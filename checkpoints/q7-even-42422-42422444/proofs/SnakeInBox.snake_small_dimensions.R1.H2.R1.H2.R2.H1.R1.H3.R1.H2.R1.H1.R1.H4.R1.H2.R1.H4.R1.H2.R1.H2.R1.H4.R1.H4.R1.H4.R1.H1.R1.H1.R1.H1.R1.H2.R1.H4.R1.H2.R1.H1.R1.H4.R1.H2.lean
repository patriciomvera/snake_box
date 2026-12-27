import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s40453 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 981901273039798283) (lf 286725) (lf 286725)) (node (lf 95669055742090) (lf 8412670155297269645356) (lf 95669055742090) (lf 95669055742090)) (node (lf 15101206735) (lf 1008926170412744794) (lf 15101206735) (lf 15101206735)) (node (lf 3449251) (lf 693631314737446924) (lf 3449251) (lf 3449251))) (node (node (lf 614411) (lf 900803493190074392) (lf 614411) (lf 614411)) (node (lf 12953460881) (lf 981901273039798324) (lf 12953460881) (lf 12953460881)) (node (lf 15101305051) (lf 1130493675819008012) (lf 15101305051) (lf 15101305051)) (node (lf 3440955) (lf 7231889378995314442276) (lf 3440955) (lf 3440955))) (node (node (lf 14295408787) (lf 1116987273641295912) (lf 14295408787) (lf 14295408787)) (node (lf 1144019871287591070) (lf 8486529194683838267446) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892553) (lf 138001058660388) (lf 1892553) (lf 1892553)) (node (lf 3359083) (lf 12348801094) (lf 3359083) (lf 3359083))) (node (node (lf 10625756950164884619280) (lf 1035951066443415592) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1712329) (lf 8486484168583169130568) (lf 1712329) (lf 1712329)) (node (lf 991349) (lf 134704134553680) (lf 991349) (lf 991349)) (lf 918828891312324652))) (node (node (node (lf 1335443) (lf 119856096428122) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 8486529189186280128556) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544308438262509879316) (lf 9371972933313251541088) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3244303) (lf 855785093665898508) (lf 3244303) (lf 3244303))) (node (node (lf 13758734477) (lf 7379562404179991855128) (lf 13758734477) (lf 13758734477)) (node (lf 1499191) (lf 1117015860944044084) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424664121374) (lf 137998105296908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293511) (lf 909817289648947236) (lf 3293511) (lf 3293511))) (node (node (lf 153933305774088) (lf 918834384642424872) (lf 153933305774088) (lf 153933305774088)) (node (lf 4765294659) (lf 8265060184905422045248) (lf 4765294659) (lf 4765294659)) (node (lf 13355938164155175485482) (lf 138001058676774) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3449251)) (node (node (lf 12013887651) (lf 918828887084269612) (lf 12013887651) (lf 12013887651)) (node (lf 981896882577490058) (lf 1144024264971468872) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 206716307161204) (lf 1103496271069052996) (lf 206716307161204) (lf 206716307161204)) (lf 105557411659787))) (node (node (node (lf 11074084997) (lf 1144039658134208523) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 1026920777309929524) (lf 7449468971) (lf 7449468971)) (node (lf 2039961) (lf 16845283422) (lf 2039961) (lf 2039961)) (node (lf 3162407) (lf 765696601867157530) (lf 3162407) (lf 3162407))) (node (node (lf 927837191354318986) (lf 8043699234030272217112) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 136901614297241) (lf 864791191127326774) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504023779) (lf 138001058578458) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 7231979452087373643814) (lf 3375445) (lf 3375445))) (node (node (lf 10671579283) (lf 1116998268757737512) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 981890278997311552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114718439) (lf 138001058709546) (lf 17114718439) (lf 17114718439)) (lf 3441023)) (node (node (lf 125355869642914) (lf 819749697295401004) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 1810621) (lf 138002668699728) (lf 1810621) (lf 1810621)) (lf 7113965575))) (node (node (node (lf 22541666230281) (lf 1026904284635398168) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416622125) (lf 954873077803057204) (lf 35737416622125) (lf 35737416622125)) (node (lf 50033349713947) (lf 1130507969201946632) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 7453340374375221149722) (lf 3211569) (lf 3211569))) (node (node (lf 14026940553) (lf 9371972893730832941080) (lf 14026940553) (lf 14026940553)) (node (lf 1564735) (lf 8043735279319965663286) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 134703328296992) (lf 15369543845) (lf 15369543845)) (node (lf 3342687) (lf 7674728336952530599984) (lf 3342687) (lf 3342687))) (node (node (lf 1302559) (lf 1117004865827602472) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167501956) (lf 1144019866924957760) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974965) (lf 138000521019440) (lf 974965) (lf 974965)) (lf 105557411561483)) (node (node (lf 1035927981531652258) (lf 8265042159511796252716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731147) (lf 8486511196778003169364) (lf 7449731147) (lf 7449731147)) (node (lf 17249067201) (lf 828755799051681800) (lf 17249067201) (lf 17249067201)) (lf 105562445267008)))) (node (node (node (node (lf 548875) (lf 1035944469373550603) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 9371900847131911159852) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206729) (lf 1026940568922259546) (lf 15101206729) (lf 15101206729)) (node (lf 3383707) (lf 828752500785184780) (lf 3383707) (lf 3383707))) (node (node (lf 1663115) (lf 1008889885857579032) (lf 1663115) (lf 1663115)) (node (lf 434227) (lf 116555346772020) (lf 434227) (lf 434227)) (node (lf 15101305045) (lf 1130496974353940492) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 7010555471708161441828) (lf 3350935) (lf 3350935))) (node (node (lf 954846693886673028) (lf 109955995041832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356162593) (lf 1035927976967716918) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711983305) (lf 134701180829732) (lf 16711983305) (lf 16711983305)) (node (lf 3539307) (lf 114361558089808) (lf 3539307) (lf 3539307))) (node (node (lf 1335331) (lf 1035953265466703912) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8412724213885960978504) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 134706147819630) (lf 2040053) (lf 2040053)) (lf 1008900880973791239))) (node (node (node (lf 1089541) (lf 1144034161448697946) (lf 1089541) (lf 1089541)) (node (lf 846773498580123812) (lf 1035922479409578028) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14832804037) (lf 1117015860944126048) (lf 14832804037) (lf 14832804037)) (node (lf 3178773) (lf 936849886958714892) (lf 3178773) (lf 3178773))) (node (node (lf 647199) (lf 864774698452910104) (lf 647199) (lf 647199)) (node (lf 1396180759362289702) (lf 1144039658134208564) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332690051105) (lf 137998641659924) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162443) (lf 8781559996377811468324) (lf 3162443) (lf 3162443))) (node (node (lf 1253525) (lf 1026920777309929512) (lf 1253525) (lf 1253525)) (node (lf 13624713411) (lf 9150503900445091135552) (lf 13624713411) (lf 13624713411)) (node (lf 7315693645) (lf 1130511269750145062) (lf 7315693645) (lf 7315693645)) (lf 3187075)) (node (node (lf 55528357404707) (lf 1026915279751774252) (lf 55528357404707) (lf 55528357404707)) (node (lf 59928820162635) (lf 8412670172889455689804) (lf 59928820162635) (lf 59928820162635)) (node (lf 2089211) (lf 1130534361507938372) (lf 2089211) (lf 2089211)) (lf 112155286732811))) (node (node (node (lf 13221601413) (lf 136347495776267) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 1144014369366392884) (lf 11879702699) (lf 11879702699)) (node (lf 16711852185) (lf 134699301470216) (lf 16711852185) (lf 16711852185)) (node (lf 3309863) (lf 828753601236353050) (lf 3309863) (lf 3309863))) (node (node (lf 3288473613) (lf 8043735262827291246616) (lf 3288473613) (lf 3288473613)) (node (lf 136351858475160) (lf 8486403093894271664182) (lf 136351858475160) (lf 136351858475160)) (node (lf 15504007331) (lf 1130514567479771162) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 101166478835754) (lf 3490133) (lf 3490133))) (node (node (lf 10403094669) (lf 981894675969933352) (lf 10403094669) (lf 10403094669)) (node (lf 125907840344261) (lf 8486511185782886891584) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114718383) (lf 1130514568553513002) (lf 17114718383) (lf 17114718383)) (lf 83565568262155)) (node (node (lf 125355869642884) (lf 7527136367765052981292) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301325) (lf 9371972922318135263308) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438225983) (lf 7231754255613330292744) (lf 69826438225983) (lf 69826438225983)) (lf 136348770959412))) (node (node (node (lf 79791760605864921497911300) (lf 1143997876691861528) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416572945) (lf 1035937872303685684) (lf 35737416572945) (lf 35737416572945)) (node (lf 12765561280206010400794) (lf 137997836664840) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375413) (lf 101166478606368) (lf 3375413) (lf 3375413))) (node (node (lf 1812111379) (lf 9372062965723380514840) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956087) (lf 9150539923744552026166) (lf 69823350956087) (lf 69823350956087)) (node (lf 65428391780391) (lf 138002265882656) (lf 65428391780391) (lf 65428391780391)) (node (lf 3514795) (lf 104465953243198) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 1026937269984591912) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 8412634141893413404744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 134701986332720) (lf 974899) (lf 974899)) (lf 123151745089543)) (node (node (lf 26940786647049) (lf 9150485875051465343020) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 8486529211176512684116) (lf 14027448523) (lf 14027448523)) (node (lf 2105569) (lf 882806691161735176) (lf 2105569) (lf 2105569)) (lf 1117002668079775816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009265149542484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 981879283881033772) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 9150621008329054142554) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 7453223273088327909388) (lf 3260681) (lf 3260681))) (node (node (lf 81000834017446539126980612) (lf 1116976278525083672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 1026940568519524404) (lf 12282388643) (lf 12282388643)) (node (lf 1810645) (lf 1103489670241091596) (lf 1810645) (lf 1810645)) (node (lf 3522881) (lf 882806693040783396) (lf 3522881) (lf 3522881))) (node (node (lf 1302681) (lf 123151745187880) (lf 1302681) (lf 1302681)) (node (lf 106115691389105) (lf 1144014369366818870) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030211084331) (lf 134701181026340) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359091) (lf 7674728344649111994430) (lf 3359091) (lf 3359091))) (node (node (lf 3422904355) (lf 1117019159478976552) (lf 3422904355) (lf 3422904355)) (node (lf 99740291179273090748661770) (lf 8486529204579442917448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 134702925660222) (lf 8121147495) (lf 8121147495)) (lf 1035922479140667403))) (node (node (node (lf 4630585349) (lf 1117015860944044039) (lf 4630585349) (lf 4630585349)) (node (lf 846773498580074636) (lf 1144008871808679980) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1745097) (lf 1117018059967381604) (lf 1745097) (lf 1745097)) (node (lf 3195163) (lf 828753600833699860) (lf 3195163) (lf 3195163))) (node (node (lf 1433745) (lf 8043681219631762702360) (lf 1433745) (lf 1433745)) (node (lf 12416639143) (lf 136347495776308) (lf 12416639143) (lf 12416639143)) (node (lf 1585320401457348640) (lf 134702523645972) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3457357) (lf 828759099599880230) (lf 3457357) (lf 3457357))) (node (node (lf 101715094446217) (lf 900825483422728232) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 8412670166292385923136) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 1103496269055787046) (lf 69826438324327) (lf 69826438324327)) (lf 3416479)) (node (node (lf 55528894308389) (lf 1144008871808237612) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 8265123241897275113548) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105595) (lf 16442441798) (lf 2105595) (lf 2105595)) (lf 119852807651335))) (node (node (node (lf 7231862348606289805445) (lf 774702701744554008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452199) (lf 981890277923356724) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 1103473177297993736) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 765696605356900378) (lf 3195179) (lf 3195179))) (node (node (lf 5435957257) (lf 981868288764755992) (lf 5435957257) (lf 5435957257)) (node (lf 3422904347) (lf 7822338321638029361206) (lf 3422904347) (lf 3422904347)) (node (lf 55531981545509) (lf 134701180551200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440987) (lf 1071957877793341482) (lf 3440987) (lf 3440987))) (node (node (lf 12684796045) (lf 109958276907048) (lf 12684796045) (lf 12684796045)) (node (lf 117111747289221) (lf 8486529200181396406336) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958065) (lf 101166881873968) (lf 1958065) (lf 1958065)) (lf 1008889885857349643)) (node (node (lf 88859811084653856798556166) (lf 8412580083304722071596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990906280989720716) (lf 9372062994310682837068) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1720444884026638398) (lf 101164196823048) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1116992772475125814))) (node (node (node (lf 900803498022609028) (lf 7379472332187444281368) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11215908654132681310224) (lf 954875276826345524) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 137453651968154) (lf 134699301978120) (lf 137453651968154) (lf 137453651968154)) (node (lf 3506485) (lf 12348604448) (lf 3506485) (lf 3506485))) (node (node (lf 10403094675) (lf 900814488306286632) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117047) (lf 8486484158687564480566) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400238163494748198) (lf 138004682096672) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 1071961177267748926) (lf 3457381) (lf 3457381))) (node (node (lf 12819095707) (lf 1144030862041055272) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 8043735289215570313288) (lf 44535120453641) (lf 44535120453641)) (node (lf 13651122103079349665842) (lf 138001461477438) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 126453166161960)) (node (node (lf 3154485291) (lf 8265060173910305767468) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 1035944469642133588) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 101164197330952) (lf 3195139) (lf 3195139)) (lf 981896878281670732)))) (node (node (node (node (lf 1597573) (lf 1026940568519524363) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292772) (lf 8486511174787770613804) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995624981) (lf 9372063002007264231514) (lf 51132995624981) (lf 51132995624981)) (node (lf 3244301) (lf 7453250294686092181516) (lf 3244301) (lf 3244301))) (node (node (lf 13758505101) (lf 8264961083723387158552) (lf 13758505101) (lf 13758505101)) (node (lf 1387172460461703188) (lf 1144034160575987764) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701903) (lf 1130514566540247052) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227973) (lf 101166076379172) (lf 3227973) (lf 3227973))) (node (node (lf 1499295) (lf 136347495333928) (lf 1499295) (lf 1499295)) (node (lf 1153027620231151792) (lf 900825485704495168) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13355938164705535475786) (lf 1130496976098770982) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3252619)) (node (node (lf 15235063971) (lf 1144050653250650152) (lf 15235063971) (lf 15235063971)) (node (lf 120410416439491) (lf 1035937872572366920) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986798647) (lf 1130517868430622782) (lf 7986798647) (lf 7986798647)) (lf 1116987273641295883))) (node (node (node (lf 4630683653) (lf 1035953265466703883) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 918834384642424884) (lf 4228259887) (lf 4228259887)) (node (lf 2040033) (lf 9372063008604333998182) (lf 2040033) (lf 2040033)) (node (lf 3211553) (lf 101165002440724) (lf 3211553) (lf 3211553))) (node (node (lf 1695883) (lf 900803495471939608) (lf 1695883) (lf 1695883)) (node (lf 12819292327) (lf 8043645207327418089526) (lf 12819292327) (lf 12819292327)) (node (lf 1859683) (lf 1130493676758532122) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 909828290939273254) (lf 3244369) (lf 3244369))) (node (node (lf 1269787) (lf 1008911876090232872) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 9371900858127027437632) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438291535) (lf 1103512761730449446) (lf 69826438291535) (lf 69826438291535)) (lf 3539325)) (node (node (lf 88255274378863047984037892) (lf 8043600165833586163756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 9150566957436944203852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2105565) (lf 1130517869235929162) (lf 2105565) (lf 2105565)) (lf 125351036878859))) (node (node (node (lf 1122313) (lf 918817891967893528) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 105560230330420) (lf 16040452263) (lf 16040452263)) (node (lf 51133398212635) (lf 1130500272620437512) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440941) (lf 909828290133966874) (lf 3440941) (lf 3440941))) (node (node (lf 9731940489) (lf 8486511163792654336024) (lf 9731940489) (lf 9731940489)) (node (lf 172626681348122) (lf 8486421108292781178934) (lf 172626681348122) (lf 172626681348122)) (node (lf 107598678076771388835266596) (lf 138000520839200) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162463) (lf 909828291610361904) (lf 3162463) (lf 3162463))) (node (node (lf 120958896783508) (lf 981896874993221672) (lf 120958896783508) (lf 120958896783508)) (node (lf 7822338331541218279556) (lf 1035933474525855808) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105521) (lf 1130507971886301232) (lf 2105521) (lf 2105521)) (lf 94560953106439)) (node (node (lf 100067236438178) (lf 9371810775139363586092) (lf 100067236438178) (lf 100067236438178)) (node (lf 6376005711) (lf 981901274113589332) (lf 6376005711) (lf 6376005711)) (node (lf 140204511707326) (lf 738665110377365512) (lf 140204511707326) (lf 140204511707326)) (lf 981890277923356683))) (node (node (node (lf 1138699) (lf 9150359763266782461976) (lf 1138699) (lf 1138699)) (node (lf 12953460911) (lf 1035940071326974004) (lf 12953460911) (lf 12953460911)) (node (lf 6241869901) (lf 1130488178260787212) (lf 6241869901) (lf 6241869901)) (node (lf 3424567) (lf 130854232637472) (lf 3424567) (lf 3424567))) (node (node (lf 1220629) (lf 1008900880973791272) (lf 1220629) (lf 1220629)) (node (lf 140200551833759) (lf 8412724203990356328502) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 1130496975964553252) (lf 1892581) (lf 1892581)) (node (lf 3408231) (lf 107764488323140) (lf 3408231) (lf 3408231))) (node (node (lf 35736342700049) (lf 119853881704488) (lf 35736342700049) (lf 35736342700049)) (node (lf 114912455598217) (lf 9150539933640156676168) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056419) (lf 16845832262) (lf 2056419) (lf 2056419)) (lf 139646432772107)) (node (node (lf 7181000739) (lf 9150503889449974857772) (lf 7181000739) (lf 7181000739)) (node (lf 12396644407632502292496) (lf 1144030862041235540) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3285391) (lf 7674701293364533772296) (lf 3285391) (lf 3285391)) (lf 112159515033676))))) (node (node (node (node (node (lf 548869) (lf 981901276328181844) (lf 548869) (lf 548869)) (node (lf 94569476931722) (lf 8486457131592242069548) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027432137) (lf 9150593986731289870426) (lf 14027432137) (lf 14027432137)) (node (lf 3482023) (lf 8781343810401557757964) (lf 3482023) (lf 3482023))) (node (node (lf 1155211) (lf 918817891967991832) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 1008922871206674484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853205) (lf 1103473177566429196) (lf 14832853205) (lf 14832853205)) (node (lf 3473723) (lf 765702101304426532) (lf 3473723) (lf 3473723))) (node (node (lf 10268876933) (lf 1144008871808172072) (lf 10268876933) (lf 10268876933)) (node (lf 9371810785588483047582) (lf 1026920777712959542) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16711999689) (lf 1103486373316771876) (lf 16711999689) (lf 16711999689)) (node (lf 3391851) (lf 130854232637510) (lf 3391851) (lf 3391851))) (node (node (lf 10625756967207516225552) (lf 123152416636968) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027399305) (lf 981894677043822664) (lf 14027399305) (lf 14027399305)) (node (lf 958565) (lf 138002669437008) (lf 958565) (lf 958565)) (lf 954857688331354156))) (node (node (node (lf 1597587) (lf 1117012562409111563) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1026915280154820652) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308434414017740820) (lf 1035951066711900256) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260687) (lf 882806691430170636) (lf 3260687) (lf 3260687))) (node (node (lf 7527046280383705464964) (lf 8043645190834743672856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638307680295) (lf 1144037459110920244) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913288357932668928030) (lf 1103512759985618956) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3342663) (lf 936838887815823396) (lf 3342663) (lf 3342663))) (node (node (lf 1261025489527668744) (lf 954863182198259752) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 5033730115) (lf 8412634137495366893632) (lf 5033730115) (lf 5033730115)) (node (lf 7315742821) (lf 1103486373450989606) (lf 7315742821) (lf 7315742821)) (lf 3473785)) (node (node (lf 15235113123) (lf 954857684640104492) (lf 15235113123) (lf 15235113123)) (node (lf 981897982089117834) (lf 9372062992111659581512) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 25233924212) (lf 134703328510020) (lf 25233924212) (lf 25233924212)) (lf 105562444922932))) (node (node (node (lf 13221568645) (lf 126450951569419) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 1035927976698888244) (lf 4228243495) (lf 4228243495)) (node (lf 15101239497) (lf 1130480481410842632) (lf 15101239497) (lf 15101239497)) (node (lf 3211559) (lf 101165404782618) (lf 3211559) (lf 3211559))) (node (node (lf 1187857) (lf 8412634115505134338072) (lf 1187857) (lf 1187857)) (node (lf 136902151184537) (lf 9150449851752004452406) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789635) (lf 1130507970409906202) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 7674755353052736733222) (lf 3391829) (lf 3391829))) (node (node (lf 14698143899) (lf 1144019866924613672) (lf 14698143899) (lf 14698143899)) (node (lf 117111747289283) (lf 9150566950839874437184) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911055) (lf 1130507971483648042) (lf 16040911055) (lf 16040911055)) (lf 3473791)) (node (node (lf 1026915284114751620) (lf 9150404810258172526636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058959936684220) (lf 1103512764549021776) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 7113965579))) (node (node (node (lf 40134926082057) (lf 1035911484024356888) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 981894675969933364) (lf 35737416622121) (lf 35737416622121)) (node (lf 12765570287955625001034) (lf 1103489669972656136) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244337) (lf 101166075904032) (lf 3244337) (lf 3244337))) (node (node (lf 14027202705) (lf 9150620972045170425880) (lf 14027202705) (lf 14027202705)) (node (lf 4362592311) (lf 8265096208204882935862) (lf 4362592311) (lf 4362592311)) (node (lf 1099004218327990436) (lf 138001863180320) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408225) (lf 936845484885590064) (lf 3408225) (lf 3408225))) (node (node (lf 2214846491) (lf 1144026463994478632) (lf 2214846491) (lf 2214846491)) (node (lf 12027628456416746422278) (lf 9372062987713613070400) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 958547) (lf 1130514568956166192) (lf 958547) (lf 958547)) (lf 109960491499560)) (node (node (lf 26940786663461) (lf 8412616112101741101100) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 1008922871877861460) (lf 6375989319) (lf 6375989319)) (node (lf 2105593) (lf 828759097586614280) (lf 2105593) (lf 2105593)) (lf 1116998268757737483)))) (node (node (node (node (lf 286739) (lf 1035944471856726100) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 8265123224305089069100) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399313) (lf 9150612001129799385178) (lf 14027399313) (lf 14027399313)) (node (lf 3178761) (lf 7010501415318493364236) (lf 3178761) (lf 3178761))) (node (node (lf 1155085) (lf 1026904284635496472) (lf 1155085) (lf 1155085)) (node (lf 450611) (lf 1117009263874179124) (lf 450611) (lf 450611)) (node (lf 15101305037) (lf 1130500272888872972) (lf 15101305037) (lf 15101305037)) (node (lf 3375425) (lf 792723699068698660) (lf 3375425) (lf 3375425))) (node (node (lf 12282175635) (lf 112155286732840) (lf 12282175635) (lf 12282175635)) (node (lf 175926223028272) (lf 9150620988537844842550) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040009) (lf 137999715713060) (lf 2040009) (lf 2040009)) (node (lf 3285391) (lf 1071971072872398928) (lf 3285391) (lf 3285391))) (node (node (lf 2617548835) (lf 125351439925288) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 8486511190180933402696) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 138004682702958) (lf 2007269) (lf 2007269)) (lf 1008900880973791243))) (node (node (node (lf 872488965) (lf 1026943869671735392) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 9150620983040286703660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295802005) (lf 1144037459111002208) (lf 14295802005) (lf 14295802005)) (node (lf 3408153) (lf 7453340366678639755276) (lf 3408153) (lf 3408153))) (node (node (lf 81605370723245044590002182) (lf 9150449835259330035736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091763) (lf 126450951569460) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332689952801) (lf 1103472078591655956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 828755801064947750) (lf 3195211) (lf 3195211))) (node (node (lf 12416393353) (lf 100062672109608) (lf 12416393353) (lf 12416393353)) (node (lf 15235326147) (lf 9371864829330008408128) (lf 15235326147) (lf 15235326147)) (node (lf 7315693613) (lf 134701315047462) (lf 7315693613) (lf 7315693613)) (lf 3219847)) (node (node (lf 55528894275619) (lf 1035922479140732972) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 954875278302806092) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056411) (lf 138002265882694) (lf 2056411) (lf 2056411)) (lf 112159514787892))) (node (node (node (lf 11074183301) (lf 136348770959466) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 900825483422728244) (lf 11879702695) (lf 11879702695)) (node (lf 15101141145) (lf 137997836353544) (lf 15101141145) (lf 15101141145)) (node (lf 3408169) (lf 828755800259641370) (lf 3408169) (lf 3408169))) (node (node (lf 5435957261) (lf 8412670144302153367576) (lf 5435957261) (lf 5435957261)) (node (lf 1116998273120780440) (lf 900819988146356278) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1035953273856082082) (lf 1130517866014703642) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539285) (lf 909828291207708714) (lf 3539285) (lf 3539285))) (node (node (lf 12684845205) (lf 1008916274136809512) (lf 12684845205) (lf 12684845205)) (node (lf 112713432342661) (lf 1008911876761583680) (lf 112713432342661) (lf 112713432342661)) (node (lf 1144045712428351662) (lf 1130517867088445482) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 774702701744422923)) (node (node (lf 1368103) (lf 7822284272944942678060) (lf 1368103) (lf 1368103)) (node (lf 990906280989769924) (lf 9150621000632472748108) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1720444884563640414) (lf 7453115184498247565320) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 139646432870411))) (node (node (node (lf 84122371432581) (lf 774702702281457688) (lf 84122371432581) (lf 84122371432581)) (node (lf 91880723694654925561987088) (lf 109958276907060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 137453719216330) (lf 1130514566271811592) (lf 137453719216330) (lf 137453719216330)) (node (lf 3391797) (lf 101166881308704) (lf 3391797) (lf 3391797))) (node (node (lf 5570207763) (lf 94561490010152) (lf 5570207763) (lf 5570207763)) (node (lf 8523341879) (lf 9371900852629469298742) (lf 8523341879) (lf 8523341879)) (node (lf 61029808136231) (lf 134704133701664) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 909831590682116158) (lf 3375461) (lf 3375461))) (node (node (lf 6375596059) (lf 1035944469373550632) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 8486421118188385828936) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 138000521216048) (lf 811091) (lf 811091)) (lf 123151745089547)) (node (node (lf 1333088032240467976) (lf 9371846803936382615596) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040730831) (lf 1026937270387376212) (lf 16040730831) (lf 16040730831)) (node (lf 2105537) (lf 101164197134344) (lf 2105537) (lf 2105537)) (lf 954875276826345483)))) (node (node (node (node (lf 1138821) (lf 1144030862041055243) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 9150566939844758159404) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470404363979179180050) (lf 9371981937213971415130) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3326217) (lf 828753600296828940) (lf 3326217) (lf 3326217))) (node (node (lf 9887797121270329483274) (lf 1143997876691959832) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12282388627) (lf 1035947767908483124) (lf 12282388627) (lf 12282388627)) (node (lf 1810637) (lf 1130511268005314572) (lf 1810637) (lf 1810637)) (node (lf 3547567) (lf 101166076182564) (lf 3547567) (lf 3547567))) (node (node (lf 1499289) (lf 125351036878888) (lf 1499289) (lf 1499289)) (node (lf 869299194305118384) (lf 9372062982216054931510) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930565173323) (lf 137999715909668) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391859) (lf 936853181466984510) (lf 3391859) (lf 3391859))) (node (node (lf 11208532131) (lf 1144040757645852712) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1026930673317609544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 138001460543550) (lf 8121147447) (lf 8121147447)) (lf 1035922481624170540))) (node (node (node (lf 1409392645) (lf 1117015860944044043) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 2040021) (lf 1144039658134257764) (lf 2040021) (lf 2040021)) (node (lf 3277083) (lf 828755799856988180) (lf 3277083) (lf 3277083))) (node (node (lf 1695889) (lf 8265042148516679974936) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 139646433312820) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401323032608) (lf 138001058529300) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3490125) (lf 855785095410728998) (lf 3490125) (lf 3490125))) (node (node (lf 10268876937) (lf 918839882200645672) (lf 10268876937) (lf 10268876937)) (node (lf 55530236715075) (lf 8486457142587358347328) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076833871) (lf 1130517866820010022) (lf 61030076833871) (lf 61030076833871)) (lf 3441021)) (node (node (lf 29140078338053) (lf 7084369473998944649260) (lf 29140078338053) (lf 29140078338053)) (node (lf 51132727140421) (lf 8412697194487219961932) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056413) (lf 16845094982) (lf 2056413) (lf 2056413)) (lf 119852807651339))) (node (node (node (lf 73735) (lf 83566373699608) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 1008911876090232884) (lf 12819226795) (lf 12819226795)) (node (lf 52233044189259) (lf 1130494775062216712) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244331) (lf 828759098794573850) (lf 3244331) (lf 3244331))) (node (node (lf 3288604689) (lf 9150566928849641881624) (lf 3288604689) (lf 3288604689)) (node (lf 172627486720042) (lf 8043699250522946633782) (lf 172627486720042) (lf 172627486720042)) (node (lf 13134604257418382426180) (lf 134701314785312) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473755) (lf 855785096081817648) (lf 3473755) (lf 3473755))) (node (node (lf 14832279693) (lf 1117002666804314152) (lf 14832279693) (lf 14832279693)) (node (lf 125907840311429) (lf 1026926275271098432) (lf 125907840311429) (lf 125907840311429)) (node (lf 17248936113) (lf 134702523875376) (lf 17248936113) (lf 17248936113)) (lf 1035911484024225803)) (node (node (lf 88859811120685952419553286) (lf 8486367059599694495788) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 8265123246295321624660) (lf 1695823) (lf 1695823)) (node (lf 140754603163886) (lf 909801896485847048) (lf 140754603163886) (lf 140754603163886)) (lf 1144014369366392843))) (node (node (node (lf 109960827576452) (lf 8043555118842196099096) (lf 109960827576452) (lf 109960827576452)) (node (lf 11215908654132547092496) (lf 981896874993221684) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1810525) (lf 137997836861448) (lf 1810525) (lf 1810525)) (node (lf 3522869) (lf 111063023042592) (lf 3522869) (lf 3522869))) (node (node (lf 12013707411) (lf 918828887084204072) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117039) (lf 981884781439172662) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007335) (lf 1103473179177041956) (lf 15504007335) (lf 15504007335)) (node (lf 3506533) (lf 107764488126532) (lf 3506533) (lf 3506533))) (node (node (lf 1564831) (lf 1008926169741606952) (lf 1564831) (lf 1564831)) (node (lf 44535120437257) (lf 8412670170690432434248) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056437) (lf 134703329247300) (lf 2056437) (lf 2056437)) (lf 9329000488)) (node (node (lf 3020251171) (lf 8412634126500250615852) (lf 3020251171) (lf 3020251171)) (node (lf 53331750395977) (lf 9150621005030519259220) (lf 53331750395977) (lf 53331750395977)) (node (lf 3219847) (lf 1071957875511640072) (lf 3219847) (lf 3219847)) (lf 1008918476045942860)))) (node (node (node (node (lf 1204363) (lf 1026940571136852058) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 1008900881645305900) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 46734814781461) (lf 8486529217773582450784) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326221) (lf 765688908775505932) (lf 3326221) (lf 3326221))) (node (node (lf 112711552868493) (lf 8412535036313332006936) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716796102272647188) (lf 1026943867054456884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825364451407) (lf 1103496267310956556) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162439) (lf 1071957877390688292) (lf 3162439) (lf 3162439))) (node (node (lf 100066162573458) (lf 139646432870440) (lf 100066162573458) (lf 100066162573458)) (node (lf 1153027620231119024) (lf 9150485886046581620800) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13355938164705535475754) (lf 1103478676869480486) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3375481)) (node (node (lf 11476983971) (lf 819749693805723692) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 9150620998433449492552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2039929) (lf 138001460740158) (lf 2039929) (lf 2039929)) (lf 1116987274916986924))) (node (node (node (lf 4630814725) (lf 125351439925259) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 954863182198259764) (lf 7449485359) (lf 7449485359)) (node (lf 1843353) (lf 1144050653250650218) (lf 1843353) (lf 1843353)) (node (lf 3244321) (lf 936849887495585812) (lf 3244321) (lf 3244321))) (node (node (lf 1433759) (lf 9150485864056349065240) (lf 1433759) (lf 1433759)) (node (lf 855785096552530086) (lf 8265006136212335362102) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6913040483) (lf 1130494776270176282) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 936849888703545382) (lf 3342673) (lf 3342673))) (node (node (lf 6107160603) (lf 1026926274868150312) (lf 6107160603) (lf 6107160603)) (node (lf 55531042054213) (lf 8265123235300205346880) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438291503) (lf 1130534359494672422) (lf 69826438291503) (lf 69826438291503)) (lf 3359103)) (node (node (lf 125905692565667) (lf 8264961094718503436332) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939107644646129676) (lf 9371927886321861476428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105533) (lf 138002266046538) (lf 2105533) (lf 2105533)) (lf 125353654517812))) (node (node (node (lf 22541666164741) (lf 954846689523728408) (lf 22541666164741) (lf 22541666164741)) (node (lf 16040583343) (lf 1116998268757737524) (lf 16040583343) (lf 16040583343)) (node (lf 52232909905995) (lf 134702523547656) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457325) (lf 936849887898239002) (lf 3457325) (lf 3457325))) (node (node (lf 11879456909) (lf 9150593950447406153752) (lf 11879456909) (lf 11879456909)) (node (lf 12953559213) (lf 918834386655871030) (lf 12953559213) (lf 12953559213)) (node (lf 13134604257418382180388) (lf 16443179040) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3244383) (lf 936849889374634032) (lf 3244383) (lf 3244383))) (node (node (lf 120958896783500) (lf 1008918473160097832) (lf 120958896783500) (lf 120958896783500)) (node (lf 8412634141899923931268) (lf 9150620994035402981440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1712305) (lf 1103489672657010736) (lf 1712305) (lf 1712305)) (lf 94560953106443)) (node (node (lf 126455515504802) (lf 7527172396562072010796) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449747535) (lf 9150566961834990714964) (lf 7449747535) (lf 7449747535)) (node (lf 17249067257) (lf 7453223270889304653832) (lf 17249067257) (lf 17249067257)) (lf 981890281211904064))) (node (node (node (lf 106507) (lf 9371720692151699734552) (lf 106507) (lf 106507)) (node (lf 106114751766673) (lf 112157300195380) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321749) (lf 134699569905676) (lf 6510321749) (lf 6510321749)) (node (lf 3522871) (lf 6272640672762163413028) (lf 3522871) (lf 3522871))) (node (node (lf 46732801155093) (lf 1026915279751708712) (lf 46732801155093) (lf 46732801155093)) (node (lf 864796144030826654) (lf 8486511180285328752694) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711999717) (lf 1103478676735262756) (lf 16711999717) (lf 16711999717)) (node (lf 3424615) (lf 1071964475802632260) (lf 3424615) (lf 3424615))) (node (node (lf 53330676293657) (lf 1117012562409111592) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646789) (lf 9371900862525073948744) (lf 1646789) (lf 1646789)) (node (lf 2056371) (lf 134703731900490) (lf 2056371) (lf 2056371)) (lf 94567328546860)) (node (node (lf 90068884478223274941366282) (lf 9371864818334892130348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502259728) (lf 9372062998708729348180) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163)) (lf 1117004865827602443))))) (node (node (node (node (node (lf 548871) (lf 1008922874092453972) (lf 548871) (lf 548871)) (node (lf 95668988559498) (lf 954857686116761644) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101206733) (lf 9371954915616207143002) (lf 15101206733) (lf 15101206733)) (node (lf 3514795) (lf 882782497342226444) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 954846689523826712) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 1026937269984591924) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 1130494775330652172) (lf 14832853197) (lf 14832853197)) (node (lf 3506491) (lf 7453250307880231714852) (lf 3506491) (lf 3506491))) (node (node (lf 14295441557) (lf 100059182432296) (lf 14295441557) (lf 14295441557)) (node (lf 1144019320927797406) (lf 9150611981338590085174) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 2040037) (lf 1130507971080994852) (lf 2040037) (lf 2040037)) (node (lf 3441003) (lf 936859785516154954) (lf 3441003) (lf 3441003))) (node (node (lf 87046201075363972919787536) (lf 1117015860944044072) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14027399305) (lf 9150566955237920948296) (lf 14027399305) (lf 14027399305)) (node (lf 958549) (lf 16443179102) (lf 958549) (lf 958549)) (lf 981879282806915079))) (node (node (node (lf 1597603) (lf 1117012563684425818) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 9150611975841031946284) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726246480931749908) (lf 9150621011627589025888) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3293455) (lf 101164465569804) (lf 3293455) (lf 3293455))) (node (node (lf 253969) (lf 8265006119719660945432) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 125351439925300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357382577569822) (lf 1130534357749841932) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3457353) (lf 7674755351953225105444) (lf 3457353) (lf 3457353))) (node (node (lf 10268876937) (lf 981884780365135912) (lf 10268876937) (lf 10268876937)) (node (lf 5570601027) (lf 8486421113790339317824) (lf 5570601027) (lf 5570601027)) (node (lf 7315742797) (lf 1130507971215212582) (lf 7315742797) (lf 7315742797)) (lf 3506553)) (node (node (lf 8338730055520019054755) (lf 981879282806980652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 8043735291414593568844) (lf 1679437) (lf 1679437)) (node (lf 2105593) (lf 138001863393348) (lf 2105593) (lf 2105593)) (lf 109955995041803))) (node (node (node (lf 10000375941) (lf 1117019159478976523) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 100062672109620) (lf 7449468967) (lf 7449468967)) (node (lf 16711950549) (lf 1130484879457419272) (lf 16711950549) (lf 16711950549)) (node (lf 3227943) (lf 828752501724708890) (lf 3227943) (lf 3227943))) (node (node (lf 1140957193) (lf 918817893981454360) (lf 1140957193) (lf 1140957193)) (node (lf 105565532897432) (lf 8043681236124437119030) (lf 105565532897432) (lf 105565532897432)) (node (lf 15369789603) (lf 1130511268944838682) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 828759099868315690) (lf 3424597) (lf 3424597))) (node (node (lf 14698111123) (lf 918844280247222312) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311491) (lf 9371927879724791709760) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911023) (lf 1130511270018580522) (lf 16040911023) (lf 16040911023)) (lf 3506559)) (node (node (lf 125355399856260) (lf 9371765739143089799212) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510062301381) (lf 1026932872340865100) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089087) (lf 1130534362313244752) (lf 2089087) (lf 2089087)) (lf 9329000500))) (node (node (node (lf 79790579942186610048679940) (lf 83569997578264) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 1008916274136809524) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765570287955625000986) (lf 1130511267736879112) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260721) (lf 909817289648668704) (lf 3260721) (lf 3260721))) (node (node (lf 936845489248239752) (lf 1116976278525526040) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362592287) (lf 8412670160794827784246) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 16442245152) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 7674755358550294872112) (lf 3440993) (lf 3440993))) (node (node (lf 4228128799) (lf 981901273039798312) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 7822338331533634011208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 1103496269726875696) (lf 974947) (lf 974947)) (lf 116557561364520)) (node (node (lf 22542605918217) (lf 8486403088396713525292) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 9150593983432754987092) (lf 7449731143) (lf 7449731143)) (node (lf 17249018081) (lf 7674638242969750470664) (lf 17249018081) (lf 17249018081)) (lf 1116998270033264704)))) (node (node (node (node (lf 548883) (lf 116555346771979) (lf 548883) (lf 548883)) (node (lf 59926672416811) (lf 8412697176895033917484) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206673) (lf 9371972930014716657754) (lf 15101206673) (lf 15101206673)) (node (lf 3211529) (lf 7231862344203410636812) (lf 3211529) (lf 3211529))) (node (node (lf 9887652990688889487364) (lf 1035911484024455192) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 417827) (lf 1144030862041055284) (lf 417827) (lf 417827)) (node (lf 1843421) (lf 134702523580428) (lf 1843421) (lf 1843421)) (node (lf 3408193) (lf 7453277329477995986980) (lf 3408193) (lf 3408193))) (node (node (lf 1253523) (lf 116553870114856) (lf 1253523) (lf 1253523)) (node (lf 175926223028256) (lf 9371981917422762115126) (lf 175926223028256) (lf 175926223028256)) (node (lf 136354878750920) (lf 1130514568150859812) (lf 136354878750920) (lf 136354878750920)) (node (lf 3309935) (lf 130854232637534) (lf 3309935) (lf 3309935))) (node (node (lf 2885984291) (lf 1117018059967332392) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1008916274808094792) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 1103489673596534846) (lf 2007253) (lf 2007253)) (lf 1026915279751708679))) (node (node (node (lf 1409359877) (lf 1035951066443415563) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580123788) (lf 9371981911925203976236) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1098999269653250196) (lf 9372063005305799114848) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3490073) (lf 828752501322055700) (lf 3490073) (lf 3490073))) (node (node (lf 1187979) (lf 7527172385566955733016) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 1117019159478976564) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332555735073) (lf 1130493676355878932) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260747) (lf 7231889380094826070054) (lf 3260747) (lf 3260747))) (node (node (lf 1253513) (lf 1116992771199516712) (lf 1253513) (lf 1253513)) (node (lf 15235375299) (lf 8043735284817523802176) (lf 15235375299) (lf 15235375299)) (node (lf 7315497005) (lf 137999849930790) (lf 7315497005) (lf 7315497005)) (lf 3375485)) (node (node (lf 29140078370853) (lf 94565113954348) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132458688581) (lf 9150539935839179931724) (lf 51132458688581) (lf 51132458688581)) (node (lf 893021) (lf 134704133701702) (lf 893021) (lf 893021)) (lf 116553870114823))) (node (node (node (lf 13221666949) (lf 139646433312779) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 918839882200645684) (lf 12819243183) (lf 12819243183)) (node (lf 16711950489) (lf 1103472077786349576) (lf 16711950489) (lf 16711950489)) (node (lf 3424553) (lf 7453250302382673575962) (lf 3424553) (lf 3424553))) (node (node (lf 2214731785) (lf 9150539907251877609496) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261784) (lf 9150485880549023481910) (lf 136352328261784) (lf 136352328261784)) (node (lf 1876069) (lf 137999044821018) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 936849888971980842) (lf 3359067) (lf 3359067))) (node (node (lf 12684845197) (lf 1026930672914726952) (lf 12684845197) (lf 12684845197)) (node (lf 125908377215173) (lf 9150593972437638709312) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105583) (lf 138000118562858) (lf 2105583) (lf 2105583)) (lf 83572212269080)) (node (node (lf 56628540153895) (lf 8043645201829859950636) (lf 56628540153895) (lf 56628540153895)) (node (lf 990906280989769868) (lf 1117004865827848268) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1720444884563640382) (lf 828743704423596040) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 864791188308672523))) (node (node (node (lf 110511187435657) (lf 6715389545532692463640) (lf 110511187435657) (lf 110511187435657)) (node (lf 11215841098488869093392) (lf 1117002666804314164) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 137453719216282) (lf 1103496267042521096) (lf 137453719216282) (lf 137453719216282)) (node (lf 3424565) (lf 104465953177632) (lf 3424565) (lf 3424565))) (node (node (lf 3422773267) (lf 819749693805658152) (lf 3422773267) (lf 3422773267)) (node (lf 106115691372719) (lf 8265123229802647207990) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219142) (lf 138002668584992) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391845) (lf 936853188446388286) (lf 3391845) (lf 3391845))) (node (node (lf 6375858207) (lf 116555346772008) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 918844282260521032) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 1130534360165761072) (lf 811059) (lf 811059)) (lf 125353654517800)) (node (node (lf 1333091880732491784) (lf 7822338316140471222316) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714443) (lf 9150611997831264501844) (lf 16040714443) (lf 16040714443)) (node (lf 17248821441) (lf 909828288926007304) (lf 17248821441) (lf 17248821441)) (lf 954875280517398604)))) (node (node (node (node (lf 1204357) (lf 1008926169741606923) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 9371927868729675431980) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 1117012562409242714) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 828755799320117260) (lf 3178765) (lf 3178765))) (node (node (lf 9731940485) (lf 7527091320773662916632) (lf 9731940485) (lf 9731940485)) (node (lf 100067571941522) (lf 119853881704500) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332690034767) (lf 134699570216972) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178821) (lf 909828290805055524) (lf 3178821) (lf 3178821))) (node (node (lf 1302675) (lf 126450682724392) (lf 1302675) (lf 1302675)) (node (lf 9445602264933595545776) (lf 8412616123096857378880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930565173291) (lf 1103512761596231716) (lf 59930565173291) (lf 59930565173291)) (lf 3424627)) (node (node (lf 11476967587) (lf 136347495776296) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 9150611991234194735176) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800679) (lf 1130514569895690302) (lf 8523800679) (lf 8523800679)) (lf 94565113888775))) (node (node (node (lf 2483134469) (lf 1117015862219309152) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 864791188308672564) (lf 3288719403) (lf 3288719403)) (node (lf 1745049) (lf 9372063007504822370404) (lf 1745049) (lf 1745049)) (node (lf 3293467) (lf 855785094202769428) (lf 3293467) (lf 3293467))) (node (node (lf 1302667) (lf 8412616101106624823320) (lf 1302667) (lf 1302667)) (node (lf 12819292339) (lf 1144050653250650164) (lf 12819292339) (lf 12819292339)) (node (lf 15101305041) (lf 1130534358286712852) (lf 15101305041) (lf 15101305041)) (node (lf 3178833) (lf 882806693175001126) (lf 3178833) (lf 3178833))) (node (node (lf 12416393365) (lf 954868679756480552) (lf 12416393365) (lf 12416393365)) (node (lf 55531042021443) (lf 954868681233039424) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826438324303) (lf 134701315244070) (lf 69826438324303) (lf 69826438324303)) (lf 3473789)) (node (node (lf 55528894341157) (lf 7527091331768779194412) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162629) (lf 8486484170782192386124) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056381) (lf 134706147213382) (lf 2056381) (lf 2056381)) (lf 119856096297012))) (node (node (node (lf 319495) (lf 819738698689347608) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 1026926274868150324) (lf 16040452267) (lf 16040452267)) (node (lf 52233044189211) (lf 1130496974085505032) (lf 52233044189211) (lf 52233044189211)) (node (lf 3375405) (lf 855785094605422618) (lf 3375405) (lf 3375405))) (node (node (lf 5436088337) (lf 9371927857734559154200) (lf 5436088337) (lf 5436088337)) (node (lf 172627486720026) (lf 8265060179407863906358) (lf 172627486720026) (lf 172627486720026)) (node (lf 13134604257418382426148) (lf 137999849668640) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490139) (lf 882806693846089776) (lf 3490139) (lf 3490139))) (node (node (lf 103364428988556) (lf 1144024264971190312) (lf 103364428988556) (lf 103364428988556)) (node (lf 125908377182341) (lf 9150611986836148224064) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040730801) (lf 138001058758704) (lf 16040730801) (lf 16040730801)) (lf 1116976278524854279)) (node (node (lf 88859811120685952352403462) (lf 864785693569187884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 8412697198885266473044) (lf 5436465227) (lf 5436465227)) (node (lf 1153061709118554302) (lf 828752500516749320) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 954868683447631936))) (node (node (node (lf 109961364447364) (lf 8412490000317058220056) (lf 109961364447364) (lf 109961364447364)) (node (lf 106114751783085) (lf 1008918473160097844) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510321755) (lf 1103512759717183496) (lf 6510321755) (lf 6510321755)) (node (lf 3359031) (lf 114361557975072) (lf 3359031) (lf 3359031))) (node (node (lf 1269907) (lf 954857684640038952) (lf 1269907) (lf 1269907)) (node (lf 140200686117023) (lf 9150566945342316298294) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015)) (node (lf 3539301) (lf 909834889216999492) (lf 3539301) (lf 3539301))) (node (node (lf 35736342749209) (lf 1026940568519524392) (lf 35736342749209) (lf 35736342749209)) (node (lf 1477224663142137864) (lf 8486457146985404858440) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2007267) (lf 138001864130628) (lf 2007267) (lf 2007267)) (lf 136347495235595)) (node (node (lf 7181017131) (lf 8486421102795223040044) (lf 7181017131) (lf 7181017131)) (node (lf 101553310987325458780586000) (lf 9371981933915436531796) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3252619) (lf 7231979435594699227144) (lf 3252619) (lf 3252619)) (lf 1035940071326973963)))) (node (node (node (node (lf 1335435) (lf 1035947767908483083) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786243596) (lf 9150593961442522431532) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132995510293) (lf 1026943867457142880) (lf 51132995510293) (lf 51132995510293)) (node (lf 3162383) (lf 828759097855049740) (lf 3162383) (lf 3162383))) (node (node (lf 11610988677) (lf 819738702179123224) (lf 11610988677) (lf 11610988677)) (node (lf 11363716796102272647188) (lf 1035951066443415604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825364451359) (lf 1130517865075179532) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211591) (lf 882795691616272420) (lf 3211591) (lf 3211591))) (node (node (lf 1253401) (lf 864791188308672552) (lf 1253401) (lf 1253401)) (node (lf 1153027620096901296) (lf 7822338327135587500096) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13355938164705535279146) (lf 1130500274633703462) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408249)) (node (node (lf 12013854883) (lf 864785690750517292) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 9371981927318366765128) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 206716307161204) (lf 1130534361105285182) (lf 206716307161204) (lf 206716307161204)) (lf 1144008871808172043))) (node (node (node (lf 9463472261) (lf 1117018059967332363) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 981884780365135924) (lf 3154468903) (lf 3154468903)) (node (lf 2040009) (lf 137999045009434) (lf 2040009) (lf 2040009)) (node (lf 3277089) (lf 101165002637332) (lf 3277089) (lf 3277089))) (node (node (lf 1695903) (lf 9371846792941266337816) (lf 1695903) (lf 1695903)) (node (lf 106115288719513) (lf 8412580088802280210486) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181475939) (lf 1130496975293464602) (lf 7181475939) (lf 7181475939)) (node (lf 3277139) (lf 101166210596902) (lf 3277139) (lf 3277139))) (node (node (lf 6107127827) (lf 1035933474257109032) (lf 6107127827) (lf 6107127827)) (node (lf 55531042086981) (lf 8412697187890150195264) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503516619794991923246) (lf 1130500274902138922) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3383707)) (node (node (lf 125905692565637) (lf 8412535047308448284716) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114897932) (lf 8412724216084984234060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007261) (lf 1130534361910591562) (lf 2007261) (lf 2007261)) (lf 126450682724363))) (node (node (node (lf 40133852209157) (lf 981868287690604568) (lf 40133852209157) (lf 40133852209157)) (node (lf 8781505959783715651750) (lf 1144019866924613684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909905947) (lf 138001058430984) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522861) (lf 101165405290522) (lf 3522861) (lf 3522861))) (node (node (lf 14026940557) (lf 1026904285038542872) (lf 14026940557) (lf 14026940557)) (node (lf 1581245) (lf 9150503894947532996662) (lf 1581245) (lf 1581245)) (node (lf 15369789637) (lf 16845832224) (lf 15369789637) (lf 15369789637)) (node (lf 3277151) (lf 101166881685552) (lf 3277151) (lf 3277151))) (node (node (lf 990895282450497676) (lf 1026932871938015272) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8412670170696942895236) (lf 9371981922920320254016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248690353) (lf 1130511270421233712) (lf 17248690353) (lf 17248690353)) (lf 94567328481320)) (node (node (lf 126456052375714) (lf 7822320301741961707564) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302214727) (lf 9371927890719907987540) (lf 5302214727) (lf 5302214727)) (node (lf 2105599) (lf 7674584199774221926408) (lf 2105599) (lf 2105599)) (lf 1008911876090232843))) (node (node (node (lf 221195) (lf 819738698689445912) (lf 221195) (lf 221195)) (node (lf 12953460909) (lf 1117004865827602484) (lf 12953460909) (lf 12953460909)) (node (lf 6510321741) (lf 137998104789004) (lf 6510321741) (lf 6510321741)) (node (lf 3359035) (lf 828753601907441700) (lf 3359035) (lf 3359035))) (node (node (lf 10182981044251920580612) (lf 1035922479140667432) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1144019871287656622) (lf 1008906379203444790) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15504023753) (lf 1130500274499485732) (lf 15504023753) (lf 15504023753)) (node (lf 3457383) (lf 111063023042630) (lf 3457383) (lf 3457383))) (node (node (lf 53330676293649) (lf 1144034160575987752) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490495625) (lf 8265123239698251857992) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 138002266783818) (lf 1859763) (lf 1859763)) (lf 864785690750451723)) (node (node (lf 96218878664867) (lf 8043735273822407524396) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448525) (lf 8412724223781565628506) (lf 14027448525) (lf 14027448525)) (node (lf 3326211) (lf 7010456379322219577356) (lf 3326211) (lf 3326211)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 286731) (lf 1026937269984591883) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 8486529214475047567450) (lf 14027432081) (lf 14027432081)) (node (lf 3547567) (lf 909804095509102604) (lf 3547567) (lf 3547567))) (node (node (lf 1400971) (lf 981868287690702872) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 1035944469373550644) (lf 3691421747) (lf 3691421747)) (node (lf 1810651) (lf 1103475376589717516) (lf 1810651) (lf 1810651)) (node (lf 3522875) (lf 828759099465662500) (lf 3522875) (lf 3522875))) (node (node (lf 14295408773) (lf 105557411659816) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 9371972910223507357750) (lf 1581121) (lf 1581121)) (node (lf 1876169) (lf 1103489671851704356) (lf 1876169) (lf 1876169)) (node (lf 3457387) (lf 111063023206474) (lf 3457387) (lf 3457387))) (node (node (lf 10625756967207516176400) (lf 1144037459110920232) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1646729) (lf 9371927884122838220872) (lf 1646729) (lf 1646729)) (node (lf 958517) (lf 16845832286) (lf 958517) (lf 958517)) (lf 981879286095626284))) (node (node (node (lf 873787397950750852) (lf 1144034160575987723) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390243469) (lf 9371972904725949218860) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308438262509764628) (lf 9371981940512506298464) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3326223) (lf 909828289194442764) (lf 3326223) (lf 3326223))) (node (node (lf 385055) (lf 8412580072309605793816) (lf 385055) (lf 385055)) (node (lf 1396180759832092722) (lf 1117018059967332404) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1843297) (lf 1130488178797658132) (lf 1843297) (lf 1843297)) (node (lf 3490121) (lf 909817290991157284) (lf 3490121) (lf 3490121))) (node (node (lf 12416393365) (lf 1008906378532012072) (lf 12416393365) (lf 12416393365)) (node (lf 5033746499) (lf 918839884214009920) (lf 5033746499) (lf 5033746499)) (node (lf 7315742765) (lf 1103489671985922086) (lf 7315742765) (lf 7315742765)) (lf 3539321)) (node (node (lf 1351717) (lf 1008900880973856812) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 8265096220299510841420) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039993) (lf 1103512763743715396) (lf 2039993) (lf 2039993)) (lf 112155286732807))) (node (node (node (lf 11074117765) (lf 1144040757645852683) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 1116992771199516724) (lf 7449600047) (lf 7449600047)) (node (lf 15101239449) (lf 1130488177992351752) (lf 15101239449) (lf 15101239449)) (node (lf 3260711) (lf 7453223280784909303834) (lf 3260711) (lf 3260711))) (node (node (lf 2214731789) (lf 9150503878454858579992) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 8412616117599299239990) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 137999044624410) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 855785095679164458) (lf 3473749) (lf 3473749))) (node (node (lf 981871590588432522) (lf 954873077803057192) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 8412724209487914467392) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718415) (lf 138000118366250) (lf 17114718415) (lf 17114718415)) (lf 3539327)) (node (node (lf 1026915284114751620) (lf 7379562415175108132908) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 9150611993433217990732) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975227999) (lf 138004682096734) (lf 69826975227999) (lf 69826975227999)) (lf 136347495333899))) (node (node (node (lf 79791760533807327459983364) (lf 1116976278524985368) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416605713) (lf 1026930672914726964) (lf 35737416605713) (lf 35737416605713)) (node (lf 12765570287955624935450) (lf 134699301781512) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3309873) (lf 101166210138144) (lf 3309873) (lf 3309873))) (node (node (lf 1204243) (lf 1143997876692402200) (lf 1204243) (lf 1204243)) (node (lf 8523358271) (lf 954863183674900534) (lf 8523358271) (lf 8523358271)) (node (lf 61029808365607) (lf 16844898336) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490145) (lf 882809992917844030) (lf 3490145) (lf 3490145))) (node (node (lf 6375612447) (lf 1008922871206674472) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347334) (lf 8043699260418551283784) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 974931) (lf 1130517867491098672) (lf 974931) (lf 974931)) (lf 119856096297000)) (node (node (lf 26940786663433) (lf 900814490588217388) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 9371954912317672259668) (lf 7449862223) (lf 7449862223)) (node (lf 17249018049) (lf 855785093397463048) (lf 17249018049) (lf 17249018049)) (lf 1144019866924613643)))) (node (node (node (node (lf 548899) (lf 1117009263874179083) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 8486484153190006341676) (lf 24741897609229) (lf 24741897609229)) (node (lf 8265082710607389065360) (lf 1035947768177016922) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227913) (lf 738667309400621068) (lf 3227913) (lf 3227913))) (node (node (lf 9887797105876965343236) (lf 83569997676568) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 417811) (lf 1008926169741606964) (lf 417811) (lf 417811)) (node (lf 14832804045) (lf 1130507969470382092) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 855785095276511268) (lf 3440961) (lf 3440961))) (node (node (lf 12282224793) (lf 119852807651368) (lf 12282224793) (lf 12282224793)) (node (lf 175926222913568) (lf 1116992771199942710) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030211084363) (lf 1103496268921569316) (lf 61030211084363) (lf 61030211084363)) (node (lf 3482023) (lf 882809985267433534) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 1144039658134208552) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 9150593976835685220424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 1130511271360757822) (lf 8523817079) (lf 8523817079)) (lf 1026915282369413164))) (node (node (node (lf 2483101701) (lf 123152416636939) (lf 2483101701) (lf 2483101701)) (node (lf 846771849111306380) (lf 1116987273641803820) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843413) (lf 9150621013826612281444) (lf 1843413) (lf 1843413)) (node (lf 3162395) (lf 7453223277486374420500) (lf 3162395) (lf 3162395))) (node (node (lf 1302673) (lf 7822320290746845429784) (lf 1302673) (lf 1302673)) (node (lf 12819308727) (lf 1144040757645852724) (lf 12819308727) (lf 12819308727)) (node (lf 1585320401457348688) (lf 1130496974890811412) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440973) (lf 7674611237864660615206) (lf 3440973) (lf 3440973))) (node (node (lf 1515673) (lf 1144014369366392872) (lf 1515673) (lf 1515673)) (node (lf 124258371535043) (lf 8265096213702441074752) (lf 124258371535043) (lf 124258371535043)) (node (lf 1957999) (lf 1130514568285077542) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 55528357437477) (lf 1116987273641361452) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928551710789) (lf 9371900864724097204300) (lf 59928551710789) (lf 59928551710789)) (node (lf 208914994790492) (lf 138002668585030) (lf 208914994790492) (lf 208914994790492)) (lf 116553870114827))) (node (node (node (lf 13221798021) (lf 1144050653250650123) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 954868679756480564) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867118911640) (lf 1130493675550572552) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3457321) (lf 7674611231267590848538) (lf 3457321) (lf 3457321))) (node (node (lf 3288473609) (lf 8412697165899917639704) (lf 3288473609) (lf 3288473609)) (node (lf 4228210715) (lf 9371846809433940754486) (lf 4228210715) (lf 4228210715)) (node (lf 59930162520133) (lf 1130534358689366042) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391835) (lf 101166479032362) (lf 3391835) (lf 3391835))) (node (node (lf 14832328845) (lf 1035937872303685672) (lf 14832328845) (lf 14832328845)) (node (lf 125908377247941) (lf 9371954901322555981888) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958097) (lf 1130534359763107882) (lf 1958097) (lf 1958097)) (lf 981868287690473483)) (node (node (lf 88858040197222780681601030) (lf 8265006130714777223212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990904631520952460) (lf 1144026463994724428) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1720444884563509310) (lf 828747002958528520) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1026920777309929483))) (node (node (node (lf 83572548509828) (lf 7084324427007554584600) (lf 83572548509828) (lf 83572548509828)) (node (lf 11215908654132681342992) (lf 1144024264971190324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1126020867820175514) (lf 1130517864806744072) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3473717) (lf 107764488110112) (lf 3473717) (lf 3473717))) (node (node (lf 1220755) (lf 864785690750451752) (lf 1220755) (lf 1220755)) (node (lf 106115691372703) (lf 8412697182392592056374) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012121219110) (lf 16845094944) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 104465953439806) (lf 3424613) (lf 3424613))) (node (node (lf 1302683) (lf 1117009263874179112) (lf 1302683) (lf 1302683)) (node (lf 40136939708425) (lf 9150503904843137646664) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 134702926594110) (lf 679987) (lf 679987)) (lf 126450682626059)) (node (node (lf 1400875) (lf 8043699245025388494892) (lf 1400875) (lf 1400875)) (node (lf 130855844045002) (lf 9371972926716181774420) (lf 130855844045002) (lf 130855844045002)) (node (lf 3187075) (lf 936849886690279432) (lf 3187075) (lf 3187075)) (lf 981896874993221643)))) (node (node (node (node (lf 1335429) (lf 1008926172627337306) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 8412724198492798189612) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995625029) (lf 1144034160576118874) (lf 51132995625029) (lf 51132995625029)) (node (lf 3195149) (lf 7010528436916257636364) (lf 3195149) (lf 3195149))) (node (node (lf 11611021453) (lf 8043600154838469885976) (lf 11611021453) (lf 11611021453)) (node (lf 1387172460461703204) (lf 1117012562409111604) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701915) (lf 137998105100300) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195205) (lf 936849888569327652) (lf 3195205) (lf 3195205))) (node (node (lf 1499283) (lf 7113965608) (lf 1499283) (lf 1499283)) (node (lf 1153027620231151800) (lf 8486403099391829803072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459)) (lf 3506547)) (node (node (lf 12013838499) (lf 139646433312808) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 9371972920119112007752) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800631) (lf 1103496270666399806) (lf 8523800631) (lf 8523800631)) (lf 94567328989228))) (node (node (node (lf 4630618117) (lf 1144037459110920203) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 900819985864507444) (lf 3288719399) (lf 3288719399)) (node (lf 1843401) (lf 1117019159479009382) (lf 1843401) (lf 1843401)) (node (lf 3178785) (lf 882806691967041556) (lf 3178785) (lf 3178785))) (node (node (lf 1433739) (lf 8486403077401597247512) (lf 1433739) (lf 1433739)) (node (lf 12282388647) (lf 7822284278442500816950) (lf 12282388647) (lf 12282388647)) (node (lf 140752589652176) (lf 137999044313114) (lf 140752589652176) (lf 140752589652176)) (node (lf 3211601) (lf 101166210400294) (lf 3211601) (lf 3211601))) (node (node (lf 12416393353) (lf 981890277923356712) (lf 12416393353) (lf 12416393353)) (node (lf 46734412161093) (lf 9150539929242110165056) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324271) (lf 137999850127398) (lf 69826438324271) (lf 69826438324271)) (lf 3506557)) (node (node (lf 55528357404677) (lf 7822239236948668891180) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535388872717) (lf 981896876067078220) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105589) (lf 138004682096710) (lf 2105589) (lf 2105589)) (lf 123154631229492))) (node (node (node (lf 581639) (lf 900803493189976088) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 1035933474257109044) (lf 12819226791) (lf 12819226791)) (node (lf 51133398278171) (lf 1103478674856214536) (lf 51133398278171) (lf 51133398278171)) (node (lf 3391789) (lf 101165405093914) (lf 3391789) (lf 3391789))) (node (node (lf 5436219409) (lf 8412724187497681911832) (lf 5436219409) (lf 5436219409)) (node (lf 172627486654490) (lf 8412634131997808754742) (lf 172627486654490) (lf 172627486654490)) (node (lf 13134604253569890156580) (lf 138000118136864) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3539291) (lf 101166881488944) (lf 3539291) (lf 3539291))) (node (node (lf 120956615032972) (lf 954875276826345512) (lf 120956615032972) (lf 120956615032972)) (node (lf 8412670172896167502018) (lf 9371972915721065496640) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105553) (lf 1103486374122078256) (lf 2105553) (lf 2105553)) (lf 1116976279800709144)) (node (node (lf 127005875298467) (lf 9150449846254446313516) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 8486484175180238897236) (lf 5436465223) (lf 5436465223)) (node (lf 140754603163838) (lf 7231862342004387381256) (lf 140754603163838) (lf 140754603163838)) (lf 981890277923356679))) (node (node (node (lf 109961364504713) (lf 774702705905336344) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702701) (lf 1026932871938015284) (lf 11879702701) (lf 11879702701)) (node (lf 6241869909) (lf 1130534357481406472) (lf 6241869909) (lf 6241869909)) (node (lf 3408183) (lf 12348801056) (lf 3408183) (lf 3408183))) (node (node (lf 12013756563) (lf 981879282806915112) (lf 12013756563) (lf 12013756563)) (node (lf 140200551833775) (lf 9371927874227233570870) (lf 140200551833775) (lf 140200551833775)) (node (lf 130857387704486) (lf 1103475378200330276) (lf 130857387704486) (lf 130857387704486)) (node (lf 3359079) (lf 936856486981271620) (lf 3359079) (lf 3359079))) (node (node (lf 53330676293663) (lf 1035947767908483112) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027399365) (lf 954873079279550536) (lf 14027399365) (lf 14027399365)) (node (lf 2007219) (lf 16443179078) (lf 2007219) (lf 2007219)) (lf 136348770959400)) (node (node (lf 7181033515) (lf 918828889097732140) (lf 7181033515) (lf 7181033515)) (node (lf 12396576851988690042896) (lf 1117009263874359380) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260675) (lf 855758700689211400) (lf 3260675) (lf 3260675)) (lf 1035940073810214988)))) (node (node (node (node (lf 1597579) (lf 1035947770391609434) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 9371954890327439704108) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262509879364) (lf 9150612004428334268512) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3211535) (lf 7010555458514021908492) (lf 3211535) (lf 3211535))) (node (node (lf 13758472325) (lf 9150404799263056248856) (lf 13758472325) (lf 13758472325)) (node (lf 1387172460461588500) (lf 123152416636980) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12913153249393756454942) (lf 134699570413580) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227975) (lf 7674728330355460833316) (lf 3227975) (lf 3227975))) (node (node (lf 18143619751945) (lf 900819985864507432) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 8043699256020504772672) (lf 1597507) (lf 1597507)) (node (lf 13355929156955920744490) (lf 134702523793446) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3424633)) (node (node (lf 15235080355) (lf 900814488306352172) (lf 15235080355) (lf 15235080355)) (node (lf 981897982156300426) (lf 1117002666804592712) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 206716307161204) (lf 134703328313412) (lf 206716307161204) (lf 206716307161204)) (lf 100059182432267))) (node (node (node (lf 10000343173) (lf 1117018061242564708) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 1008906378532012084) (lf 4228243499) (lf 4228243499)) (node (lf 1646745) (lf 138001460928574) (lf 1646745) (lf 1646745)) (node (lf 3227941) (lf 1071957876316946452) (lf 3227941) (lf 3227941))) (node (node (lf 1695919) (lf 7822338305145354944536) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 8486367065097252634678) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 1130500273828397082) (lf 7181492323) (lf 7181492323)) (node (lf 3342675) (lf 1071957877524906022) (lf 3342675) (lf 3342675))) (node (node (lf 10404368998033136959498) (lf 105560230330408) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 97926090784102505085681668) (lf 8486484164185122619456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13503584176538181550126) (lf 134702523826218) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3408255)) (node (node (lf 94569074278532) (lf 8486322023603420708908) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 1008918473831350348) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007229) (lf 134704133816400) (lf 2007229) (lf 2007229)) (lf 126453166161972))) (node (node (node (lf 40134925950981) (lf 1008889885857480728) (lf 40134925950981) (lf 40134925950981)) (node (lf 1450033) (lf 918844280247222324) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 1103486371437723656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 1071957876719599642) (lf 3178801) (lf 3178801))) (node (node (lf 11879456905) (lf 9150611964845915668504) (lf 11879456905) (lf 11879456905)) (node (lf 1548461) (lf 9371864823832450269238) (lf 1548461) (lf 1548461)) (node (lf 15369789605) (lf 138001460477984) (lf 15369789605) (lf 15369789605)) (node (lf 3318163) (lf 1071957878195994672) (lf 3318163) (lf 3318163))) (node (node (lf 120958896734348) (lf 112157300195368) (lf 120958896734348) (lf 120958896734348)) (node (lf 8412670172895966150788) (lf 1116998268758081600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140753461969072) (lf 134701986136112) (lf 140753461969072) (lf 140753461969072)) (lf 9328558120)) (node (node (lf 126456052433063) (lf 8043681230626878980140) (lf 126456052433063) (lf 126456052433063)) (node (lf 6375989323) (lf 8412724220483030745172) (lf 6375989323) (lf 6375989323)) (node (lf 17249067233) (lf 828753600028393480) (lf 17249067233) (lf 17249067233)) (lf 1035933476740448320))) (node (node (node (lf 352267) (lf 864774695634239512) (lf 352267) (lf 352267)) (node (lf 11879686289) (lf 1144026463994478644) (lf 11879686289) (lf 11879686289)) (node (lf 6241820749) (lf 1103472078054785036) (lf 6241820749) (lf 6241820749)) (node (lf 3391803) (lf 828755800930730020) (lf 3391803) (lf 3391803))) (node (node (lf 10268876947) (lf 94565113888808) (lf 10268876947) (lf 10268876947)) (node (lf 1144019871287656606) (lf 9150593966940080570422) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2040039) (lf 134702523777060) (lf 2040039) (lf 2040039)) (node (lf 3539303) (lf 114361557975110) (lf 3539303) (lf 3539303))) (node (node (lf 10625612834976808763408) (lf 1026943867054456872) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13490495625) (lf 8412697192288196706376) (lf 13490495625) (lf 13490495625)) (node (lf 137455329886386) (lf 114361558278224) (lf 137455329886386) (lf 137455329886386)) (lf 900814488306286599)) (node (node (lf 783720904639398026) (lf 8265096202707324796972) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448521) (lf 8486511200076538052698) (lf 14027448521) (lf 14027448521)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935)) (lf 1144026463994478603))))))
set_option maxRecDepth 524288 in
private def p40453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f74114819b04093f760858dc51b153f3627283689b8b16a418882ad05f9042e09b8d1720023f3469d810b03ca31dc01e838700e5042e7ee810a8ccb0a84183900684d73d5c135410b9a7619946b6810b03ee40041118d4f047a01fc02a85a91b8e3f2c05586210bea19147eb82a11fc1042e0fb90010cca35b411181370af215ec0d28cf101063f3406680d518ee371401e817302153f867f482fc821709342d48579060a03041f4837900de0cbc0858f508ccb04dc68b8d3b0316400404181f7040e16d412f822904a608140108cb5199e01f43328fe105fd19967e58dc685ff08dc02a85a901563f4c31083070bea0bf432282a1039d04de0b98cf105fe31dc80481371b150bfe80081f7044a353c80282571a76089c6b682350b520bfc17e83070cc9402680080471f9a01ba803c26b1eae073a802d00103ee089c2da85b10b520c047f8831ca00316d42d99001200705c40ad500183ee3ff412685a91fd20c027ffc72b0c613ff62da8ffb845a08c404382531fb53f360fb85b50b5202b405780b1060209ec7e6822d04623f6e0ca82049f9b07dc05785a901620c0413d8d6d060e3f1c05980ad040e16d42d885ab0136037406c839f1b8a33c418e8c771b7a3f6c1568053010234ec11b81e71f993fe61e183c11b6e36a46e2832106da17e46e346ad8e521a6a2fcc3d700ae05ac05586210bea1a7c1b145f38e56187a002c13f0c6218cc2f985f90c3e1ab40558005071d07de0fb8d8a9fef18dc0c04fe59fca18927dfc5b50b6216a47df4ff582fe02ac7e786369fe702bc14141f783ee3fc60b985a91fdf0abc1824cb582e23e9a0fbc1f71fbe353c2da85b30b5202c405d823304ae093469d8d6d0412082c68b8ca5008e0abc17e830719e2199463b806f037e04c40108fa702b11996332811d023e32d47f6c0ef023519960f380d31fb605fc31e85f90cca09c2276c5b50b6605620fbcfef1b160c446b6817303ee13b42d481c11a2e078c69d8fed055a0c127f7c1730b520c047f6c1f709da095c1268d3b1ada078c0e08d169fd71cf43884fe98622362a7efc0871fbd3f9e1e0839e9fcb073c2fd86489fc3034c67847038e7e07e6398870283ef23fc3ae8fdf1a9e07dc0fc87590eb63f742da85b30b6205cc7ea8cf102b6056402280ef1fc23f9418e82af024e046a7f2c1730b52093406d83050182028c15082b907a60ff469d8dc5039e03547f1c649015617ec3124fe18b520bfc17e4fd58b563f527efc25304013f767ed8cf08383070400b81c89fb705842d58163199e3f660428fd49faf063c0e74fd581ea051a7e9c26b1fa302ac32f8fcf8e5218727e6c0d704d6197c2f7861d01560f5c6db4fcb87c636da7e4c13102b13f1e2d48fc5815e02c41824fc384ae3ede0c981d889db13b42d38d8a8c07095c300c19303b513b628386030b5228cc51782e113d23f0c63b890109f228ac25f859509da1bec30087410b9913b62768fb709dd3f0e3048fc18b6a16c42d48fc08c0716a41708fb50c06164427c8a2c9f8301d40398137015e3efe05880df1f730c7418046098af215cc020804309c5180e1708fb50b52141c4f58a310b62167438d87230c12180c37b86a509f2240c51684bf09da13bc7db8c771f720fc41b6855f1b523ef606f8fbb808601ca7dccc770af215cc6e2837501c20cc4039804109c53ede1b881e71b8a156c6b64fb58b1e3e542e64fb380323ec601281be9f5f010c1bc4fad8b2a3eae2e68fa98e761824396c72d0b5d3e9e2d58fa5810a051a78dc58f1e350bfe1578d8a85fb0bfc05d82fc8cf716a412d854b017a0c022eac5dd0a821752303c6070cf53e8616a8fa10cf93df67be867c833f06740cf857e9ed30b742498f689f473e247cac73b0c123e527d0c6090e3616827cfc09907a13e762c8859c9f37163c2e74f6f9ede19f27ccc71d0cd71cc43354f978e3e1804347830a9f2b1c6c2ce4f938522009a7c8c58f0b413e3e0cc80269f1b18243454f8b808e070a7c4c5970b9d3e1e0bd830c9f0b1824345830c8ceb1cf433a4f83895e1b0c39886e28cdb19b41868f818c021a3a7bfc73b1efb1cf43344f7b8922170a7bcc2991e9716bc7a5866c9eef12142e14f75850e073415247158e2a15c27b9c4070abd1b1639086c48c5b16a42ea46058c0a18b27b8c6d50dd21a12360c6c10d9b1cf43664f6f8e7a1c6a7b6c7210cd93dae140827901813da604c815a9e6315e42ba8f309ecf0b742e14f6584a207fa7b1c4af0e3e1c843724f618b2e0ba41524f5f802a008c1ac4f5d81be01ba7adc38700e93d661368f578c821ca432f4f558b5217847a9c2db0b853d4605c80269e9f160c26d8f4d8b5e1bbc7a5c7210e6506660cb81990afd3d261c180709e8f122c1e646d98e521b627a2c48b07a13d0e1c280729e83037c0394f3f86fe01ca79ec69b1e771ca435a4f3998d6117c6394f3781120ca479b437981c20de40394f37877e0fa41cd4f358b5e0c2c39787310d193cce24982df0b853cc616e8f2f8926170a796c47907161494795c4630b5e1b34794c73d0e593c9e12a82009e4b16042cf84d51e471c74376c7310dd93c8623c852d043216bc32d870f0e693c7e24585c29e3b11e41c584689e37167c2e6871b1e331cf439d45a38b02168a78bc5810b26168278ac28b05c60b4a0f0c19b04a207822cec5810b39) (ReplayFast.packedGroup 6 0x19f434086870e7a1c8434986690cf21d1c14b82a5036207940e690a11862173c84d82c91ae231747e3860900dd42867c490a109f616ac60784970872308a850c5ab1812125c21c8c1c9f43355484f8ab121423e247d0873ea14316ac54a849708722a7a84fc5970b02167c38e8fa18e6219fc39d4d55851616a46aa8c3b0b02164c7d04d55851616a455985870b52413416a867d0e7a19a42d38d71198205c41828257049a2acc6908d5503c60a5a84ec4ff1555426e2d48c3b0b56305424b843b185142662d4830705fa423a7c2cf850cf91c7e390871ea12b1894055504d8b52265c2da85b1212a0b8417382eb127e24ac18b82bf132a245c2c0858f051241342da85b301f2425e3ac8158a09b413414c5095a11e424c15785a9132e24ac1458597054e19dc398867f05a9424e3ac8cc08b43168420884770e3a1084361c7310d8542462c382890531423e3ac8cc2a11b0a2416a508b840a350a844c5a914620b9c4ea508786223302842c5a9210a0b8c1758b60a10b16a458882e715813e367c6867ca10710142af506185120a5a7eacd9507c23672657c085195d3ee60b88304995f080c100802101763e9a3acc16f1fa91cee14582eb05a9050639e873b1f3504de17085ab0b5205047dc810b0476420c48188f711fe1d6c3ac813720c214d4480858f0a0232bc84288eb0b020a247d05085827641447e84fbf997a145c6644caf8b6a16cc7df8caf00e5420e12f8fb91fc2050469081e303ce340462e90831f7f02bc7df508384be16c480a855e9f73050412f85b50b5216c412d81731f713ce679c8c46893b04ec24e8ccca10308d411b8d18a0ff0c9c008414184be05047fa825b1fe13fbe01f8feea0f70f8c696507181e232d280ec13502b13d6627a854a828316d42d9907104b6050480e81311eb241de0b881589eb316a47ac503b8b0e41da80ec14120e2096c80e8fef8b5201bc03a80b30a02152a0a0c141002a0e34838825b0b523fba0a0d07104b616a40a08fef82e63d6618282bd060105060a0838d82e641ea17fc5a90a960f4c33341cb84b608dc02a85a9031e0bfc1e9854b09ca3d648114141a0e2096c8288fef1fbe16a483f80bd0a96139400d80230b5602f41d18021046e072c02a8141201206fc82f88f711fe3f441c6903aa0ff008c00d802120e2096c8288fef046e072c02a8fdf0b5616a41808307037e417c47b88ff0eb63f4c1e9838d0a960e8c272903ba07635227f7d07104b616a40b08feea0e314cc838907902c23f5283ec3e90abd41e68189078a0f70abc08d507982560abc7e3806ea0ef0a2482c5071821614cc0b08fd520e241d60b5907382c633ba838c1cb0af2311c0f390708c8f01543118647015614e40ea453384be14ca838c4f7026d41760fd80ab0be61942825d05d20963222835c0d900dd3d6e0208f5a8beb03841c280768a67042c2998ff48bdf015411d80ab0c4217d4322861d0bde197c835506f83ea3f42836c08704a60804102820703120bfa835c5a91fae0a8417e830704e1414e2d5839f20a60e94015808ea0d3063c27581d4a0cf01547eb81d309d6351a832d00d1fad418e38c8644a0c313fc09b505f83c6079c627505d842a082c67c501d8b6a16cc657c015007a32d40ad45338b5205cc15782fd1f8e0c1418382530a66034c064905118fa00f4320c12b00dd14ce7ea90090b6a16cc2998cd70c820474095812718aa32bc0bf901d209318ec654c7190c1d14ce7ea85b50b6614cc320d05f023514ce08e812b024e14cc2f7860b0c6e05fc625901d195114ce02a823b0b52187432080ab07ca31a40f390230a6614e44cb501d80aa079c8244ff5821608ec7f085a920b6417480e81731faa0abc65d82fd19aa0c1c0b19061023604740958c5300a63fd2830cfd50b6a16cc82fc0ef02b1407603c807d00fe32ec68c8171203941760698cd4a0b70f946965059852e3df416a50578e7a19f2802c0cf019240147f38c42a0ab02f418250538b5602241cf8c97078236ba828c0d3019e312a827c587052e41367cc859ea0271944809826ca09708246405049805a0192823cd2f09d636aa30bc72b0c2d3f467e8826ca08b0a847eb5043997641062758cc69e5315c42d78f290e2140fe7d485ce9fd713542b88feb0dd540f6321872b0ca140368068644a07734bc6359023019e3d6281cc163206f02ac04790358c3a1ca430a50338092028a818c5b50b6600f401f815c9fcf0fa47f3500b87c20f946d546a18d4617fe05585ff0c4d17ee32086490bde17ec30586a1201540be2fa902d8c4202aa815c0ab0c3a18842f785f50c161a7c805d00b00d140a638c869ea04f015402b8d2ca04b06241025023831e0742810c4eb20413f9e04185ab1fcd40861938368a03f13ac1b2501d9f4e094c0108204a03701540e78fd7031234f41298204a0330f946b050178a2e0c9c22f83929fab02147ea501580823d0a809c72b0cc1404601f806ea01f02241f480c0a01b1c6431046678156189413785fb0ccd402e0018364a01301f403f8cbca00b035c0678c6e935714c44d550018a0201ca7e7c06501563f3c3054fe984ae0ab40ec4fe182e63f82319c70b0c653f862da82570b6216a41808305055a0c727eec2b9060907de2da85b10b5202bc7dc41378b5223fc481853111f9042e2da81f72002020c09b810b04ae)) (q (ReplayFast.packedGroup 6 0x2ec0b987590b6a16cc6718243046e08f46a18c7d1ab1338e05d81730eb216d42d98d25047e08e468c8d1d18fb42f40ad405f82e6017c136c26d048a091c692426d9a76090c6ce405f98fa05cc3ac8161017602d4029805f1a76333c6ce8dc71f9601f4055861d0c421ca438c860b0c8a09b46a782050312065468b81e521e2073c08e82a11f8e362a136c759059e333a02fcc7d02e61d6402f8d371b36333487a8759199a01f40b080bd017602d402985ab040a00940c481950746344c6dd81e507c23f8c2758db280bf31f40b9816100a616d42d585a90b620f9c820831900be436c03e80ab0c421c6434f8ce304da33546928d2f1a3a1724874426d817643f413681e703ca33f287ec5b10b6a05cc18c80bb016a16ac2d481890316422c1028cfd0b92335c6a490e98612117c5a2426d87ce0584029807d0156188438c86450c3a1ca432f85b10b6a05cc18c81cf054209b42e490e921fa33a422f90d084db02ec05a8d431ab20804103826ca1d3172487e830921d2434287ec07d07ce16ac2d48b4521fa43a622f8d62a1b716c42da817306320f9c3ac81610b5232ec6618cb7197e17240f383090fce43f202fc17320820f9c3ac816100fe017c65d8cc3196e32fc0f3830921f941061f38c7d0eb2058405e80b500a616ac8748c3d197641048048fbf01560e8c3109043198e0c7c1948719198a1a7c86d50418eb2058405d80b500a6081485e90b3031231e465c807b03ca41047f150e987ce31f40b0805300fa02ac31087190d3e017c67186230e161b7430e87290c2a05cc05d80b522121724880845f1a92080485e820721d23262884c07d017602d46a18201217a081c8748c8ea2030584252501f8b5616a46a18d490b92117c6094ce3817a02ec05a80530b560e8c012831f065208146a28d19220e351a02fc3e718fa0584029807d0156188438c86450d3e187c39586ab0c621874394861502e602f405a85ab22020e7c1d183a5063e407c19483f11fce338c649805f20a5324e03e8d29190a00c4047405f80fa014c275902306ca017c1b790391925338e0298cd519ce338c883c4eb21b5407e05a80bd0b5605cc1f3816100a601f4055861f0e5618c4355910107460c7c31087190d3e441c66a8ced19ce0dc480f5107816a16ac05e817307ce0584029807d0156187c39586310d5644041cf83a50c3a1ca435a82cf1b32364c255837107e9440603e83e702c20b3c6ca845f0a2e4402882c2cf19bd31f60b987590176033406780c5196e337c66c8c7d217a440e1678cd69fc73f8c0e8510187260036006813ea1ff0f9467350fd848a014c06790cca1f708dc05e80bb0b52152c27281d11eaf3d5c13850f9840a335a389c7310e2615c287bc195046143d61678d4ca1a30b8c86850f38b5616a455c82eb168943c602981e5005e0192877c27d063143b605e80bb0b5213fc2a550eb840e43a2845c0bb016a06240c7908aa1d300ac04650e789ca152a872cd4f2166345a871c23f046a3562870c3e721a63f2a86fc2471a9d437618482709f6f02ec7db50db86de0d9286cc4e503b5435e25583faa1ab028411750d3817a02ec2d48f58a01b0f9c7e541d3a01a074a868c5ab0b520b9c57b50cf8aa233c2866c0ab21971874394865f04e143261ef80aa8be7004405585f30be133f667e8d3d1fb7021c7ed467d855e19f2859c19521651a6638c8698a18f07040e290c5832a08b2861c2491a314306077838ca17f1a2435150bd8106088c1005035a06a02aa85dc047044a06540df50b98c3e02aa79dc0ab07f63cec30e50b7859e356285ac087213542ce043821f040542c6824817ea15f09f41164fe983263fa2854c053018a0234033909f995218627c8c5811f2141367d380f102bd3fbe132830e9f0316d42d98cc18096011c0af464d9f021932653c5b5046208bc1248204987f0b9c1854c3d8eb20722473c73f0cff1cc433f44ed89f207120e4c609209a072465f84ed188e079c66082b1197513b647381c909da329c2d8803f00de02c40708fef0abd239e2768ca7026a33020e4c4ed194e072401f80df053b04cc03741c9988e427c843909f09da329c61f8609039242bc2d488e709da30f4304904d0af60aec65d82bf03ca23944478f9105123e6414e41c989da329c82685b50b66018c8588cbb03ca32e4025815b044e07242a8850709f2333c8218b98a13f1824854909f023a42c42bd82bb0b4e0b32858c609215f0ac466050ad8d7642ae344861aa15316a412690a782e60c0284fc4ed194e330c09485a9213d429606d82270505428e38f868e8bff17fc35d50a185ce40ea84fc8e705ce22a2276c0f909d9426e0cd82510409425e1b78cc48c1316d42d98609212d426612581d88b3f167c842c5af0e3a1cc439750798cde193e387864ea0b300f40af46098eb218227fac70b0c45182630482e1210a30fc6608fc78b4e0b227d0c0af202130fe2da85b1024e0c5a2d0c5810b4119f62d4831105f91826304867d034e40ec522467d8cfa16a484c8609212630fc0b8830504a62b04188904d0b6a08a452289c10b0e0a240d69058987f2b04188904d1fe2095c12d8fa11aa919f66b88609148a30fc30485a916220a2416a867d0e7a1c6c7c885a7161d3e8665f81e720f2311a6aacff51a391b3e39886ce8c1335542cb828b209a427c7d0858705aa) (q (ReplayFast.packedGroup 6 0x44b62d882490abd44ae22f8db901a204ec6de900d02d601f402f80530b5244a46a482410156188438c864522560b3c7ee8d94a257090402f85a91a5e0b3c6ca830506020a84893512980a6021c84d82051a5e06240ca82451a1a07948238fe2a24f014c7eb81e71afa0c446b151258542046a79ec3d701a216a42a584e507ee3cf4890512383ce3d5a88fc3d500a60c9c88f512180a6447e1b88364a1c3025c1184f579eae3f5a6c3c3111b0d40ce1039032a05f014c84d82051a6e065412190e11a25357602983e3205e34a2645c0cf018a322a694c0530d3e19141b2836f1a5235740c781e703a144760b5807d00a6432c69e8d471a323514062802b07c6079c1b785ff8bfe02aa88dc7290d6a0fda88cc36f2055445e2da8087040208140608195222d444e1ec907f80a60dc41b3413d841204da09dc13d0276444c83f8d9b04b63fc46c3507f80fa017c2da82cf1a9a021c84d8255040244541028d371b7606240ca82431a2600bc83f8dc107d6446283fc05301a20f54055861f0e5617c483f8db2a227444c88e8d9304b6017c2d483011fe2117c88d808907da030414081f6a23b153c22f91130b6616ac88d808907da0e7c1d1831f06520f44045911d0466096c2fc8d8aa23b117c88d80890b560fb41cf85b307460ca41e8805f0132030288dcd9504b6446a7f2cfe50155446e7f88d7ca227117c16791131a8e44546d551198182155488bc0dd046144560438255040a00942d583ed0745444e167813b0a9e0f8c22f807d00be16cc2d5911101120fb41cf83a3004a0c7c19483d10116444c2fc90cb04aa08122fcc07d01a20dc42fc5113846608e4060820501b634f2888c05319d235246dc80cd010e426c12a820506e234bc0ca82431a1a438605581e5005e17fe3108ca900d1017e3ac85ff019e0314068805f197e31e46658fe70aaa4382887cd610aaa36ba886c55b1ac544166508fe71b81362e6cd8d99191e117c6c550cb9a9a32246a5845f1fce352202fc5ff019e033402f8cd92196371466e50cb8bfe033402f90b5220a335a2ffc7590bfe432c66346278c4e02aa885d109047e364a884d0b51a8d43e67db8d46a02f436480b50cb80be17fc85a8d4702e63ede1678d928bff1d6402f90b5201205840298fb7219617fc6678cbd21f2090405550179a8609046ce45ff8bfe432c7db875900be42d4804816100a605cc6cd8d431b3a0904055861f0e561aac88490171b2944263ac805f216a4024865816100a617fc7db8d9d1a86090405580bd017602d42d591038746434c1948d8ea203172425245ff80be3edc3ac90b52012432c0b0805321b202ac2ff90f9a1963edc02f8759017a02ec05a85ab21c20e8c8698329198917fe2ff875900be42d480490cb02c2014c7db90d90156188c38586dd059e353c6a58cd721f235342e484ab094143fe21590fd8252113a87cc5ff0eb2017c85a9009219605840298fb721b202ac30e87290d6a02f405a85ab1a96335c1b88d4d08be12ac6a483f521d30e941cf45ff8ab617fa870c05f216a1d6486fcc3d1f7e333a86dc5170725436611f90dea1a7188438c869f063e0094029836f21b20d92867c5b50b66056a865cfb700be42d43ac83e5199e353c08582cf1b393cee2558f3aa12f37146c345ff80be17fc84b8fe11ab1425e3ac85ff197e017c85a82cf1a7917fe02f90d30bfd40ae029902a99c71a841b345ff8bfe33c4029875900be17fc7f090b518fa337c8048161017a02d42d58ce319ae145c87f80ab0c421c6434f82cf19920e8c6639089863e0ca484b836299c7440c0e445ff8eb2017c85a900902c2014c2da85b10bfe3edc7f0855f063231f46718207045a3f9c80586670612366a805d00b1b6e0f746de4ce38eb2017c85a900902c2014c6cd8d4d21120824671508b8116056a844c5a906120b3c844866713b214d4667507b8c3a02aa671c05f1a26338c6c34d8b9fce36522ffc05f21c21d6402f90b52012058405d80531fc231f42ff81e91b160c24333820720f632e41678cf8a0f7064c0ed84f90381362e6c58d048bff02ac30e87290cbe42d42ff90dd032607641588d709f6f434c02f4d8b9ae2338e1588fb698fb438c11c8d428bff02ac7e8861d0e52197c86e8d430412341202fc75902c202ec05a805302e631f42ff8cbb19aa349469b907b00fa033402f8d1d0612199c1038201059e346202fc55100bd17fe05d805f016a014c67185ff19de033484585511ad60c2487d8189031e362a845c5ff00be079c2a88d6a9b1708146a645ff98fa02f405d85a900be152c272875902c202d402985ab1b1617fc65b80cd1f8e4104102802503120e8c7f18081199141068048cbd031e3f8a7e3c3e3198d17fe6c58c7d017a02ec2d4805f0a9613940b0805300fa17fc7e390411fc60f8c6735041819e034466c855519d93f1e05d80b50312063c87c45ff819a01f46c58ce318fa017c0b080530aa23f1c2ff80ab0612432a7e3c0bb016a0f8c6b0830921f606240c782051a8d362e02f852f03ce3f1c2a880cd0a9e17fc1ec8d668bff1d6402f8fcb00fa14bc7e38c7d02c2014c2ff8d8a9f97154465f4fc7a19e33626c5c05f0aa2153c6b08d6709560dc41fd4ce398fa02f405d85a900be152c272817302c2014c8478cdf2116366c03e80cd19c63f8c0f385511ab1338e1f18d9298fb) (ReplayFast.packedGroup 6 0x79c0c481d08547153c888413b827617e41518db30c4a31041678d9b20e6371c2f7824107ca01f4029818f0c9213ac64c8fe29883031406891048c4b04ec2fc8dc7054636cc1f2808900fa353484d8d37048a13ac64586251b3605a46204c8b8bf2353415180cf1ff209246b54c418112426c69b8c8b1b6631048158c9983ce35aa645c5ab1b660dbc1b88da51e6e3702620cdb30112017c124902f0d2a0dc46e042a38bf20a8c0678d6b01a2156c6e0449d849242f2151c13b0bf2371c6dd83e10546366c3128d4d0a2e12742f7cd37212e3f8224ec13b0bf2371c3128d4d00fa04e42d486491ad6079c4cb849d0bdd192602f85a9049a361c180462580fa017c02985a9010e426c1298d37040a0c141228189032a0a8468981e5039e192436f862520e602aa151c5f9054613a685a90f4854717e487a85f91a6e04ec6e383e100fa05a40298247015611642308c8b1ad6079c15144e789d60da2151c087048e02ac31087190c8a31047e88207040606240ca8fe3039e344c27484e70546085c7944c8b810e187439486150bf201f412490bd040243ac65045f980be32642fc8c8b059e339c06680c501a2362c12b8d171fc1339e2fc813b1932322c1678ca504820224806816b00fa014c2d580ab0c3a188439487190c2a1ad434f8ce71fc235646c98da91b3234a46c54c938416324a673c13b201a17e464c8c8b059e339c6524da98112014c6d44ce780be092c34a807d02d609046738d991b8a360a673c24b00a602ac30e87290c6e017c67380531fe302ac30e87290d6a188438c869f011236a62d5837107ee0e941b1831f074135760668cec9a53082c1f48c93a1d23522645c5f91932324c1678d29019e03140688d8b049a322a694c13b193217e464982cf194a02242d580bf07460ca418f8233201a05ac03e80530156188438c869f1a5209347f88d5d09d63552694c13b194a014c6c98d25220e363a649cc9900be324c06680cf01a2322c68bc69519d9324e2fc813b1b52329412085ab19320224806816b00fa014c055861d0c421ca438c86150c8a345c7f8905320963f9c79b83e9073e0e8c1d2831f1a5213ac6495053a01a01f40b58ca50482014c05586210e321a7c82984eb2225414e6928d559aaa34827f8cca51b2634b48978d609a2f04ec806807d02d617e46d48ca50482014c05586210e32191464c805f0d2a414c03e816b0482014c0558ff11a2d414e8258dae9fe31874394863700be414c673cff10956339a68bc05f0b52349468b8300a0a7188438c869f09d641fa34ac0890d29412e120805f00a616a46998d99031e13ac18282a103a93fc62d48d9306020c1c0c18ce69b530b3c2fc4d9d8652036c1e8469587d2038c06045f980be16a434a85f9216a350c640c2571fb917e609d8695194a3264044900d02d601f42d585f9190202fc119825304920e8c6c98d251ab20ca427580cf03ce44646c74c818bf204ec34a8ca51932017c2d48ff9190209b411d82450602347468bc3111a4132062d58089040a00941d083a507460fa40ca8201040e40340b5807d00a616c4055861d0e5218546404ca5821636722fcc6951a86329409d8d4f1a32091434a8d431a8e326404485ab017e09341d1831f065217e488e4ca59fe2350234acc99011204ec806816b00fa014c2da85ab194a02fc119839f07460e940128019063e0ca468b90b50496351c6a28d3d0bf200c41b780cf219602ac045861d045a1ca430a869501220d0482584cd0385345e64c80890b56329405f83a3004a08cc68b8249040636a406780d11917322c7f38d669b53081c09d85ab193202241d18329201a05ac03e805301561874394860b1b52172486983f11fce01f402980ab0c3a1ca430a80890b560e7c1d2809320a63214275853ea1a716c42af4da980a634ec6db8d6d1b52079c018836f00d1345e64c80890b56329405f83a3063e08cc09d8d471a9e17e468b80c52195329664c8089027640340b5807d00a616ac7fc8ca5216a351c86c80ab221a3cdc1f48d4521a60e8a886d0b51a960dc4806807d02d6014c86c80ab0c421c6434f861d0e521ad483f84e5011216ac0ed802507420e941fb4ff98112017c06180cf018a034486580c107d2359c85e8c9c994b04ec170826d0b563264044900d02d601f402985b1015618743948615194a345c1008205040e00940ca83a307420fa41d28c818abe42f46408d4980560242640cc9d190a325c640837109d607948154d178276403403e816b05c209b402980ab0c421c6434f861d0e5218542d58c990112351c68c84eb20fe352c86583e9005643a40474ca5811201f42d58d4f040208141038025032a0e8468b83a51ff200bc0488ca49933117c09d900d02d601f46de8c99225235248968d9504ae09348869130a25b117c894912b859e3522894c13b201a01f40b58c990466014c22f82491ac6033c05b909b1b7a094c6ca85c9208e14fe05586250dbe1c3429f510d819a33a264cc13b08be36f464c8d49048244ac806816b00fa014c89480ab019e4432894c13b08be36f464c8d490482017c2d486210e3219141678d95060a0c041509127057234ba64cc13b08be36f4806816b00fa44a406780c51ac642f464c512b8276117c6de900d02d601f46dc80d1225644b46a482cf1b2a095c12691319a5e358c897c1e70bdd)))) (q (q (ReplayFast.packedGroup 6 0x3f741f6800d00fa014c30790e30156188438c869f06e2014c8398da91b29183e1f6823d216a0dc4318423d87e200342d8855f017e003402f80530b5208f4053816b1b5634dc6b58301060a079c18382a104e63d5c6a64273817e02e410282010312081c803423d801a09cc0f7860f210208f468e460f84e6017c2d480bf10520c14150830107da01f402980ab0c421c64322860f224e34ba307c07d00a63712139c0bf00be16a44148301060e0fb405c8371001a01f40298cdd040a08040ca82071b1e1a6c11b8cf5005e07a4034860f0e32198c139469b817e00340298d1d1ac633f4193802f03ca01a430587290d360d8a6c7c0bf0172017c2d48301060e3374100820707da014c05586210e321a7c3228d8f05fe3f4c27281e7223e34ba6c7c05f0b5202fc18282a10172347467e81e5203533760298d3d1a3208dc0f390cc90530fb405f80b906e2003403e805319ba20a4102819509d234946ac8d05046e079c01785fe89d30dc4006807d00a617e42744cdd87da02cc05c8371001a01f402990e30156187439486b507ee41cc1d28d251b2a35641d583a703ce3f4464790331b1d20a61f68631801a01f40298d3d1a8608e4274d0730155003609d805f0b5616a412f800d049613a41e986490c624424887900d059e32946e080e3018220a429a88208c63192412583e31b821a542aa900a89d30034125805f0c620034125805f0b523f74274800d193342d487c44e9801a092c02f85a91fba13a4006824b216a04ec03e805f00a6154480b80ab0c3e1cac3558cdd1b6e01f4029800d216a154480b8c9899bb350c6cc8ca50d2a36bc6ca44e9801a092c02f84e90c6305a481544e9801a092c02f85a91fba003431884e91b3518c603e8053001a337488580ab0aa218c46c94cdd99ba366c6dbc4e90019337666e800d049642d409d807d00a616ac2a890170156187c39586ab0c62350c6528daf1b2a022488146318c461c2c36e800d216a04ec31885c909420b3c2558cd699bb0034125805f0b523f7466e4daf864e436a66ecdab1b5e364c00690b519ba405c03e80530156188c38586dd027618c488090f49b5f36ac00690b519ba405c6d78d9b001a42d466e901709d236be1b88cdd001a01f402980ab0c421c6434f8db71b5e35c26dbc07d00a6326605582cf0c461c2c36e813b220232626d7c24b0562077c272836699bb003485a8dab19ba43e26d5c16902d6366a66ec07d00a636ac0558cdd1b5e08fc6b84daf801a42d466e8d409b5733741f6837120e635c266ec00d0496150c15881de83a7188438c869f223e44848298d94801b017c00681d30c921544126810b07ca36bc34a900a8c930f5c6db41d383a6003402f85a9049a0c04188855b1b05074e83a800d0aa2042c126805f0b520c041888d210d460fc402f85a9049a0c141508301060e16cc2d884b703a61922351c05f0b520934180831119b9074e03e8053048a02ac30e87290d6a18dc09d85ab0b5212ac6028c01030a14c40e9806321ad0756600853117fd074e0e980aa801b00340ea855b1b31075602f86a303a934a609c85b50b66402c6948dae8d470f4c2a8900d1b8e0f946d541d5801a04ec02f85ab0b5207542a886a31a6e34cc69d85c901c620a406082cf21851a8e0b4807d00a607542a8826d0d4602aa671c0e3212d1a8e09d805f0b5615e42d484f71b5618c42758c13059e17246718d4c83ab154413686a302d201f402980ab0c461c2c36e813b0af213dc642816900fa014c05586210e32191405f80b9027616ac2d490bd09d6304c16782eb0b92353481281d4a17b05a403e80530c6202aa855c72b0d55425e043824901810a8e044839e801b00341518d929b6f0f646d942a38546003402f8dab859e351c671c24919c5342e02980ab0c3a1ca4305806900023f8a671c0870402325e13f80c0854700346c9800d00a604ec15186a2990b34dc8808d3a8d4704ec2d585a91b6634b46db85c9059e351c8598d0b03ca25f2151c16907a602fc05c807d07da36ac69682430156187430f87290e56185435582a3071e000c1678d47093a080464b820701210a8e1d58c97093a0b3c6a3400d80fa014c1eb8371001a154413686a31b3605ac15146a3801a1544136837107ae01f40298169054702ac31087190d3e0a8a318c2cf19310a8e1b18367063e0c9c7fc90471b7900361b883d700fa014c0068d9b1a4a05ac2a88ca504da13ac671400d87ae01f40298169054609b405586210e321a7c30f872b0c6205a41b883d7027601f4029800d06c50a8e1f68169017e02e41b883d700fa014c83980ab047e090c1518d19064e12741008363190a081c35183ab21563522839c0530c421c6434f836320a705a403e8327059e0a8a825c54f194940be0018362a05716a40b18fdd19bd345e1268d169ff316ac794c0890745371605586210e321a7c1b88da9864e0d8a6d2c24b0181327664e849d1a95362e1b983f4991716a46454d87827216d42d98d4707ae352c694cfe702b5139e19380530156188438c869f09cd339e02984eb03ca3f8a64cc6210e32191430e87290c16353c043909b1a760b84136805f00a6439412481e5031643c410281cf023a00848924c8b84b23d62620c6251b560f542a78dae8c4b0f741eb854f1b7117e611c82431a3917be0298d2d1a8e35840438255040a) (q (ReplayFast.packedGroup 6 0x17ec00381d089cf00341f4869b19950e7e006805f00a60fb488a8ff900460ca47d38cc5197e331c65d900900620dbc06781e700d2182c394861d01560f5c2a78cca82771aac09d839f216a1d64350439f8276051c1368759201600346678cc919760e7c0b28cb6873f02040068cbf019e139a09dc6ab0eb204ec0068cc91916051c0068cbf001a32ec0f3839f04aa32f41ee80810472033c61e805309d241ba1cfc327001a30f42d585a90a9614042a78ccb06e23cf41c5894883a7438c63e8d3c8277051c3ac800d09d20fac09d83d300a632fc6648ccb198e08e40408dc4828f0034847855100be16cc2d5862503a642d412581470d2a1a841f88089073e0e8c6ce8da483a71aac2a8857909ee09b4312800d00be014c2d585a909d2074c04483a300460c7c1948fa7198a333c666904306de0f942e48365108e1a7c38c86210156031409d8fe718f1074e2a8862503a61d64006805f1996338c35041d38aa20034274826d0eb20344805800d199e32ec66484eb03a5051e2da85b30b56051a350c00d21bd18963508625017e154485a87590d2b003461e805f1996333c34a8fbe8c4b00343128c418eb2331a312c6a1017e003402f8c410d2a1892620c00d09d21544136875907a602fc05c800d187a333c65d8cc91f7e0204859849d040a32e463c8189018a339a350c6a10d571d640068cc68d4315443ac86a08d47353c2758d188d4303441e9800d187a014c66782470d3642d48048fbf09d23fc234dc00d199e32ec275857909ee091c06883d300a616a42748ccd0b92211c05586210e321a7c83f46258eb2332a0a3c085028e03c4307c0c101b6057a2f7c6ad0c1513a60b68759199909c6055911b0c39074e02980810d42447a006c00d019a033c66c81d3001a033435141d3801a033c0668cd9001a033c06280d10ab6359c6cc82cf1939072e06780cd19b104ee0688d5c801b04ec00682710c1e072c0858fe10c92416c0f3869a8397153c00681d304e2183c27483d3015204ec03e85ab1ace322c69981e7039607d44bc44e98a5e0b841e9805f09d2412c2f7460f8c4a0b3c138860f03a61aac652460f8a9e183c3124829a1a243ca312c271001a04ec312900d0c9220a41f28db2905316d42d585b1194a353c043909b1a760c6467881e7061224da355c3e51a51192680c8d6c8c4b09c43188d471b0e1892318d115188113a66b38d3d04aa445a138c00d027613a4138864902163f84318869b8b5615e42d4897d12f214c427b897684e7014c0f382728bdf352c12985ee8c9309c40e9805f0b52096c18286490a9e0ae4699464989d2192411a805f0b5209c4331c25b060a0a84180830700a6448a324c27104b613a40e9854f0bdf017c2d4830505420c0418380531a96021c84d8fdf040a34cc103818903ce08dc80342718c923edc32485ef03a636ac03e805309d2003413890b518fa02ac30f872b0d5618743948615027616ac3318d99194a36bc6ca80891fce0fa46498c8e8cc70b3c324c271216a350413890b51a86003409d85b50b620ac4868831921e517be0e982710b52096432482cf0bde3662324c259216a16a46a585ef87d63d62138c6491b2636ac03e80530bde09b405586230e161b7409d8c851b5601f402985ef04da02ac30e87290cbe13a409d85ab0b52079c4be82e704e119266d5807d00a617bc13680ab0c421c6432284e90c920b3c6928ca503ce13ac81146498bde09b46d584e900fa014c3248d251a8632940f3808709d63f8c0c48203040e3f42324c13b0bde36ac03e805304da02ac311870b0dba321409d85ef0af213dc6d5807d00a609b405586210e32191430e87290cbe13a40f38649010e3f44138820721a2080c1508189039d19262d585a91a9e419c27582eb182517be2f7854f0c1f074c1678d988bdf153c27481d31a66352c6cc8243010e0954102820102d2062410385ee89d3074c006813b1ace13a43248d611fc234746b685b50b5615e427584f7181e25dc0f2860f03de145c0fa8d63141e3f9c116460f9a7a094c67e44e9801a358400686490276183c85a84e91a79192600681d30a9e359a0e9c64907e200342d881d30abd18c60f38d548bdf01f402980ab0c421c64322813b03ce3f4c0e782a121a1074e0e9805f0b5217bc12d83050c620ab46bc4631801a358402f85a904b60c14150807d00a634b46d981e7046e05ac83680ab20ca351a2f7c1d3193236ac0e98d93059e003403e805303a618c411c80ab0c421c6432286631a8e16a412a854b09ca17ba331c13b00fa014c05c80bf1b5634b46c9824303ce02ac30e86210e521c6432f86451fa209c410390d104020a847eb8d468c6300346b041d387e200342d881d30abd183e2bc84f70b5616a46ac8d1d1ada35ac11ec5c909d6304a0e9c23d06e204ec2d585a90a5e074c170825b0a96140427c84ff170e2dfc5c285831e35074e11e8c8b1b560dc4006807d00a6074c87180ab0c3a188439487190c161a7c27482cf1a4a079c817806889d3003485b41d3801a13a40e985f9046e34920e9c4e9047a0dc403e80530b5202ac307911504aa439c0e9460f80fa014c05586210e32191430e87290cbe182c68c8d4303ce01a400081cf05c609c2274c00d1ab234f488a84e8847b0fc400685b10abe08f405f805f0b52183c7ee8daa8c1f08f405f805f0b52) (ReplayFast.packedGroup 6 0x15c05586230e161b746cc805f1b35051e00690b5225600340c48147206203847a14147801a02a42d885b5063242d40b040a98152001c0a340a98152003485a912a815300340c481c9059e037c85a8cd701aa031c6a580a9191107262ad800d216a40242a8818902d20b3c85a90171a9e352c1f08d4701be015c19380ab0c421c6434f8363216a0dac1b68073008635120c4d0b50249061605586230e161b7424f40a9807a3d0a053c0871e4d0036053800d198616c42da8319197617e465f8cb701a63324040816500aa33347e380ab0c3a1ca432f8637061202a486e8007188e03840f19015197102a66668cb701a6001c6238cc9039216cc2d585b1199612dc2558b3b030a0e2c08e8b21014a0f32006c0a9014e365403e8cdf02c600347ea8d711ab2337c0698d2500aa08dc055861f0e561944652800718c2434c0708385047a01cc6a18013031108f611b800718c216d42d9818f0a2e07ec104820b1a0a323c0208fc920d5062607085b5070a40540398017007a08c4101400d801a34920c1c2550a9504ae0208072801b153c66f816300fa35640698055046e366c1ef80ab0c461c2c36e845f001a3662054c0a7015217e40958d2f1ac633a402a830901a636ec0038c6b19d205a403e85b50b664034055861d0e5218dc818815b030605fc06c84ab023a3d246dc412b814e02a40c485b10b6a029c18c80a90b56433c11e8379061209b469d905b1a6e117c3eb812a86f300f41d18cee84db09b40b4807d01a601542fc83e10156188438c869f0b6216d418c812b07c201548108db284db00f41d18dc6847b001c2d585a918ee312c79c8c73061217245a241898b6216d418c800718b2347466c86491ada01546b5812b8bf205a403e85ab0b52117c2e48379168a04ac46a817b02f212840558ff50db902a61368255010e08140ca8201040e029c2fc816900fa02a46978d631a1a33a402a81e30612034c3188fd28153029c136808704aa08140ca8189002e16a405480af017a152c11e9001000e314c625905120be015418490fa847b005c003900118b102a62da808704aa080410281950462005c10386310b6216d418c85f902d201f42d985ab09ce191406c80c107d612dc813823d1a6633540548d36847b01f40b485f9047a1874394865f074633bc68980d303c64372322c00718a6312c828905f00aa19061848fd289cf001c2d985ab0b5216c462c8cd91ad6036422f80c107d612dc6b384ab16760b9c602426da256139c13646258c4602aa273c0a7024a433c16784e68747117c1d144e7807a022c1f890cb07470de4095906a86f316d42bd85b105760c54414426d814e16d42d8831902c30b3c0b0423d847a359c6768dc101a6432211ec3d50156035c06a8cd882c316c42d984b70b5634f466b8d4d1a9602a6184845f09562cea053c0a9016a02ec0b080a71986332465d808100aa090c11e90df199e42cc24e8201040a0f8465c8c79040e005c01a826d073e031c65b426d800e311c1d883ab198a0de4665423d84be3f2a053c0a9014e001c63085b50b6635c40ac81311f41029e2ad85510af213dc0538dbd208e36e42d985a90b6233a425b8dbb095617246134125800e0b3c62a40a781521544136900b204e01f405d80b50b6a15ec2d8823d059e029c859820507460aec18b882908be344c6e08cef093a32841d580cb006a40e2054c4e7000e3184054808704920814010849d0b6a16cc2bd81248747037c1d1412581be0e8c15d811b024a0572273c5510152021c1248205047a037c273423d8af213dc00385ab0b52314c63b8c691e7208f463944e7804215ec1d182bb025a046a1d1c0170c810e7e81a809084e740c4039414798c2037c6b890310c8102a60a3855121be09cc06f85b50b6640c40544273800e0b3c63041cb800e312c06a8c6e828f15440538cbc81530a740ac40a79a9e15e46a386a31a9a13dc80f40a5807a41aa02fc45f001b12ac24f40078b52017c0038c810eb20e7c0448147039602940538007001a017c2d585a9197632fc0548cbd04a60c041828205060e0a840128273074502a60a3800d197e32ec0f3839f198e072c05480a5014e001c61e80530af2139c08584f7208607d447e90231ffa17ec7f383711995139e0e580a5014e001c02f85a90cc50e7e3ac8147039602940538007001a017c02985a9197632fc0f3839f010e3f7c1298205040e0c0418281890cc90e7e00681cb014a029c003805f0b521a843318cbc8397001c27381cb073e017c2d48c808397001c02f80cd01a2345c0e5439f8eb2139c0a38007001a014c2bc8cbb198e32fc0f38237073e042c27b83e509d641043b7906c89cf001c02f85a91902139c3ac80cd001a32da273c4e70eb2001c02f85a904660c040068cbb046e421c65f44e78eb2051c00382e1001a32fc6648cbb09ce0f841ea904b1995139e0f3800d19920204003805f00a616a4055906d0c421a8465e871904b619148228304828f001c006805f0b52093418083112125001e0068007211d04ee1ee8d92800f051c006813b000e42d40e984e709d20034620800d00a61d6465f9009199e033c1f280ab0c421c6434f862521123fe2312c5b120f9139e1f68c8a800f0034274800d1882051c09d87590bf20e7c0068053199e32fc65d904307ca033c0f384e71ff20ca4662836f1a16))) (q (ReplayFast.packedGroup 6 0x353e03e80810ede104436886c50841352e2b782d89a93149c28f4d4784a60c026a2c71d0b39350e2f585c280f3177403c4d37820e10b2692c4c50986009a68ec3f1095d33f621080f902bd325e03e807f1a39210e13b8c9680f301e467e884280f301e436b86870c5a0b846924cfd80f21b4c37b86d70d0e01f4040807f0a5e14842b682d88feb101425b407980fa020469b88090ede01e440e476f88ee33f203cc76f105a1fd403c846d028635062e985490a8e030420684b69a7b15240604d3ba1460c3269bc76f085e20b2699c71f1e2d34be37b86a28feb01f4040847309021224699476f9a5e1dbc24987f50a4a210a699c81d19fa2022697c76f1a5e20e429188429a5f1dbc2d4858b0b860b7c3c88d298a4e210a3b7c5a900fa01ec03f8d2908e611ec404858d0b860b7c3de879105120b64341829d043606b43b74d299a5201f403f87bd1a5b1cb4144905705b134a62c387bc9a4b01f403f82d69a3b1ef468cc28905b1345e0ca81fe9a27020403f8d049a1b1b44685c71f0b39341625e851e99fb10442344cf584a63ee2678c015037d33be242846e99db0a8c79483291e8933a602581c499cf185c34e436586ca17be2f7806899c7162c0e24cdf891a057a66ec03106de0d942f7806699b333646e980c51c0d336606680c71b9531760468c5d0301335e06f80431e7d3356184816506253336270837b06b5332e240846a998b032c01b83b701211cbe104872e998701f402a824302d23f9265fc5e50b8532e624583ca996f0424650c49102b532762a385d2993310442314c9388560d72647c5e30c59322e17f821899130f643544c8582e60302640c5df0bad31f60158373076e019c63cd09f011d31de2ac85c298e7154c2e1406f81be00fc0374c6f88ea1a82635c3db04e131a605f840e8c7f1784316455d891e170a0dcc55d0b8506360c681fb0c7e06e2632c32106c5318616f822e98bb185c31c432b86560d7262cc47f0b5d315615a857e98a7058409f4c4f85120b4a625c6951efa0b4a623c3b7011d0df61be8074988b00940e24c4382a6054447e4c41804a0d6a001c6a90c4e182c85f8002987b184431e8180800701a40018362984f1aa47fb406f826201ba47ec5570b8520a60cc81c68faf32a4034473d85fa1ce617d825b0ba51cde0b98fec8e6b1ad41fa47339e9a1362398c0dd078e028a397c235031a404c0fd472b8b5e1a44186432b865615fa394c5df0ba5194e33a86688c7f18fc32947218d7a1b9c25747198d661af2321c6430e2f185c0464005810200121cfc07b073d191e12286468e2b031c81c45fb80ae17ea388c0d11b151c3e1ec90d68e1b015c834470b80f642a2383c07b1a911c060038f388dfb012c0df41f7816207da034c05300d10196029806480cf014c03344d78b06135a26cc58309b1073e02a81ce812301ec04841fb80fe07ea09fc07d027d0d9602b8364811b01ec046439181020e421b1c05706c50da602b836886cf015c1b341d180aa07421c7c081071d023e03d808e812701ec049429b8b0e0a6a14cc58705310a7e2c3829e8847161421144278b0a109a212c585084910862c28420852f161c14b439381020e4a20fc585083d136e2c184da89a7160c26944d58b06135237dc7210e291bbe39086fa8cf31c8433c46e98e421bba355c7310d55195e39886568c7f1c6431f46a98e5241ea349c7290d511a4634986908d0f1a4c34346738d2619ca32ec6930cb91b9e37486e68dab1ba436a46c98dd21b22359c6e90d651a9e37486a68def1c3c38346f18e1e1bf2358c70f0d611a9638786a48dc31c3c378469f8e7a1a7a36fc73d0e011a2639e86f688271a2420946dd8d121b8235dc6890d751afe36f870c8bfb1c2c2fe463d8e1618f22f8c72b0be11a5e39586968b5f1ce42d746bd8e6e16ba355c72f0b5d1a8e39a85ae8d431ccc2d745718e2e15c234fc7110ae1104e35f84128bfb1af420940118bfa00422fbc5f7002117c62f880108627033402983128d37094c10246958b0e41822eac5a90ba919f60438f64873702241cd40a38106028a1cec08907390e8604483a0840b021c10241ff810e07fa100c0870401080e04382028bb316a42ec45d38b52174a2ebc5a90bad11b62d5846c88df16ac237446b8b5611aa271c58b09c510b62c6842c88e316ac23844e982d213a2093c127218119960208f408cc7001c63b465f800e31ca32dc00718dd19460038c6a8c93001c6344645800e3192317c00718b1188e0038c548c43001c629461f800e313a30ec007189517e60038c4489cf001c62144a1800e311a1d1c00718c10de62ef85c28637130c1974313a162019217fc66f053b1c3c32d427385b608a20abc54d0b8505560ab85c102a909b635a83f8847b0c6c2dd831283a701047ae41c9807e0a720c4c13b0cfa00320b0c7290c5d051e31b817e8277001c62e400d8eb20032055c03f0b6a16cc82c405f83623c92006c00d216a017c66490df198e0f74193813b216a40246618cb702ca331c02b8cbd047e32fc06980ab0c421c6434f830904b2051c0c98fcd03b5051e65f8cc700ae096485a8cbd201232e410484f505fd04ee02f800d216a154486f40a98326096427a81da80bf001c0a38c6100be03841398007070a318202fc1471b2a003485a9009015204ec66f81631ab2034c85a81d31b26) (q (ReplayFast.packedGroup 6 0x1c7423b841122f13e567ca85caa3073e5c2d14dab9b5612ca8c0c43506b145fe155857ea2fb06fc271517b89260f3a8bcc6c3083d45de2ee85c2a2eb3c3478385171d9d45ce0b38180a2e30854046516f892210b28b6c5bd02bd0f261e488fca2d701fc0c785f0a2d300cc063808ea2cf124c2165165891a113a048c2150121458e39185a2a2c31a44185515f85be44f20e7c18b039d45760fa8f14a2b719cc14f5159a08a136a0a0c1411f213d5e7ab9042827b04f4311515788ee40628aacf572121454e73a83711ce145460f28e96a29f15a414c514d8e3a19ac8214c3d987a43c28a5c59d0d3e1c6a8a4c4bd0a46135238ac07d0e29451e25d84d2a28b19ac14f514386de3bda8a0ceb503ce3b5289fcec904163b5a89ec58b0b8544ee86985a2a273163c2e5513781420f4289ac1350856113a899c5a30e363c647cdc2e71f3544c62428cef029a0f32897c71d225b19ac14b512b83621a52832d0650b4544a60da852b09b50d962f58f66801f44846f54001801e00041b2512785d23bba892c3a506bd41be295906ea24711d481f4335866a17ca890c37106e63bca88fc60b0d5a0d8a673cce7011d447607d8426a23711ec20f4cdd8642337288cd045052d445e1748f8922270c2c888c6910e8d20b616f882ca21f19ac14c510d890e170a885d009212144260f381e51d0d441e0f38ed699c716fc67145fb870e01da0e8c5fb03a103de07b80f302b14416243815ea207062c12281d08faf0fd43eb86b8a20300f406c807086fb010c1be4c9d8bba327287dc329073543e611d80c9205943d6196857ea1e71214875c39508d543a606c8072a07340e429e50e782f6439669d85a2a1c70b7c0ad8cdf21bf03c47d250dd87da0cb41ce50db8d461bdc28c50d98dbe19a286bc1db003a0302869c71d0dda134a868c5410ba5433e29683b8a17b14a485e4f538bda3d4a211c03f00e90d8619d8361084615ac2b784d9208a0a621b0c6c70d961b843398360a19b15b414d50cb8676432625e84d2a01b159c2b4900ca187123425b50c185e23fd285ec33909a542de28c87030b9542ce19d8d8aa16315ac20d84d8a15f1acc37950a98d461ac41de509f88ea125c231509b85be028411650938a5606bc132821ca11f3bec6f9836f1e0542262c3902ea10f377c83fceb506de3ada83ec6a11eda0a5a83dc2e10c5941d623d858505160bac79c5073842a3852837c1af09b5408e24590228ae315c4836c6c9083d006e041801b00260214084815c9a87124416e8d42a0d7124c1e647f98a5a1fe2834c2dd1943020c0428ca0a0cf12047e350658e3a19ac8484d438b1a350a830cf570531416e2928796a0b314bc31650538106004c043801d038a08ba825c083010e08b2823c4d5208b1b843374fd785b63f5a821c28705313ee616e8fb8a08303e40ae50398d7e4252819cf6d0d293c6e2c082eb1e35387e10782091c3d40c60d6902f9e961a52815c71d204b19ac34a4e899c16082c74450238112020c20283cca04312f426a47f98a4e1fe280fc38b0a31406e0fa851aa0331044210451d83ea147280bc089010a120c237501588fa1a82809c0f902a93a161c58e84a01b1084805c299201319cc3654cb78106006c0098085196e0552803c083010a056a800c083010e08ba7fbc013003a06fa7fac5e10bad3fc616d80830026021c00e8f5519c7338c1174feb8a4e07d416c851b1fcb1bdc3414fe38d461b842694fdd802600740e24d2f9a5e146a7ebc083010e42ba7eac089010a11c23bdc77b0a4e1f127e6cfcb054d3d5e3398f569f97181c3934fc985123de2232c49708c93f1e044808508dd3eb60158067213e1c1a05ac01b016a3eb408d4fbf85ba0c5a7dcc083010a12340ad4fb7810602140aa4fad8106021409481549f471bec3a04fa185b609f418e4f659b1e107a7aec5c106393d662c0859e9eaf1c9c2ce4f4984a2066c0ed4f43849618027a0c04901453cfe4b489570672251a79ec5270a623eb279cc52703ea1cb482b82d29e4f16dc2d881a38342068c2bf4e0785be36626e9c39d1e5212142364dcb81020f7c3544dc7848605b48164dc58b2a17326e0c04100e105060a0871a9b7b3c8c2ce4dbb897a13626dcc5811b6f421478b45ef87ae0dc42f78366871f117c1c74db3809604226d7c24d050536ae37386bc9b53095c0ec47178e2e1832694c4c70afd21167b6868e90730bac7d1482d892602840af481d849a0c12404c4bb09a91ef625d8fea8f23179c2e147538912170a03cc791103a01e44228809105a20e423a8079108a353c22087bd0ea5202603c88450f22207422684450ea6202423b8d4f0f7b03ec3de4839886620223c8c791090e16ac6d4479180f2211403e807b00fe0b7c3c887bd05120b64341829d1a52086c0da88389b5301e44228d9b8b12366a6d2c6e90e093676050823086c30a6c2b684d886af0d5c00c83609b37178c2e14d9981ba028a6cac04907860ca41ac4d93850e19cc14b4d8f8d921af241cc5051071325e35883ba908f1c747c84079992e1c7403c8f91108d344e2918d129b171b0c37684d31b0f15ac20f4d7985ce0b5a6b8c5270e5a1b7c28e4d6d850e0ba41534d6b8d461bdc28f4d678dbe195264bc67f192d358e1a784e29ac31a047b690909abb17a42e14d598dc612ba233c49708cd355636487250b39) (ReplayFast.packedGroup 6 0x4b7615183a107d20fb48e7926895c32b8423a8ae2a5b727f423a89fea5b306b410c52d78b0e1aaa96ac1b525293e5e7cb859ca59b149c96652d38a5e4b4612f855ea59f148c6de90c8a59b49d438192b0a59714ac355527d867649f2964c33b1f4241b683686f2a58f06d40d888eea58b101c7cfc4931f3d4b0e23b847f17654b067a690c8a57f11dc23f8a72884303ec21051d9898a4762600c47708f6300295ec529067a3d9295dc33b083d4a761f4929ca57311dc23f8bbaa56f1ba43474d0b9a1649d295ac5270d794ace2c8924ea56314c42ca85caa55f10447b2514b850e452a956c33d1b154aae0d78f24a4fb49f4363841ea553069c79252a78806353a952c47708f62a3a951c47708fe11ec5d852a188ee11ec602529f81f6403294ec40505454a6e29389d0a533446440452978b0e41f294ac1ad12d14a4e8058426a52306c4481528f802e4262946c47f0d651bee23f86a28833161428c87050dee3db437d86a308320a62945c1b5251312ec2c88f24a50f0a1c2cc869ea50b148c29389a8948716445215283835e24326d5c17b1b554a063488fee9ecb16147b2512fa25e3c5a93fcab50a622ab2930d26114b926ae4d589b0a1b714bc86d526ba4d249aa93ec6e1219149ae935839ca4f70fc4297855ea4f306d48d6c287052d1ace19e85250b0a1af435091ad0d661ba41dd820f226d456e8ad85aea4ef1a8c37b9274a4df148c9375269804a0064934526b817e02cc9355275897e14c428c52738a4e14944d052718d421ba48c64d9381c60a0a5e2cd930b5d27de5e2852b0a5227da5e2ca230a5a2f12937c5270a4a27ca936c0f9201949ae1419256a4d30cb4194917ca4cf138c2838358a4cb411414d525f8de61bd433986c924be0a6a8e0c25f0451403680691c0a4c7078c18552618a62295a92fc56f0849497629285231779496e2928523178d49666c58846a4af0fa41f6855ea4ab06c4404525387d20e72928c52921a546ee8dd8424a49f161c2cf4d8f9b1e109a926c9151236245c2988dc4a497148c355524995ee3c5c60c524788224842922c4bd0a46490e7a684d4a25f0a1c8975241897a148c86d523f8b5215fa69bcf2907fa0f421a8c48f06a234da8ead1d50d0148f616d8790a47716042c18aa6a47317742eb4d3b85c634ea91bc5db0bad48d61748d3aa46702f408d52318042008c10280bf1e51481e05d80bd240d48be0b88300a45b04e468c522b80460064084522983f2476a90ac58b01420b7c24992150b8647162ac91c4a44f04e40ad522581f20a621a4c3491a9d488e07d8298997f162465f522181f61682682c5231a09487e67e85a2a43b0b3467f521b8b2e0ba42e6521981f204e40ae52178aca167290ac58b01420b7c24991e899fb124c38e86c319f9484e2f085d2a42312fc2c8914aa41f3df46274fc98b0e3f228e9c4bf0b2a474a906c2e71f223dbc6274f719ee21dba905c6c90de53e668488f991f2148261f68255240d41ee297907aa40f08140128f28a40b3dfc2e651c18b3a1c7433586c32381480e2b78420a40344bc2d14d0b8b1e342c38251ff8e3a168a8a7c6ab0d421c747b6914f0b3947f66c78424a3f7169c6e851f98a62423a8fbcedb1cd612ac76e5145a28a1c7284fc411213d47d65288a4f14a6296c52e8d0d8822427c2c78d0ca3e7043422751f188221dbc360841ea3df362c38e51ed892e05028f5c04f0389479e8f38c28a3d323f41e851e7892e30528f2c0190389478e2f484b6a3c30ff41f691a0a3bf09ec11847918b121e428eecd191efa1a528e9d1d323b712fc2988520a3b30654271434b86960f428a6d14d1e2d475e37b87430b9934ee69d8f169c7f38d471f85c91c79475638f8f90a3a71bec38251d18b02161454551cf84fa46828e6c35307a1472e0d3829ea393163c79251c7867633228e2c4e10461470e2139009053d239e47385cca35b148c8d651c1884246ee2b78298a35b12f46b551718b1e167a842d0850b4545ae2c7859314911f5e06887d6a1c7123487148398b2e20e2666c04f199931760638c5c9d13034c8b84e1f9c3e3a2287cc07b21f1371e02a8dc68bdf03442f751378a4646b2048c0350121432e02a916a9f43148c8654dbb8b1a15fa623c0cb188d119e23a846698fb032c63e470f81aa1c3a386c2410e191c2e015870a9a9f124c89b4ccf8bd63e82664c5231b75331e1748f88997b11dc6a74707818a1c1a0fbc0db03ed32ee03e80811992331c03f8cbd216a32ec88a8ccf0af246ea8dac5e1236946562799194a0b714b482d50d18bba4342874c03d21d146fe03e807f1a3146f60f481d0a37713ac27b8078a373161c35151b7836a086a8dac2f10c5946ce0d7852b101146c612581dea35f008400a81c499ab064c0ee400980120d8a0e8c11f005a3352000c00103a146b619e8dbaa3570cf419d8944a3532fcc19e8bca8e2f00ac38b51a7825a0e0c88051a589c206540e1439f81960f6c1cf51a38992009a7cac58f1f2946862f5855e8cfb066c33e4717818a1c5c032519f8ba60c028cec0f50719466e24682df1ab9466616e91978bc20c5a8cac5750af2067c12581daa3270c841eb8cc50c3246468148362a31f010c1bf80708bf7037c2fd518d8a52134a869c5910976434c2ce518b8926057a8c4c1650281461e103808ca30b11dc208841ea2f3))))) (q (q (q (ReplayFast.packedGroup 6 0x294c5258a51149a293c24b8f82a89b0a24900544b8d2a19cc393859d1f2251262c88b5ca88f26140e68c24a88b40ac2ce4d5d891a3572871c0c1012e438aa21d201151951069008a98a87f025c11652e185be025c13d822ca5734ae4970543d836a4bbaa1dc43510f550e619d92c0a86f456414b5435949650ce25e90bca8632a54a118a7aa85f29fc23c8a989deb07bc77a400186e2000277ac3890a3d3b6651581b515593b2e77e8ded1db23bd4765836f041227a2a16ce7f1d36145c74a542b897a1462a14d35f0b39509e1329160a84b140453c542388f2167aa10c24d0605507e174830aa8330cf4a0c5009a0124612a0ec0fb06c14a0e94189a2a837506c23b84791759506e5ed847f1771506619d8b6ea82f0ce48374d418bbe12346a044b1892e12c2a0ac4bf0a35504e2f58318a82311dc5765265836a4994664540f86860cbaa06c5eb1ed60c729fed3fd14114be62c192f8a0fb160c83e5327a64e1352a05c57f2347131c8d154058b0650129f3c52b27cd4fce2c193f2a81310d454452ab897a148c9555407a2c61352a02c52b22e1500e23d8964a657163c29581b52655500619893ffa23233229f3c583036a1a843748f6d053e0a5c07c856d27ce10b2810c52320414ff650a84110b0226c48a589c4a7f7195c34653f98a56148c51753f7892e234a9fac47b0b0642129f9c1b526fd1a4e3498614a2c71b848b14f239e46168a8a5c59322954fc62918a10a7df14ac2918a04a0431674791cf2320414a869508be6a7db256c23c8972a7d7027c8c55223850e488a948c1b5252123de0d888f6a7d311ec23a8bdc8dcb1ba43725291a52226c2790c1ad04ca3c82359c38b0d65480e07d86a11ef21b1490153e7866213629f2c47b25b53dfe6638f7f2359475e8eb93e0a7c714c44e953e1897a146a9e9c1b127a54f7e10d865d0de94f7623d847517a94f6e23d847516e14f6623d847515014f5e0d78852a7ab0cec8c253d3a35a411481053d1836a4f3e88c9020a79b3e1c9e5c84505314f260e684eea78f005c0108108a0fb06d483e53c5886a223a9e1cf6d235a4f060d6894ca77f06d41b0538d81f64e329dec33b14bd27de93789f6a48b160c92253bb8b0a3d3489b53a9802e00849d44c97992e1b4a9dcc15902b64ede0228108a52703ec94953b5817a103a9d9c2550c7d4ec629782e1191d4ebe2c09170a50305ec94085aea67f4cfc68553ad87120cc41e553ab89f22fca9d4c10902b13e0e19b83f31f064612368c6d10d8a46129d3c04902b9402e07d900b22ad36ae1f98daaa74b14bc99853a3890e366a9d0c3371ec93ec60278fb106b14e7e13382610c494e762498d9aa73711f423d8a70a7331aac39f85d0a72f06b49005395827205629c9c0fb22ad4e460d6897aa71b0a1c7bc52a3a68645c2232c6cf08c90c3e0bd830e97a74a8c5e94d5988220cdc1f9938d230a0e2c361935d1ab14e3e208838b271b0cdc1f9841f07724e2e35886c6a7134e24296852513814e2656d852713694e1e6aa9184a70b0cdc8c24f639ec616729acd3590a5a149450253599756149c4f65273a4e64d644d64f1d88223c729c1c017004a0d625e9cbd308fa11d45d24bd3974e11e45e953818ace3d929bfc5af0ce60a5c2b4859ea6874d0c292852713dd11962088464a6fb4df4292852713e14df65df852d14354dee24b89cca39b124c04f91cca6f3124c00c809f06a634da9bbc2870b260a929bac47b08ee300a9b9c967035a27fa9b8c591155d4dbe132830aa6db300c2088be4a6d711ec9b4c47716754d9e04c8d95078e0fbc060536588f6109a8f8c47723e14d8e23a8bdaa6c3101c1e6535f8b1e164c2c88b0ca2fb009400c84c322f94d76559849715294d6e1f69330a6b314b453d535788fa11d45394f798b0e3de2919d23305454d5617085d69a6f34dc1e7535388f227c29a8c58b22ed4d3e339847d0b5d4d361a7934b86520e729a4d3490a4a149c4fd5349946214b45e75347a68e149429389f8a68f28bc2968bcca68b04140af5343942214b45db52258ade4892889d1130b994d060d68296a39703e48e5533f9f2245c438d8f1908a64ac2912d22508594cf60cc81bea67704e42345339836223fa820c08b20814cde0d691aca66b164c927533388f611d45ec4a29a1a628a2998c5db0ba54cbe07c9166a65b16447ac532b9f224ca6792871d0ada44b2993c56922314c9629486bca64714a47ac5145a28a168a990d04510114c7e29590d2a5f306d497c531d88fa11d45d9531b836a06c447c5319897e30ba98bd31708f211d45e05317980611f45dc531595ea2d0c1748c18a62713242bf5311981611d460f530f836a06c4480530d94ea11e4547530b892e294a091c06302454c262c09084a60f17ac861514f8b02453a6dbc5811b6e2c1a981d30308ea11f45dd530595f211d45775303978611e4602530187e612ba97fd2ff164211e459d52ff88ea11f458f52fd977a11e45fe48f7836a23da97dc52714194be635092f19eda1ba414d92f109b14bde0d7890aa5eb287c0d68986a5e706b44bf529b8a464a6a978c33101f210b2977d047053d4bb621a88dea5d7308423e8bc8a5d3120c973c04f009610b25e2c58717894b961328f34a5c72f7c4ff91b312cd1c0e29892750e063712970cbdd08f22eba96fc5250a462ea28ecd1d903fd) (q (ReplayFast.packedGroup 6 0x45d689381ad03ea2652893c1f51561093e2c08f911f2a44cc38e8b4924c2517c3358297042206b48b8847d126504360fa8c3a800343a40008049021a036c05183c30506092c0c48249049e0d141a7849304be1cc42c584dd09c215642e1814d23c6449a8b0d0ff0afd449e1e1849308de0124198808323e6009c0d28291058e4ff48938a2f143a284c24b9174a24f06747c891270e4e172c2e49160a48f1604923410d800204346ca83c31e8202cc9a653e38092020c7c9419d833a3e529b3d13328dd4c069af859ea1ff0a44a244e3d8a9a3b442e1410d80021cc471e855f0b7617a40864f93822e3e4c6dd50b7935626b2398c0490e61043671e948109c213742c590b7078e358c1a2855f0b6204320ced1330b9504362278049010651dc9b3810d004e067408982fc833b09740ce857ea16f38f400080491b32157c2dc90b71e8202bc215815928ba3f6285bcf41015e3d7c87f43a99ca60ea42e59133145e14c451545cba7c627521d4cf95145e27e451585cb143a4d1c25f8595075242da729ca1f146628b49a49485265938f6000948109c21374024858b0a9a153ca4880a30926358c1a291e30092524405184930a5e394c05f80bd060200342e1814d02a211bc9808301033e38f2a49ca2f145626bc50e8a07097e1654144858727ca15c2980c52f260238f2729c0492922028c249852f0a9602ec12c825b001a170c0a6815108de38f6024833121d2020c8f98027034a0a44163811b023a394c71e93fd28aa449ea35912713954ff65198a31145a12fc9fe4e3d9d3238f473b8df11dde39ac0e85491816202cc2a554818002012410080b104aa028c1e3855f0b7617a410080b10176520410152118b024842a40c0490146124c01090ffa8ba3e9487f8158a8ab287424b8a129cd75204735400189c20002a24c293004d4c0612c81da9da319ec0064e5f9cbe3b441678ef08b97172c2e8859505ce2d6a793c525173d1d162928f4a87531d143738f1908fa12bc1f983a916f216143964b2b965651245b14f0da8aa2a8a783c567083d03de2ce92010e4a29bc37393008003028416f80490106162c0008d95065212441d085ab08da170c0a280270ab2068c114400185be43a42c5800101ee357463bc2cd027503de07b949100020b7c87484910b160b340fec13b18ed060e0bd847d292503de16f822929220d1c24880490142060c041858b09ba3c1c0fe8253004e003407b857e9e0f0b7c248809701423c1c2ab88fd081e003405e919e9e0f0b7c1148f270abd062e7838f0d07c2062aa4ac2eb15853c9e7938204a493492415d549387e612ca2f7cebd1e0217bc78654918002012405082df21d2162c1ac802522ca0fbc114844f040a3574129800c87df15640c485c2800310d416f8001045209dc02480a1030643a42c5855b0312357404b808307de523ea3b80c0a91b4604a379456a30344cc88b946096932d2c2988b48800301240508001017e081401291809f533ea4a458f950512296aa45c28924c12cae5b18b2b169e2d84a44c58108fa14942cf4001886a0002924c253214d00067a4822303de01240508183012e0b7c19890e90b160d647af8025040a02ec1198253001a3574207855f0b724924a2e8000a8df3e540a082eb28cf2b042988abe9f53517c5af8a5b169a2d6c5948587256211f42928fa8a8bf3e44a2f871ca4c3498452c545f8cfe0b62000cfa528de517c08982c728ce3c2c2e483e71d1e0004774545fa8be4074a44546fa8de522a785cf0b0b923bb2a37c11328de0b1c2e483e71d1e3ba477680019da63acc0008de6a91751cc80e946f29133af478085ef89d617ba000c4eb03c60002924c0a103de5174924548787e642a2a42c47b08fa2eba696c58508f634b2924cb4502264922000c0cf000149265e994690e3a50a49248c3b17462fec5e88c2d271f14949c754838b923ba47768ed31d66379c73680d5047613ac0f18000a90307a40f18ddea8ff0fcc1ba4d199e2a3464524547b85ce439aa2cc42b02b1060e16f94590b1609540c18205017a0fb40128d47001a51ec1ac547d852615faa3dc49102ad397672e8942a8af2f4ca2b8b4ca8a72a8454b849728a551e690788e70b2a2ab2a21ca7f289a2f42a20d1dd156945e62d1944122f2510aa3bc111089d51d6050906aa8cf51bca3354738226113a473c2e711ce0b5aa38c5871a5951bea35946d0e7e19fca378f1515d151b690d946d0b2a2c2aa37c67f0d86461478a8af4a8db0b9c2e6546b85ce3ed2a34c67f0d8651a48c28f1515d551a678a8af6a8af518ca2b5467a8be518ca32d465224f3e4438e86c3230a3c6c55c4b4596c62d7459c8b4522f23e7276ec2e705a539ae75891091bc5394e7588e531cd63b6c6f18e871da647dc0b48c3d81aa30f20c5d1270315397678a892e99870134084418b9be23bbc75e8e5d1dba3a6406791090316330a2f7ce991be23af47808f09005e44242f754659e362adaa31cb43092e2d32a2fcbd328bd518657a8add15d22b347c18afea8bf3e54a2b8b4c81e703cc2bf545d890e11aa907c69505ce483aa2dd02b1f213d8614581cd1ec151662a88228a8af2ca45a18b371f062c6aa2ad2011859514ea2994551f2a29b45458a7d1f062a5aa2aca6f153229fc7c18a8ca8a72a847ca8aa2a8a30b9c6e24ecf9dde39741678ecea89f) (ReplayFast.packedGroup 6 0x2a820eacf910e4e1a441868fb502821604287917108a612a40ea450f9f221c9c348830b0e363c6438e866b1f6a143c917936f041a4dee906924ca45f1a544d651d98b864ee4097813aa2a7156c2a78047037e064c85d8083245d063624983cb1e5202fc05e83ed05060c047d2855f0b7606349dc4d6d8b2e35b2771c047037e064c0cb90bb0132069c04192a11dc6454c17091d90a9e156c1fe922f84ba523a8ecc49307963ca405f83ed050652842af4ecf85c62c4a72fc18b008e063c00084f921d2366405180b1015e036ca2f949123b2157c2dc85bb0c0206fc0108fa527523c840c6c11d02260b1c7678e5f19ba3c2a0c5c18f09f2527c0c5818d23e72f4ca2b944f2906163c8ca83a9035a3d642968932a32b50a40d68eeba6f6273a0c5c18b031b0004271809f098a40f4a56418b800213e40c784e3293e43a45e98eeb17a6133400084f9031e40f427184c5293e46542bc858b28a6062c47e8557029a06320c5c55f0b76062ca2f80a3008a47cc9178158831747cc0ed946d031547ce05880bb23e551b605980bd23e7028c00a80451f4a05620c5c20304ba0e840c5808323e6009c04a80c083172f4c87480af014600a40b7818aa8a72f4ca365195a1d216e42398493029e0634775c25f01b6156c2a88283232a09342279473025e0474a468f0b19ba0b9c7784cdd87b217247368ee71d663ba46f380d519b906361d0820321d251b42af80dd1b32103c01480bf017a0c040ed818ba8a606340c58ec7a8e60b1a0c6c5c9187a3bac7638e6b1cba3a3c28b8241031951b62979453a8d64d1ca2985870e5a3c64a39946ca93f000427184c5207a063c27c80831e42027ca514f21a542394c9a493091e41519e4e589cf1a1a2732a31c2e706194b364d7936f1231454e8a985a31466266455a917da6de211434a51538e3a1c9c335869106161a5448d8265136140f60c7800122f914762438f910e3a19fca2e846d071204e428e873b28cd14767c8871d03f23c6c9c48ac10a3a26ca7f0c39707953b8e5b089d916c62d74293932c9dc3149c6854de593ae518c5af92cd16b50c262558de506123c446fc836f1e2537966f28ee106de3b8a0fdd1531ba1063e00084f921d2162c10382df0142527ca57848d1aba15e42d584e3074208941138e3d0ca20034311862f0cc60bf47f082350a2e0a843108649031e1c3481e81faa95f527ca5984c5295d52ce00084e30376527ca5754b1a266526aa57c09d295b020ca5154ab890e5174236839d028a3d42a51d1f3004d527e2c580010986138c113949f294652a62d5857ea94f0bf466a825d018252960a1846ca947028419782a324ae52862d8857e99bb13ac66e549f8046009416f858b0af60a546ae9472a93b2c6c5af91f916b5526e2d18f95204b1c748129260a933495c1515495a4fe2ac29aed35d092e521e2988a92a907513ca2d94569f9b163c7e68f9083a33b7c7788df303a239e2a32c953130a0fcc4b054299272125c49b400189f200029f4cb3717ee2a2c8dec1f5241d442617394949ddb1a5452e4c3d859a17be08982c6800300041038731009243a42c584e10bde036c2ac80a30506124c1e1834f0492092c12681890b8605348f1846f0662158c61e947322120b1c74791751d8d30f6103873121d251cc2279109058e4d9c08e8eed1d1e379c7368eb302ce12ac61e51098662167ea3991088ac74a849f485630ace167c5fd84111831167e2d1859f0e3a149c3618bf9230a305a719c2e303ea2c426f0ce7f1d8a378473491bd1c6517be00082070e6217bc24691e2a7c724bc1718942968b2a348c28a988bdf138426e8001040e0cc4874808b0bde365419483c31e8202c4059945f1ff24f8c16381df1cd62d14a148b4503de10d4a328867130a24644a0895312c2161c296946988fa36aaa32cf910e3a19fca32891d120e0bac62754659e2a48344825179835a47727c6c2e726de3e3416b45ef89c20004103833121d2022ca4c82fd058e17bc1a78f410162077c7358b4522f250a672e935f85d60b9c48e5179800217bc1a782071e8202c41004b45930e246c4aa89630b0e14b4a4345efa9320b1c17e84e100020cc42f78b451cba442688482e722362b0c5a6907516bd44269b385c928ba442272ecec71d1e08247694b45968a2c4c5fd8b63156a30b461d82e30b0a11ec1438f38968b0cc4a2e935f0b3a1c742c092a127d22d142cf856f28d208448bc45efa9320b1c17e84e10002081c398833121d207bc7a48e6b1cba17bc496896f130a24644a082eb0b0a11ec9078c4f1da61a1c10b85ae8bdf0b1c8748f491cd607bc72e945d05fa442429785ef0b920f9ca418e8ea21351aca324e5d9cba2664340871f285139ae7358dd5221239f2a4cd473010601240008207069e3d0426e834728be00347c9549785123ce2790c10d17a22d8c55a89991832161c790548788fa521aa40c1ad288551de1738a4f26e624d2a37c58f1f221c7433582e7241a1a541048f96a7fb3d9420f85270d962ac44ca867326e706b434a511b85ce2cda59dc5a30e3a1b0c3358fb51f2a446c9b9918505ce2cea9b9ca8326e61a5288dc49722360b9c59653e9a5424fa461d93fd17f54fa62c085a328de1c72950d3e9254151be361841f0d56149c5fc545f816202bc180544985ce3cf29fec5271ec9492608982cd2491))) (q (ReplayFast.packedGroup 6 0x2fec0e58c2c88cb38f42324d59951629f454b8d5914d93d7e0a0849725453b2e71f825b20a93a5600b802524cd119600082dd04de121c2498e5308e613e474a827188e6121c24982711ca611948b8813926b249cc93681549d2b19843a285ca88cb394c1388f9122e21c749ac8465268509c6729818f04e2039c54b8e81a92e3052138c271092e0baca30427185d62bd2137c27d046107de5f28bc1066e2e3a0e5cc3b17462f449c78c18812b0e2c8e94001800217ac16e90e90b16025424885c30af216ac0e584e31ac6012496e800d03ee187c24882dd062218bc09e8e8108ba51620fbcccf03ee028a0e5c0010bd6162c16e80950922170c874813b039609bc248814909c210b2137c49104dd072e2f5858b05ba12442e190bb0c4601fc2d583a3001a08fc7f392dd0c92196c1d2834f00ae0f5c322865f06da05b40e5827081cf4d1c0c78497207e15a42ca8f39186d025600082dd012a039c2468e949d3719fc6274e958bd6378418b831d04f2113c089811106093a062f5827d04521a6c18c4e3d857a113a6f0c12f089d36ae9a49300831f27e45098a0728aa063a3a2ca1d130a06b45504661a6fa45c22a5d127135d039e2f582dd21d2162c2e185790276187c2718d95001a0c4431780e704df049c0ac413d9fbe04f2073cd95001a32d422e8f5f0142080c09e409580020b74874858b012a12346ae84e10276039c09a80ef1b65025627080010bd60b74874858b012a054c2e1813b026a113a04ac4f9000217ac16e90e90b16039c2d98493012a025c13e8ccf0632137c137917f059109be1378ccf057a0c1405e840f0a96473a2fcc66b0d861a545a28a8d14de0cdc53f45cb97ca2f045508b8f1806171e19b90090d2909be05f825b081e473a073d0bb008e17ac16e83070b16170c2d586450276188c2fc80390b8e06fc10380a104fa4b74317800d0ca208d47f483230c4205648288cb504de039c86586608b8f0b740ac845d804a00842d58fa5196a02f40cbcff90019025602380a31b32036ca4891a080030004217809480030254248800109f243a4041858b08ba172c0d380470b8e15ec142857d032e10b42e181bf0292041408085570a9a0284166802708da1d149818b2b1e1a510c6f08ab5174630ec47485871b5537862c09201156629bc4498dab8a4a36aa3a2c491085a03e474093171bc22d7c52d8b290b0e1d1414d4de1892210b408280f90cdb0cbc6f082e7071238f43364e818b4652c438e866b053639149858a509c8b1604a35935d261a2a7c53a852522e138f60bd93cd03f629b26f0c8bb11c647e4472466d978230a461285250e0503de786944308fa03dc55a8c3b0a4a3de207bc47d24024dc407b45cb8922020c27184c3098a10b40838101004d171e04a858b09be43a421a82cd027615fa2b8c54d0aa238f42e192571ff1117604a849100020544216445b952e284c8de8c1483e7515c5e9931505d22bfc24b9460831f3e0c4f4418d8cda0a5a04ace53012a12340c7800109f243a42c5818d09c612e42bc84c3098a3574101814d02a207447408fa903e64d1ca0d845b08ba16bc39686910ce63c6417385cf259a165434a8991035a28aa22ed41b1ca62ca45a18b1b14b62d6c59b833705121654208857088b70e842f490c30a9e156c21d82cd293a0b34a0d93471ca60b9c2d7872d0d221a1c78c92cd08ba3b2c2e585c70512313c34f917508b6284a2e5cdc5211e2e6a22ed347211107ce1d08e5321d2163c7c8871d0cd6478c2a7855b031600a40f981411f2a0674173949b291649840d6871328ee104449b41f39f221c74335858f1ca610ec16681f31c8a37847da85cb291649840d6845d126d37862e48de1211e3b7c10489c69c8b3e4438e858f05ce3ed412785f308ba0a2485b445d8cfe1c4c22e82d48be728442988a0e83e750b474a8dd51d223a6c7228e2d1cc639fc917808107be0c8c02980cd02d603a412081f30be53ea620291e29d03478c2028fa91466266455a8bfb17462f4408681ad066e3a027d4d34925724214729c58723a133763398694849f3e44393869106161c6c78c936f04124dea0e8c48d08d9063604a848d031e011c8f1818b880a366204ac18b090e16ac81e818f000213e42c58095049e02640e8839519ba15640c64cdda176337271fc25b0a9534b67c891450e361c9c78c869126de493266ec4870b56020c236814d0b8615341d4d473294d093e02380a301660e74a2e4095800213e40c7818b207a020c27184c522a602520e8c4870b5611bc1e5814d11f90256729848721d252aca2e846d012a01141ce90dd028602fc1f482830602076c1279473089e0b1c08e8e6b1e1638fc66e81d0849f0ea409c8d2d1f52093c0fa8b5e849f3e54a45824e9a5b44cc9a38d2d22ea42848934d2d9f1a25bc48c8d2d1309394e0418e5322a7027c0138e5f890e39760a2846c9ca7080c2438b2b1ca651741ce80bf016602f4141830108da04e472f85a30e3a19fc2368139089e51cc0978e5d1c66346272fd349185a2ad4086948528e106362e1814d08d904360868a328317397c0c58047207a063c00084f90b1606fc262818ca04b3e448128fb49dc73794a2591f4831b3b8c02381bf0326008485d8099092643a40c6855707fa454c02381bf032e008487481731f4a47642da857e8a1f4fa45034453a6ba) (q (ReplayFast.packedGroup 6 0x69c7d8850f16763b1c2b14b3b9ca607dc23d85710d4240cc89340e7a4d20e840008f211cba022407384e3098a0146013844f025a040c0284719940e28744fc89e9066e1c62073c001012a3c848ba83ed07d2063c2af85bb09ba039c0af4a5d8272404a38cc3f308f61c641dc49439d8a41cc73f487b92de47c44bd459f940e47c45094571a3ba296c7c689188ac73b9c77c85c91df5039e271804d01cd11967108c7d1bcd0976a428be708fe2f0a0eac0891805039e2329266806b168c38e866b0d861b3c073803503aa0974a2e43a988f625c21cfc5ab22c1097604a85a30e3a19ac01a81f909f20e246a480011e4219fc36186cf01ce075412e83a9072a29742b883d10a9e101c1cf85628ae30ea4270856388da51cc09c82fd058e3464719907087533bb44a1425d94122764848828901f621ec23681130272271417182d483ab3c8400081d5079e0cc42b191f283ab3c84000838924d234dc1988b450ac604e47c1403583aa51740ea85ab1676039c04a84f914ba3c84000858b24d20e5401a83d10a9e101c12e88fc873f3a047ea83a884bb168c38e867f073e3f5423694730272050c17e8cd5018209740f78d78873f39747ea84e3098a11b4013814b00a204b403b403581ce075427c92691e423f542d58b3b012a2974000858b06a60efc26e84e1006a458417e82c705ce41c201ac0350b76157c297946a806b16ac1d2857122c2067417e82c70b3e3c2c173819d0b461c9c348830d1f6a0c2c7108ee902ce08ec01a8057073d167e17e82c705ce3a3a0eacb3b01ce0e9404a84f914ba3c84000858b1dc60f3c1e6833109c23ebc2ab854f027a170c5a481d50b3e093a5a4c5a30e363c6438e86c3033a2d2450785f328a12d268c2849713fd1c5617382d483ab168c3938691169233640ea8ea71d5238447508e8d1bb6391c2e483e7061a015c11d802b0e2933665a4814b19b207562cf81d499b33a9c7548e111d423a347178e6519b20f9c03d916900ae08ec0b390349dc7039c52e8f21000249a479480bd24ae16ec0ad8ee19f4a03c48c54b498b461c7433582e70d2a42dc7da4b3b8002025479080e71676168c38e846d027251cc33f8b4923a5343649f8ee112792d265a48d0d035a29645278a5320ea28d2686c93f127224d483a891c96931cec4d94b3b8b461c74361866b09f234341c483cf079a0cc41f88ee31692526c81282970b9215bc59d4b498b461c9437391951f2a06745a481ad095e11ec49a4ee3949e4614528413d8c5e003409e861e9a1b3b8c8fa9467035a24e449a8d0d126d3d464e5847b139d039e04a8abb012a039c2d1871d03f213e452e8f2100020e24934917524ae16ec7a893491a92057c07c9145229e521497a4f51a2a645fc72e8f51034e057c07c8d2d85ce168c38e866b1f6a34b4917869513553d4627184c51ea2057c081844ea2ff45fc1ac4b45968a404c84851f39412461450a51d9a5ea1a528e9c67f0cd61cec34a8a34a07f050c81f51d188f611f458e517f809a057a05bc0ad016e0a0a804c58b0ab615642e185ab1ff20a8c1a283d094bb13e48048f21000229748bf4d49955e2acc4d884bf03ea3522877c2bb02260b3252ec095031e49a47fc808914ba402473c825f1e4200042c5855b0b460f448e6871d0e4e1374270867f0d220c2c87791d122c246c28e8cf290112397423680270272069414882e31a3238cc4e24a5da3a216ac52e9008a3a34744804c095031e45d455dd45d01cd297604a8f210002162c27c85510ab6168c1e683d1239a1c7493484dd19ae19ac55d8a5d12862764776c1ad1dd92aee044900922c22aea73cc24904012aee9b382c723623c2c73c84ab16923c6c55d4e7983f639c473c8e6709d62c5a8e8c095031e3c840008fe922ff156c1e6504d8b8641340ad5175a4d20e720c7c0bf031d454ea39851c81cf2f4c07350ef9f221c9c3488c3ea19709240ff50c383ea0b4a85dc0af276941c67698e21042a3a3a81fc0e501813b065c28c1112f62f6c5dc8af5066e0734760503d84ca07b27f9c0bb1fe54026a2f8dae9e43124404a848d0926121c23980e789f23c848f982e701cd3e0e504876f1429063e0598282812b00042c582dd0bd602542468d5d02b6057c0c7907121dd02562f582dd0002162c04a84910b863e0c2f58491031d3fa69348f28826f3f7c09b820b0c45311e01b8c468dfb04f4317418f8b160b742e185791ab21bf427140958bd60b74000858b031e02542e186fd1f0709f47afcffd06313a060ca82028dfb0b740ad815f08ba1bf204ac001012a113c16e827d045a17ac18c8ccf057a33d409a81549b5705bc07a811a99e302c405f85cb881e157a138c1711f490256249848708e6063c0d385eb05ba00047298cf11d0236cc27c8271062e0b8404a42719ca6124c2438473057a09c46d581ca84e3394c249848708e609c49be91710b953a06243818f00020554678816f1f4933c60108cf0831f17ac16e80010b16063c2e1857909c635660ad815f010a11740789071009a0034601c329004d119619484e2831f124c243847300020b7413784f90bd6119418b82e101cf394c04acf831ca6039c9be91711852287404a8aa081cf394c7af9347031e039c7408d58812b4db45e08c25180607d4144809488cb000423282dd04de121c2498e5308e63e0e9a490850397) (ReplayFast.packedGroup 6 0x7bc2e585b1022617e4a2e839d00460a542bf45f98b461c7433f8bd30bf2056ca4181391af10fbe16f858b0cca15641f79009017a41323a2c703045e021c118858b09ba156474a8ca70b851b463a38095091a121c23985b9023a00d416f800110f6069c0dd86d10e8a172c33284e10226025400082fd28d61196297825f0ab6460478585c908ca158a43dc03505be0004330886f898a3a523a3c09508e6121c2468001006a0b7c33c8703034e1b443a387450986069c24684870b66162c2bf82852402391489945cb845a081405880bf04aa172a3a3c095000200d416f86790e060b1c26f82df0e0606ec0de85b30b1651f409a8155010a009a3a2d45b289d1c0e117823109c609dc26282048da317e48ff4679806a0b7c0008679004a13843304679806a0b7c00086788d172a0c8c28a8e8cf30d6400b81bd0cc308bc1188277040917ce368909e8b9b12fc80d459f85ce481434a451d83ea35e2229c1f504310e7e0d6945a86034afc540847914e1093e23b8479163904362c591e8806b13e401a8f211f5200d412793490bd20254935810d19960c02086cb631466266455a810d04ca06b4645937286030c042c0839f08a650bc842445388a60a2423c939712f9114e2c092b308a50c062c089fb145a28542c89422849f025401a85e924d6093c9a38301199614722b8c1f526e6436428d451d8a3a0b9c2cf819d152e2ab453e85711561167e4b08991132a25ec2b8c38b0e0514765af8a5b16b62ca45a181f50b0e14c41c584791ae1093e04a80350bd249ac000851d19963e4439386910e363c6438e866b049e3e4438e866b0b0221bc8b8857126e6294423c8a4c8ae334344998937071624fa28ecf910e3a19fc2c7858128ba14742c089d3139a27544e48525267d04de317813709cd14761738fb50a3a49cc4d594308ac30a2438a451d9f320a2452e87148a1f10147a24419966e2c6c19b8b28833b06b48be405184120c2a01ac4f9012a014401a8f21000210640ce93490a1e1584519450fa69214742c089fb0a1e287a2b0cc2d13322ad45e88587035a15c228ec581073e168c842871d08fa19ac2b04453932606b49bf441980a200d4198834f08a614746168999156a2f442c381ad083115c623e902e8a3b114c2d1871d0cd60e7c28e8561a3b22a8a28ec5810a5a143e23e908488a728cc4fd8a1f120627ac2d183f30e461a941ba806328750e7e53f948112c5014627c80351e4202540008051069e06761e783d1011249a41f484071a6e10b41a881010b16009c26284e3073e156c2a78e81294d014601a80951e4201440ce83010a1e167c21680f905ce15c4346868b0cd63c648488aad156249fc6e2419d9e42014401a8095033a10b4083810101f2405c2c5945d24d2009c26284e3073e069c696851c833b0674330858125fe21ea0cec5f31dd60672028c035012a000402883010a1e1584229459f8e8a167a2b0c56128b915c6173936f0cf211f44b0456189ba138480b8355068e162c9a6818f0ae1114e9a3931705ce19e4346868b0d563c642b085870b9a114c2e7467985ce4b349b78587051219e2028c035066202543a3945d00a219842f949cf8d2a23be1048c4e8cc33e4439386910e363c6438e866b049f0b9c127936f0d2a49322f9c581033a0b9c7da85f3092e4d4c33040519f221c8c352858125fe014443dd17110df14b42938b268e8f025401a8f2100024d340c792570b7610ac0af457185ce10d41cf82cd05fa41c2287ca5b13ae2d34594887b0b0e106634a852d269d084e083815e81cf07bc62740519392271c47789cf07e60dd4031843510dd00d601a8e5300a230ec55a8a3317f630b44cc852708f640c2028c0e7006a0254790800109f2084c1e7838924d234dc1808419034e014220cce530a1e10642cf847b0ae22ab4a248ab08ae315c4293902e8ae3265422dc2e722f9014604484e3098a397c028430193ae26bc4808a2b145e0b9c2ca84bf0a62173439f87410e8e19ac37786910d2a498c277421389f2039c01a80950002162c19884dd09c20d4c1a2830108b62d241c482130e8a2d1423d896f035a2a2a109ce530a1e2f042cf847b04264ff42b78cef052e04e4893857097832d7c52d8b4d0a4e1a5423d8f4a96932d243a28b450b5a11ec88d8bf70e064eaa5a2c87b1ca62d142b793fd22362fdc79e93aa968b19e40d68b448cf319e44ca4b499ca6143c20c859f08f64ff42b78213052e2d16558867985ce3ce2109c6730cd616bc346852704262654170936e8b3f2a848de8c288427149c558920f05ce084c705441996be296c5ad85270512165425f85310831116e3cd89d7120228ac51782e70b2a14c42e687410cf20e7c7b089c286030cc407380351ca60254790800106020f341f8859f08b61d145a2849708ea12bc37186e70d864ad48c28bf6968b4e4454b487b94b606b44a0445b8a1e4dd49fe841108b62d0a2cfca0714261044a494301866200d404a8f2100020e247f48de5017e02f40c79257060216ec0ad813910f6167c1738e1f1f19039e01a80951ca64d1c38c85af0cba039c5b18ab514662664086826525b12cee2dd815e95770b9c9b740e781ce025455d47198e322f9423e8bac8e3311ec23f8bc081cf00d49a380951ca63c84000838922ea02fc05e83ed07d2063c180855f0b76056c09c871901ce)))) (q (q (ReplayFast.packedGroup 6 0x72e0e5880308f21fb28f4c58324811536144854ca3bf40a470f513fa27e38928ecc2df0cc1474e24b8df0852b00940118294a38b124416e8b48a383123c1a7842ca37b148c9e95097845e425c11850f78b5a404a1bcc5a906f13d7e16f80a104fa17ac7af8f329dd70b7c05081450286009c77590f721353bae8758274830f3bac0c35195867a2d12684c3711a1144b6376912d0ada135a8c0c5291d19359606880cf1ac933ee687855b19f545fe4888a9b035e269a622c04f188a0d728bed31b25e6285a8bdc529077a42bc26d51658ada0a5a37fc6ff0b1616348b288f48dff162c2c692d48c0f181c37f5165836228028a9c58b0b1a2f7c4b381b11505452e1668cda99bb337437a51398b225112209c52b2035004619284130021445625d8fe2962f034458b51118a464b0205cc5bd0b161634009801f010602b405c8fc706ba34dc20750d9912206d446f50c98a5242a285bc589211f238c07d8aac8c1f16f42df860ea10b0a240fa82d8a0eb06c4a2d50738b324f22838c2e31e2a0c2c0f791c09ef7163416f8f7aa0930a246255031835e4522812c0f920c9406e0da8e8c9b17362c6a242b38afe13dc0cf82b29883005c62042b384ae0acc0ec501383623a32804c33708fe14a492c4d49839a3522801c5b5045204f27f4c19319d13ec62c685ab0906170a7d4c49722713e8e01980c7011a14b48b44f8d8b8208b27c4c197065200326decdbd1f413e0e175828b05a532e62028cb896bb16fc2de8158957f2d741758abe9eef09541024ced8b3207346764f618bc2155c2eb4f45931a24640da89009e7b06b40d78aa69e433c8452081ad13793c860d881af13353c3601780669e170b740ad4eed834607fa775d04900c93b8e01580669d9f0fa49a54ec7871211aa754c0151d513b0614582d49bf701fc03e8dfa9d53008c1ad4251833609440ec4ea7807e0422750c05505513a5612c81de9d1b3a342b293269d1b4ca42ce4e898b0e452a0e3c04f038d39962c18f590aca490a72ecfa30b9d391e2d593a29c8b1bc43a14ca7897a1b8437b8ca709a938ce16d827d282538be61885ff8a522f322a9c0530bfd088688a9209044216f423642218aa609541f69209040a080401282211eee0e72710c19f03b9387e1ee832706c538460748163027d35766ae868c9c17120c2364de585e20b226edc47d2645363e23d900c998f331c88894629ae311f43554d5d8cfe42326acc1f50a3d352614582a49a7b04e439d4d2d89223d9a68cc2890d3d343633582890d3e1aac239922499df377c2758dea99db0a2c17182a499b3148c37681f91012329e5b181a703de08a2645d29d19d9300e0198e88978702848bd4bc18a4650aa5b1c52327c12d262d49350968b148c864409181920242368c5db0da12cae2c3923a962f0dcc018806694bb160c965487b8b0a363a13ac27b04ea030233cc48d0cf21d1e2ef84b68e8b11e435047038bbe120425b46d18ba6096c2eb46798a9e1ca2336c03f00e117be640840d0aad172e2aa862c8ac7151c69e455785ea0bcc060454da796518a26fc4971f11119604b91de8833010c03a4309810602241e7424f85120b9c0c641fda6ae4c320f9c24f163e11fc59641cb88ee11fc3f8412b88ee4aba086cb170a622c6207bcfff0c19025616e8cde806b10442124001806a0b7c04a80010396124407b834f07a207f42038703025604ec16f834f0922043207bc4f90396124401a82df012a00042c581f30e0606f40fe80f71aba1b4403a813a81ef000404a803505be072c0f981fd0e0606ec0de81a70922162c650842d0202041421180270276170c2ac85570a9a08b40f780f703ef400c6a340f78b16130c211813b0afe0a1407c81f701ee2e8c8a28a6e81ef108c07c8f0d03f62cac18480f683ef07dc261832f071210643368b1a88333e448a2871d14d648a453441fd89224d1416641f783ee3c248908df083ef3c2c84791210b92379a0f9c03505be072c0008491068e162c27091c50462170c66b85ab074206220e5c4f9006a0b7c04a800103960b340fb849303fa06f403a813b05be124c0f941fd8b1608c413f807703f907de0e5803505be00040fb874507df057c0ad80f11b6507de8b281cb800200d40e585ef0376124c16f858b03ee08b410280bb168a00d400081cb09c217ba0fbc001006a072c3a385ee83e7138408641cb8b16000401a82df03ee1b441f78231034e08b40ca81ef09be025410280bb04a6095427081cb03e6489ca2041f382260b1c236856302721064850949528f1072e38c8f49039607cc924815b05263e920f9c2fd03e507de000803505be0fbc118822d032a16e424685ca83e70b1c0f985631d823bbc24b81f687df00d416f80010cf211941f7870288cb137c04a887b0cca19e40008473090e123408e8ec7022615440e5945705fa07cc2328ef093573b3c5b145ef89260b7c2c582310e0615646ac85c289bf137c249803505be00042c585ef037626ac1168205017629745a2c3d10aae413252ec4df09c217ba4d5c4df0bde1d1e24983ef806a00041f745ef892600d416f80950002162c118870304fe0d4c03985ef03f91b462f48d5d19be056c82685ab01fe09c42fcc0bd0546003226fc03500020b7c36887450376069c04a858b09be0fbc1168205017617e42f4904c8bf30b7c1168205017e) (q (ReplayFast.packedGroup 6 0x1b848a489e6a64712ec57841eb8c9607aa98dc1b122c91c4e1458712a2cb161c35185af0dc219cc8b253158a5606d4376866b22cb459426a530d85ce4ebc7c881410e4e12a43489462a40711ec772c58724053b0e7b585eb21e13a967728ea503c63b0a985c33d26070a24a1b53018a4650e28d5c4f51d29413e2c8904e9e7f46ac79f895ca5eb0134915835ca5e7022c1058942a5bb297c96cc33d14c13cfe79f91ab066e25328d5d1ab1e7d4b5610a820b1cf54b3615e83168e731ce42eb439b87d20e6a1d7c3a7075e1c821c7c3df071d4b2e79d83d7223d4b060ad804502b1181e6a4860720e53f9628d8fe505a54afe294852518654ae616d8fb0a56b14b42948a0ca55f0094101527f836249fc14f522f826648ba951c04100e94336376866b219a135294ec1b128894a3e2f48f1e8ea717a43a94c138a52148c5db4bff8b0e3cd25d8ca91121e26948d98a9295e30cf48c64817a4d6304c2c88bff0baa49ac4b9926b0b222ffc94e8817251d2bb60f782d2902f164c9358aed18260be417b881715e214ac2948a0b1762177464e88431ee6321a94ed26b151e49ac2c88bff20264a3e27c8bfca4d7304c5788728a4d30b7c0ac4c138b22163c2b48565180a304c9358c0d153225f40d882970cde1b8426b92690a022e1a93fd04509ad49b60d8897ca4d7163c2c884f918252bc6578858f0b22304c60b84f90b1e2a64606858f12fa148c2b481b1279d49a619d842f17b92bc62a08af0a4cf0f441e683291e512bc62c88bff0b22164c5788c8105f2207c6a0526387d20f041514fbf8bda3efa930c27d062949662c7842d06624b3a92bc001090e11b42ee85d30bae050c089854905f549360fa8f82a43b04e423651738662069c664514b804e44961a1916ea2134dd49b18be4a2070f640b686a885070d941414f0d81a63c32878c2dd06312cee2dc8b3aa17f0f046cc801924a5322606a8c88a14b01240ea4fad8956128a034c03106e601a2001c05300053cee1b88068833f067c0ed4f0d847640b2767c1671b95343e0b38d0e893f114424f4c9fa17e327a6e1c36d18c934fe0d1820487230f5419183909a1f0f6479d4d0981be0302675c07f047e40b2034c0d100d1338e1f28366998b4a3c0394ca3877e3b3a64fc4eb06420f941b44c9b9ac2423264ac2df012e057a648d36f108a4d02643cc9d0181320e295852913f52c361738b54957f2afc1718b0c98ff0b9c55f49aba21226aa63dcf17160d30f624983d096bb121ca52470789260f2a117c0d30e5d087e117821e8c8704bc62d421f84fa087c92b811322e508be13f81c90b7a16fc09680a502bd087e10f858904fa30f210fc21f0b7a16dc2ad84b6843f08bc10f8b5d0b12163413e8cdb019a190c9db9261023e113c2ad836b1b023c3430986bb0e1e3612321ccdb019a087c11782231a7e014c08e855b0aa236046c483db0c86182c1288f0c8c87090403f86a902ce3612128c3711aed08be13e822f191a04bc63d422f845e320c12880d1045e16fc10f802f0b1209f4103811d059a31ec0468619205232a403481e51a3e154492c8d8909ca35dc1ed836684a3162413e8251023a0b342ad8d8084a308bc103870b18fd08be2df821f034e08bc2c58589040e0dac2ad85510a1a13943838c9b1b86190c698825105623602321c0c5005e079432191028e0f16242df821f034e08bc13e80d106e232543838c87023a0b346bb4c87a1e2321c12882b11aed321e2c48c3d1a3d1c1e1b8837306d6162c2c682070c1a185c38383a506ae367a386c5890e19320e103870a98ff156c64d4c7b8b120b34646470d859a35ca13bc5892439087e13b827d043e03340628cd1214a31ea10fc55b198a087c386822718fd1c363868c7f9a12343a386c36b249a36841b88d9e843f33142ad8b5d0b16163413b827d040e1c346878da119d6429410f804f24ce326c67191251f591c366628b5d04fa081c9318c7f0e1a33849348c908e1b087c671858b0b12163413e8207009e0d7c1d2870d18f6452c7d6470d8b16013c0e28193043e2d7413e92670b1209f4103870b190e320c64f86b920c632342a882c719463254150870c98ff31fc935870aa4c733141138d070b161634050837b06ad33162ad827704fa081c0189263198a089c687837324d6019c30982271a1e1aec3878d10a4d716249354cc5840e09f413b855b24c600c45ae8cc5193631fc1b9926700ce184c35d8c9f8e1e327a662cb5d04fa081c662837306de36b2662c0310b1249a46878cc50c3232a4033926b823a4872934c70b24cf163408e811f1b664982931c0310b12334467590a506e631ec66286191952019c8a5c11d22952d7607780f516b949862c482cd196145ce2c482c718b542b631e917287ef42b41fb52599e923d0c11752578b120b3462d4ce3804a0064671524d8b7a162c2c68357009e0f34924c32906b9490651f89bb036a2be291dc0fb0a564efa917c0e10cd9241e48392c7127548a68d98908a44f14a44ed520582f615328fcc0df00ed071e1ae8025038d47d600b802506b947ce291852b0f2d40be009801d038a1fb27b7cf171ede3c523d5c7b50f5611d481187b69057408c3f9882b08ea206a3f9c48f069e0c221bcc48d06f11fc681787f308ea1fc2817c47908fa205a401c581205d1eae3da84790f551fb6041808718c1) (ReplayFast.packedGroup 6 0x3ec885510f8ad2443a9b1c59115254d4e34693551f0d4d2624b91329abb35741865313861a428e8518f908457076c7a4824b04554be62919012a217442c8ab52bb85c63b0295ccf191b894ab6144927d8362362a935cbdf0a462f8a92bc5c1245f440420c92178bea0f428f7cb330a622cd28ebce0b0bae05c439c50a1834e42823e2c1630f8946de29492aca32711ec95d44538a4e114a54fc021153d119616e846487230e9c1c850e58bd64ae26e1c3d71b8542ce253926a998b037c66241379ffa04da81fc48121d53b8e0628ee284e709f41395019870648ba6fdc07b1bf53f660b78fd89fc3021481f4f8f8a564be27c6c36d23253bae29191d69b17148c9e746b388ee1aca559c47b24f92ac629493ba954b16147a54a9f802a52aa54ac52727a12a2629591b694f70bcc9d94a6b890a3f82137c2db04dd296625393e4935b11dc9c7491785224c4a447c1c1038a06547c6404b80963e3a3e2c0c703011f06024832907860d6a29fc2551a2d12660b685c90a7d003e0078efe88c7041c08091a2884f095c0ef43af88fa0cf46c543758d7a04ac36a83af08c505de7758ab106ea0b840bb87c526910dd61ba923915650dd63e28a5905ce1f1452c8eeb156243940bbceeb15621f142139371084e2acc7758ab11f221c7433f8375153e4064544847b122e2a943e28a5902ee05f43e08499092e2a54243846d14ba04e417387151af23ed4146824120b9109e447842714d60dd454f9019151211ec48b8aa51dd62ac48598331067a29ec2018d4f272e26b2447c5dd0b52245c55287c514b20dd454f817b111e14a42958a7b135a20b40508f3305be040c10f9171a18e08c2859c47b1e9d109e1ba8a9f20322a2423d8917154a3bac5589171084e29ec29490b2a2e3245c552901915120cec7758ab106ea2a7c4d6852b22e1109e19d85dd0b5211ec16f882d01423ccc07c821f084e08c436386c9034e1b84392921709ad45c623d9039a7023d6280cc7c514b20dd454f817b27893d7e2c08aab88fa14a43554917a0721b0c3e28a5906ea2a7c0bd888f1dd64dec21a8a8909f22aac7af87270d2245c42ee850714d6495c54a918520320cdc07c8a7b105a26b42eb82e126de245a257c4af08c61c1e1f883890e0d45c6775933ea0731c747af84f915553d7e7758f9d15613d3e8f785a29dd7178c775850b14d53bae7758a7b06ea2a7c23e93629dd745c42858a6b0a0a2a94249858906ea2a7c23d833b1dd614ac4d682df01423ccc72385a9152a2acc8c285f3092e1b0c1c486e31a3a0f32775c505154a142c535833b06ea2a7c23d85830d463d94370856b09a529162cc8d488f8b291416e85eb26ea0dd454f87c51e9e2ac47af8ab3092e2a542d5945d090e11b489e8aa5207226b49a9852914f602841cb8eeb04de012c4165353a6ea4eba81cd13d154a50145594f5f9e9e2ac416e93750f8a4ea49d190d127693d3e52282dd26ea1f1448b8f5f27523d3c4d64f5f86ea2a7c5598497207129169ba8f5f135a291455889171e9f4d4c2858a6b0a5606bc7a7833b22e310cc5444a459ebe26b416e93750b024e849dc8aa50a56297438e91711eb23e745598593155629149dfc54123694ee62cd8001274613e49dad32d15554e867af89ad26ea4e5e280850715562a942c893a09ebf1f149d49375272e2ac42c4850b14d63d7c9b18a7aa72f4e5c9d5c2e11c654ea616e8c9d1c660bcc2ab84651fb64b829d1c9ad24e614ac2498b4915494e862958f58a72f05045595395832a3dda9c8c27d218e09ba859d0b323fd4e1e14e821c80db01b404b80e4a6ff0b742f58fb0a6fb0b7c6cd52cd85ba4b329bdc375153e11eca0453758bd60b741ba8a9f08f611d45448fb115294dc6559913314b1367616f8d9c834b075c0d2536d81f24e529b3c3ef04614ab623f92aca6af11fc9d0534f897641ca9a4d0e514b10dd61ba842f15110dd61ba843915610dd69a68a7b086e29ac19b837521a22aac3e285910b3a1c743619185152a42760e881431a810dd69a68a7b086e29ac5598375111e4274558844726922a2284ec375111e4d3453d934f086e4d8c53545ef8b4e333a1bac5ef14b242741ba8ab1269a4d5c53d53638a0a13fc552935d155542762f78a5906ea2ac484e85ef14b20dd4558934d14f610dc535935d26a7141455245ef8bde4d4a9aec583097614a47a690bca6a72aac9a98ab1155614149a68a7b086e29ac5528583097614a485e86e10d464d5e23f844515114d4e559934d14f610dc535859b1f221c7400086ed154a1f0e25d90bc8bdf13943e185eea073391c54a47c395660b9c3e087c30b1e05047da859d07ce1c9c34890e5187e05e40ba823b20714d4617390e48bdf13fc55843758bde0dd455945ef8bde10dc9a68a7b14d643445558591091212045448a95066e4e1a2f7c7c523c610042f746a5827207421bacf910e461a942e2859b086e29ac16e8001260e2a949a683f114f60ce480483751512001c3a9534f88fa11fc54f844715111d4e2c68752a69b17a43fac48b0fe94d268048001154920a69748828a4c30b6c2f59260a1a7434c1988f9d0e3a343438d53458a4614ac4ea518982ce46229a1c5830b0a2dca99fc50700014bd621592f4a0bb01fc82e4c93809a324a886c5ab22194ca629189e6a64f23c44cf850513c606c407c829f0cde))) (q (ReplayFast.packedGroup 6 0x63456794bf158d532e16f94c98142124c0ad54c785d6415ca628ec0a247125c8914f859f0a531609c8e0aa98717b487854c18bda0c72a5fca3720ea247aa5ec47f275d4cee249933aa92f08b40cc93d0a927068c10152998b063f8a62ac2892531063662a843303193dce1408f72a91f12f429586810d061ba414e86f709b22a241d8851ea80306bc9444d2d8bba27862c68d2c831b06342ee8c550b1a16a4696418d93c22e540c688bb18aa475ca298a6d020a0a248b79401173d523623e8b6ea903175428650d3897616442c090d2a3af16a42ee8f7a93c3523c0c685dd18aa16a445a888113c221c48eb8529115a0b7c2ae51d7a026215a4f0c881082622d20c6d48d29023154a5e85a90bba3dec4f08b1b13d2514c5368b8f0d2a0a240bd866f031a1bdc170862d173e14bc80dc1f516c527862d485dd1ef616b44f094970542475c80d9492a92f17742d48f7b13c216b480d85dd0b523dec4f08a4b14ca28dc0bd85d302ee029c2eb81f5055e39a24f0c9c7133e27840bd8475292e277aa5ecc55291a52042ee8b151712299c0bd847516fe525e70594970bad116622c8d04a9035234a404d3b82f634eaa40c5a918aa17747bd94bd265252044f154bd98aa2caca5e85a90bba3dec24894c1297e4f9c9848a6ca983271c9f38a4aa97f52744f054bd8bba2c54a4e8b88a9770af48cb54b98362254aa5bc6eb0dbe2d8aa5ac1f51a0952ce58d82e3159952c60d681af14cd52be1448a94a95b0bc405a8556a937526c4844de5a1e2379418e54a7a8a640eaa52d043294703e441654a18662527e9128e88a93b1aac9a9549b836a23c28a5c3512295525e09c82e11ab952564f0847513bd524e532847514c55246532847d14bd3c8e7918176a91f10d462a5453a8a629b286ac2df21a952362178c54a8b34a245345453836a27a29a1c28124af32747b050db85c217627f0c33d1159135666e84d498ab516486d93430b52516486d8487193a177462a939d1faa174c2368b5d0da2514c0a685630226101c92b85511fc131562d485890bba174ca2e923728a6437462a548b929a0a2464889e2a8b3516486d948585ba3f5464e90c11cbe2d7408d812f2819489e2959226a90714a42918b6ca8b3177486d945916ba51cc39c521da43a4212a2cd09d21b54f6e64082f91a814276833909ca6870b742d484870f21463618581ef04be426a836c47f067a0ebc2b2856720da4632914d1b71a89445616e939ca1b74f6c86d911516e613fc5ba85890bba16a47998a6113ba51e44a35115a7b6162486d85dd268616a47998439290648a44ef8b7d14c614ac88a522988ee48a4a2c8289201611044385229933e13fc2958a690d421ba4914548396fe278c5338477129a06b4a409088a8f344ac82291b2a8b306d4295847721114fce170908ca7b74f6c5b98b7928f227742098a60a7b751e4a2c93f316fe2e1453189df16fa14ac0da93db10054fcea3c945926864fca9fac52b27914fcea41932908ee4fcc53693c913d14fce23b86a10e3e3e74a4293f527e552168688a68a90711dc5ca89e3261252062938b92a8f3436ca3bc5dd0b523ccc10f946d9b3a426c0cac19528c308147bb82530c594cee16f80a1178605741c4933a9acf2a246b38d04a65314ac9945459a1b61fd62ee87f4a22b06d49ed9088a22344548a444cf8e26133c8c250dba686436c5b38b6516d22db44a2852308ee44429fcd1b3035e099488ad3f90de944463508f6d28b1436ea3690db16e22dcc5bb838b08f2518499850dba8da4d0c86d911522222e0a88ac33d0a5211fc9d2911509fe2e6286dd0d116fe11fc5c88b93097e4cc41c5852521b551b6868850ca8cf3f6c11654618a5e47a2a09c38b282551668958a5ea74b0cf41c593a52825444619e847f2221515e8db91fea8ab0b6c18e541996f250645ca53f3a7e627828ccc2f12331514e2ed945196ba1ce2a27c5d70ba60b8429782d30ada146a19fc321067d512e2948744a89317b4a21c2dd063951062f58f7aa87703ec8aa501f8a4a407a74cce631d3212ac74b54399ba237c42558deea86f09cc34d8e32a863120c216542f82724aeaa16c3d706c5014617180511e29381e0ac8e0702a950ae2928f58875f14a41d752718a5212ec93854298856330aa11c5e90812157a9d3c04d274d45ee19c917aa3fb0a2c1448a3ea387169c7434aa5954a0a642b791fc8ca716b48e142a98ca60aa27e5c2f9247135261718d491f963e72a09cb45281336945e0517f83ea30728bed17d22fd4ff616f8228a7f3197422953e59816125c60f516d8b7e45b2704c2091c11180616f823089db0bec9098304832701049f28073016218040c984ec9bff01ec0408dfe8e6b12ac39a53e98b0616145f650c988fe0cf486453e58082064c28381c4a7c3123493453d3a16a08b21edc3db07f54f4602381c4a79f14a4a3840f79c2203dc0324ecf87da0e7239ac3d501aa3b3c39a53cb897606c426b455d8b1a15729e4c1b521114f1694893bb92364ee60d781b113614ed69da815480cb00b4066811f00c94ed68828fd8a76701fc11a902ca0f341e40f653a3a7462f1c2968a24a74714ac29489f8a7434fe4512852718614e5e0d8932122554e3e0d38694a70304e46ae45cf8b2a125c2e7537b83de0b5a9bac5832221499e2e092669f0b0b8c7c292baa6e3) (q (ReplayFast.packedGroup 6 0x17ca1a8a4caa6b24cca198930aa6754cc49d89d1266e2952a99d149258f4b1c48381af133954c63a9813b085a110c2114b6383ea14c45b1552f81f64192920c47b248154b65d5847d17c5272629385251391546654f8b5d02354da67ac951b26d15286554922311c145762918f170e36164c143869f249d3b1e2c9859d0e3a19ac453922314a911660fc867f139607d452e8d0508e63b1c22c50439b72164c2ce871b0cea1c740fc867f0cd61bb45a29149064a45744d145fd8b26167439386910e3a19fc2fe9042a57745744d45043885e3dbe7b7915d10e93dbe7b782e31f0e285a2fec4910b26167438e867f294254642178d3b22ba269a2fbd15d1341115e1c4945c864b00ec68984bd0b260a1c82181ab1d123a8419280eb0bee17f422b92baaa47148ca91552b8a5a54a623f83372071549e51d8ae5082626daa92c5270a4a26d2a91d021097a4b3ca90c1a706623bd2a8fc47d1b714a1e25f928689a336e423984d0a93f3bd451c44d1a25e0cc4268949e9a33161c68c43db81ae0f6a6a4c5911a913eb61ec8faca7a716d49e94a9f80462a7a5cbc18d172d53762ef94dc9bff01f46ff53e98b024fa2257c475095d34362c38d0ca43f11ec90f4cfd88f633f2a8ec5830d41181e2cc86069f9f014c7e7551b88f63d620c3c0cd030d4b2e1b892caa5e7097c9794c8982ce32227d6c1671f5920ae80b882aa50f161c9434ab38a462aca558c47f156154668ae886aaa2f2c0c20989c09deb435477a8bc2a943168c38e866b0dda12f4a508b44a59336f42b392c8aa2b0ce45d552fda63a4bf21afc04d06bd22fe19d8339117d30ae3f893088d3f160425e92cf082e1a7a5fccc2b08f62fe2a89cbef08f63082a86cae508f62be2a08ca1708f6280222cc28b22ba07d416c84591659300652c941103ea3002a08c1f52a192b86570847b282154461048b62aa1f4f745ef550da6662f8a99dc331267549a6082849124d1542e5738a3b210a26da44cc899147e4a7c571550988f625faa69c0af29a5256e4ad896708fa255aa83ca9d08f62a1aa82ca7908fe2a1aa81c5bb0451172e2e5831889db0fac276550182e6175a580c5930b222c0263fd25d18392afe63f8abe9fd712fc7f554ff85924b0e16e8c9d24ae02bca064ba9a5862ea423c8bd4a9fb2d1c23d8b309487164c52154fb88fa4ebaa6ad10b29aa2ef2a7bc9fb08fa287a1b2c58b06c94e6e9cd8a8308fe29d2575cadf08fe2baa56ad4f715aa11fc57154f995fa11ec57354f788fa11ec5684b4f969e11ec59c54f596ba397c08d4db7a75e36daa79c0b1015e02cc1828ec289330f9c24c53efa7de26f429189c0a7df149c2958b02a5374d1494d8b52a71715ac26c4e3fa7de28042938bea97174e2c1dd4b6b971611f45b54b6d8aae38fa4f3cb490001274e5ac852713a5276e5b689db0a4a279a5b6c5270a5a2db2a78c47916fd53be52f847914c553b623e9334a9d70b7c3a95361891e4d82a74cabd15f22c1ca3d889a9edf07d47b750618b260a1c07d9060a9cf294c23e8a4ca5b711fc23c89fc94b3296496d8477141553967a494e485ef0bdc2a485d89ecf12342f68f66a4eb3b1c93a54e583b6092c114496b930211ec4b554e38a4a05daa70c59b0001537e20383fd0181537617c85d6a4ef14941c59276a9b751ec4454ddb8b1e376aa6cc4810b85535e01280190385535623f8bdea9a70b7424381432582028c78554d1804a07faa66c2dd2819441616e910492b711ec23f895aa98f23dc487539185b64e42a5dc58d295152e60c48136a94f0ffc20580c0a91b30fc5a3406d8182210c0365483a57e2f22a0fd41f29062e4a9e8c22927a208b2a29c21f1fe54a169428176a85f108c09d541fa90614945b44f638b1e11d424b8f62a29704148a55199857a46629f0c695108a30fa81fc46b207e4c1c1cc9252a22f0bc4a5d48298b1a16ac414510b88fa11ec5d4504985de03027c2d21b25a6507a7bfc4051b3a51d46a7804f24913c56530847714c51a9612f86a49b3302741ad46a585c2530a0bec17d0bd63f345ca8583159a06345d182eb0b2e0b743528b8f1b322e7c2919123170a16aca63855d291a1cb26cccb9514da2de423d8d9913d2514c29590889b3309f40c68ba305d6366484d8d9d03de069c8244d99972a2f165b7852929724222352c17d1f9a06345ca8d990d4a2f14663c44705911a965d18a6d159a0bac66386a5294d331e5368acd051638cc5ae830504a609cc0d38d8b173d2f167e68b7914da2e148858fcd031a2e8c5ca817d14da123416e8acd05d603e40ac8139294e38cc1388cf5235e09ca0becfcd178a2e3c0c68ba316362b345ca8a6d27c22de4a17852302fa2e147c2817b086a22ea0bec2eb09be125c39f8cc7222e3dfc33f817d03621cbc78a542f94da160c1758597224650bc5c2847d1f0a2dbc25491171efe097c0d38d9d28a54f862c1847b27c250be175859722461cb45c29057090e50bc2364bc59f9a2e549f0842f17894f862918b9e978b3f345bc8b1b159a2e545e2847f269a2dba5e2ca6d0516160c3968bc51ef2415ca2980f9257604e49f044cf8822133a7e8c3e71fa1366616e848d28923efc667881d02e24c1c9a68f0b25823662a5fc47d14b9329e2918ca69f9b52fca6682eb05163f32a67c1ef04e553362c9818d172e255494e8a6ea97f) (ReplayFast.packedGroup 6 0x167438e86ed229212f429184d3007607e4689871b0cea3d6497f939b08a20a1c8a681ab1d123a8434f80eb0021249621a805e9247543c9ee847717f91fc680b87f09243149423f8db8923b11fc4f848a9934611ec4d344b38b261674143871b0cea12ca44ec5812495226e16f889a8c53314c314489b8142487a44ac33d282521b62c9859d0e4e1a4438e867f0cd6410a327c1a720e112262c5919a80bf017c244892b1582227443689c10c9e05da436c05f02ee017c244889d1256168c38e866b0b3644aca978b031aea2b9a244c05f091222a42c988558b3a1c6c33a828b09670b8c1534489891212cc2c9859d0e4e1a4438d86750e3a19fc335805f02ee01468d6805105c63dba028c05111fd122602f81770966164c2ce87250dce1c74335805f0b365294911848905963b1c2838d7517c62ddc0c18baa8913164c2ce871d0cd612cc911805f0b360b2c2448beb069225b2244c5930b3a1c7433594a505be1c6c33a91d7091221547b7834905d230ca42ac9971306262c6ed895e8967164c2ce871d0cd6017c49f84b313aa4cdc0bb4703868a29aa259c05f0b26167438e866b0b3612cc5a98d7502ee488c59a44b380be24fc2c9859d0e3a19ac0bb8349836246b202fc05f06922154259886d0b461c74335937310f912ce02f834910aa166c16582df0966226c7638d7522e24c2429288950926443a259d2f910f90d261a4805f096624742d1871d0cd61c0c293852511da266c4da892509260d3c14484f9244a48444df464f8b461c9c34887230c9e26ca381c91d2612168c39386911242248c492899b1476099423d847f08ee30fc51f8a39147a29242028702924b168c39386910e46193c49289b384ca3fbc0d681ed023e4512492d52f136d248e482952f12452486259891d0b461c9c3488921124a266c1328fef26de30fc0bd82e11492320451f4925885e4c242d1871d0cd61c6c34a81ad09f226fc4dd8591097e11f4686834f1369248698485a30e3a19fc335871f0b0223b44829091210a03e409c91c112421d1423e892503a2249a48ec91d146a26cc44cc5a30b431c743359372896712cc2d1871d0e461c9c376866b0c9e1a442d08f21229226f452082651fde0a7c08f81ec8b4324a44768413120912ce48e8a3525f22af21a4d0db0b42168c39286e700be166c1658ec71aea45c491a8525113205ec25983f1069228e494f8ad086930b7c249834913cd48d62cd805f21b60b2c7638d75261245c616f847315aa443e4f384030691436e02f90db221e45c4520952f15c945c62d1871d03f21bb429184bd25f2501c5a28a3b034e0cc48db949ea21f166c165805f0b42436c16f91d70912443c97c94e8a21f475c51f947b1491436e2d1871d03f21bb42c089290a4612f4a038b45034e0cc43558ef5124250cc23e91b7123e249c22189228b43017c16f859b21b62af46ba8a35156e168c07d871d221e168455c915d890e1c3286dc91d25f228d27b7c593235a3e5c0f193768caf4404211815e80bf166c02f86571da7141c33c80009d8f12342c582df23363b1c4f3465780be166c7b786571da6162c2cd8507000216a4248819925ce06fa32bc05f0b36195c7694fb3820e04046924d3ba362077c74a8cf08caf017c283859b0922279c2da85bb000213e432b858b0b26167439386910596388469d8f851cd6108c20c916e9f0b097c2a890db061534ee2c9859d0e3619d469d828726aa0a9a32bcf6f00be164c2ce871d0cfe19ac32b8f85034e3ecc8d68a53133a0a2c0fa852705b2086c984951b02721384045847329ce293c7058d369f0b017c2cd8f851da5442e0ef8e9504ae17627c2cf6f00be3e148e08d63020e04043f98d249f0b2724984951925fd34ee4298d3b12213dbe2cd805f1aea3b4e283844e9aeb0b7c6b6c4910e1b141c4f3448989121d4c6b6953089a3079c76944179a9e0754a3a405f882e017c2c9859d0e3a19fc2688f6f2576222c2cd82cb1a762a6c21b870d080a353c7bf837d043e04ec8cd470d94ce2a1453b8357066e35d4386919a9edf134420b805f0b26167439386910e363c6438e867f0cd6166c8218f6f0bd2442c2028f8522ba52845f7515da1a210dc286510b8b2649bc92794f51751410e8d681a722b917f68858bde89a3105c02f85930b3a1c7433f84d12576475c2178aa929b62a6a268c41700be164c2ce87270d221c6c33a871d0cd610bc2fe91d7294a134499a852524ba230c5e482e91f0d35b61be813a89a335b497544178b26167438e86ed168a12f4291805f0b0213448b893092086105c389517180be164c2ce871d0e4e1a443769149034e19fc8aec2df20e113462c9859d0e3a1bb45a283310a46017c0fc866b085e1344218916f0bfa03e4a9191d722ba45c491a88832866220291ac7250c0a05ec091923514dd45c6532943314e94576485943312113b1e1c3813a864b164c2ce871d0dda45245a281f90a461c6c33a867f0cd6493c8ae832480bf164c2ce871d0dda19aca99859b0596017c7638b3122e22c8c2929434a2e30b7c21880a106a201d409d8f7b0ab245c2a1ac05f085e2d1ca768a54875f018ca3f405f8b26167438e86ed0cd654cc0fc8523097a45245a281a706623bd402f84372869017e25e85230b2650d4218953500be294c52683af149d54d649a9229126550d625e85232a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27bc2928a10a1b713746dd50b19e9239aa4dac5290a5626d2838c5290a5623ca82dc58f1f223d6438e905514ba14a4479505591f614b44ae504391f211ec47a4fe19a4a52a27a3c5511e8d0dfe052850d06fe485a7c9c8d30716231a7b7c3eb0c593d962d491769e8f153c07285629e772f1c605838b1861086610c93fb26dd3c4ea5b91489e2311f423d89ec9a5f07d479c907b1a5d3c3e522934f05c214bc31f4ea39d464fb2717c6ab0cee33b2581d25b1c5d2bf6201850c834716a40d1946095cf06bc5764adb96062b9c57e906d15b53b1e19e92709d4711d423e89589bb34d642968527230a2eda0c9c1931bb201c2750cb2528311cce2c187329bf32c3461a4c5398a630c2053c0a71fbe18b2017c02f1e7537dea6f83ca9bb3517c15d4c839906376202fcfd500bd37d625d84ee9bbb2b9423f8ad69bb74ac42988cd90e7d17fe92d85fe9bb32f242968a269baf4ad45d94d7588fe4af267ed2491e8d22be4578fe11169314e0fa8a24925724ac5fb487b8d4621ec7b286e121612d869138b690a5a278a592cb2516c22fb23fcc7f920b61e025b0c33706762f1a592c33906762eb2584c1f50f352bce2d594d895db160c9214ae197824c6428c439996ba0e64a2e4ad986720cec4f649c18b6616ac0068f89138122ce1b78ea2916322c445e849711652b4e0b1875909410e869198023074126f64de899494d72b4c535836f06e63c4a569cf111bea0dc47874ad180460d72560c49109260d5a55ed05f0c412ade26284e28b97155c2e54a6b9bee0db46fc43998732030251eca3d1bbd180e3018f43062928f675b83711d750136026835c94773a4c1b88e96838f13840e34a399cfa384c1078eaa93a70bcc64349c187a20a8a4dfcdd91bba0db46eb4925a812452232dc65b0c8a0db4324400f801e24948a18dee937b25841c5897a937706bc88849b780c63cfa495c1f5140d2496890836d1bd11f8605f90548e27160c980464b9d2e37bc0f28eba83db192c0f644b38b0a1a8c370833b09a615ac7b242e58b56121c89e42499a4a3e4a0d9c6ed03f22d149d68bc0828b34a48d1916081fb367486a82491a7d017e235846d072e051401340118966004407e805f0b3610d4a7c81b315b61c4c172800128ee05dc14489c1240206b449547138a0e03f400881b315b6017c21a94f905cb004407e805f086a2b9c0bb87e12a2d06ce00880fd15fa017c21a8ae70b3641b458181b31596000419b85dd09f22c247ce871d0d864614a288af28367017c21a801101fa2bf4573906d0a0e2c0a07ec05f08760b9449287130022168c38e866b137e03f40d9847b137906ce34a8a3a81fb2494008871305ca26fc02f89d315c211442d1871d0cfe19ac08e80fd08f628fc4dd81ad124d03f64db8ab71476542c0d98289212207d416980e901f9274e2cd9170937f017c08291c0937b1a5451f49b9835e18a6132911085cb26e449285ad0022017c21a950d2a4e12f4920940681fb03f4172862893732494389801100be10d42d1871d03f21bb42d6950d097a501c4cdd5211689249649289d314724c2438980110b36149c4db899b137a141c2dd8001051213e4a2889bf248e26e251cc2df13a61c4c2cd89bc93a7249438980110b02168c38e86ab0a464fbc5208ae50fc3528c80647138022017c3f080110e2624942cd93090a4a54945688a3905be141c4f384f9090e2b64569893f8512491a389c01100be1c4c3f0c43515a91c4e00893090a46149456b405193a61c4a008c0110fc205dc2c9859d0e3a19ac39386910e3619d433f805113aa4cdc49f4a35aa5a11fc23d8bbe93e3167438f951c899f1b0c267486d8ad610923f0c7e1002221b40bb47e180be10ec008805f086a2cd43f082df0b262d2c2ce871d0cfe27c459380a128ee33f45b0856f08222d045ae90f31086426c1758aec93e3164c008859b00be10d459a859d0e3a1b0c16f922916a6141c58c89e7066e121c8c28b4093a712e42714855a2ae461407c933a8023164c42a8010913743a46ef4459897a4b3ca9091488023017c0088459086a226c2cd8507087626f400085bb09f25144145859313e24da429389d3248e27324f8c9cb165e2cb429384751b71116644d929b0b26017c21a843b0b3a0a2c7ac871d0e3653f434f84589137166c44d801113930b7c4dec4930e19226e008805f0b2610d421d89bd0b3a1c744e48b47167a2cc4208889a939307e4a9149bd85be414c2c98b5d21e6210c6ce81a70b3a1c74376866b229246b452a4921897e14c4839464f8b160de42fbc4370001004600884b38876017a192c5251645004602f8435064a004478b871d0cfe193c25985f68c9f14946dc84b3273517f6170923880db529c036432580220c9416f8f170e4e1a4438d86750e3a19fc2c9859b0a0e279c23984f91eb214942fe890b19da29e22fec2df0c9d0c9602f843505be004478b87270d221c7433f85fd12420c942918a770c9f193c89743259242164c6dc951b27360c945de45fda5be36e49cd83250bf9004602f8435002227242c9859d137a27c438e401180be10d416f80110b26166c2ce871d051626f428389f10a4a279c24384f9163e491c59249f18b021aaca8d847f164126f65979489163926ce23e8f5883571fb442190e1018103ae16f915c802324942c9801129fa50ac59140118b26) (q (ReplayFast.packedGroup 6 0x9cc0f785a321e21c741708e9a9e0f11fc29492d684a7094c15580511552246c53f8f07154641b454684350bd609f4139826f1ef642d40528a209e0f094c0288aa914fe515c2178a8c9bbb2a3419e847f1e9d2af68e7852f194d288655e862e925f260c4af906d12d9094e155892f1f221c7437687230b1e0b6c13e825302ee2d146ee8ca70a622884280890314e236f452f4903a866465453044019f5249ec7b1425384e609f416d89032986094c17781ab08024c1a6eecf910e3a07e4376872305b617ac13e827321ca329c0f7852f0a6234142af83f11bba29d47b18a729bbb50cc1c58a630a022a4a6b8c52f1e352b5e1c58650936714bca0a43af866e0eba497c05114ee01444978a9b29c653ea497c05114ee10bc02894e3297a2a12481c48d05b6166c1398e33199e33d480e82c885570144155892f1366320c2099013120526ce02882ab125e320c48d8a7f277226cc551847d1cc926ce4978051055610bc4d98ad7082627ea56bcc8313664a44209930b141126ce48d8a8d136229fc19e906f0de61b2423f833d1e0e48a2497c2ab125e26cc9958ad700a210bc9958d7120e223e26b8c05113ee3e4438e86ed0362433426d80f9066245ba56bd07511e526ce49782ab15ae26cc2958f910e3a16046858d7095f3297438e49b3855624bc56b8f910e3a1bb44d98af9121526ce7c8871d0dda377422189b31211377656b8d0b9f221c743768af9a06205da56bcf910e3e16044d0852915ae40544d34ad793423e4438e86ed0886267c4d9d43302ed24be7c8871d05560144497932b20ea1d8c90b492f925e26cc9194a2194f20cf454349b39f221c74376852b035e465c8d98a5d0a025412497c58f134248a44d142ab80a20aac6418bc9144e2aa44c781ad125e124416e8a27035a320c619937303ea19bc8ee829d0272422c10d492f95522fbc23f8802855724bc0288f910e3a19ac4d98af9055628849b990d6944301442178ad685573e4438e866b15f22b5c5108d0b14ee1eec248858d1f221c7433f93af08f22a44a69903f0b560b74761940d02ee2a7c17082ab03ea051416b813925812b5e7c8871d0cd62b5a510ca210ec52be64d49177140227dc4f98af929f6285a57ccf910e3a19fc335871f0b020b7424889f70f1e27cc3a29091141a03e4a698159207e04e49f98ec2936701444d9805115f227dc7c8871d0cd610bc86b93731a1729dca7d8a9a95f33e4438e866b00a22b5e82d8ad7275e4dcc53b847f15092b5e7c8871d0cd6288629689b5a6e629da4d9ca2113e627dc5118d0b07120e2ca2e8a0c925f24bc028858115ae26cc3b190db1f221c7487a88f911e6547c47649b380a224bc56b89b319064ee44da8af922d6104c38e94bf14fd2be62098aa2936b53dc8b289b0936701444978ad70b1e26cc9959066936701444978ad71f221c7433589b51366404c4d049b380a224bc56b8f910e3a19ac4da858f136645f474689a695af2b5c86b90da95af443c7c8871d0cd62be456b89f295f33e4438e866b0b1e377429689b322fa2a6c8d68af89bbb285c23e9156925f3774028842f246625c4481898f12c624bc48d833d20aa411489452338ec63e4438e905b242e4cac48691b71215485e47988eb11ea11fc96b505b92ba25a423f905a9bbb485c6ee85ed0b3648cc9dc9235059234044f05235888e485a919cddd00a2443a90bcddd00a2443c91a921720de48cc19e841314fd48d64e289fb1412164c914510f95522c1c8878a26a467104c54652178dc21c8c8b5c59d082645aa8cbc6ed262a485c26d4ddd885e01447c8871d0dda465c6ee932b20de10dc90bd217277a29c290bd41725b137767c8871d0cd62b5c29693af15ae11fc6ee93371509465e7c8871d0cd6465c4da9216a44f0cf426d5217a0264ebc4d1847f1341465e500917793e611fc8abc9f7275d43d69958d719ae2244286dc903131e104c48d50d792fe2574838c47d20b5419e955817695af29dc99b8ad6a0ab240c4c79279123530aea6a90f7273526d629589b50a520d244d04763a0e241521aac29521e90d1e16e910c85070b7c172405189f2141c02894e10506166c1a385a90bba3deca39434785061d8c1a384e318563eca1a3c76306aa0d1ca70828300a230ac87f85a921b530ae3fc8c2a8ec70a0c2cd844f02260142141c437085e01448a191570b3610ec64e82f7091a16a42ef915f29ba162c9ed87290026007c056835900e2435c14182cd0a9e003c3b14d41a0ce35023b1ce6b0ec545c616e82bd06393ece7d9916ea2af141c8ab515d86aa0d1c124515780a253848ab85512369084e2488212956f4e0c55b4c2ba02e30aa0d2c2910349455e028859b0bd6000417890f09eaf0af4a604dd985e2465a6b8cd7112152b56488951b1219193e164813a80a3166c0288011040b0b746b640518022166c437805104e6081499f405180a2193c56a9389261101462cd805105be35b4008805110de50da028c01100a20b742cd8d6c80a3455c8ae864f17a6164c2c0859d26123d5c38e93590d863764198841b00a1455e327859324e6455a8aec487002216ac1b25157a7363d628a1c59b267d29ee14582d88c9f166c32782dd0021081653d82048d172a0c53a8a65066e1a2a2e5c4010b95448606f82308b831704118510f835a44ba870c5e915e537666ec9359230a) (ReplayFast.packedGroup 6 0x1bb4335829902ee4a148a48e6520b611d48be514b86a2452c280843500ea0ac409d514b899a490c248924109ee140490485430aa23ca484d802306864494a6b914b0846187c32d9249a0ee526a921c58d004a245c0eb92431e52491e2a184f6a4870034a3a8fdf03820692920c08301120f32751d1f30aca1ede3db841320261d726f6c1fd21ee3a8a6e7cded1be2117c6e7523595d211ec57f52338a46160c9ba92450d460cc40d386f71de948a623c92768df7161437d5217835e24b28f2c2fd00193c7e2c58f1ea2b7161c8ad5197836a0a249ff518b836a0a2425e8139210a4bc4340473983ea21e2388c1730e710f561ea83a70e2145fe9af93e28433099410c4ad1802a2b428bdc0a5224201da634c0b118d145de2138e95191d45ae02980571bd545961f383e51e01455e2aa9330a1b3436443c4f5d8b723d72894ceb707c63af2584cb091095443e16f9366898b13140dd84e2a1eb367402850db96f211fc5b750d78b1216a42ed8f328e0f104409587211e560cc438350cd866212ba67ec5ab0b1a4ba499e46fd8b0a161c530450f8dfa187a1a9d4df07a10d161a2835321fd040e16f8447014210140818cfd0a1d43260d889909557160c555508b97ee11ec6144d4f930a11ec4b745f39a9e51d419883890be541de0d881af133d41c6838896708ee25ca838c475280541be16f8e46a0db06c49224dd985b63762834c93508f624e243dc58310f5419e0bb81b111fd4156266917d08f6419c0d79054a0cf410c0d888a8a0b7531c47b81af134941162c19044a0ab06d44865045867621ea47fc177036a23fa818c859067a216a776ceed10a206c443550158922041c9d3916e985b30b423d8bfa85df0b7417783169feb309423e8bca9f9b0cec5384ec78b0611fc7634f31954211ec5454b4d966e11ec5a64e9f8a563a7a788c2dd02053a7e0da8aec923b3c4448e89fe9d3b3a7474f8371137d1ede3db84750f693bb60da93d68f7b160c3de4e659dda39921d4c3a9130d287e50f847b141109c69b58270951b2a8c23d8a8c9d531334963492f83ea24bc8424c8583720f32615c3992955084e17c94de813b02741094b1d9856256a588c69b216a0aea56fc33b06722c72009c013003e0d74184490388fe2cba40ec0210021193e2cd844e899f010c1ae434b8cd619fc524409f8926027c1a543cb9b66057a138cb2d08ea2cba0cad2a527b22a0a07fc49305ba462c78580ff04e100861e58021032a166c218843505ba133c83485eb29e61574038864e899f041c9f543cb804216340ca82dd09263d92010c0210bc2065416e859b099e0c7416483cb103a240ca568099026a462a481d0f31fb1207616e85e1063a124c80e44cf80420f2c1408c9d29590f2e7fa802084af2b6c0254021832a008405084931e1609f47198cf5213500860ca80210bd63cc2010cadf0042095c1708b5d079614bc7da89032542164c26743cb804206542f5825716ba0b742499077017a166c588881d0206133428084f71b520094794835d0796156c09a831c84af0b740ca85eb004202f42cd8b11103a040c8788b5d0aa2124c266850109ee42640128f2906ba156c1e54021832a166c2f58b11103a02d4010830504b6095c27b402185ba17ac249831721e23b0c2a190f309ee42640108fa52039207616e82c9062e0c740b9881c962302d42cd84cd1622310621f850c962353cc2f582dd05920c5c18e87e104f23212081c10327d52bae255917c95bf4d340ca4adb804a4792524d09126da423212ecc411d524292093c127233a05620cac4cd0bd609741298ae71fba09f487882f305ea17ac643819525c109762f5859b099a09741298ae7235e09f487290f104e2333c93482c892074054524425d8bd640c413e825321e2069c170890304ba13342c78f910e3a1c6c3768675229205dc56d8287054d240e8188253034e133416e848d19824e4421b808b260e0fc47e6890316221c7478b8adf15d645ea588c6ed0cd6452458891ad02ed240e2c78f910e3a1bb4335869502ee240c6de8a7084bb09747a75031899a2b9e0e08252938b14ac57344cf8b3a1c742c18f5914ba28244e284cf14290aae155859c957b0b6c13e84031579405620989c49fc7202495c86ea884b0cf42124fb98a520cf42b249f189ca14322b2c58113e215947f14e65a75e4eec7324f73a9c629da7b1c33926053d3e5518a8d20da29fa776d3af2522399245fc8c311960cdc45a48af917e22ba2ffc4cd0bfd0e6600f83989a5b121c23644c98b5234b20d2c4c903493a6e2f58f729d0b16148644d0f995e3bb224cc2470931331e241925894870354687492f836a523a2e5ccc7289110360af80f104e1094e12990c104a61784206827d1fae119487882f513a51036206805104a6172c7428e9b0a8202d44fb859b25860b2421a8bd3125e290c7ac4e8584a6172c028840d0a9208044fb85410a8e2c0474d82a31d093a6e05a854705ba17842cd94d31ed60c7409782c8925f27dc7a782891d362a544974f4f93ee404a742ce85263a3d62742d17d142e2ef45fe8c1d22fe3a122e5d21304a510361298fb905ba1784983840d0b953c6e0fa8f129d3736e447642aba59e1c7438d83311a19097612e8e9b05564c6c4b142ab855625c483689869d3714a44b181b128990aae294901284a7094c15585eb04fa))) (q (ReplayFast.packedGroup 6 0xe24864812502422c2c14593ff06622f0c8d443bb8b9630bc61b8523024a0b6c13e89250d5e1c146828bc103de14bc11691cf011614342018409179646a47fa83ba924b3db45568121124a2c2a2e5cc37185e0484092827d0b96309409290e51822148c2c18121161621b42648c38924b0d244c8486d8b2e0bac891429b8536497c33884d90cb31b244364125824a2ab2302c47f0cde19c437086c91b0e1362092c1250cb228aa092ca2b155a161c0928bcb0a5a3fd40908b0b1e964cdc4c84125824a28ac61b8aad0b0e0484585828b0a4e1a8479c8f6d05d630e44839279185d0496612847508f6249460841218bd6048455682bd05ba0c7412f827d1456264417f8c3682432ab42f58ac9212219c43648289024a2fcc47182dd0242309423d939318223de4886858b1625048656490910ce2181456488e3132210dc5cd8063024104965648b27024a309455682891ef211d49bf8c10824b2ab41448ac9024a30bc61b927d1321049655684910b1a30dc0928a2b1eaa110c0004125a1223df40924b27986e14942938523179628ac4e48c2e959303e48478bf309222b2416e8fd902b12c4e6178523186d2c462928c369593423c492d37f17e5247e2178bf28f7b0b9c10c4659986e0a2409286811eda4d044c84125851207d484282d302720b8409244a1891a0b741378cc1272112768198658824b530c7df848d05ba056403780f902b6036c04592c104be17b413e89911456028c0d68125053e30bc337852b270d049678f84a1093a0492329c0cd184d0d8607d865306c11a4e27083568cc714140c644998b321654589438f8a0a0d5a191c32307620e3c349808e88c302f48cd840e86cf31941b38efb09d63ad212cc2591e8906fe66081be85a34c3c0c4425983123cf498789ae83b34fdc4744189931a3cf45124137803200944e082d103b204dc00681890d36400c5888ada826f18842da85ab0af216a42d88019004600940ea86490cb6498c2ad854f026e198c27b83a309d60c6455f41d9a16a07746d4909903b2188c27283a3001a18bc12c807f200a198c32480570932197a168c019138216ac2d48023004a2c440be84ff03ba18845938ac7123e2b2c5678ac90a4614c42ca86630aa243b47bb862f1f4e188c0f184a105a21ef4492846115892c9e00c89c1004a07743108b271722253c5cc91bd14d12c9e2d481cd12a2255429882eb194a3b2c1d149c18b5243a403980b301c23f144e04b118b6a16cc28289e6920f0b742c585a90bc23cba47fc8ef1f2d231614382e927990aa614381cd05524cda3dbc47b01f64d4c14cc66b0d860a62388c5310a463f8a2b8c5270ae110860d3825285330a642b784208a8b099417f454385ce4a749a8920d08263ed40a08f9701a6059c1208fd085ff06b422982ff26e5139e2c1858714cd131e282933e88c716747c8846289632e8c1738b1a88c716445ce441785ce292a1eec5eb068d06ee0de81bb004d0cbe17589c28567219ca228852852725041738998850b015c04083dd2059073e11b81e3039d03c60af815b01e23a9a12bd17d02f6075e754890714aa06b44e8414b8bce43c209ec43d00ee01d40578015023504162ed8711246d04065009295150900de21a8036813b13dc2ac90b527a100de01b84cd02020274129804f15b614041ad409d820a166c166813d05be16348cd813b013a110c03a413d820a040419891d7006e04f42d58105103a166c16682df0922163426685c3122e055c2ac93d1162242d42be84f6827b168c38e86ed168a1c943738ded0aca14a46098b27177e23145e7817b09610406080916e820b133401b89f7020204140a584cd027a4c2423e847922fa416c6638b5d1a824f120a5c14b25ee26820a5c413202623ca09ec177202623fa082c037099a27dc0e14101806e133408281010b6a0b7c16e814b13ee04f40e1ce8d1e4504f62c6859b059a524c2668ea91dda10bc8be817b21ce390c1678e68820310ac6508501020e2074082813d0b36133401b81c3059a075c080858d028a0a1421180f9092223f4007941f0b464c2438e86ed0cd60a64a4881771212466c83b914883af1404a1741c3820e094c7ee81c508c6075c27b413d8b1a20740838101006e13342cd85450a8604f408282cd0a82150c2a284910b1a070c263825708620cbc21182a3027634b4639814911fa039212bc5430a8a041c263802518560a8c19741c38922401c083858d08c645848538196827b094c7ee81c104ae2b6c9c88197012e412201bc58d006e16ac9bf901706a2004409e9161072e503a09ec037202e4dfc0088351022e468a01bc037097204f42319167066220b40e1852b2275070e8b18b4509ae4ce40bb413d8922408c1848ca106620b7c8f987b7253100de24884cd09ca070c2028037027a503c149808706120cc47ee90d51d450a4e1a8858d22c2207209ec58d09ca13340e1803707fa10140448ca31e5245bc01180f904ae03f42c6857f050a13342a782b30baa399201bc40306a2101c03983fd074a153c2ad86630c5e04f46518fe71e524014324864509ce0c7c1f2803719ce0da209ec00d297202840e0813c83870d44266881d24860a4c8a58501001a51d47e081c3031204f2149c49124820d44266881d248616342bf9161050a0a4c1a19125082e0f4407c8151251e3d94732c5a30e3a) (q (ReplayFast.packedGroup 6 0x25b21cacc2308f62fc20a1c49d08a504de838819517a600ec10381ad026e070448392a10286516c88441438076081c09b81c117a60b7423985e70f2214247408c0126f2188c33292a322e2270209bc195007606b416e820708e604dc8848791180233e49578fdf040202fc0cb4137832a00ec0d68bd31626248c483945b254100ee09b803b22121c0c38c86051626248a01dc91d00761c0c38c80a108e63f1c50185b714b20af488780a105ba09eca6483ef0286238c1ca909694b3028416e82ef14b243cc13a4a599ff60c52501c3dd0075247648e803b0e061c64302813722120084491491d8e061c6401d8473123a17847f890eb16ba09d4a36491d80761c0c38c8605026e2474a8980211859247609b803b123a008484585ad0e061c6452c81370076008491a873b0272280a52cc4bd0d021a0c37486f713364522501c7030e3200ec16e94c8923b1c0c38c86052a1a04dc38187190c0a1e2441680f9229a22a654d847b15091c6652c85ab026e2c4401d8473208622a487b8365282104de09b803b0bce162416e8ac8826f1c0c01d8473247a028438c800d04fa498428591e1057e04dc7fc471984fa3ff2381c03b123a11cc5e985ab26fa1c64501871d0cd64e6c210869480772acc01d8a030e061c72501c5a30e3105760ae81ef24591c0e335871927361a540d38051163900ee5598a0300761c0c5a64a03956600ec50180a10c0a0b7c23990531616069c6ce821f162616ac5934b138b5a2c4a593cc8516430e545ae8842962706548099070961716b40e14a1f85be3e44173871d0e4e19fc34894c9143e0c2a501c6050f12280c5028a9a943f097c09c937b21352816a519064940711eca3b8b0a8f132fb423d8c1e8e070b7c2398f31091251dc616453785c6085a19ac2f7018100ee5598b11002200ec2398ab314b2247419a94110b160bdc7e38b5d29be1c0c8e690ff022e3f8219acb11115216b4809904280772acc5888f51143e0b9c2c78b131f6a0f9c7c893130e3a1c6c39384a902ce2814376869120861e2c3c489ff0a6e14c41858a0304d213f4a08869f259e4524147828d00760cd227ec4fd00012c4e5598b1122663d42588ca0708f62872585c60505be11cca7e951309122a12481d1d112062c820dec1bd1fc12b5e25e85ad1dd615a47f24ad39b3a4e5484d4ab38b12178c5598ac908e64df42d5819508e64df42d485ab254209c4173821717a52b268868a58956716b416f88a909fe14148218a03272e5042501ca1908f6280a502ca1b08f62812556c5ab1b352a9623985ad24e928ae8518aba9393293c23d8a5293230bd42eb4925a1fe0aea48fcad30c39238e249846a8d5f00445af82e3161d181628289c88b970284137420d88222aca0e8c4bd246504962c38bff0b5e097c339882d23963672090c20d0d5e129c0908b5b155a08340928b0b05c6085c7fa8bcb16220dfa092c20d03a230e4a3b81248b7316e464a4125986e2f2c292820d05be074461c8aad02422d6c09282f71fea42240d3837f05c217642a38fcb03550dfe2c385af0d0e42240d38bff189e097c0f793fc842f20b407c90910cd219ac82b868d231a313a106ca2b155a04845ad89910a8a30da0e8caad02422d6c173821704be172c34a920f207619cc3358f6d03de04e4346820d184a07445e5909b06fd172e2e286051db2172a302c12116b60b9c3028c4f0d0e19fc346820d0d5f04946124605834e085c12f81ef04124ff4515421782422d6c173830b0d22161c0908b5b05ce0c2c9f0868d034e19fc62781ef042e16bc1088a2b21aa2c445e5421783de069c10b90d506ff28ac0fa8c36842f2f2c7fa847f123d08360908b5b0b0e0b9c2e28c3f1f0e238c21a8bf308f616bc106920f042e28ac16f837f179614a42e5d33f185d08360908b5b187e097c0f7820d14560b7c1bf8229271e2f2c0908b5b05ce2ab42c386690ce619ac7b690570d1a313c8468c3f027207447fa8b110b5d074655685870b961d140e845cb841a0494515448985ce02841bf868d0cd619fc848921921190dfe61f825f2992367409c90a0824b0494170812116b60b9c6408c38824b17a41bf85cb024a157c204840517961224246915f0a1917de2c28aa48b9704841bf867b0b962fcc2c285e905be12348cd915f155a30bc2fb843702062f2c23f85290e5a16bc82b8673149117de10f8bf3216e42443349057189e07bc9fe909b034e2f2c8d485290c09172e1bf81210b1a172c33d919a8b970dfc2f481250abe10242028bcb29d612262d58ffd1fce30dc60883bba1d22b5a0e8c1d118210dfe16f848d0e1a123416f83bb0bd204842a8850d089612240ab910d1da20e8c1bf949889130b346b743bb8bd204942af83f1081210145cd8bcb155a161c1dd8c2f0a520ce498181a705be08c40458e8521522fcc23c8fb118210eee1dd85e9024a157c2048000877716a42f481250abe1024244850c824b04840928b5b18720b9c12f8c3f0d1a19ac33f82df091a29245564125843e16a48cd4121955a04941dd8121187213245f982db0b160de461285e1050630444838bcb0a0e2e6c4d68c36824304941dd82db024235b45f941218776162c09083dd182104860908b0b05d6165c2c3828b0822172c612886d09be125c39f8e5d0cfe3e0c28a8c368b9717142fb83bb955a30bc61b85cb0776) (ReplayFast.packedGroup 6 0x28f48438731078e118201dc2cf1d5500be022808301de047401d82b505222494759814902120c7c75b91291c9210ac03e908706c640a4675902d1d56091c7bb8ebe8013002406e8ebb1d7a12ac73340099d7a3adc0048e131cce01ec02b80dd1d7604dc521802f01ba3aec1ec813700d2377c06f8eb1046a3aac16c86b90d6e40a430b80911c3e3ae2048c0dd1d76030c058809b012239f468b82070125026e1d283b71d9e0ca475a406982ce037475d83d9026e030c05980690d721b6c1fa83a507560edc75c8eb5093e43ea034c13701ba3aec8148ca91dc6047408f8e3101de370c024d4291d6900be75f8e6700ae04dc06e8ebb005e1c3c35c86b500921b6429d8fac809304dc8148ce2805f399c03d80dd1d7604dc52140099d6e015c75e813701ba3aec06d8eb11cce002475c8081005e3afc11d8a42805f3ae41938e6701b63ac406c8ddf00ae037475d8ebd026e14bc024802f1d6901261ec803107aa0e9c3eb86b90d6e1cd40f48699215608d41a08f13072100be75c83271cce059c06d8eb100ae037475d83d9026e030c0178eab23224eca017c0491d72036c06c80dd1d7601a40178225234900be6ef8e6b005e39f2034c32701ba3aec1ec8137223d002606d8eb101ba3aec1ec81370186002430586130d5a1aec03483f507b60c7c1d28ecf1d7d002606e8ebb07b204dc061800907f501a609b80dd1d760f641b140099cce015c06e8ebb07b204dc35c86b5205201a40048c8880d3036c75880b3047608d475f8eab00d20e740128f7680d3036c75882351d5608ec75f80d91bbe037475d809b078614fc75a8e6b00d10b6609b80dd1d76030c1fd413786d6037475d8a3d1d6e0db475a8ebd01be3ac406c8e1301ba3aec733813705b2186c35d83d7018612ac1fc42d981ba3aec05983a507564d2c75c413780860b641d283ab1d720ca409b8359085638c216cc09122d239f471881331eb504de09b8c0309c239f206ec0dd0517153c75f4195a852421a06ecebd032a038c758852f01c2377c02980dd1c26399c1f3816721f240a484383671d6d065673381950433059c75e41959d6e0f940718eb1047603846ef805301ba384c015807b1cce030c05790f9217232a430b81951f9e019408e803b1c62045ca14419586ee03846ef80dd1c2600ac73380e3018639ac270804f026e461ca6b413786b6324c1d291691c6100ee7338ddf023e3fb47184005800a00ec0ca40ed836a135201dc28b267e03b410c813700762fe484582d91f2211ec393830d16690b6609b803b17f2422c5158b4a843304dc01d8219169e26e4a894219826e00ec10c82d90b1e3e44955872729fa0c363488aba85b304dc1738b4c843300ec16c81f504310b6609b803b0b1e3e449558727284e53f210cc137007616b45a68789035e0862076c03b08a204dc1d48d4f20d20b9c7c8935102823ed438e872709520f9c0b3867f0d221dac3b48c3f13064e7c0fa851d0c663b74076813e851713fc2858505123a0a2c38c896b075204dc83482e70e220fba145c13700760a2c4e494fd26e60a243378a950dc246cc1ca428b8b5a0a2ca898a8d272e4c0c5fa833b17390a2e01d826527c22aeca838271115106560028195254109c695b91b2832b04dc138803b20e206540d6845a800b0a2c00282d90a0a3cc216cc0050a0a04dc01d8b4d211615146a74005800a0c342d6891d18aa0b62186c005007619944548703061a2442381c00508f622a4332803b121a0c369fc8176800b0c34454803b040e41540bb91490dd61bd436f8004861b00ec16c830d05122a541ca430d80760a2454a84ff21150b6609b803b29fa1c0c2a2871885170b6414590d112d50a2e2c8859d0e3a19fc335803b05b20a2c09b90690d2a17f447f428b82ee168c38e872703f200163438691051600ec0ca81f508a219941d285ad11320b84185830d05a60b5c13081630ada0a3c28d851f07c2099c0024899807607d42d6889885b300ec2d682d90cca09942d1871d0e4e07e4348830b05c205dc0fa88998baa17644d995068ccb04dc4e442d9913200ea145c03b026e240c4ad8a350a8a4e6a09bc28b0cca04dc2d5803b08e60d94a6a841327350a2e332859b026e0b7401d820705160b6447185eb221a070448e8cff0a0238f248ec03b040e41548be847b02010b662f5866500420b6409b803b0b560b742e6950d2a261c0c8ea924c8b9b162c79742d9807619942d6890721820084a8687030b2607d46a285e10cfe07e4a27428b923a248c4838665026e00ec23985ad0b9a0084a868b010e060a2c2ce81f50e3a19fc0fc82d9027211bc1c4851f097e306c23d8be88b9b19948da896b0a5e1732491c1370cca11cc2d58365123a00ec2d6896b0b22248c2e68ad50a62104c4c745cd807616b42c8859d0e3a07e42e68923807616b4381928b02ed247647181370cca11cc7e3891d124625b4a8990f7151925b61788508924711cc09b8fc70cca00ec010950d1602544c145859d0a121c7438182e10cfe430a48ec1370cca3e4438e866b03f224740bb8aa52a0d24769b9803a91c704dc2d5847306c919963328f310cca238c9cd466588e604dc2d583650cca1e24a6a88e3826e16ac88a4719aa1225a2381cc1d08f62faa332c47305ba04dc2d58791007652bc8454509993a2d74761449d83ea312a1f7c98308f6)))) (q (q (ReplayFast.packedGroup 6 0x430c1708ec2808b141c2e28000807b081c01e896715060a249a0866f0dc213fc28292e317c100f65f28a8308262f7c27c8be10b22167438e866b26e6259a017c875111606b4430402d96ba124c1848509258a274a015c59109310026733802b1d7a059c0048ebb01aa12ac0c0863b007a00240178e131d6e00b48748a3c805b00b475c832720520024a168eba807b3adc1b5803d06f63ad201ec02d1d720c9c75e80091d7612ac06a83df074e0fd435c90292859002675e8167005a3ae40228e310056002475a8039009600f41b583831bbe3adc066806719520a1201ec0091d6a00b475c80451c6200f470983b122d2185c0348eb6807b002475b803d234e421a01ec04b1d7a059c0168eb9007a477c1424069809600b475c8ebd07be059c0408057007a42e2025c55b0a9e0242004cfaf00d2392400484511fb1002675b8faf00d23924004802d1d720c9c7d78ddf019a014c75e83df02ce020414290b90c4e40a485586dd06d20e4c2528531051500260b78085001208cc06083eb1d7e08ec02540699bbe03340228e3100a600b475c8ebd07be059c040802b08be03dc708863302c2189431b817f04c6012e2ad8eb0807b031c066889b1c2500b60468e131cce0114718802f00963ad401c802b005a0e9401e8ddf210e01a2046c09307823aec7338ebd09560f6406a83a5011a09b204dc07d02c6194a049ce6701263aec06a802b1d7a059c25581810c6e02360258eb50d5a370c75b404b81360234709402f9d760114718803301463adc017804b1d6900be1eb83b706da00ba051cebb008a38c4019802b1bbe31f475a8a3d00d20eac0468eb8813700241e18f4105be0dec6ca825d086610a44f3408d86f6023475d83bf012700b4733408d811a024c6ef408d811a3af473384ab0135024e0048fba811b0fc451e804b825a0df201ec12d0be900b675b83e90012347c690804b005a377c1c1840f1d7a0234709803d014500b6066802d0c2218f41f4800901260e0420740938056129c10c8180805b03340228e31005a0164015806500ce421c1948ccd0125012e75b80451c6200ac72480e902c6012c6ef802d019a030c31d863919523ffc033813f0176421a061ceb70096377c06680451c6200b4724816307d200ac0048181094e103c1b5837700ce3ad430586ad22523192025ce4907d201140048383081e3af425a804b1c2600f470340bb88a23cda046c4a71cce01ec1f18057005600240b380c7184e08cc0b7900e80970114718803300f60f8c02b84a7005603a40b58e67018e1f1462e8c270c72081c1198fff027e11440f8839b29a23aaa022cd211a3e012c0468e1300120114051808d1c26012c0a88d1f1a424a3a051d19b0145026e062802b1dc618448568ebc81233afc11d8eb0811b02340638e66811b012c253802b001204a475e81c91bbe399c0b381810c7632a40488ee280d33b8c0628c7880970234034836b0056026c70983850ab6377c758804b0e15026e0468d1f1a42310a049c55b1cd50236034843f1d760024046802b00763ad458b86110c7a399c06a8c7d1c2605247248163030212ac75e40699cce00240618ddf00d2024c75a802b01363aec05d8c7d1c25030e099866c8177348405d409b80d2348480c8ddf019a026c05dc15102a6366a04dc0931d6a40646ef80310056384c04d808f0c3232a48438ee2813700241d283b1217631a48078eb880d301a487e4093825201a40778cc280d310c4034408da022377a034c08d1d7601a42198435012501a621a808d1d7610ac75a809b082a00ac004866d1bbe00c40348b1681370db475b409388563ad407c802b07660edc1da8e132202377c1b98881229e22ea046c02b0012023421580930862103c75e945d2032421c21a8c9d1161024e046800907d210c4207408d874a10542158eb52032377c7339087019a00c4015806700d3183434b833f1d6d00ae0158e668097081c10582151d563a0473e403b81de50a2017c0cb07ee023a015c02b1bbe04740178ebb0012463c75a83871eb617ec75b91011cfa3ac470982151f1900be0158ddf023a17d2015c04b005605cc05d8eb31c92347c6908d3f007500ae025802f023e38c4077811d1a3e34842bf802b1c26020c022940b1a4a4edc218804988661432015ce4922523adc75e8167019a00ac077807d00a60024a1480911d6a3194191869d2052012475c404ba2523af40b3811f1c62033408e81491c263adc077802b00963ae4a1480911d6a387c1d88ce6809701ec0b780ef00a60024a1480911d6a319434e90290093185c8168c470466403c75d402f9d7a059c08f8e3101de0334029811d0012347c690802f1c2601ec0158069056a0a4475994291d6a024475b91290126012472480851fb205bca2e8399201e02340258ebb14723e32024cebd02ce03340244093846640b48148c64809304e4024408d80f607fc7bb82071d7e02341239034812303bca14907e80d300bc70980591d7a059c08f8e3101de033408e87371b563adc8948195009301247248eb3005601ec75e80530646319475c902919d640b47558239048e3ac41108ebe805f016475e8167023e38c407780cd00a600bc0b9816f1c9244a475b807d1d6601140418d1f1a42054c0a8803b0342009c18f806906c640a48168239048e3ac46398ebe80d3002468f8d2106d6) (q (ReplayFast.packedGroup 6 0x167438e872703ea07e4348851b0a5e0d9452985d905c24dbc488436786824cb454e436386820d6e19f802086b3269c2cd835906822a7499f8327864e2a6a1acc52b267e2a6a1a0c4f915360d0451f8593134e14ac7ac803700090d0627c8a9b134e24448be8341277e294c132911102ed0d0627c8911134e2a6c6858aa2867f2a7419f852302ed0cfe94481a70b3605a42e584cd22f905a653a833f277e2a740b4833d0992028a19fca7502ee12f42948aa1154610848e44327a2fa4a220b4caa10b220682064d38f154100e60da84bd0a4e0a240fa869523ba4ffc337866900720a7437b90571512114c28d851f189e03241d8824707c205a481b431f8272326a186d01b20f6430a16cc1ad20f24d02106d073276229120f6c1b104ca4c540f641a5867214a40d8915906910656335834882c709648444153836225ea09bc1a5138504ce0d8886681d3358c028405f81ba054c44180e91116037402f88910266222423e850b032a2202074c883050a222423e85051122168c38f858102ee149435040dd826e0b640b180dd00be2244074805f087222420bfd20b0f8504de2198891026e058e448800100be222a074c50b02ee2224282888b01d2017c448888102c62224442820d02fe2ab444340e991160b640748880861310cc00242d98a16224409bc05f0a0e222a074c88308fa1334074888b00be13fc4484133826e04ca02fc59b00bd04ce18481331102142c099888111062244928833d08862212099c5a911061f0c370872305b21624099919b10d50b667ce8890832b0ce49ba8176826f13340a982d9110504ce142817710fe222c1038853005e18a2074d35d1119017e09b889301d222342a091ff00be22740bb405f80be04ca09bc89101d222342c781a10a02220419d819481d305dc448813710fe03a444982f98a6251aa074c591034203a40a98883067a475c4424137912216440bb84bd0a4620747928f9d034e1c740fc8137112646d4297851b03de406c139886a826f22447ce871d03f205dc25e85230b223c940d381370a62533c28d41379122163c09b886a85b316a4445852905b20be40d3802f05b60c34442850b11020ce46cd844504de11cc27f8889011622341f983bd215e1f0a17cc2f9063d0c8e80d8176863f222c29488810672136c37586890cea0b6442990c110fa3c3c184430d9d8e0c2627f888c85f30b64429888b0a524304281887d111a202437586750d123c3a16cc88b074a22440108253010a0702162c51702ed0a2e29889211c8a486a142c5051da509b67c988e484bb149c9d7423d82ee14c455a423583ea1ef2110c4bf0ae108668448a6c842b207c3df87f708f24222109d2531946130c27141f189a2379a0f0cf21120a23b40da892883934f144c78a27035a2aa201dc129007500be776802e834b485c58241a3a20203c20d0d2cf02ed058e0a9889302c614c444684ff1122163c6de8195806e22120b1c5bf0b6a16ec799819482c310140d941538e9a16a40a9816102ee05ac29781630a162204282888b02fe366c16f819590d63bb478d417f891e12142458885110e0834444416f85ee05ba0b1c1610e9a054c0b58541111a14bc448859102c505be7e594de82d70bdc2ee855f042618b20b1c89102c2167438e874d05ee05dc7e594df190e124c7cf81b31116162c1a284dd247d05860a981611122207444584f902c6223443e88530592073400484270479058e0b080111121058643e874d09fe22342cc81530a162204282885322ee222c0e684bb00120b140b0852f0a9e13bc0bb86f90dda06cc7d0848f110905868d08c8f1d360ff42ab41538aa2054c43e816109fe323c446885322ee07340048311058905860a9887d1122207444584f910a646c4164888d02bb073400441538aa2097c2ee8153236a18b4448887f05c2460a0a9c7f51112097c3a685510a0a46d4647805f111621fc17082f906161a3452e886b193a210a09bc1772556214a02fc4a7000a475c23a8887094e001402f817711224dfc43f80dd10d6214c776862880bf04dc02f8907236a2074445405f88ea221c25380050b1a16a4a49835108e600440a9888b105203a42c8888d034a017a0a9c475110e1d342538005069e3ecc67e8d62826f220c23e81338e522222074c59d0e3a07e40bb84bd0a4621ac6ac817700224b3c2ce871d03f221ac52e901b0a5e11cc198874d07120eb444182f70bb20be46fb40dd8a0a222a06dc41110a9032ea2d8f91034e1c7433f80c589260b7c050815d21a9030e6f981e71dbd02ee6778df281472a0c033c0a300ce2f7a051c967036200149228be281270afc667408da54645ea034c1e1236208a2033c50500ce2f7c5f2803d1039019e5f2808d00a2069c01e806715c500f65418069165e2f8c5f28005007a2f9c9d7920d01231444a35403d807a2f8c0348b2f17ca2014048926b0a4a2e9c17b84f90bba17645f082e105f216447cb94df25a102465f280051eb216445f084f9012100f60348b2f17ca0014297946b17ce2a0c01e8f590b2215045f0403da8d62f9c01e89ff24d6162c27c85dd17c216442ce871d0e4e068c335869105be3e1434a81a7045102465ef901312cd023601e860513fd01a65f2803d13fe00140428be7275e00f403489fe810b0bc4719406997c649ac2928605174d019e8978a828097) (ReplayFast.packedGroup 6 0x21c430288ac878311cc1e082850002279c00291d705ba21c4450854501d10f0645d839321ee03a607e843310ca017c159885b08fe2164074886101fa162400285e5051211dc42e85ab1e6600bc6c540fd856616b4074886110ce03f4434858f1f221c7437681f90782216c23f885910ca070c22c802e8783219c07e88691f221c740fc86ed0b1e0acc2d6805f01d22184218831f1d1a00bc432943308b2216207ec867056616b402f80e910c216a41e0858d1d1a069c01783d5213a217c23e80fd10b10f561e085a90566217423a847905be217c42c85df0ab90f06159885b000a11dc1e042b387aa10cc159885901d221841ea850b063e14a4259885a87ab219c159805f01d2218442c8529275e21a4401802f0b5217747bd885b206240e21e1c2e7042d0ace02f80e910c2219429182b3005e4222159c0e910c2074443240e9850a141443383c300be168c38e866b01d2017c43382b322aa069c07c91c100a103a62c8886309824e3c07443c390ce0f0c02881a709f2017c89c88628787219c002805f0c0a214427c88632566149c43243c1a13a217209ec1a700a104b6096813c877b11fc21241c7890240fa05ec0bd038d0ede23b8c98806b11dc01a41bf8fe200120c9c5730b6a16cc2d8845d037e089c82681710b563e040e286050bf101060208192876b18147bf41ab85be06aa0e3c0bf09d9013e02781c6876702b4a79431f87660c7c42b43b388820e9a18fc3a708720ecc498831f12960ed41738954876b0ecc49883a71212176c3db83b4876724241d385890bce0b7422088570866251c144900b07650c7e1d3831f0882215a18fc3a7076a242407d83b71292121c18f43b7a6e2242218fc909063e11b21dac433128d0ece8868948876303ec2a643a792120ecc0d383a7128a254429289530762200a1d9c3a7128a2544292895300a206341c98955097a163c7c892cf0e3a1c6c1988f3f1a1a24221d8d181072611f4142894a87570a141c943a7874e252c1d58955050a06321d3c4a71212254c1d8848f076613e41a7894f0b22167438e871b0cd648941d343b192a6001498483b107670e4c2098a0511e10ec630288f10a4e25421d5c5c5075600041c943ab92a624247c8871d03f21bb42c7841311e225441d4c52308b10e9e34a8d19034e12e40744399898e0e4e533858707260e641d38ac707562c5416e82bf07521a547b68ccf038234049ce8b610d410eae4a68393172e0b9c0ce89e3042e507c1bf43a7972e0bac2cb8289074e19a433a82a6874f0e6422088b524460e9a1d4c1a7057e253427f81ad13c609f4137827321d242c21cccb97172a516c0d38399162a0eac1d489e2875709f46ce825287332e5c5ca858f0b3a1c9c348871d0cfe516c0d382e7241a30fc47f81ef04be0eaa1c9cb9707262c541738399172a163ca2d920d1f2e069c0f7825f04120eae9fe89e287332e5c1c98b1505ce522c5cb8393162a0b9c10b82df16d2391ca78439388e60e4c16d83991b3616ac5bf847508f22e245b4839b814212821ccc39307322e521c9cb9713c60e6c1c943a9a96225321cdc9e307362b1c5c98b97249a4f0c340439b93c60afc4a681c1035a34041cd83a788662dca1cdc47f222a2da21cccb9714ce163c2ce945b1f321c740d380f90cfe03141294393972a4f04a2d4391a88e2bfa064c4f90722141457f8121130a07347198599067e0a1c17082a50cee19ac1c980c908c90e4e7eb9257098d0e4627c83930b220e421c9cafb0b260e4613e833f21ea0d6e0d39444867f083417c836715420d6c08e891102d228fc01082c9153613e454e81cd072105a61b38aa105f205a41c9833f15350e4e2838169153a0be41c9852f236a2a8c1cac53102ed0e4e1b38aa102d22a742c8859d0e3a07e41ca820d0b5618140bb8a8f072629d21cac36706b60474227820d28820be21c9c4bf203d05a627c836715420d6c08e82f9277e2a8c7c8871d0dda1c8c2c78911041a09f416d8a9b02d205dc55e8ca72292299429781a71b7a473c137827322f6454c1e490b514410d6e444836715420be41ad839900420e521adc36715420be41c9850706b62a6a1c9c88907260d9c5508a9d0b220e6417c802115360d9c55082f90bd6083416d89e709220a0c6aa868a8733083417c827d0bd645c21c9c39315361814106439386ce2a841ad82f887234984213800887070b845224359857e376206dc6c30d9e036a17cc17706b229941c18aa1072229d429282f92a52028a17cc2f9153a0e4c1cac4f915350e4e1c18aa105f200dc54e439187062a841ac817705f22a74532820d0c0a2a6c01b80052592028a1c1c2f909fe2a721acc2f90a022a7217cc36706b22a845518a5305f205da1b3c50b0a0a2a6c0bb843314ca001438980a286b308341b390d706ce14140bb8a7506ce2a6c1ac80a3274a2a3c837820c86cf2a842c0859106b200142ce871d06ce29d40bb83778a4a1aaa1b3caa10b22167438e86ed0bba08342d4860505be3ccc0508a9b043e08c40d3834086b3475c1064341a29205da193ca3b1ba908361068a9d064e13fc550420d864e2a8428281771536269c0fa84cd097e0c9c550891122fa46cc9fc8f130dd6294c29785310cea1a24551820d236a28fa193c9a7064e149c0bb432786822a74193836708e60d642d48341153a16444d38177097e))) (q (ReplayFast.packedGroup 6 0x1e82252c07d0102119c36b868700fe35e224fc07d010201fc3ee881501463dc46bc445780fa01fc82b84570fb235e44134457a0ae1b3403e808100fe352c2344363829e0bb49be4345a40e48c47d242ed8eb232ea15ac2b5087221243e382ed107a344c1b1870885db0a1415a42e5850a20f215ac08100fa0ad417282ed10460d14407876f0dae1a1c215d1bf0f8d0d1615a82e505da0d1415a82e505da1f1c411807d01020e8423343458992213a176c34508560bb423a808100fa0e84234856b08ce020403f84331026484c29791bf0d061bdc290880c885701f4040807f0ede1b4c37b842b05ba115c3d484930f2205dc2d48d130f961ee48ed84fb00f1115e040807d23e20cdc21e87a48857020403e876f07431b5c1b1c687237d0d1622087b30e9e10cc40080fb063735848df42e5856a20cc40a843308820d9c033875101f632f215ac2e505690c3e220805e85db10cc3d742e585ba179c2c4910c856b16ac24387c7109246fc34186f71a260d9441e426b81b20012116c2dd0bc20b920e2c33d086227f20e1c215038a14ac10393c5038508562c7852b1eb208b410a932b040e076c1b18f910e3a07e40bb847516c600dc549422d842a4dfc0ed421583b608549958f910e3a07e4a0282f908ea29440bb8aa5006e295a10ac52b26564c3419f41db800a08b20e2c413038a168c38e87270dda07e4348822d000a076c21a805f061e439c17085d90a5e08520edc1c508ea076c528817703ea115c682422d95f2168a10ac1772a220d020edc5a30e3a29742648004838b104c19f41838b1a113a0abc2ed209101760c186e50f85016e02e805b063d0526848805e828b424419f40d9828a124416f81590292475c01180d928820bf206cc149288210ac21782df0862124421a8145202a036407c843323ae008c165801113563b9c6f3815706de3ba20abc3c116362e8c5c78acd118a29b206cc07101b2056a0a4c145086a008c2d58737001a532c1d04145804610d46d5413da92e08a2083d0c5046102763bb815d0fa101265828c1f181621b461a40238862076c0118048808316a4020813a80471244011858d013a06640ed92e70389008e21a809d028a027421a85b303b64a8c09d80231fd20ab47c4842c8047027421a85b303b6041c01192a3004a15e416f84f70aa23ddc674822d085a1f0409e4107820e05162bc80b31b8204ec1589246820f3fe408b92a30279027621a8431020e10cc15082df013a16cc2168145029208c466b8c7682930a840a2910118ed0516103830704fa08a411890b52202188430f862f039e08dc82f905104d502760a2809d0b1a34a416f810703b60524630822902ae36648b7415785be15642ae4149828a02746dd84f30b1a245c219869b02ae0aea0a2c1db009104f609d838d0019041e16f8107027a10cc10a814504fa0b320a2c117020e0b7c09e8215071a0ac480081db0866027410382310292051465d86490cbe1884813800d074618bc30e891f07c6090c802905f0c8105162c6814484333a744df83731165085608b82df2002076c219809d0b1a04ec0a2c1450a19076e218849105be10cc4f3409d813a06fe21781bd803a131a04ec433086216342bd82df09220a442be809c82af38cc166409d9ef614340ab809c837714a41bf413da2024484038401d8112141400e85a90b161374a3e915d0a0e51ca044c505003a06fc08b8c9d011206f42838113254604f47e58215037506f62c5923922ea0a8c15a81bc83770074283800f034e02242d4945d03b60c6c0dd89db043209260029308843345bc083824883b7003c98b81db1e4e2dba10ac2af1d860b320edc00f043106fe00e850709c614147d99472827b17742a785d28113007419a8099003a0bdc7e594df066a32742ee85a90b1617347cf84dd068a52a4933401d8112241c044813d003a05dc3b98289240251dc0d68796803b02247ea813d003a1f6c3da876720ca151407c882d0f0d0076044813d09f21fcc00e87d50fbe24fc3d1401d811204f427c87f3003a1fcc00285a9261248543bd401d810600740df880b0eca16442a294450f06069c8ec41bf8512104490887710a8a51dc3c9413d8a0a16a43f287c910961ddc2a292150f3502267ea80ad193a141c0df840f093e141427c8089027a08543f287c9106a20943fe87e90b0e26b4a348811086a1d5a044c2f7003a13e40ed8505011246d47eb85511fee014441a882510961ff43f4877707160fcc752449f8ff20b7c82584998bba15442e9413d82ee212c09e9088842b06fc02881a71eb2164410a448b89762712240ccb11966170a078c0a501e111962b18c8e88c3017c0d888c288bb09f40e0429b88fe06c4294833d0535116e31080ab13810c560ae842723620c5222ccc7f24ba14a45df4429a8621f0423744258ac60304316824d0abd10860f48e9287f745446f7436186760d821fbc0fb0bed0fd625d8e9e87e3528c8dd4335993a3f2c19a43ef8b160b7c2ee910c869312ec1a481b1208d09c6138936e87d70afc09d43e983620a7c93f86590ce10f061e088b881cf161c5ff90890b5e097c0d3868701ce08a21f0c47325ad0f7e2828392846b149c11a43d588ea125c9cc43c187820e4c07492ad00bd0f06282805f11760f041ea818d072622f41edc523275d0f5645d84f9116e16447ac85270a4a) (q (ReplayFast.packedGroup 6 0x69c977805e83a30a1446f88e5034e231c89b842f1199052614281c0826701e401c408180be23941a288df0266234c1a688db08ea05240e88080869b052416f813300be12341a688c7080a0284a3a8c8b193a1224474434d91ca0d1446f84bd0a46052409988d300be161c3a286e901b22bc4466434582920d1430288c6868b04cc469828511b611d40a488e500be161c292838b0d7a1cb436a82df1ada233420883b703b213e400e8121250e227a160c4f9024105264728879068a017a099c13311be0b04474805f02920d3407c90910cd2415c02f88e51c16475c09c908510f10d3684e88db00be120ca188331069a0d3c1e088c708d6475c1f9847d071221e4867852d0d6246e20a4c13311be017c0a4860510f223941a2c54510cd052624382c111d204cc46f88c711ca05241f788788293017c16088e9213a00142c385250b5e1a1c90e4133858223a484e88db00be0524463847d0a5204cc844431ba1b242220a4c2c111d2017c2428149068a4f9c18d434580be0b044748149090a16b470588e523160c6e8eb88788293239416088e9213a0014266805f0b0e148c2d786730d0e42240a481a721b20bee07c80c485db06b443342c190ce017c1738289192221e41608217118d0b062e282c10a520b9626388de8583017c1738289192221e4172847f0582163446642e585ce0dfc02f42c188fa236c16f90e08407161462c414f90f214a439c93df226d036e13e8ad3239d02fe06d85f30dc63472040c8c711be239405f8081119902fe46f88e50a46236c463847d097a036486c8733067210c445d408182662ac203ec331067a4a9c463407b95762c6a03cc07900f601f4689870500ff1c7c2d1407d80fa1c7405f407d8cfe0b0203cc079029e131c41d4079829e01ec03c87050e3e3e442ce88410b220d5203cc07b029e01fc03c80811082211c101807c810301ec2cd84fc80ff020403f84bf23b6147c42085270a4a1e7430287fe829f053c03d807d060e004415ac2850039053e05f871d0cfe0b9203ec07b00fa0bec0a783a10635053e03d834500fa0ad4010814f1f220bb4426434585f601ec15a834500fa0ad403d8f9107420d8c17687ca874301ec03e8f9105f60ad442082eda77e0bb21b1c1b1036a01ec03e8f91056a1de4042875a85f701f417d807a86ab13e403c4345804201f418dc7cf0b26167403d42fb89f20bb67ce807880fb0ad403e871d03f219fc1728d1305810b968df87b880fb1c7433f82e50b1607e4040807f050a01f48da93bf0a5e0b0403c84bf0a4101f638e867f237e05a42f586cf00fa02043e58467068e1eca172c67f00fa01fc8df8a7b0f3d0b068df8176856b02fc38e867f0969053e8a48da51a2502fe2d1807b817e01ec32a9057085501ee05f82c10f32053c15a87e300f60a1441e90930ee90b0605f842b0d061bdc16087fb0c0a20f46898848858302fc0a7842b20ae0364407858508fe1cb429482e4829f02fc419814f0f321f1c1608823074201f4040876f08ce203c8eb884e8583121c05f87c7029e1e6416f883300fa01fc18d80f9105a1fec23e94710a521c3441e414f817e01f403f87c723ba06b43ba40bf856a10e405f414d81f6028a05fc2ed029a02fc17d834500fa01fc0a782c106aa35e4173867f0d1a0c2ca31836304ca1e2c0bd874a86c71dac7c38748829f01f4040807b1afa389c22b8e58829b0bec05f836305fa479403e808100f6127c3e982e31d8239847158683029a053c37b85e3227a2104689884c893f0bec05f836305fa479403e808100f60b9c7308e2b08af05340a78d9a86c701f404087e70fba1f3439d86850daa119ca2e87d885db0d143be807d00fe0d8a101c07d00fe19fc6bc40bf80fe080c17680bf00f6386c0a78d4d093d0d8e3d091dd035a1d82176c363017e115c0a782ed093f05346cd4457817e080c24f859505f601ec03f84a51c2e115c17e44a5868a172425282e70ef9129625282e70ec1129603e807f11ce45e43d0449f85f60d141aac79d00fa01fc3e591790ef1080e05f83450b1232bca4940bf868a0d541008203017e00946e9435580fa01fc728807f00fa0bec1a2807b06aa1f7441b878b105e35e42938683053a14148be821a86ab01f403f8dfb068a42fc1aa8e4e86c713fc03c43558956390217dc3450b1216a42ed836326b60bec91b80a7093e0d546e9449f80fa01fc1578e4a85f7176c1a280a7093e01ec03f92370da205c417d845788ae467470a4363868a176c03e808100fe0d8c0538e4c86c70d141b1849f8bb616a42c4814d029e170a1b1c5db010201ec03f80a71c310d168378363068a3f646ff4345868a0d8c6fd906f1fb10d168379209266212946a38345266241bc1b1807d010201ec7008e031bfa1724219849e894b41bc903445780f601fc1608e1486c70d8c65d8457090e4df222bc4570bb60d8c65d80a1094a3dec002807d00fe130c26087ef279e1eca260c07d010213043b744c380fa01fc3f593cf0f5d13062c186d507424c943d444a588ae176c1b18cbb00fa020428288190f7246fc3428f7b0daa1dbc403445785be391c1b18cbb0bc63dec03e808108ae127e41388130ede1b5c34391bf0f95115e16f8e4706c632ec2f18f7b000a028424f8457094a1fbc40085850e5a14a42828818894b01f404084670dae1a1c25284b5a37e) (ReplayFast.packedGroup 6 0x169c0fd41958b4e06540d9c54f266106562e2808506d61334219835706d6110416f808d001d061e82d8360810b040c0428187031a142c2808a97182a302c090897b0a464e5a0c3c5070cc62e120b5c527051234ba042c59b02d6061c0d98a6309f22e042c88195074e3e7438d8675010a2b1414381cd27560a920cac195030d06ce0b58507030d066e05a9256830f06340cd81870ece206c3da92f91041066e8cc802112ea2bbc78b8a91050e1c7438d866b0cea4d0450685011c660e0c60341878bc2061c17885d6830f166ca7f416b82d6061c531818d16ce014414281a716fa11f484485251705061e0c3819b0a0e2a420cdc187033642cc1428bb3181214947ac84311751066e0c3944d034e01445d98bfd263a30242928f590b22140460341878366066c2098c13030e475c12441b38336104c859859d0e3a19ac34a81a70022304c0c382f729ba1fb464e90e2833729cc29484cd033642cc2ce8f590e3a0c0437691d7006e2ec20cdca730a5207f47ac850126c505ae0cd818d080607143da8a51152214040e88a930b223e7438e87270d2205dc2918f5908e606cc2978f8502d507162188289038a2cf42808b3f209e06c449b41d1903a2bbc28081d0838b51dc28081c5103a2bbc0e8cc071a9225d20e2c1c5000a4c240e88a0d0a4e30220e8c1db27e10716201849324824f6a0cdc5070c0a065653189df09f22e042c8859d0e3a19ac9b9831e830f28444f78187038a15920c3c4bd08fa4b6c40b82aa829f45dc0ae41038206053c60c41039532061c08184131429040e0818187981a061c2838b86820749b4081912f17ba008c57b418792fa053c60c85a30e3a19ac0c38c0d22562a620c3c14f06d600020c0c1cd032a06c40f5414f8a0a30344be8a9903622a642828c0d0d2a19bc3709149182d048e0bd80fb029218ac091414981f60a62081ca9912fa06c420a8103029216b4002844d0a162354a0e8b8682072a640d884cd1832404c87b929f0a5614a446a8a151776028416f8103086e053a081c2df0142040c0a7cc05240215bc90f414992fa142c5c3833b07d203ec22088d481ef250c979820f1d0d031e19684f680cb047c0744033823e059c06380650c2218f40c084ab006604bc07440338292059c06380650c2218f40c0871700660c4c07b820700ca183430b8fa322d211f4130814f1aa23cd4121823f001219f4762414f84660c1c1038d9281ef01e40a48167018e0194308863d030200cc38b8fcf07ce0f8c24a80f7040e022c6bb8f031cae155489f82551a1d05260b380c700ca184431e81811afe019430686171f461c5c0b380330626081c254814f04c247dc0a48f34829f01e4063803302ce3f3c1f18efe8293090c11f80091d9a066c8654109986a427460f408188224d5a03ec285160500a603e88c70052236c472805f0b0e042446f84bd029223a404088d304da076423e85250e5a35ac79686cd0ace119c1679122810300a446d810911be01f4463847d00720204455805f090643949f38878829300e40a7848308d60e240a4414f80fa09b40a4c03923ae052443c810911be239403e88c70a4a00e404088ab00be022c248918b1e150526084803923ae21e447288df00be1ce46b341098072020410288aa80fb01f4172805f0072020445582890052236c24788e50b0e148c25e937f11a611d43508f8f25e221e40d385ca80fb020445580390bc216a416e855c807300e446688e5010222ac02f82dd00fa21e41448109118e09b42d5848706ca237c86c833d125e053c932813920810426249805f005201f414488e510f2149c04088ab00720e2400285871e720b840068365063501f604088ab007201f4302826d0bd60a0a03ec8df010222ac02f827d00fa1bd4339810903de4e3c9fe410991be01f43759057010222ac01c838900be04241368487245a11ba084c27d05ba124c0508d9d079e041c8f5407d810222ac13e8039071223344729195118e124c0508d9d22e60f3a01cc10903de00e446688e500be03f40a488df1a0a06c438286e91992471c03e88ba8293020445585eb0052236c47282830c0a234c46389ad0a0e22ea084c081115600e408481a704e5042601c8029000a05244728605118e1494084414991ca237c2918029000a0426844805e807321e402f82ed00be239443c8527005200d6002908880530a1421781d101f2237c04088ab091a00e446388e5119a0cf4014808b1e1604e408488d3006a1b0478e4109810222ac01c81d12456332c92993068053074401c922b06be237c46388cd067a03e40408149094e017c14f8a9f276e3a9c0848e051b92383401481b1030d0a7e463847f11ca1494469826d171600d20e8c8e511be0204455848d05ba00e4463809502b2022c09c81d101b2233423f834511a609b414f4345810222ac01c814919964c1c9298025286d0a7e292833d192e3c720e8c08111560b7424681590272239446f8039118e017c4978878807301e40a480811156239402f87550b9621e414f88df0072074214fc8e5010222ac0a485cb10f2149c16e85ed0b161734886857911a6358c27188cd066204aa0e8c05f010222ac0a485cb10f2239486c829f0e7219bc3348289053a415c22986a505a5052604088ab02920d1407c81d1014202520e8c1a700be33740e8434591ca0a1446f84bd0a46))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa416f90f300462d74050884304620ed40d38034864b0004040818c85e706c41d3414f829e03dc2d38bec829f03dc5f682f309fe2b944b480f717da053c5f442f381ee2fb422082f321820d3a179c8cb014605ec4b48a8505e628041aa937285e7232c051817b12d203dc5f682df05e60634046806323f50bce07b850b17d90a5615a80bc81ef03dc05e427f834e0d8a0e5c843039509d61928b5283970b7ca1f8c86812f0bdc16f809681ef044c07b419ba0ce1a5207bc5a30e3a03dc002819b056a072c00285810d5638fc94f82750386148c43b427590ea149c46e41cba50a4c220cdc2f705be32dc04bc335193a3f2c13f809728ce06aa07bc0bd0b461c7407b82f729ba3274142848d0b520b7c0d5919b20a6087c0608cc1012e431a07bd09d0b024f6c81181cb0ff21aaa072c34114a902f60168010809b250c07b8e091c3900b602682f5005901360168907005a0ad401680511fee013409792c2809b166c164802d00a23fdc961402d8bc226440268ae7005a01ac860819a80d70b747b480991dc10136035804d04ea094c07290c1017901362f08f6f009a43c205ec2f3017a3f6c970855684eb00b4a6590df105901ae71980e500d602cc2b191ce845b089c12940ff85ba103478540e585ba414a035c2750aae025c07282dd0bc20c74016859b045a03fc098806b04a6223c0af427ba2fa0d8a116c2dd0bc23792026d02f04e900b601681391a5900b6026802d0bc2175c909848704f63f54116427b87da11aa116c48705c2155c64a80f91935013601690c1004208b42f087bb009a43cc2eb92130aae09ec569404da18200841168a410b26427419f8a7708fa3dcc7ac402da13a08b48608021005a27dca2e8d2d0272434458092130a5e43741f6835f073a546c14a94bb15ca00146dc402da18208b4a2e839721e6397c05a85e10b5227847b08099220a00b4026843f19850d7e60d8a17183a47f47f54283a18253d204ec307123200042ee9451000204544b7831f024225ec208809d12c20d7c9ab409d822a0a1400285dd0b0e1814480832d13290226002915a8103131c17a809d09c20a1404080890021020626385dd0c0a141417a809d09c2069c28384f902420454141836514da05dc53e8a8b152e1494040436586ca2f345cf8bf70b8e30521b2c285000a0a1434a90890cd20d7c1b285250cea33b40448adc86cb2ca42928b5e86c71a5419f41bd948e073448c409d8c0a027414281bc86bf25842928994813b141417a82c7050a13e42838363013a0d7c7de90e90c010d8e7a491ab03be46c4a818cf086bf141c282835f05be000424c823086bf027402885070a0a13e4142800907220b7c6b68001012e279c6ca848706be3274207435f9d3250e40f29465137a3c1204ec50706be13e42828051024213140ee82f5058e027400080970bba54042b185d286bf13148ec42f5898e3f5c2d4827d0bd60bd48eb92570a0e485487892e10d363f6c55b4355908a3fba1a7c3631662141400ec01d00222cda00ec34f06be0d8c00e8b30869f0d9459b834f098e0d521a7c365166e2ce41a781a728b6293a1a7c35f01462ce41a78497165a16ac1b28b3706c62cc490a8050869f0d9459b8b39069e47bc7ca43658a0a2cc41b1cb350a46160c1af8005069e2ccc49a8a4f1e9a49521afc935050a2cc41af81b1149d0d7e21c8b370b461c7437682851662452459a43559662272c295834f1666500449a434f949e13e459884ff166e168c38e866b0d2a06c449a434d85be02321a2c58729390cb625f816a86370bdc6434313850a177400e9450822b0a1400e91c50bba10d418985d7022a1cf2189d50102350bd617985490c7d01062bd80411a010bc61788b3715162fdc2a2896e85e32a2c1038bf70a4e24ac17a86810d063db437b831305e22ba499b896e862718fc2ea852f282a048217aca8b0512204492b80af193a012a03cc07918d50bb603c865285cb01e42a142cf80f2309a155c0791e19000e03c8002854b01e4881418580f2061214fc07914850a6e03c8552853301e46e3426d80f217c212ac0790c4d092603c8624847f01e485c422380f21aa2107c079205907f603c909483f701e432341eb80f2199a0b0c0791fa5052e0fd81eb099a06340b0820f14de05dc7c8858f0e3a0684198924903fa00dc0a541fd83f212f42918ef482c307ec246842f03fa13340c684630e3a29bc530817714d2515c298816114bd083e0fd81fd83620c7a0fdc1fb044600dc10741fb844607f401b81fa844713340c6822314de163c81081768447516c266818d16f603ec8a2420f899a0634815846283fb008c4cf41fb882614aca2c41eb834e47fc376866b0d2a0d020edc023089d0766142850c83a3088c7ae4195867a06c4294829b0ada15bc26c920b077901a666a806882974b7406fc3391f9902b626681950382416c0a585c5015a065405b91571fe6063c04285db0b4e109406f8326829702b40ca84cd03a229444d281c120b6052c48741d1832a416c0e881d90a5631520ecc19503b2110443941d98b4e17140ca80ad139a416c26681c1010a0d844fe84451cc605ec50541d189fe2a4c0568195099a2cfc50781b5038225dc0a5c265238502b605682f5191e15440a540ada18202b464e81d0815b169c05980ad29990746a5680b508c9065686b8194838b) (q (ReplayFast.packedGroup 6 0x43ba030c21f1b2602dc0c78d0900c210fc03480b7031e04d43074069809636041288c5a80c3162c0e085bd0b120b3413b8cdb03ae01e4017401b8036162c2c483870a19006e03481cd0036162410f85bd0b16070413b82cd04b200bc0eb806101c6336c03cc17b23c645f2030c5771b5e0aec008401b843e162c2c482810382006c016925704b2021c5848cf6803716240e6858b043e070413c806904be16f42df858d03c601840148259189a33cc67f805306223344681811f022e04641218cab00764edc00d8d0706a63444592829f19f5018610f80690b12162c0e0825f15ce0e940308c4d19e633ec67f80530aa2143406883111a2a0dac6688d03048a0592030c21f00d207340f1858b0b1a072403080790dfe4a0a03cc061039a01a403c821f0b1601a42c480d519a6156c28684371a622bac69a40d5843e162c017858f15ce07949a68215287623aa03cc58b043e2b9c1d2858900f1018610f858b15ce0e942c4806900c201e66288c5b00aa0c442ad85510a1a312462f8c6d18ea0dac06a9189048601e2030c21f0b160734017858d0202163c57383a500d2014c15c831102320b0c031806103ca156c2a88d2319a634e4698824702cb059403c42c38b16087c573876d12263dac91090f312e90ae62c585770576002417081e51f6a35dc275898883c716242c581c10b1a0b2462d8cff001209640f0802f03ca00844b490611225077e1288d80839b162c2c48c4080d33d0c12581df043e163403480f70aa2052e2c582b1057233fc6c48d6f1b0a17240e44069843e162c2c48259056233fa025c04b0872052c03440bf892e02fa049c2e7092e16bc795912307aa1a1c2b482c505a501a6049806907821104025406980d207345c08b7526e229a20e6c04b0a0a0e4c00280690096073427f8a68839b012c03485890bc613fc88693f505be27920c6c5a7027504362c2849706a9024e27f804a80d30d940f1818d09ca012c16f80690a0a0e4c18f8093039a14c408681772636507c145c493091107360f180690126012c2828393063e0d942ca818d039a06c4836859f1631024e049804a839b012c28284e7072605dc291828b199e0732145c04b0a0a139c15f81cd882e3eaa034c1e305be139418f806905160b0c0e6845b009614149ce8393283e0d22161c325031a0c52145ca3702ee0b0c1b2831f0516292a161c4e503c60b7c034831f06ca012c2c485e7068e0b0c0bb8a3714c6073422d89e11e661bf49148a5e85870c7c192818d05860c56565906d07310b0e2c3804b0b12179c1a384e503c60b7c034831f031a0734161845b078227847998315271a1414a0f431586ca2ddc5b2922916e10b0e02585e705be13941618315063d0d9602583df064a29bc2c38ba1031a148c35186e124aa0c7a1aac4111cb9078e18f81e307260d544cf818d09150d56025831f08660d521afc2dd13c2124432b861e86ab012c282804b031a0e4c0e081b107ea277499385a71c5a03ec22083c083c71414025418d83c606341928355010a11dc06c8b7a86ab11cc02585ab04d60b7c65f43258cc6012a0c6c325031a0ad41aa432583c627ac1928a6e86ab078c02583550cc62b3a1aac31f03c616b40258663009629bc1a483de83c70d941af835508e6012c4cf8a3703c648f42d583eb1e2a53bc224922e83c70d7c18f804b149614141c98417072a16542d68dc51fc6444c3a081e30dde37d21b2c04b0a0a0e4c25d82eb06be0c7c1ca860686bf012c282839305120c7c2d69255036244621aac325009614141c9831f23661bac36f804b0a0a0e4c5b18176864b012c282839328f20c7a0e3c47f07ed052e219804b8096071c1d584cd02962072179c2890d3d071e0e38393064a012c1c980bd0001071e02585810b461c7c1aa81c70d424ca42918b8d02ee168c38e86c30cd6028416f835f16ee363c179921e838f001402581c3099a0d94a4a937f038d0d96002804b06bf008c40e43558096168c38e84cd0b02507c3558005292200dc8698b6a85e7106c1f841db8822125c8669184838f0e4c0c6804b0efe267c4f589c70377163c172417d85ce29220a5c393029610ec1e0407b885e03da025c07b13d2012c040817c8097012c03d808113d1012e536804b170a0e4c0dd8b8f08ea2f1403d89e9031a2e8c0dd82df14da124c2448b1b0bd609f48b881da83770634536807b13d2071c58d84b10376085c5b741bb831a12c458d839314da01ec4f4804b170a11e40dd41c780f627a413e85e9072629b40258b85038e01f45b7847905e5071e03d89e915a6420a03dca6d0b0e012c5c2807b0bd6071c0be8285171e11d400084f902420cb45cf41c7838e0c9615a8000838f29b40258b85072614ac0da908908ee11d45bc842f171d01ee5368b1b00f606340e3407b80f62c6c53682b5038f12c40ce831e80f729b4144858700962e140be94b3050a2e3c23a8f39173d012e536832513d20d541c981b50a5606345d186950cd61a34844804b000a4dfc03d404b864a27a41aa8393036a1a54335868d0cd2415c144818d1746012c03dc07b074d012e19289e90fd22d740e3804b173d0d5619289e90b0e0a1400084f90bba04540908b9f000a0cb2192ca6d064a2dbc2d5848705be279c1aa83930a520bce179908886ab2dbc86d847d0ea62e3a192c32502fa29b45cf83930a46) (ReplayFast.packedGroup 6 0x19fc150858f0a564cac0e184471526017c55d9351187e51ac7cd8539251205e4397816704c2065a0efc5c5267e068c01c85a3039b1c7433580c7141a2cf454893730d2a0a2408841af891205da0d1c0390b461c9c348871b1e321c8c378871d0cfe19ac150858f03464d4461f946b1f36034c0b3825f04760f9c0cb81ef27fa069c34a81768347031c5a0419785ce3b7416b856d051e0a3409f86350c661afc0fd82490a7a015c2784085942200e42d1871d0dda28345a28331097a19ac2e280f7010a42f44f7932f2121063e4f781af12b1054e0638039069e515c58f40c78072031c0a984e5031e13340cb8afd01b5065e0638153097600e401681030b1e094c60992a882a7068c01c80c70b461c74376815304a6069c8a48c0f176e00dc7838bd882a7065c01c80c70b461c740fc86ed005a040c2c783a902a625e20d1c1970072031c2d1871d03f21bb401681030b1e2a4c01b8a8128ae29cc1d48176832f00e4063818f805a033c0814153a0ea05da067c5a30e3a1bb4266905b2292033c1a040c7807200b499f8039005a040c16e80c7091a054c7c8871d1c660b841a58a9082a728344ba8039005a040c7c8871d0cd64dcc54840c7952225d401c802d0206031c1cf8a0c818f00e40168103018b00e46048f911f32516c38e80f9034e19fc0628bb325fa149496b40459f221c7433f8f9926da421201cca97008a302c0a98a9700722ee40228c0b0a52031c844418386720592063c039018e0364a0d40c78072506c98b80c702cb110c02540c7952e01146058a13036a00e45dc80878a523d8a022c08105824cfc0228b43040a2f6c2c285eb142600e41429317010e2a5a022c04502060ad40b2403980721714063933f1815031e00184cd0926060c16e85eb0b86063c50980a101b609f47fe840307fa2b4c9e9800d032e031c286418f982a52bc54b418380722d0c17381831426085c54b4183952e00e45a182e7033a25ea01cc03902062a5c14485dd022a475c6058a13036a1a5433786690dee415c1868c148073000c0818a97010a16a45ed818f0072060c2ef8f3314260a1491d8c0a831f10ec0c1c0050006040c54b84931eca51dc16e8a1305122d0c0b282b5181605b6295907c82cb2a5c1448a1315ea0b8c648897a8297411402541298676012a088c7270d221c7433f9463187e08bc76e40e38a0a2cf2070c50515dd035e03181ec81ab142c02540d1a04a4702067ca112656302205cc9a503862a42054c5ad07b64bea043c32d182901e619e938b077901ce0d8836080d3141446740618a0a2a4201fc1af207900c695f8bc922922f3a012cdd7256a14ac4f7401b9836070c50c40038006006c0708385000643a4039803f22d9006e012801b0b6e157a012c031000643a4001802500c204c48b64061800616f42df858d034500960128031870e000a012c54f1aee3604025802506da35ca012c0030b7a162c2c6804306ae0d7419490e90799000e0348025000616f42c585bf0b1216340188357078e101489a815e8063000c012806900c200c403c80870152012c1b78ce48153012c1b7858b0b1a1014054854f136e059c02584a706de014c6da823b07ce0bb2054c01b1abd021e03480250b1216346f040798b1216346f084a719c2059c00d8d5b019e014c6cf854f07c6369c11d82550dba33840b385bd0b7e04bc25185c9024e3632030c0690096009401880030b1616242c68de100c236c2034c38100050096001838119b6361401880030b1616340258025080a0d5c6b9836f1aed009602581670036354c06780530b7a162c2df85b70b1216340c18129022202e42408d7706de35cc1ab83bf074a0094a6f8d7b22d208cc6e5861480c30dbc20283571b4500c663880030b12163432180310702113a018cc6707c6015c00d8c570b1616242c68409080a0d5c6248c6302ce0c842a78c75055640a44f883688007000c62d800318ce015c6368c7107b201a42c4812f0062318c6e1902905920abc15880d718bd00c609785bd0b6e16242c6837b01a1000e00d85b70abe162c2c4858d00a6359403080d500060dac1b8837300f20d5c56883a503be36c46af844f071a0f642538d91010e0fe2001c04b00360dec0018d771ae6354c1908031259607a40f38cff01520022001c01b0b120b2415782b101c6367c6ad8da31b1a349c1eb823902da079c00140e3803600c40718db11abe364469583d902da08e40f3829a81c700c4029801b07ae370c19090292596038c06b8d6903ce34d2071c01b1a46079c6ab40d7803605b414c820f0472346a06ac01b1aca16246df8d811b5a0f8c06a804b06f60b246d082af056231946cb8d3120520a6206ac5bd0b6e16242c6836b01a312dc2274061887e04bc03040b7887e012a043c6b504720a9203ccd9f1b420dc463140698036359406b8c5680c3077c02540259ae60f1c646401b803615d4012855109ed009601280610b160ac4034845d19fd01a60128061003613d48da81a704fa052a012c061003615d410f8281016a495c28085510ab601a427b80610622012c2c581c10b1a42646628017004a0d7410c8a6b03c20bac0e4406980361404025855b0aa215d46c084f71aee33141b88c5a80c3018410f94530b120b1c2c5858d038233fc12c81d703c203dca1081c905d235ba030d4530aee1624030824d0496))) (q (ReplayFast.packedGroup 6 0xb4039871d0cfe123469e81588153000c1ee4085885e0084016937f007e0214583930527de4eba042c021007200fc9bf800b005a01cc38e871f0b0202146378087144e149c6194087892e20e2042c66b235a19fc6108a171f061cec41c821108aa4b5a039cf9118f5018621a800300c2124c78882dd007e00e4010802d038217ac2e1910d1382187c005813b020207840e4841108ee3e4474493af0e3a4074367813908d2144c304406195ce00fe01c8021005a00fc58385a30e3a19ac030882d01f24242030c59306b6094a01fc03f00c203643274061886a000c0258039007e3e4438d8f190e3a1b0c03080210bd600941a38bbd00ce01a69c2800a80c302840308f11272101862cd82c9199d00fe01f8f910e3a0e6c24682db0072018407c8cdf045a530c170834a80c300fc7cc8038807f008401680031866123416d90e1233638cc00580ff0fc24d3415183bb179100e60108a41007200b45548f910e3a19fc01f89a9249a05da01fc0030bd600b40108aa91f221c7c52082db04fa2bcc005803f1ae2420a01fc58114ee3dcc3a24039805a2aa47c8871b1e321c7433f833f005a2aa40bb8025249a26a2012c00305ba17ac13e8401221a002e00585050016110401f8039167a00e401f8937007200fc45180850096018c0128ab9001629440c084ff167d00fe01f8085009602a40058433000a0184012850500d22f540708a91066e0a1c9494069810a002c219803f074a14141ab804b067201a40e0905b0b4e3a42034c5ef00150186005844100c2002c21988c880c300fc23f807300c201a4159407380160094220889680c3002c2828069007e0214025805f034a233a007c00f009500fe067800b088200fc042800b05ba124c88a8657031900fe5d2800b0a0a2ecc0428a7300961104460807312b100960058505010e002c042803f00c2012c88a8025152229cc48787c30de61a9c0678a8108720c3c1d78366804b002c042803f00c244540258289004a2ecc0678bd517520cdc9498441119d00960058085007e018488a82bf009600944ac852906724c0c0d388f704e609bc0e8923c804b002c042803f00c2021c88a85e7009606c434a866f0dc21f0c40493cb004a0cec7bd8ba4810f002c042803f00c20b749ce800b0172021402584ff180e2a4c4bb8bb50362021a030c2bf0bce0b741f580ab1f820c5a01fc039010a2944025800b126e01a445180cf069e01cc07140398072002c01f8060815b001420f403f8006002c056810300720c1c48780d5089a142c06e804b00c60b9c01f89a505be466c0468177074613fc33d9487021500fe01f864d1575035601c890f001602b4081817701aa269482d823481ab00e40bb800b0a1603640258a81000a1c4a01cc03900d3110400540398072002c27f8069024606d400580cf19ba04fc1b080d4827f2f5c8d989648113105407d8088824701a400580a9027e036401c81230146142c025807312e5048e09f80d902a601a40bd81230362093a0a9c06902f6048c1d88964827f04fc5068069001610f4219804b030e27f209fc4cd0071048e0058103015a00e2067c433001501a60058069019e21cc173819d01d1033e10382df0246033c14588c0819f21cc1d288d101b2033a091c0690015033e460800b019e01a608180ad00d1033e464847f0a4a031e16f80c585ce039a01cc039015310e40054039807202a405c80c5001625d450680d9088200145ea8123119d031606a800a8173141400540a9941602045fe40858a16002a01cc00b0a0a25d42a28c08801700e4005810301ee045404285a30e3a07e433f91d7141a2a4405485dd181207d429384bf189e41ec28d4085801600e408180f723ae0454042842f017102160058039020603dc8eb811508260212054c00b020600e407b91d7015200dc5078413152502a60058103007203dc8eb8115018e2a4459e8a0d180e168c2ea871d0e4e0b84335867f0d22273c185400b8072031c0088039015203140e1800b0b461c743768b450662452410381f904ba52d41c483ad1972063a062c5c5098e02a400581f50072031c59e920d152102a606780a905be00e42d1871d0cfe19ac063813f0d2a42440d380f9105a014459e80c5091a05f209fc0cf0152002c01c80c715222944302828514e60be4292930c819f02a416f800b0072168c38e81f90dda163c06383a9019e04fc5398a5128664654a3d804b1502110c17c413f801600e42d1871d0dda2d141988523097a19fc335871b0b1e4b5c686847302fa054a067c00b0a46033c01c858f0b461c740fc86ed01520ea40639309027e07cc22392fe827f00e4984847301520b7c00585a30e4e1a4438d8f190e3a19fc3359351187e51ac7cd930d02fa059c11d80d30a6a1ec416740cf81520b7c01c85a30e3a19fc33580c700be228c1f0817c8153031c4e6800b00721714a358531141e033c98684fd0151033e01c8a0b050a033c506400b8072168c39386910e363c6439186f10e3a19fc150858f018e068c0e689cd0f0a4d4461f946b1f36059c11d80d307ce065c11f905d1ffe002c0c8813f0e29073601c85a30346171499f81cd03be1c740e1932b14ba4d3418041df83be068c063803903c627349958a5083c700e40ef81a30b1e078c3c282e51349078e01c81df006e168c39386910e363c6439186f10e3a) (q (ReplayFast.packedGroup 6 0x7c8118d3703860cc45a287968073133440e803923fe19ac089852303364a12091c09926c1044e9ed81c301ee00dc376805706624b1419a410d89220634a188b5d02a20d4a02bcb45145100e62d1871f23fe19ac266859b0b0227dc01c8aab0e8a002c84e8057028900e626689f701ee00dc01c90d3134210bc0e14109a61a0832083c10901fd033e33584cd0b020a2434a912b0222320c06790d3006e28b2067cc83019e1aaa03fc10900fe10d401b805f0226041c4ce8a4d021a295a089ca7f13622abc086c183263d041e08384430b1e012c19c81a0820f26843d38a7905ce3e74944931f04e24d4407f81411f6a06dc0d4817502f210241f385310a76012c088823f06660a3c136407f821201fc5268a7f05ce041c485407f9bba01fc1a79009067a012c928850114ad01fe086807f0d1d043608693af08fe268a086c5a3275e1c7438d847f0dda3c643d68f9b187e51ac9a880ff07ce099c1308167081207f402586bf0f8650cc29e41098a5214ac9a689a0820f3e44393869126de268207fd3af08e6478a06ec529244d033e4fd847f141102de00585a30e3e16043a2930917520c0423b90f712ad015e84e820d01f2015c07b85a328621c7419886ed0cd619fc34a80b7142e3074a629084816f06d45a28a1a80af08344188c29143a04cc024405585ba16c42d485ab0b66002c02b827d1b3a08a402a917106320c743f08cf505460564098870080ab015c16e827d0462029402b82dd04fa08a485a85b1040e0c1c317813b0c42015411b905f123e0c6482885330c62058202bc5b305ba033c2d88057023a16cc2d585a905ba0c1c8b883190fc23f0c07f80a1044a0a8c05b861d123e18bc310865f0ca2414484080551b96051a05bc0570b660b742d89171198210fc4e0405780ae074c2d985ab0b620b7418c80a501fd015e09d85ab05ba0c1c17a80b70746003406e80570096041c93187c10cb5041e06e82dd0b66041c674815e81bb16cc16e80cf844e064c0ad40578c92015c2d582070c5e08e480280cf05460f4c27481ea819f16cc2d584310142426c91883ca816f16cc16e812680d710dc246806b05ba195c05b827d024e530a05bc48d0276033a035c5ed091a0b74226844708960bd41cd806b1d42008415e8f5705de08b406e406b85ea112c223839b06ae042c25090e90c890126024810916aa048c0c4404980d62a9c1448049016e00a2035caa702122d5405493112742058a024c11300d630d458282eb0b2e307c55382890b0e04245aa80a9086a002c0248bed021a137c39f867f189e14546184109954e01ac08483071bf230d40dc8148821301ac1838df90b0e0424005848d0356078423b8152835701ac1838df9039a01ac1838df902930824512406b829201ac0148aa7051202de084800b2016079a035c43517da042400585dd0876307c0358bc718622c0c79d89ad0df6012c37b85010ba614bc570406b80d62a9c5aa8c3128ee02da0a4cc3100d62a9c5aa80b783f62892035c3070b8a20fc64e9257016202bc084806b016e072c7ed81aa8213121c0548b5516562a9c102820f178e042461a8df903c6078406c847f17d904261078bc7040a2d740548b55154e2cac243883f0b8a42742368109027211f4144814904223de417080f90bae17642dc8562841f08140548b55154e2cac243820f0b8a42742368109027217f4108c1e11aba00140bd92ec841f2a9c0548b55186a37e410b8a2501522d5455382e704130a24648898c840b4e840548b550b560b7c0c085dd186a042c0dc41fb8a8a26320f0c2891e6a42240f085af20ae19cc1698a4904120b7c51241f385ba07b62f58084834b17ac0d24123860e07b45828aa7050e0b7424681231c6630d41708597069619dc15341ed96aa17b40f981a503d907ce5aa8189944a04fc6188c53154e06240e0898d05fe33e412f8fdf298507b61cd8f3b0bda0e6c24680cf199e09f425082bd2932029432841e781b22fb20f1cb550292307c5128bc727462c340f1842f17da4fa41018f350d0e2a9c477908883c7307c5e3847f02a710bc5f64149a7462f1c23e8aa70312422205bcb5505ba30d40a98c1f0bc230c45e384c903222fb40a4800b11be26b405b41b985ce0b7c06c800503722a9c58180e683730b9c0dc41e18b0e1cb20a4cbed03c22d540f18c3516aa05ec23d94630d1a052455341e397da17743db8aa683c30b740f08493094e2fb423d93e9031a17ac0c08c352742002c9f2870683c32fb423d93a31dca2a9a0efc41108f60dd20e8c5ab0215073610b807c8373085c55341a585be06020d1c487085205520cfcb0f05d630ea0ccc131084504f634a9091034e0bea001c0030279065e001819e8323000c1a3418f800643820c6c0031ec9061e0018af28303000c886415380060de209fc0031ecd048e0018f548217000c8cd410380064a3a080c003079103ce0018e2081c7000c79940e180060caa06ec0032099035600180f2819f000c7a940b9800606e2055c00311f9021e0018198810b000c2e14067800615fa030cc6f04f5006600b8019099500fe242800a807327d42098a78804300440258039007e01840428021005a019c58388e120c22fba033c02105ba019c46588752a56230c249804511b9019e2c780210152002c9108ae5229a03e4055808700cd02ae0108ae505ba) (ReplayFast.packedGroup 6 0xb400d8c211f221c7438d87270cfe3c64348809104a6020c5a38005006e0cfa048c01b01423674137825f2919020e016801b1842163c22c8f58802301fc01681a70022168c38e866b00a200b403f81a7002200942d1871d0dda0b7c2c080830016121c7e38431000a1aac01880a10806027c8638b2120d500c600d8f7328b600c2041c5a30e3a069c23a866b0dda160435580730d2a4d24072407380362aa45028030804b168c38d8f190e3a19ac00d85eb01b209f40c8917100a2002c2008aa917de54bc47040118022036400281a7003601cc38e871b0dda3c646db80550bd6038c018802508b101fe016801f0b0201fc00280910b461c7404186aa812301fc002802d15ce17ac0c8800b0b464c2438e8725250a38fc33586c30d9e1b9c34a827b03b6072203fc491003600b400f85810b461c7438d871f0cd63c6413d807f0bd60b74218937f03da002c637928526e642445138a2301f210047d4916f1cf23ef4288862280ff168c38e866b04f600b400f807f01074a1494d85a30e3a19fc335801b26e60a245138a2301223b7203fc01b005a007c03f8a5516ae075ca2d407f80364c346198a2700f71514554404588fa4bac9868b22805b03dc2d1871d0cd600b414a91d700f609ea016c0f723ae168c38e866b003e0a54016928526e60a5400f802d250a03dc02280bd0036419407c9125010602a4059807f1e5102a600d878f0669020e3c78123066901fe07b84310b461c7433f859b00fe0b84a40407fa11a04e40d1402d81ee011405e82f70bba00b42d1871d03f21c7c00d858118de1aac005882b16ba43cc086835101820d0c87f809926c252ec1c484b900fe288c28c852f233e176203fc5a30e3a07e42d08d5902ed01162d1871d0cd6006c2c089f70d5611f44da89f2803f0114253801b010601fc00f80f7000a25a44c7900d1f2203e438e87250d861b3c37380a90926032c0ed88fb001651bc2d581f3127502a603f801b003e03dc4c78083008a516c0d384a7000a4ebc7c8828912ba094c29281111275007e041801b00fe0114054898f003e257423e80cf25ae47fa067d1d70ec5007e03f801b010601142c085a3140a1c7438f88fb0cfe262c293908518de04e400f40a9803601fc022859b015210d401180fd11f651ec49d80cf08ea03469bf800a819f006c03f825d131502a603f8431004101fe03f859b0191020e2cd80830152032608a933e8153006c48940838036244c03fc0f72285014634a8168808b01fc00d80510152244c022893b00361db42d1871d0cfe262c04182df11f60a240fa8edd27b6263a041c01b1316168c38f85810106257429286a10e8a11fc00589690b561d4a041c5e9091a006c202818d0106263a022c01b0152244c028848d005a0b74035898f11f601144c540a9850a014603f85a30e3a19ac00d816912fe02a449c80c911f201441b1828901a203dc002898704ba0442028c01b12fe168c38e866b04fe0142064c01b010225fa054c02d0036131c4bf407f802200b4054807f067e23e4493898705120bac69986812186260a03fc2850036166c03f40a98022006c03580c912fd01fe01089131252110c225896920c203f201ec5e90105006e01e80d9003500f640e80a90b461c7436180f700fe166c07f804b019e002c9ea834f01be00f40839349175d041e2d18f5f0e39037e05485a30e3a1b0c07f804b019e002c9ea834f01ee006c03f82df0cfe19ac38f8581091a512c538817d175d033e07f804b00fe168c38e866b099a033c06f912b1e7d033e03f80cf0b461c743768b450b36006c16f818f007a168c38e8f5f1755033e03f80ff0096168c38e86ed1f4246dc07b80ce81ff10dc07b800500fe03fc9d78107202625c47dc8962820f03dc7a740ff80fe03dc2948523019f05dc5e7907512bd02a603f82530bd6006c16d85a30e3a19ac03f84cd034e02a4067852901fe061c05b40ff8b461c7433581a70152033c2cd8aab0079033e03f869514e102a60d3801b00fe168c38e80a90096033c19e944d01ee29fc2f5827d05b6168c38d8f19030201ac005840102d1033e376912d09ae136c25d8529284902a603f8253034e168c38e86ed00fe0d04896833b0dda4524a8a912c80ff006c502807e8107168c3938691187e4b4ca35407f8b461c740fc86ed003605dc1a08523097a266a00dc01b0b461c74335819b02ed01860c8800a803701fc00585a30e3a148c335871f099a1604030801b0b461c743769149034e094c202930680ff02a400d4057871200e6235800a806f15847cd813908aa007e705800a803713348ff866b0b461c6c00f801b006e015c01c8523250a28c414486952256044201cc01b23fe007c01b85810d56001433586ed00fe00e407f90911462282420e8b4480ff47fc2d1871b003e006c01b80570dda1024202804b00fe2b645a280ce80af16049a289d9133a27541a786ab0b1e0bca01bc1c323fe4c5400f81f90dda01fc0bb8b45066232e41c494b48037166c01b8431003607640e1401b885e006a01cc01f020e26c200dc01f006e168c38f91ff099a006c4ce89b1250a042200dc4cd0b02015c01c800b18de434c00d4057899a148c94d8a310f2a06ea01cc6ed00ae0cc48129430803f168c38f91ff0dda13342c080f7092200e480b800b003e27dc355944b0f564c543c0401f8106)))) (q (q (ReplayFast.packedGroup 6 0x1be40248df500aa05e203dc1210a6205a495680d080db3f5c0ab8e32806f09f42f58e3328aa00dc15782c8806f38cc12d8fd7006e02bc059806c806f1404719844b04fa17aca2a82bd05c20bd4008852f05b6048466c86f9194e1d0c7eb8b6d0a8e00ac6fa816d02f200dc0d2800b0b9e2254054404981ba0bd400882db04fa0124068405585ea4ab40084049892e376a01bc43105ea004402881b10d2a19bc3708036808b100c06d403785ea00442f580d900aa014407181310a524954012c5010241008601280d90042012401b84c7028d00de02480370016011407e802100f6121c16f80eb035e054203ec1d10015012602480258182011407e802100f60b9c02280fd02ee0674012404981ee05dc010807b008a03f41738217022211fc1bf403781ee012403e84770b0a008402280fd00f600dc060872d20ae05dc173908911de3cd201bc02100f6114423b804501fa05dc173804501fa049401b811080fb008403d804901ca03dc23b803d028e02fc0a8404982ee03dc23b804901820a149fa8010809303dc23b85850042011407e807b05ce0b7c24680490e5a16bc82b8673149205da024c02100f6011407e82e700fa085c0bb4011802201220bcc01103790276008809c82eb0044178407d802201f2014c011005104de008813682db00441c84169802208f20b2c01105a1058e008832e824300440904161802209620afc0110525056e008854a82a70044987415180222c0a0a4c0110bfd051e00893a0828b00444d541418022446a09ec011224d04ce00887c8826300445d6412780222b72091c01113f1044e0088a7c822300445e6410980222ca2083c01114b5040e0088a4681ff004454540fd80222d7a07bc01117ed03960088c2881bf004456140dd80222612068c0111331033e0088a068197004450e40c98022275a060c011145d02f60088a32816f004457f40a980222f42050c01117f5027e0088ab4812300444e1408980222582041c011135d01fe008890080f7004461d407380222462037c011128101a6008892c80a300444b74045802201440058045004230ec2f582f504fa01242c1806b00aa3dec0718c2917ee4ccc5e68b03067a05dc1fb886d005245c45874051834a01160088177145e00f402481b5274217ac0228c290322002c23a9088808b004402282dd02ee28bc01e8049036a123434a903b0cde04e4370815901f24d345e680511329011600882dd02ee28bc01e8049036a4e8417086950cde1b8414e899503820114a61825f043a022c04a80f900a23efc0378bcd0c3e040a028c011032a505c0b28bf6808b00440bb8a2f007a01240da8021033e1a547b685eb05c24b3401493a10b0e30a40448c6f01a22fda01ec021098d00de0088585004230a461d800b23ce077a012c01113290086008817710960a240108025056a01240b68097145d0096008803716be05dc14486af004a020401e40258022008401b8b5f02ee0a24024816d145e51dc581837e8043004401b8b5f02ee0a2401080250d5e00f65178c91132900960088025006e2d7c6148177004211f45878537179900de008803710964ea201bc01105ba00dc5fb8045222e2c3c0189347145e2f340bb803d0a8204844ca9373069219c402486c91692141c2438069009501160088177051200a48058283001500f600880370bc218b417091b5161e2fdc0188a2f179a05dc4ca9373035a19bc33486e10cea291409084f901ba012201bc01100624d1c517802518522f3423e817701924f24024403185ba124c0c64025850a0044012934d179900960088177004a28bc02481b50d2a19bc370848d0e8e434420481210f86012a012c5a90215008601285fd00410096008884b27b500860088c2902ee0084008884b004a025c016c011056a4e82012c01102ee0dfc8448a2f056a06d40244021802211cc0028475086a002c014846d02f64e0200fce5f0015006e218850c802300b42638011003601ac573934d0021006e01085a30e3a19fc3358011005a007c00d8025006204f40228aa88063006c01680110042007c01282df0b461c7433f866b091a00c47b9948302fa09d2018c01b005a002c2d1871b1e321c7433f871f0b021aac3a280b716462f2401b8a76804b006c2d187270d221c743358031004a2aec01e8a2313521014217926f17524b5a010c01b003e00b400885ab0216008416e803108a2168c39386910e363c6438e866b094e006c0128c3f28d6518c7cd8abb04c609a41f381670f1a0612018cc33144e01ec5ab4025803627449b98a548043063c008c07f05be00b400d80110042168c38e866b0cfe0094610805102d2069c09e808304a611cc0be8b46804b004401085a30e3a01fc0168091034e0094018826b0b461c7437685810d5601cc022c5a30e3a19fc335801b027a287c52a40318dda160401880450d5502462d1871d00fe00b400d85810122094c022809e81230044010807f05be00b42cd80a121aa124c1378661216a07dc14890ee802301fc016801b002202440548431014220b4249840304de0f4407c83310b461c7436193651662287c5f740a98122004403f802d04a6168c022871d0036160404fc09f16a60ddc591409f8b461c7400d85810d56520c2d1871d0cfe19ac16f801b05ce47b4005848702fa3dca022c01b0b5a0112048c01100fe) (q (ReplayFast.packedGroup 6 0x17419f82e702163294010805f08f22b5c08981ef0aa2426a02fc2e70d561cb47d591e90e7e415c2b485d108be1c5202ec055001600ac08384c71656027c01e82e707a9015601085ab0056041c2638b2b0022027c01e82e7003a1cb48f48fab20ae0e2402a401d840e042c00e800480ab15a402a82d4803711dc00d403d8042149c29285230106044c30280108063004c263402d840e01cc0b08234803b036404140018026000200dc0d901fd004e00d81b3003601ec009850b21d200b428289f7092648bc1e8906b08920ca4267401380f600c4016801b0a1614144fb8493003a05bc2198012803b006c285804b00f6141433c81c100da45f4016801d0bba00f4942802f0f6e10cc71f403d803601ec282802d13ee124c9208031021e0c6c04c8f47266100b6018801b0a16012c282801d21a219e42ee85a9005a00f419f80a31ef611248be827b051219bc370805d142e235c4bf826500c60b6202ec8091432260406b88d8807b00b400d850b0a0a007486886790bba16a401e80e326fa475c239814f0882012c04e931b00be29c402e8a86813b03a41a2890c807b006c01686790a0a00f4219814e807b006c33c803d013a0c2498d409d807a160c00e802d0036142c025809d13461244224805f02f651a403189a1245e47ea04ec01d04ca26ec0bb403d8b06007401682f70036142c02590d1007a243447589150ebe112402f817b28d2242c0b7809d001611d42fe872a813b16a400d939d021a44c419881770712451c6d294b4807b160c00d801d005a142c025803d11ea1d74248844901d205eca3488f302de48bc0e2403d85ee19e42ee803d27ea06d4002847d08ea4c0c0058331202e04344af406d8b4e0c9a016c01b0a16012c2ee86790a0a16a401680e305be391c0058411082a00142c286a1096604ac9ab8f6d0d8a3cfc53b869527261104230402d803a19e420a8005003614142ee8061005a01b43db8441005d01b600d850b009619e400e8505082a001403084b30b0a02744d49281061d00b600d850b009619e400e8505082a001425981c10b0a422404e89a904ca4b948e182e10aa2323a00dd0d10cf20484018807b056a004425d801b082a0014036803100f600b200dc03100f60ad400890d1014e14ac00d80ce814f01ec01882b502c243440908031056a19e400884bb15da006c00240978ce609ea03dc08105be414c04b8030803b01ec05390d1024217742d480ad0102038c8eb801102123b1c00e40ad806201ec053810721a2048406482b5002212ec29580ec814f4304018407b80f6029c1ac8030814f01ec8eb85a90bba038c285804b014e2b7c16f818100160d3c208937d08e6434433c80af14ae29340bf80ac815f02bc8c9911d08822292057c6c70d961b843398695036224f49918932814f01ec8eb834f0bba0b7c0c0800b0a0a29542209371114d01ee28585050cf200c417b90c1014e02cc17081d70382080494d80b510121bac37a86df0cba19cc13d80af133a05dc0fa901b222239fc10d825f055a022c96a84eb00f502be0eb929b10121bd433986f30d9202ba05aca5513a22d4c144849c816700c486080a70a0a1774316852f016629544e8893b04422d4a059c0312182141494d85dd0c5a14bc05381d710121bac36f80b306462672059c0310cf2141486081d7014e4a6c40486f50ce609ec37986c90a1602be02582970ade464c219834e814f1414868893d14ae2d449568b58813b01cc282891281230ce402540698b4e39c2030c33f22fa4222018c061020a00c2030c061006217742d3944280c302d49a1403d836a1a5433786690dee415c144830c806343442ee80311d2a109c3164031806251dc01e4031807a4344090806102f200c40044061a1a2048401084bf00c204540088165028e1352030c58721a2048425f86790bba0014030816b00fd018601e90d102420184048815d006300c41634061a1a2048425f80610a8a088406f852f2425018686881210bba166499b866f0cd21bc433a8f7505c24164839403da1a204842ee806102260224093806902ba0b1c0158123266e19bc33486e10cea46cc522801105c200f482c822080d343448854061a1a219e42ee80690a0e34ec03080690102141c02585dd022a029c8688121015e0cdc04e817902b63ab42708e7a813b01a4040867921a2048404e80dd016e032c2cc82a8813b01a404081150a0e02bc0258021135a027400540af82ea033a04ec069290a0c4a030c0690102141c0258679022a008486885dd034e21bc0ee809d015e02cc0d680cb00c2033a059d0d1024201a40408115034e21bc0ee85070096177405380210cf20cfc0bc815b01fe0fcc75789ad0426517400540af80d2141c0258115004219e42ee80dd00a201864d68060813b020428390d102420b1c0048179015e027403740af835a05740484069a1a204840088b2b0a5202cc0b0802b015e01a40d881031c5e041a034c02b00e601a403782e306fd02ce008852921a2048499080110a52434409084bb0cf21a5419f847d15d902be33c85dd0b523dec002407b9d06383c1058e8a80db05845764055827211c2024c3f30095011694b809e806f06c4037402b80d609f42f5802b025e5152015c0d9089e00840228501024200dc13e9423239e0ffc205806d242600ac17a801105b601ec0d28cd90016) (ReplayFast.packedGroup 6 0x5600082dd003600a4249911508820052014c01b05ba00a401a8001023a141400683570bce333c18e81c123f23a440158dd4806b0004014811d0a0a003400d801305ba179c66781c9063a47e409d8037006a125c8be848d01724c1a01bc0010052006c08e82dd0bce0c748fc813b00e100d61ab8ef91be200ae0318f3e80530004282800d00360d5c16e802500aa03a40148e91199e00ba014c00109fe14142f392a30382180c6f4827d2281009622080008043053419f401b8a16000200ac657027500461c78001801a0002002c03f0015000600a801100020a240028e53005601e43508f6d012e0a5a00ac013002200147298079013e03fc19f86bd0daa1b9c00a8411092e04ac0ef8331095e044a00ac00105ba01ec04981ec80230a14000802b002207040b0801505ba12340f68cad0c3e04d40784011802600040158011267e0702008c001005600840148005006a020c01b805f0022122c012801a806b00d401bc0010056025a01ac029000a01e484440298042000400982850166340409f402180be0004015807300f2058401a800100560584039802b00fe512412f81430041006e07f80790295000601b80010052004c00d8083013e394c03c80050d561a3401e4029800200a40028079014500a603c803700020014009828905be031c02280e702be02040594001806e000407f802900fa033a014c0130002028407f803702820182000ce53000200a49a68112807b2aec0394029802600f2000c0011ca601e40148673050a004410185af08ee01ec0858051269a048a028d197004100a684880fb087600a201bc107069e000403c8051050a004401b847700f6042c04d80c8806f014472980790b5e19cc1428011006e041a028c1071ca601e400285af0ce6017c0088037806e1a52000c00100a203241a78095010a0422028c001020e0d3c1988e5300f2014433786730dee080c2d78109000a32e41428389002252d40104051a6e601ba000c0130002028407f828905ce01f402880ce80fb004c05082e700f20f0c1bf8131000a11e403e40618512014664880508003004c1988e5300f2018404f801b05ce020c000808908fe4b940394089817e044c044840307a2022c009801b0106027c173807326de4fec8494001825200040084061802601e403082df0156001404a80a9010b0cf404240958662181495380948153031405440ab850a004421b812880c301e40558031002204a421b8079000a0182055c47b0147422404bc03102c10216040801080f3017c0088523004101c616e8093010901b605b8dcf014e3c0472b845f1df9015e02b8de9014e3bca02bc04b014637aa016c06b1c6d003606c802d0382003200ecee7015a3ba2006c435085e10cc00e82c90866015c015802d001a0584731802d086600ac0b08011004249148a484ad012e1bd202bc01d08660b2c0168013028a0bf40578e8e801b003402b8433005a10c400e80d9086a0d44009840700e201b46a182cb028a0bf40b08e8e80db004c30f855b00f2143c1d1400d80ae10c400e842f18d242ec00980b509220b740368305201e003405540b580ae10bc21890bb18d2004c00e8303086600b406c843500520b2c0a28e6d04ae3a3a02bc43508660074164805680f304dc00880b5036a0bac04f40579d2e03642198161005b10c42198000803b06fc00e40239dee37bc0568efe803b1244219842f0022007407c8021097a008c0a38057086a00a400980790042020c083802d013d01e6a1e80cb0192481405e40578862007416e802300f2066402b407988620b7421a807905ba195a03cc13b03d9015e0b081c10c3e07b200ec079086610b4198842f003a0044295809b067d00762198013002201e4295842d066210c421a80290046015c1a89125018200747db81b527ce43fc23a807b00ce12e466e84d8803b0cc459580110266027c87f810702f60074a31807b0d1a019c37684b909a503062f5816103820d7a02bc013002214ac59580c1013e044c23e80490d461c84358849700ae0ee2060c0110a56026e0da930280f310cc0118083051210b419880110042054c9ff403d8036020c04f847f007a1a8436286a30dc21cb482b828500f200442468021027a1acc94682d70712026a03cc28500220b9c083801502c201e2044c05f011102fe02f80108113124c00881490926024c2398013011202fc1c58020817f123400980110b0611cc39686cd092202fc07f809f213e0cfa05fc4730022004c84481610362057c1bf806e8113022408980b3211102de05b8f04813704e404d40958252004202ac055117d01ae6e680ad1c71005624680f905ba0564035809523c6062c85f8015017e02e465a800c817f12348f180f9012a01ac0c58015217e0b740ac94c302e2027401c40b79e12117c72d40b582c602f2059c0110362006c0b040af81b20582025c36d009502b61b7804a814f0dc402540a386e6012a031c063009502762288fa4801711b4005409b88de002a04cc4710015024e243800a80f716ac00540798a5201e202ec11f00b901b600983b280bf004c99f405d80a6026a02ac4cd115d0076173803d08ea448c2b380928037015401081690242006c01e84c716561a8c37084c70022036407f85011f42012a00dc01d0b56006c00540558056041c2638b2b0022027c01e80550016))) (q (ReplayFast.packedGroup 5 0x164012801b001a007c7819165001639c401f8ef31e7e00cc00e93b700ca00b2019c01b00a2059c0668059004a0034019806b278e001c02983a501c6023c30a8223046609040ff8ec8807f39c4012801b001a4bd41ab83c71c7200cc712400b8002045c7808059004a006c006800a803f000408b8f0100b2009400d800d0a9e002e007800b25ea47d48528e391c4a00cc738400b8002045c02c801b001a003c1ab81190015007671180ad1c49004e6f481e91da9002e03d809d092600e2002c04703820b7c9da40018036009401b8031002636ac0058001027600d4079854f0ab6002400f811b02e642ec0028057007e4bd400e4057806e004c034403f800236ac009805c803f002c2ad8001027600dc0798035001a00c400980ef235e2b44735802d008a03a401f811f0042474c00f400b8002008c6d5803100ae00ec01180571582055400587c100d90076037801c80bb01bc01f8ef11dde379c72a8e351cda125c24d824500b901ee036809880f300940744073934203ec4f6401d803a379a034c00903e201a400480c3017613ac883407188423b5a00ac01504ad010600a8040800304b4000406f802a45fa034c015157d017e2d3800080a31694000404f85be5392011c0010a1600042208022808730f40218ad123ea0754835402380460df40008023001a017c6c1805100d22cec074804f01c60d5c349938309f60fec1158008809f0004028804f1d2e1414017406980460004006805f1b0601442d280691d2e01bc16f80e306ae4e0c27d80e929ca192a037c0010a0a014401740698d26138441691f51f15008e0068ef7004600040289101187a141402a405f9b06017c211800e80bf50a497a84dd01a9014673a801b00a237bc08f8e3b0076003a028c001087a000408e80a51c5239d46c1842308324a8c03b91f91c763bdc74b80b11db6300c096861905423bfc784902920c60c841f18369039e13940cb8008808b00042d3806923f602b4737403f808a0004028803f130e11ec282850b131e04a402f812b10f601ec9be81c880c3366c00040518002124c0498963082235d4282898e807f00042858031131e018448d803f12e210d402880e8807f000401f844d01d100fe018898f00c2258c01f891a80c30004282891b131e018421d80e880c3017c037800d12e203ec030807b08ee3f22037c987001a480c4b840618002179407193c505120a5c33786e1001a25c498188090252140c4c9405f8a46265a028c963007e01160068970807f024429481c6802b00042d38014807b10642fa8e371c76012c71c403789fe000201ac439000100ae7498e91015a3752014c0f50139) (q (ReplayFast.packedGroup 4 0x704020916b1bd637a400782df0a9e156c6f98de31ba20f94069823b1be2000c0b38f4904aa327c004400b800e00c400280250036002c006802f1baa3a4c74885f50096008a006c031004a006c00682df011a04ec6f4800f00c201542ad81010b81002e0038031000a006c006800b002237a40078dd51e7e156c7358dd11e924ff400a4011804a006c1a680250bea008c00d800d084600f4010804900ee02c403a801723f2440403981ff0099002e0038031000a009400d800d001617d48808042801700c400d813b001e37542ad8dd1002a0b7c0808600800f000408b8031000a009400d800d06fa50a41ab8c451baa001c00580151ba1002e0068031003620b41ab4007905a00ba002c0250036003402c800b00c6001401180a70062003c62291f51d260794017804f00110016000800b022e001c012800d0062156c0088db315b63f740438005004d00460038059003600340008e6b00e20adc0568067002200640704011802600aa005c0250036002c02d80e880170164012801b001a000400580ad014e008c03c801d023e004401681171b664edc74880310ab6180400a40118036003400883c7077e0f140008119007600e40148154803b016400d800d0002011400883bf078a39cc08c8e770072117c0148e42801700c400081171e02) (ReplayFast.packedGroup 0 0x17c01a8037000e00040188005004a006c00581a72546)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40453 : (runProg 6 (evenMask 217) (s40453,get4 s40453 0) p40453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u75 Z2219 75) 107) 108)
  have u111 := (R u108 (R u107 (R u75 Z2222 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2224 75) 107) 108)
  have u123 := (R u108 (R u107 (R u75 Z2225 75) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s40453 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4559,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5271,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 Z2064 120),(R Z5819 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3333,(R Z6929 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4787 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1228 120),(R Z5374 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 Z2377 126),Z6048,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3593,Z7504,Z3593,Z3593⟩⟩,⟨⟨(R u78 Z473 78),(R Z5071 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1603 u93 93),Z5494,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6364 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3801,(R (R (R Z7751 u28 28) u99 99) u111 111),Z3801,Z3801⟩⟩,⟨⟨(R Z780 u14 14),(R Z5173 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5682,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6550 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4636 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,Z5298,Z1104,Z1104⟩,⟨(R Z2159 u44 44),Z5842,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3385,(R Z6992 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z293 78),Z4826,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1341,(R Z5401 u90 90),Z1341,Z1341⟩,⟨Z2425,(R Z6092 u111 111),Z2425,Z2425⟩,⟨Z3649,(R Z7546 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R Z5091 u84 84),(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨(R u1 Z1663 1),Z5601,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2745 u61 61),(R Z6412 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3861⟩,⟨⟨(R u65 Z854 65),(R Z5197 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1922 u117 117),(R Z5704 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6610,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z5321 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5942 u111 111),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3498,(R Z7295 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4851,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1430,(R Z5439 u117 117),Z1430,Z1430⟩,⟨(R u121 Z2535 121),(R Z6256 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,Z7597,Z3707,Z3707⟩⟩,⟨⟨(R u78 Z626 78),(R Z5125 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1735,(R Z5628 u117 117),Z1735,Z1735⟩,⟨(R u120 Z2856 120),(R Z6456 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3883⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5218 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨(R u126 Z3209 126),(R Z6680 u111 111),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4297 u90 90) u117 117)⟩⟩,⟨⟨⟨Z158,(R Z4762 u84 84),Z158,Z158⟩,⟨Z1184,(R Z5353 u90 90),Z1184,Z1184⟩,⟨Z2313,Z5996,Z2313,Z2313⟩,⟨Z3546,Z7364,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z367 71),Z4893,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1553,Z5465,Z1553,Z1553⟩,⟨(R u116 Z2602 116),(R Z6318 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3757,Z7707,Z3757,Z3757⟩⟩,⟨⟨Z705,(R Z5146 u84 84),Z705,Z705⟩,⟨Z1764,(R Z5649 u117 117),Z1764,Z1764⟩,⟨(R u57 Z2933 57),(R Z6508 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4139 u84 84)⟩,⟨⟨(R Z969 u67 67),Z5251,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1993 7),Z5769,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3294 126),(R Z6819 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4571,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,Z5276,Z1077,Z1077⟩,⟨(R u120 Z2073 120),(R Z5824 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3341,(R Z6949 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4792 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5378 u90 90) u117 117),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u126 Z2386 126),Z6056,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,Z7513,Z3613,Z3613⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5076 u84 84) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1614,(R Z5499 u117 117),Z1614,Z1614⟩,⟨(R u116 Z2706 116),(R Z6374 u99 99),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3809,(R (R Z7760 u28 28) u111 111),Z3809,Z3809⟩⟩,⟨⟨Z811,(R Z5178 u84 84),Z811,Z811⟩,⟨Z1871,Z5687,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4225⟩⟩,⟨⟨⟨Z35,Z4648,Z35,Z35⟩,⟨(R Z1124 u118 118),(R Z5303 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z2173 108),(R Z5848 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3412,(R Z6996 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z315 7),(R Z4834 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5407 u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2458,(R Z6112 u80 80),Z2458,Z2458⟩,⟨Z3661,Z7556,Z3661,Z3661⟩⟩,⟨⟨(R u108 (R u75 Z576 75) 108),(R Z5096 u84 84),(R u108 (R u75 Z576 75) 108),(R u108 (R u75 Z576 75) 108)⟩,⟨(R u65 Z1692 65),Z5606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2789 62),Z6420,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3866⟩,⟨⟨Z871,(R Z5202 u90 90),Z871,Z871⟩,⟨Z1927,Z5711,Z1927,Z1927⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6628,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4715 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R Z5326 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2284 108),(R Z5970 u80 80),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3505,(R Z7322 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z337 7),Z4860,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5449,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z6272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R (R Z7645 u28 28) u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u78 Z683 78),(R Z5130 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1750,Z5633,Z1750,Z1750⟩,⟨(R u120 Z2860 120),Z6472,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z3979 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5236,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1965,Z5742,Z1965,Z1965⟩,⟨Z3231,Z6723,Z3231,Z3231⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4767 u84 84),Z164,Z164⟩,⟨Z1199,(R Z5358 u90 90),Z1199,Z1199⟩,⟨(R Z2320 u61 61),(R Z6004 u99 99),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3563,(R (R Z7424 u28 28) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z392 1),Z4903,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1560,Z5471,Z1560,Z1560⟩,⟨Z2631,(R Z6328 u80 80),Z2631,Z2631⟩,⟨Z3763,(R (R Z7734 u28 28) u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z719 7),(R Z5151 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),Z5657,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2941 57),(R Z6522 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4161 u84 84)⟩,⟨⟨Z982,Z5256,Z982,Z982⟩,⟨(R u71 Z2007 71),Z5774,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6840 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4584,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1083,(R Z5288 u117 117),Z1083,Z1083⟩,⟨(R u57 Z2089 57),Z5830,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z6953,Z3355,Z3355⟩⟩,⟨⟨Z270,(R Z4797 u90 90),Z270,Z270⟩,⟨(R u121 Z1276 121),(R Z5391 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6070,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3619,(R Z7523 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R Z5081 u84 84) u90 90),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1637,(R Z5505 u117 117),Z1637,Z1637⟩,⟨Z2723,(R Z6390 u111 111),Z2723,Z2723⟩,⟨Z3833,Z7771,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z828 1),(R Z5185 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1894,Z5693,Z1894,Z1894⟩,⟨(R u57 Z3020 57),(R Z6574 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u118 118),(R Z5309 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5858 u117 117),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3443,(R Z7097 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z321 71),Z4841,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u75 Z1375 75),(R (R Z5413 u90 90) u117 117),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6130 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3675,(R Z7578 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z586,(R Z5115 u84 84),Z586,Z586⟩,⟨Z1712,Z5611,Z1712,Z1712⟩,⟨Z2836,Z6430,Z2836,Z2836⟩,Z3875⟩,⟨⟨Z879,(R Z5207 u90 90),Z879,Z879⟩,⟨Z1931,Z5725,Z1931,Z1931⟩,⟨(R u126 Z3195 126),(R (R Z6642 u99 99) u111 111),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4281 u90 90)⟩⟩,⟨⟨⟨Z87,(R Z4751 u84 84),Z87,Z87⟩,⟨(R u71 Z1167 71),(R Z5344 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z5978,Z2295,Z2295⟩,⟨Z3519,(R Z7340 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z341 7),(R Z4879 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u29 Z1464 29),Z5454,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2570,(R Z6294 u80 80),Z2570,Z2570⟩,⟨Z3737,(R Z7651 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5134 u84 84) u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1756,Z5638,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6493 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4023⟩,⟨⟨Z940,Z5241,Z940,Z940⟩,⟨(R Z1976 u118 118),Z5752,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6783 u28 28) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4364⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4772,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1207 u56 56),(R Z5363 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2347 u105 105) u111 111),(R Z6018 u111 111),(R (R Z2347 u105 105) u111 111),(R (R Z2347 u105 105) u111 111)⟩,⟨Z3569,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z418 65),(R Z5061 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1586,Z5483,Z1586,Z1586⟩,⟨(R Z2637 u52 52),(R Z6348 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,(R Z7740 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z745 71),(R Z5156 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,Z5664,Z1825,Z1825⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6536 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u29 Z1025 29),Z5261,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z2030,(R Z5779 u117 117),Z2030,Z2030⟩,⟨Z3319,(R (R Z6845 u28 28) u111 111),Z3319,Z3319⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4627,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1098 u30 30),Z5293,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2143,Z5837,Z2143,Z2143⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z288 78),Z4806,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5396 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2409,Z6080,Z2409,Z2409⟩,⟨Z3635,(R (R Z7528 u28 28) u111 111),Z3635,Z3635⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R Z5086 u84 84) u90 90),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R Z1656 u80 80),(R Z5594 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2740 u61 61),Z6404,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3854⟩,⟨⟨(R u65 Z847 65),(R Z5192 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1908,(R Z5698 u117 117),Z1908,Z1908⟩,⟨(R u57 Z3033 57),Z6584,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z5316 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5868,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3470,(R (R Z7130 u28 28) u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z326 71),(R Z4845 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u75 Z1384 75),Z5435,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2507,Z6240,Z2507,Z2507⟩,⟨Z3691,(R Z7591 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z599,(R Z5120 u84 84),Z599,Z599⟩,⟨Z1724,Z5616,Z1724,Z1724⟩,⟨Z2842,Z6446,Z2842,Z2842⟩,Z3879⟩,⟨⟨Z887,Z5214,Z887,Z887⟩,⟨Z1945,Z5730,Z1945,Z1945⟩,⟨(R u126 Z3202 126),Z6656,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4757 u84 84),Z141,Z141⟩,⟨(R u71 Z1174 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2304,Z5988,Z2304,Z2304⟩,⟨Z3530,(R Z7356 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z361 71),Z4884,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5459,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2585,(R Z6308 u80 80),Z2585,Z2585⟩,⟨Z3750,(R Z7691 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5140 u84 84),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1760,(R Z5643 u117 117),Z1760,Z1760⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6500,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R Z4121 u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5246,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),(R Z5764 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z6799 u99 99),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩,Z4439⟩⟩,⟨⟨⟨Z194,Z4782,Z194,Z194⟩,⟨(R u120 Z1217 120),(R Z5368 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2356 62),Z6040,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3575,(R (R Z7452 u28 28) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z440,(R Z5066 u84 84),Z440,Z440⟩,⟨Z1598,Z5488,Z1598,Z1598⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6356,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3786,(R (R Z7745 u28 28) u111 111),Z3786,Z3786⟩⟩,⟨⟨Z775,(R (R Z5168 u84 84) u117 117),Z775,Z775⟩,⟨Z1857,Z5670,Z1857,Z1857⟩,⟨(R u121 Z2958 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4187 u84 84)⟩,⟨⟨(R u29 Z1041 29),Z5266,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R Z2054 u56 56),(R Z5785 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3324,Z6851,Z3324,Z3324⟩,(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4560,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5272,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 Z2068 120),Z5821,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3335,Z6931,Z3335,Z3335⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4788 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5375 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2380 126),Z6050,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3594,(R Z7505 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u78 Z477 78),(R Z5072 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1604,(R Z5495 u117 117),Z1604,Z1604⟩,⟨(R u116 Z2700 116),Z6366,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3803,(R (R Z7753 u28 28) u99 99),Z3803,Z3803⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z5174 u84 84) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u108 Z1862 108),(R Z5683 u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6552 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4643,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5299 u117 117),Z1105,Z1105⟩,⟨(R Z2160 u44 44),(R Z5843 u117 117),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3386,(R Z6993 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z296,Z4830,Z296,Z296⟩,⟨Z1352,(R Z5402 u90 90),Z1352,Z1352⟩,⟨(R Z2426 u43 43),Z6098,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3651,(R Z7547 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5092 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1666 1),Z5602,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2777 62),Z6414,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3862⟩,⟨⟨(R u65 Z856 65),(R Z5198 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1923 u117 117),Z5707,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6618 u111 111),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4695 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R Z5322 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2279 108),Z5956,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3500,(R (R Z7297 u28 28) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z334,Z4853,Z334,Z334⟩,⟨Z1439,Z5441,Z1439,Z1439⟩,⟨(R u121 Z2541 121),Z6260,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,Z7618,Z3708,Z3708⟩⟩,⟨⟨(R u78 Z629 78),(R Z5126 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1743,Z5630,Z1743,Z1743⟩,⟨(R u120 Z2857 120),Z6460,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3884⟩,⟨⟨(R Z913 u84 84),Z5220,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,Z5737,Z1957,Z1957⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6686,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨Z161,(R Z4763 u84 84),Z161,Z161⟩,⟨Z1187,(R Z5355 u90 90),Z1187,Z1187⟩,⟨(R Z2316 u61 61),Z5998,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3547,(R (R Z7401 u28 28) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z370 71),Z4896,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u29 Z1554 29),Z5466,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2611 u118 118),(R Z6320 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3759,(R Z7713 u99 99),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z707 7),(R Z5147 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1787 u43 43),Z5652,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2936 57),Z6512,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4144 u84 84)⟩,⟨⟨Z971,Z5252,Z971,Z971⟩,⟨(R u7 Z1995 7),(R Z5770 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6829 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z5285,Z1079,Z1079⟩,⟨(R u120 Z2075 120),Z5826,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3351,Z6950,Z3351,Z3351⟩⟩,⟨⟨Z247,(R Z4793 u90 90),Z247,Z247⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5380 u90 90),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u126 Z2388 126),Z6060,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3614,(R Z7515 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u75 Z522 75),(R (R Z5077 u84 84) u90 90),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5501,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6376 u99 99),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3823,(R Z7762 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5179 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5688,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1125 u118 118),Z5305,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z2177 108),(R Z5849 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3433,Z7003,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z317 7),Z4836,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1368,(R (R Z5408 u90 90) u117 117),Z1368,Z1368⟩,⟨Z2463,Z6114,Z2463,Z2463⟩,⟨Z3663,(R Z7568 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u75 Z580 75),(R (R Z5098 u84 84) u117 117),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u65 Z1695 65),Z5607,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2790 62),(R Z6422 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3868⟩,⟨⟨Z873,(R Z5203 u90 90),Z873,Z873⟩,⟨Z1928,(R Z5713 u117 117),Z1928,Z1928⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6632 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4716 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R Z5340 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2286 108),(R Z5972 u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3509,(R Z7333 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z338 7),Z4862,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1445 u84 84),(R Z5450 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2556 u117 117),Z6276,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3715,(R Z7646 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u78 Z684 78),(R Z5131 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1751,(R Z5634 u117 117),Z1751,Z1751⟩,⟨(R Z2877 u117 117),Z6476,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3983⟩,⟨⟨Z917,Z5237,Z917,Z917⟩,⟨(R Z1971 u118 118),Z5745,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6725,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨Z178,(R Z4768 u90 90),Z178,Z178⟩,⟨Z1203,(R (R Z5359 u90 90) u117 117),Z1203,Z1203⟩,⟨(R (R Z2342 u105 105) u111 111),Z6008,(R (R Z2342 u105 105) u111 111),(R (R Z2342 u105 105) u111 111)⟩,⟨Z3564,(R (R Z7434 u28 28) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5057 u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u29 Z1566 29),Z5472,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2632,(R Z6330 u80 80),Z2632,Z2632⟩,⟨Z3775,(R Z7735 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z720 7),(R Z5152 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R u57 Z2945 57),(R Z6524 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4163 u84 84)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5257,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R Z5775 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z6841 u28 28) u99 99),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4587,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1086,Z5290,Z1086,Z1086⟩,⟨(R Z2105 u43 43),Z5831,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3359,(R Z6961 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z271 u14 14),(R Z4798 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u121 Z1277 121),(R Z5392 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6072,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3620,(R (R Z7524 u28 28) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z5082 u84 84) u90 90),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R Z1653 u80 80),Z5508,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2725,(R Z6392 u111 111),Z2725,Z2725⟩,⟨Z3835,(R Z7777 u99 99),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z840 65),(R Z5186 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z5694 u117 117),Z1897,Z1897⟩,⟨(R u57 Z3022 57),(R Z6576 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4667,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,Z5312,Z1129,Z1129⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5859 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3446,(R Z7108 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z322 71),Z4842,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,(R (R Z5414 u90 90) u117 117),Z1378,Z1378⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6132 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3677,(R Z7588 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u108 Z587 108),(R Z5116 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1715,Z5612,Z1715,Z1715⟩,⟨Z2837,Z6432,Z2837,Z2837⟩,Z3876⟩,⟨⟨Z881,Z5209,Z881,Z881⟩,⟨Z1935,Z5726,Z1935,Z1935⟩,⟨(R u126 Z3198 126),(R (R Z6644 u99 99) u111 111),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4752 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5345 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2297,Z5980,Z2297,Z2297⟩,⟨Z3521,(R Z7343 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z342 7),Z4881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5456,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R Z2581 u52 52),(R Z6298 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3738,(R Z7688 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u78 Z696 78),(R Z5136 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1757,(R Z5639 u117 117),Z1757,Z1757⟩,⟨(R u120 Z2913 120),(R Z6494 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4031⟩,⟨⟨Z942,Z5242,Z942,Z942⟩,⟨Z1977,Z5761,Z1977,Z1977⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z6787 u80 80),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩,Z4367⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4776,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1208 u56 56),(R Z5365 u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2348,(R Z6020 u111 111),Z2348,Z2348⟩,⟨Z3570,(R (R Z7447 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z421 65),(R Z5062 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1588,(R Z5484 u117 117),Z1588,Z1588⟩,⟨(R u116 Z2643 116),Z6350,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3782,(R (R Z7741 u28 28) u99 99),Z3782,Z3782⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5165 u84 84),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1831,Z5666,Z1831,Z1831⟩,⟨(R u121 Z2950 121),(R Z6538 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u29 Z1028 29),Z5262,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨Z3320,(R Z6847 u28 28),Z3320,Z3320⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4628,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R Z5294 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2145,Z5838,Z2145,Z2145⟩,⟨Z3380,(R Z6979 u111 111),Z3380,Z3380⟩⟩,⟨⟨Z289,Z4807,Z289,Z289⟩,⟨(R Z1312 u28 28),(R Z5397 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2415,Z6082,Z2415,Z2415⟩,⟨Z3642,(R Z7530 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z5087 u84 84) u90 90),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R Z1657 u80 80),Z5596,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2741 u61 61),Z6406,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3858⟩,⟨⟨(R u65 Z849 65),(R Z5193 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z5700,Z1919,Z1919⟩,⟨Z3071,(R Z6592 u111 111),Z3071,Z3071⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4679 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R Z5317 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5871 u117 117),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3471,(R Z7132 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z330 71),Z4847,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1389 u123 123),Z5436,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u57 Z2509 57),Z6244,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,(R Z7592 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u29 Z615 29),(R Z5121 u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1726,Z5625,Z1726,Z1726⟩,⟨Z2843,Z6448,Z2843,Z2843⟩,Z3880⟩,⟨⟨Z897,Z5215,Z897,Z897⟩,⟨Z1949,Z5731,Z1949,Z1949⟩,⟨(R u126 Z3203 126),(R Z6664 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨Z155,(R Z4758 u84 84),Z155,Z155⟩,⟨(R u71 Z1175 71),(R Z5350 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2306,(R Z5990 u28 28),Z2306,Z2306⟩,⟨Z3531,(R Z7357 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z363 71),Z4887,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1541 126),(R Z5460 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2586 u52 52),(R (R Z6310 u28 28) u80 80),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3753,(R Z7692 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5141 u84 84),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1761,Z5645,Z1761,Z1761⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6502,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5247,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z5766,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3291 126),Z6800,(R u126 Z3291 126),(R u126 Z3291 126)⟩,Z4440⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4783,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,(R (R Z5369 u90 90) u117 117),Z1222,Z1222⟩,⟨(R u62 Z2360 62),(R Z6042 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3579,Z7489,Z3579,Z3579⟩⟩,⟨⟨Z456,(R Z5067 u84 84),Z456,Z456⟩,⟨(R Z1600 u93 93),Z5489,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2694 116),Z6358,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3787,(R Z7747 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z777,(R Z5170 u84 84),Z777,Z777⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5671,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2960 121),(R Z6546 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4192 u90 90)⟩,⟨⟨Z1046,Z5267,Z1046,Z1046⟩,⟨(R Z2055 u56 56),Z5788,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3326,Z6920,Z3326,Z3326⟩,Z4547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5273 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 Z2070 120),Z5822,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3337,(R Z6938 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4789 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5376 u90 90),Z1235,Z1235⟩,⟨(R u126 Z2382 126),Z6052,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3595,Z7506,Z3595,Z3595⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z5073 u84 84) u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1605 u93 93),Z5497,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6368,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3805,(R Z7754 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z783,(R Z5176 u84 84),Z783,Z783⟩,⟨(R u116 Z1863 116),Z5685,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6558 u28 28) u111 111),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4221⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨Z2161,Z5845,Z2161,Z2161⟩,⟨Z3388,(R (R Z6994 u28 28) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z304 7),Z4831,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),(R (R Z5404 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2427 u43 43),Z6100,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3656,Z7552,Z3656,Z3656⟩⟩,⟨⟨(R u75 Z574 75),(R Z5094 u84 84),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u1 Z1668 1),Z5603,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2780 62),Z6416,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3863⟩,⟨⟨Z859,(R Z5200 u90 90),Z859,Z859⟩,⟨Z1924,Z5709,Z1924,Z1924⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z6620 u111 111),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R Z5323 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2280 108),Z5960,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3501,(R Z7310 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z335 7),(R Z4855 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5446,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u121 Z2542 121),Z6264,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R Z7633 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u78 Z632 78),(R Z5127 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1744,Z5631,Z1744,Z1744⟩,⟨(R u120 Z2858 120),Z6464,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3885⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5221,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1961,(R Z5739 u117 117),Z1961,Z1961⟩,⟨Z3211,Z6688,Z3211,Z3211⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨Z162,(R (R Z4764 u84 84) u117 117),Z162,Z162⟩,⟨Z1193,(R Z5356 u90 90),Z1193,Z1193⟩,⟨(R Z2318 u61 61),Z6000,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3548,(R Z7405 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R Z386 u80 80),(R Z4899 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u29 Z1556 29),Z5467,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2613,(R (R Z6322 u80 80) u99 99),Z2613,Z2613⟩,⟨Z3760,Z7718,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z713 7),(R Z5149 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z5653,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z6514,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4152 u84 84)⟩,⟨⟨Z973,Z5253,Z973,Z973⟩,⟨(R u7 Z1996 7),Z5772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3302 126),Z6834,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4575 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1080,Z5286,Z1080,Z1080⟩,⟨(R u120 Z2076 120),Z5827,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3352,Z6951,Z3352,Z3352⟩⟩,⟨⟨(R Z268 u14 14),(R Z4794 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5381 u90 90),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6062 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3615,Z7516,Z3615,Z3615⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R (R Z5078 u84 84) u90 90),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5502,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6380,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3824,(R (R Z7767 u28 28) u111 111),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z817 1),(R Z5181 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,(R Z5689 u117 117),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6570,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4229⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4655,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1126 u118 118),Z5306,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2187 u105 105),Z5852,(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3437,(R Z7085 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z318 71),Z4838,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,(R Z5410 u90 90),Z1372,Z1372⟩,⟨Z2469,Z6116,Z2469,Z2469⟩,⟨Z3666,Z7570,Z3666,Z3666⟩⟩,⟨⟨(R u108 (R u75 Z581 75) 108),(R Z5100 u84 84),(R u108 (R u75 Z581 75) 108),(R u108 (R u75 Z581 75) 108)⟩,⟨(R u65 Z1704 65),Z5609,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2792 62),(R Z6424 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3873⟩,⟨⟨Z875,(R (R Z5204 u90 90) u117 117),Z875,Z875⟩,⟨Z1929,Z5715,Z1929,Z1929⟩,⟨(R u62 Z3191 62),(R Z6634 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4273 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4719 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R Z5341 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2287 108),Z5974,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3510,Z7337,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z339 7),Z4866,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5452,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2560,(R Z6284 u111 111),Z2560,Z2560⟩,⟨Z3733,(R Z7647 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u78 Z686 78),(R Z5132 u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1752,Z5636,Z1752,Z1752⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6484 u111 111),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R Z3988 u90 90)⟩,⟨⟨Z926,Z5239,Z926,Z926⟩,⟨(R Z1974 u118 118),(R Z5748 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6738 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4319⟩⟩,⟨⟨⟨Z185,Z4769,Z185,Z185⟩,⟨(R Z1205 u56 56),(R Z5361 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2344 u105 105) u111 111),Z6010,(R (R Z2344 u105 105) u111 111),(R (R Z2344 u105 105) u111 111)⟩,⟨Z3566,(R (R Z7444 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z404 1),(R Z5058 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1584,Z5481,Z1584,Z1584⟩,⟨(R Z2634 u52 52),(R Z6332 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3776,(R Z7736 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5153 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,(R Z5659 u117 117),Z1819,Z1819⟩,⟨(R u57 Z2946 57),Z6532,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4168 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5258,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z5777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3306 126),(R Z6842 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4623,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z5291,Z1088,Z1088⟩,⟨Z2136,(R Z5833 u117 117),Z2136,Z2136⟩,⟨Z3372,(R Z6972 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z284 78),Z4802,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5393 u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2403,(R Z6074 u99 99),Z2403,Z2403⟩,⟨Z3632,(R Z7525 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R (R Z5083 u84 84) u90 90),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨Z1654,Z5592,Z1654,Z1654⟩,⟨Z2726,Z6398,Z2726,Z2726⟩,Z3837⟩,⟨⟨(R u65 Z843 65),(R (R Z5188 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z5696,Z1899,Z1899⟩,⟨(R u57 Z3029 57),Z6580,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4237 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4668,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5314 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5862,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3447,(R Z7128 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z324 71),Z4843,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u75 Z1379 75),(R Z5417 u90 90),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u108 Z2491 108),Z6168,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3689,(R Z7589 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u108 Z588 108),(R Z5117 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1720,(R Z5613 u117 117),Z1720,Z1720⟩,⟨Z2839,(R Z6438 u111 111),Z2839,Z2839⟩,Z3877⟩,⟨⟨Z882,Z5211,Z882,Z882⟩,⟨Z1936,Z5727,Z1936,Z1936⟩,⟨(R u126 Z3199 126),(R Z6650 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4753 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5346 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2299,Z5984,Z2299,Z2299⟩,⟨Z3527,(R Z7353 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z343 7),Z4882,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5457,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R Z2582 u52 52),(R Z6300 u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3739,(R Z7689 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5137 u84 84),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1758,Z5641,Z1758,Z1758⟩,⟨(R u120 Z2914 120),(R Z6496 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4041⟩,⟨⟨Z943,(R Z5243 u117 117),Z943,Z943⟩,⟨(R u7 Z1981 7),Z5762,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3259 u123 123),(R Z6796 u28 28),(R Z3259 u123 123),(R Z3259 u123 123)⟩,Z4432⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4778,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1210,(R Z5366 u90 90),Z1210,Z1210⟩,⟨(R u62 Z2351 62),Z6026,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3572,(R (R Z7448 u28 28) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5063 u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1589,Z5486,Z1589,Z1589⟩,⟨(R u116 Z2646 116),Z6352,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3783,(R Z7742 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z764,(R Z5166 u84 84),Z764,Z764⟩,⟨(R (R Z1844 u44 44) u52 52),Z5667,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2951 121),(R Z6540 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4183 u84 84)⟩,⟨⟨(R u29 Z1032 29),Z5263,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2052,Z5782,Z2052,Z2052⟩,⟨Z3322,Z6848,Z3322,Z3322⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4631,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),Z5296,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2154,(R Z5839 u117 117),Z2154,Z2154⟩,⟨Z3382,(R Z6982 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z290 78),(R Z4809 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1313 u30 30),(R Z5398 u90 90),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2417,Z6084,Z2417,Z2417⟩,⟨Z3644,(R Z7539 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z546,(R Z5089 u84 84),Z546,Z546⟩,⟨(R Z1658 u80 80),Z5598,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2743 u61 61),Z6408,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3859⟩,⟨⟨(R u65 Z851 65),(R Z5195 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u117 117),Z5701,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6600,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4687,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z5319 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5890,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3472,(R (R Z7134 u28 28) u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z331 71),Z4848,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1426,Z5437,Z1426,Z1426⟩,⟨(R u57 Z2512 57),Z6248,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3703,(R (R Z7594 u28 28) u111 111),Z3703,Z3703⟩⟩,⟨⟨(R u29 Z618 29),(R Z5122 u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1729,Z5626,Z1729,Z1729⟩,⟨(R Z2848 u56 56),Z6452,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3881⟩,⟨⟨Z909,Z5216,Z909,Z909⟩,⟨Z1950,Z5732,Z1950,Z1950⟩,⟨(R u126 Z3205 126),Z6672,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨Z156,(R Z4760 u84 84),Z156,Z156⟩,⟨Z1177,(R Z5351 u90 90),Z1177,Z1177⟩,⟨Z2308,(R Z5992 u28 28),Z2308,Z2308⟩,⟨Z3534,(R (R Z7359 u28 28) u111 111),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z364 71),(R Z4890 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5462,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u116 Z2589 116),(R (R Z6312 u28 28) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3754,(R (R Z7694 u28 28) u111 111),Z3754,Z3754⟩⟩,⟨⟨(R u78 Z703 78),(R Z5142 u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1762,Z5646,Z1762,Z1762⟩,⟨(R u120 Z2924 120),Z6504,(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5248,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),Z5767,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6801,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4784 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5371 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2362 62),(R Z6044 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3589,(R Z7491 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z462 u14 14),(R Z5068 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1601 u93 93),(R Z5490 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2695 116),Z6360,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3789,(R (R Z7748 u28 28) u99 99),Z3789,Z3789⟩⟩,⟨⟨Z778,(R Z5171 u84 84),Z778,Z778⟩,⟨(R u108 Z1859 108),Z5680,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2962 121),(R Z6548 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4203⟩,⟨⟨Z1050,Z5269,Z1050,Z1050⟩,⟨(R u120 Z2059 120),Z5817,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3327,Z6923,Z3327,Z3327⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4567,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨(R u120 Z2072 120),Z5823,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3339,(R Z6940 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4791 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5377 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6054,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3596,(R Z7512 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z5075 u84 84) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6370,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3806,(R (R Z7756 u28 28) u111 111),Z3806,Z3806⟩⟩,⟨⟨(R Z784 u14 14),(R Z5177 u84 84),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5686,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6560 u28 28) u111 111),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4224⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4647,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1114,Z5302,Z1114,Z1114⟩,⟨(R Z2162 u44 44),Z5846,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3390,(R Z6995 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z314 7),Z4832,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5406 u90 90),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨Z3658,(R Z7554 u111 111),Z3658,Z3658⟩⟩,⟨⟨(R u75 Z575 75),(R Z5095 u84 84),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u1 Z1672 1),(R Z5604 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2781 62),Z6418,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3864⟩,⟨⟨Z864,(R Z5201 u90 90),Z864,Z864⟩,⟨Z1925,Z5710,Z1925,Z1925⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6626,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z4269 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5325 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2281 108),Z5968,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3503,Z7314,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z336 7),Z4857,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5448,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z6268 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,(R Z7643 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z651 u93 93),(R Z5128 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,Z5632,Z1746,Z1746⟩,⟨(R u120 Z2859 120),(R Z6468 u99 99),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3886⟩,⟨⟨(R Z915 u90 90),Z5235,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1963,Z5741,Z1963,Z1963⟩,⟨Z3228,(R Z6708 u111 111),Z3228,Z3228⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4766 u84 84),Z163,Z163⟩,⟨Z1196,(R Z5357 u90 90),Z1196,Z1196⟩,⟨(R Z2319 u61 61),(R Z6002 u99 99),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3550,(R (R Z7413 u28 28) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z387,(R Z4900 u117 117),Z387,Z387⟩,⟨(R u29 Z1557 29),(R Z5469 u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2626,(R (R Z6324 u80 80) u99 99),Z2626,Z2626⟩,⟨Z3762,(R Z7733 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z714 7),(R Z5150 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1790 u43 43),Z5655,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2940 57),Z6516,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4160 u84 84)⟩,⟨⟨Z976,(R Z5254 u117 117),Z976,Z976⟩,⟨(R u7 Z1997 7),Z5773,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3303 126),(R Z6839 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4583,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,Z5287,Z1082,Z1082⟩,⟨Z2078,(R Z5828 u117 117),Z2078,Z2078⟩,⟨Z3353,(R Z6952 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4795 u90 90) u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5390 u90 90),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u126 Z2391 126),Z6068,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3616,(R Z7522 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u75 Z525 75),(R (R Z5080 u84 84) u90 90),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5504 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2722,Z6382,Z2722,Z2722⟩,⟨Z3830,(R Z7769 u99 99),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z823 1),(R Z5182 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z5691,Z1893,Z1893⟩,⟨(R u57 Z3019 57),Z6572,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4659 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u118 118),(R Z5308 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5855,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3441,Z7089,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z320 71),Z4839,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u75 Z1373 75),(R Z5411 u90 90),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6124,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3674,Z7573,Z3674,Z3674⟩⟩,⟨⟨(R u108 (R u75 Z582 75) 108),(R Z5101 u84 84),(R u108 (R u75 Z582 75) 108),(R u108 (R u75 Z582 75) 108)⟩,⟨(R (R Z1706 u99 99) u105 105),Z5610,(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,⟨Z2825,Z6428,Z2825,Z2825⟩,Z3874⟩,⟨⟨Z877,(R Z5206 u90 90),Z877,Z877⟩,⟨Z1930,Z5716,Z1930,Z1930⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6636 u99 99),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4731,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R Z5342 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2294 108),Z5976,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3512,Z7338,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z340 7),Z4877,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1461 29),Z5453,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2566,Z6292,Z2566,Z2566⟩,⟨Z3735,(R (R Z7649 u28 28) u111 111),Z3735,Z3735⟩⟩,⟨⟨(R u78 Z687 78),(R Z5133 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1755,Z5637,Z1755,Z1755⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6492,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4019⟩,⟨⟨Z938,Z5240,Z938,Z938⟩,⟨(R Z1975 u118 118),(R Z5749 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6769 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4347⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4771,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1206 u56 56),(R Z5362 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2346 u105 105),Z6012,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3568,(R (R Z7445 u28 28) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5060 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1585,Z5482,Z1585,Z1585⟩,⟨(R Z2635 u52 52),(R (R Z6340 u80 80) u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,(R (R Z7738 u28 28) u111 111),Z3778,Z3778⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5155 u84 84),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨(R u57 Z2947 57),(R Z6534 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4171 u84 84)⟩,⟨⟨Z1023,Z5260,Z1023,Z1023⟩,⟨(R (R Z2024 u99 99) u111 111),Z5778,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨Z3318,(R Z6843 u28 28),Z3318,Z3318⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4624,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1089,Z5292,Z1089,Z1089⟩,⟨Z2141,(R Z5834 u117 117),Z2141,Z2141⟩,⟨Z3373,Z6973,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z287 78),Z4805,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2404,(R Z6076 u99 99),Z2404,Z2404⟩,⟨Z3633,(R Z7526 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R Z1655 u80 80),Z5593,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2735,Z6400,Z2735,Z2735⟩,Z3840⟩,⟨⟨(R u65 Z845 65),(R (R Z5189 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,Z5697,Z1902,Z1902⟩,⟨(R u57 Z3031 57),Z6582,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5315 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5864 u117 117),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3469,(R Z7129 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z325 71),Z4844,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u75 Z1381 75),Z5433,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z6236 u80 80),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3690,(R (R Z7590 u28 28) u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u108 Z592 108),(R Z5119 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1723,Z5615,Z1723,Z1723⟩,⟨Z2840,(R Z6440 u111 111),Z2840,Z2840⟩,Z3878⟩,⟨⟨Z883,Z5212,Z883,Z883⟩,⟨Z1937,(R Z5728 u117 117),Z1937,Z1937⟩,⟨(R u126 Z3200 126),(R Z6652 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4756 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5347 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2302,Z5986,Z2302,Z2302⟩,⟨Z3528,(R (R Z7355 u28 28) u99 99),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z344 7),Z4883,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5458,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R Z2584 u52 52),(R Z6304 u80 80),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3741,(R (R Z7690 u28 28) u99 99),Z3741,Z3741⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5138 u84 84),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1759,Z5642,Z1759,Z1759⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6498,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,Z4044⟩,⟨⟨Z958,Z5245,Z958,Z958⟩,⟨(R u7 Z1984 7),Z5763,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3260 u111 111) u123 123),Z6798,(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩,Z4437⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4780 u117 117),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u120 Z1212 120),(R Z5367 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2354 62),Z6028,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3574,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z430 65),(R Z5065 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1597,Z5487,Z1597,Z1597⟩,⟨(R (R Z2665 u99 99) u123 123),Z6354,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3784,(R Z7743 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z768,(R Z5167 u84 84),Z768,Z768⟩,⟨(R u108 Z1855 108),(R Z5668 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2953 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u29 Z1038 29),(R Z5264 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z2053 u56 56),(R Z5784 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3323,(R Z6849 u99 99),Z3323,Z3323⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z5297,Z1103,Z1103⟩,⟨(R Z2157 u44 44),Z5841,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3384,Z6983,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z291 78),Z4811,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5399 u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2423 u43 43),(R Z6090 u111 111),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3645,Z7541,Z3645,Z3645⟩⟩,⟨⟨Z557,(R Z5090 u84 84),Z557,Z557⟩,⟨Z1659,Z5600,Z1659,Z1659⟩,⟨(R Z2744 u61 61),(R Z6410 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3860⟩,⟨⟨(R u65 Z853 65),(R Z5196 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1921 u117 117),(R Z5703 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6602 u99 99),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4688,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R Z5320 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5918,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3491,(R Z7136 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z332 71),Z4849,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,Z5438,Z1427,Z1427⟩,⟨(R u57 Z2518 57),Z6252,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3706,(R Z7596 u28 28),Z3706,Z3706⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5123 u84 84) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1734,Z5627,Z1734,Z1734⟩,⟨(R Z2850 u56 56),(R Z6454 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3882⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5217,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,(R Z5734 u117 117),Z1951,Z1951⟩,⟨(R u126 Z3206 126),(R Z6678 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨Z157,(R Z4761 u84 84),Z157,Z157⟩,⟨Z1182,(R Z5352 u90 90),Z1182,Z1182⟩,⟨Z2310,Z5994,Z2310,Z2310⟩,⟨Z3545,(R Z7361 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z366 71),Z4892,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5463,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u116 Z2590 116),(R Z6316 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3756,(R Z7696 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z5144 u84 84) u117 117),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1763,(R Z5648 u117 117),Z1763,Z1763⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6506 u99 99),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5250,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),Z5768,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3293 126),(R Z6808 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩,Z4452⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4786 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1224 120),(R Z5372 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2365 62),Z6046,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3591,(R Z7502 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z5069 u84 84) u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1602 u93 93),Z5492,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6362 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3792,(R (R Z7749 u28 28) u99 99),Z3792,Z3792⟩⟩,⟨⟨(R Z779 u14 14),(R Z5172 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u116 Z1860 116),Z5681,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u123 123),(R Z6549 u28 28),(R (R u121 (R Z2964 u105 105) 121) u123 123),(R (R u121 (R Z2964 u105 105) 121) u123 123)⟩,Z4205⟩,⟨⟨(R Z1072 u117 117),Z5270,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 Z2062 120),Z5818,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3328,Z6926,Z3328,Z3328⟩,Z4551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40453 ok40453)
