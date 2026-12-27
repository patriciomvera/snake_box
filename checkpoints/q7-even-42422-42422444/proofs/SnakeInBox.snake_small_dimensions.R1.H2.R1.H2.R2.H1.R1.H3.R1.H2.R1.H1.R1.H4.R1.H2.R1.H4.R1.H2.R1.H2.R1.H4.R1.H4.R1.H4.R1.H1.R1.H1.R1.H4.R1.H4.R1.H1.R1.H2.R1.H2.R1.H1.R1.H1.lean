import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s38973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 972891879727824932) (lf 57349)) (node (lf 10805829785) (lf 136349643374616) (lf 10805829785) (lf 10805829785)) (node (lf 13624729795) (lf 1130488177992351752) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 134706147819630) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 106507) (lf 3285391) (lf 936856486981271620) (lf 106507)) (node (lf 12416508041) (lf 7822257255745224917044) (lf 12416508041) (lf 12416508041)) (node (lf 1044953874766020744) (lf 1130491477332590612) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15906676941) (lf 6272523563778688778248) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 12080021511) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 8855464076158700388406) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 1130517866014703642) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040053) (lf 972870987395973132) (lf 2040053) (lf 2040053))) (node (node (lf 119309428007049) (lf 1080989263955099748) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 8486529211176512684116) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 1103490771497566246) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 936849887629803542) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335429) (lf 3391821) (lf 7453376409769309945894) (lf 1335429)) (node (lf 11208532131) (lf 100067101294636) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565911115702276) (lf 1130511267736879112) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 128108608413863) (lf 1130534361105285182) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 139275) (lf 3473785) (lf 1044949475108126800) (lf 139275)) (node (lf 32438747488291) (lf 8855392017465150701620) (lf 32438747488291) (lf 32438747488291)) (node (lf 119860459299010) (lf 1130517865612050452) (lf 119860459299010) (lf 119860459299010)) (node (lf 131957436235982) (lf 828750301493461000) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117110136283283) (lf 12214919222) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 8412670162993851039802) (lf 12282405043) (lf 12282405043)) (node (lf 16175079633) (lf 1103486373048336416) (lf 16175079633) (lf 16175079633)) (node (lf 206716307161192) (lf 972886380558991372) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698143899) (lf 16107044875) (lf 14698143899) (lf 14698143899)) (node (lf 1531963) (lf 8486529214475047567450) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 972888580253368342) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 7305793452179133595690) (lf 4630618117)) (node (lf 11611185315) (lf 8855392013067104190508) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 1130484879725854732) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 134703462727750) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 1026904284635267079) (lf 972888583340376132) (lf 1302663)) (node (lf 3288703019) (lf 8486529193584326639668) (lf 3288703019) (lf 3288703019)) (node (lf 112713566560397) (lf 1130496975025029142) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363537) (lf 5682263784414951669772) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84022336846697872777953286) (lf 1026932874287022156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319124) (lf 8855464078357723643962) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698569923) (lf 1103473179177041956) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 828753600833699860) (lf 2105589) (lf 2105589))) (node (node (lf 87971266199692) (lf 98966247473176) (lf 87971266199692) (lf 87971266199692)) (node (lf 434221) (lf 125359358771296) (lf 434221) (lf 434221)) (node (lf 123709890961617) (lf 134702925594672) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227941) (lf 101165405290522) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3391845) (lf 14497022000) (lf 188423)) (node (lf 56628540203047) (lf 9150620983040286703660) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564253833) (lf 1103486371706159116) (lf 14564253833) (lf 14564253833)) (node (lf 16712016101) (lf 138002668699728) (lf 16712016101) (lf 16712016101))) (node (node (lf 5436088337) (lf 1080958477629521964) (lf 1071975472126869578) (lf 5436088337)) (node (lf 129753983254668) (lf 8264979114614571089974) (lf 129753983254668) (lf 129753983254668)) (node (lf 5302214727) (lf 137998776385558) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 7305586270103599759372) (lf 2023669) (lf 2023669))) (node (node (lf 88520954929301) (lf 14227767303) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802102669479) (lf 9150611993433217990732) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 134704671260708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 7305649325995941199894) (lf 3219847) (lf 3219847))) (node (node (lf 10805829787) (lf 8855419023669752184856) (lf 10805829787) (lf 10805829787)) (node (lf 17248493729) (lf 136354743648356) (lf 17248493729) (lf 17248493729)) (node (lf 15504023779) (lf 134706147213360) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 7674737335355692335136) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548869) (lf 3227973) (lf 7305676356389798494246) (lf 548869)) (node (lf 1319065) (lf 8264952087519248678956) (lf 1319065) (lf 1319065)) (node (lf 15235375299) (lf 1130493675550572552) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103490773108179006) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3408241) (lf 909835988728627270) (lf 1155085)) (node (lf 15637880997) (lf 837768493851426868) (lf 15637880997) (lf 15637880997)) (node (lf 58829979639883) (lf 1130496974890811412) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 972858892499451912) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 837769590141796363) (lf 12013756563) (lf 12013756563)) (node (lf 1369121227842879504) (lf 9150620988537844842550) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448525) (lf 137999044821018) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 118756651433996) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576584) (lf 15301640203) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 8855473099850629562452) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224275482) (lf 1130517866820010022) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 1071957876451164182) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3211601) (lf 972891879862042662) (lf 1597575)) (node (lf 11476983971) (lf 8264979109117012951084) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 1130514566271811592) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 134704671522884) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385035) (lf 3219847) (lf 130856380727406) (lf 385035)) (node (lf 90068884532267570048622602) (lf 8412697181293080428596) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 1103509461987557396) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317645164718) (lf 747672311242735624) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108257235077) (lf 981886982408585274) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550856883) (lf 116560715481146) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906966672) (lf 1130512368859136032) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905775456473) (lf 8781559983183671934988) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120409073868947) (lf 7822194189957278826520) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 1035947768177016922) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810645) (lf 1130514568553513002) (lf 1810645) (lf 1810645)) (node (lf 3490073) (lf 8781587010278994346006) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 972886382572257322) (lf 9463472261)) (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893165251) (lf 1103469879031496716) (lf 13893165251) (lf 13893165251)) (node (lf 1621361844068098150) (lf 1103512763877933126) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1695903) (lf 1080947480969019403) (lf 8781560015069509140550) (lf 1695903)) (node (lf 3288703013) (lf 1035926877456089140) (lf 3288703013) (lf 3288703013)) (node (lf 130305886822541) (lf 138001058545686) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011731837160) (lf 6272559594774731063308) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 819738705199775878) (lf 112157300195339) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307581975) (lf 8855473085556978401338) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734814781461) (lf 134701180649508) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007261) (lf 118759605043220) (lf 2007261) (lf 2007261))) (node (node (lf 120957017686156) (lf 8412553050711841521688) (lf 120957017686156) (lf 120957017686156)) (node (lf 1432179320012783646) (lf 15033253984) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1153045214430691536) (lf 134703462531120) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3260711) (lf 972891879056736282) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3408231) (lf 909835981346619440) (lf 1237127)) (node (lf 10847144912193109417990) (lf 11543593004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027366537) (lf 1130512367516958732) (lf 14027366537) (lf 14027366537)) (node (lf 16712081641) (lf 1130534362313244752) (lf 16712081641) (lf 16712081641))) (node (node (lf 14026940557) (lf 11543085067) (lf 127557845188702) (lf 14026940557)) (node (lf 4228259887) (lf 8855274924974350483510) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1130491477735243802) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 7453178237092054122508) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929289) (lf 119853881704455) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 126457528238156) (lf 105015642742935) (lf 105015642742935)) (node (lf 7986733127) (lf 1130531060825522212) (lf 7986733127) (lf 7986733127)) (node (lf 3285391) (lf 7674593214670058078230) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 8486529178191163850776) (lf 12819095707) (lf 12819095707)) (node (lf 17181425824) (lf 9150666050922397696102) (lf 17181425824) (lf 17181425824)) (node (lf 15504007331) (lf 134703463465030) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 972868789983297572) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 882806693175001126) (lf 286731)) (node (lf 10805780625) (lf 9150395803058917769260) (lf 10805780625) (lf 10805780625)) (node (lf 55531042021443) (lf 1130496974085505032) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808365607) (lf 1130517868430622782) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 9887797121270329483274) (lf 3391859) (lf 1044943977549987910) (lf 9887797121270329483274)) (node (lf 127555698213028) (lf 8265060178308352278580) (lf 127555698213028) (lf 127555698213028)) (node (lf 99740291233317385855918090) (lf 138001058529300) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856897071) (lf 675614714117668872) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801122323) (lf 981884780365135883) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369155862660497424) (lf 131953610063926) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16174948559) (lf 1103472079396962336) (lf 16174948559) (lf 16174948559)) (node (lf 974951) (lf 909828289194442764) (lf 974951) (lf 974951))) (node (node (lf 50031738740763) (lf 15435874315) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 14227947604) (lf 16711622837) (lf 16711622837)) (node (lf 1126020867820241098) (lf 137999850127398) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244303) (lf 8560172038198548529174) (lf 3244303) (lf 3244303)))) (node (node (node (lf 873787397950718084) (lf 3375445) (lf 118758664699946) (lf 873787397950718084)) (node (lf 15235113123) (lf 8855274919476792344620) (lf 15235113123) (lf 15235113123)) (node (lf 15369609413) (lf 138003205914632) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394310) (lf 1103509465208782916) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 819738704125280280) (lf 7453376422963449479230) (lf 385055)) (node (lf 102816082649251) (lf 9150566944242804670516) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104460) (lf 1130488178931875862) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913457) (lf 101164197330952) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295670933) (lf 1026922976333217803) (lf 14295670933) (lf 14295670933)) (node (lf 12550824083) (lf 8855419042361449857082) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 1130517866417356832) (lf 5704933395) (lf 5704933395)) (node (lf 9445854497302812360888) (lf 6124994653782087483412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14832378011) (lf 8855211858086892765208) (lf 14832378011) (lf 14832378011)) (node (lf 105015911211163) (lf 14630600794) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338127) (lf 138003206193194) (lf 6510338127) (lf 6510338127)) (node (lf 3244315) (lf 1071939182069006358) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 972891880130478122) (lf 10000375941)) (node (lf 15369347237) (lf 1008900881645305900) (lf 15369347237) (lf 15369347237)) (node (lf 14027382981) (lf 1103473177566429196) (lf 14027382981) (lf 14027382981)) (node (lf 15638257893) (lf 134704671572042) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140957193) (lf 819749699241558060) (lf 118760544124998) (lf 1140957193)) (node (lf 11068262641749675245580) (lf 1080962874132480052) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132620) (lf 1130511268676403222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153054011597586640) (lf 7231790286609372577804) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 18143619768341) (lf 13690830859) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578646) (lf 9150666026733141884986) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 186922681532436) (lf 1130507971080994852) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249018081) (lf 7674737328758622568468) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228128799) (lf 9150422813661565763608) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 1035953265735155812) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214162190496) (lf 134704133701680) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195179) (lf 972870988738150432) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 118761215098928) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 6863008549512073887796) (lf 12282355879) (lf 12282355879)) (node (lf 15638143185) (lf 134704671064076) (lf 15638143185) (lf 15638143185)) (node (lf 58830516477995) (lf 134706148081774) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 936836693155217544) (lf 954862082686615563) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7449468971) (lf 8855392018564662329398) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 137999044444186) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 972867688861040652) (lf 2023603) (lf 2023603))) (node (node (lf 119307280507017) (lf 14630469643) (lf 119307280507017) (lf 119307280507017)) (node (lf 7010591510958326464662) (lf 136353133035596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 134701314867238) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 7674611229068567592982) (lf 3514795) (lf 3514795))) (node (node (lf 53328528793625) (lf 125354526933016) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033730115) (lf 16643981418) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 134704134553680) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408183) (lf 118758262046756) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 118759605190694) (lf 548899)) (node (lf 2617548835) (lf 8043600165833586163756) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021381) (lf 138001058430984) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798886) (lf 138001460740158) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11610988677) (lf 3375481) (lf 111063023206474) (lf 11610988677)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 1103490770289606676) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503521126143398363182) (lf 972859992011096072) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10268876947) (lf 1080963975187660854) (lf 10268876947) (lf 10268876947)) (node (lf 3557187619) (lf 8412634134196832010298) (lf 3557187619) (lf 3557187619)) (node (lf 14027432081) (lf 1103475377931894816) (lf 14027432081) (lf 14027432081)) (node (lf 16712130743) (lf 1044936278015803404) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404369013426501148682) (lf 1106026) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1515673) (lf 8412724223781565628506) (lf 1515673) (lf 1515673)) (node (lf 15101305051) (lf 1130534359494672422) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 972886381230080022) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 118759605223466) (lf 2483101701)) (node (lf 55528894341157) (lf 9150503889449974857772) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 1130531058946473992) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 1130514570432561222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187975) (lf 918817891967762443) (lf 972891881472655422) (lf 1187975)) (node (lf 102266125508770) (lf 1008905279691817012) (lf 102266125508770) (lf 102266125508770)) (node (lf 121510062301387) (lf 1130493676490096662) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657386792662138928) (lf 8781532959386884407304) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 30238247673875) (lf 12483354682) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387137825643986964) (lf 1008908578226700346) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586579) (lf 1103509462792863776) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 972859992816402452) (lf 2056379) (lf 2056379))) (node (node (lf 10805747853) (lf 8486313005409049673752) (lf 10805747853) (lf 10805747853)) (node (lf 1126004372998013082) (lf 8486529217773582450784) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332689952801) (lf 1130531061228175402) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 8560054946807259938842) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 1044928579018407978) (lf 13221666949)) (node (lf 125905692565637) (lf 8855464070661142249516) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335815) (lf 134699570036748) (lf 14564335815) (lf 14564335815)) (node (lf 1908967) (lf 1130531063375659082) (lf 1908967) (lf 1908967))) (node (node (lf 2214731785) (lf 1026915282100977708) (lf 936859779476357194) (lf 2214731785)) (node (lf 130303739076749) (lf 136351522422836) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 1103496267982045206) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 972858892767887372) (lf 811091) (lf 811091))) (node (node (lf 1261025489527685140) (lf 1035944471588290644) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717107957911) (lf 119860458373196) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 1103492970386636836) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105569) (lf 828750302432985110) (lf 2105569) (lf 2105569))) (node (node (lf 6375596059) (lf 112160387203096) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 1117018059967381604) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 16442441776) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 1071957877122252832) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188963496839159814) (lf 3457387) (lf 118760007991358) (lf 1188963496839159814)) (node (lf 8486322024707295297670) (lf 8855256909476329340980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874766020804) (lf 1130534357749841932) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1630361895557480490) (lf 138004682096734) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812127763) (lf 1035926879402246196) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 8855419040162426601526) (lf 11745452199) (lf 11745452199)) (node (lf 1071971074416656582) (lf 1130511268944838682) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859795) (lf 7453232280287582666764) (lf 1859795) (lf 1859795))) (node (node (lf 119307280490633) (lf 15033171979) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 9150566961834990714964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 1103486373450989606) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 118757322522646) (lf 3227913) (lf 3227913))) (node (node (lf 1297089471455674392) (lf 1080947480969691160) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 13356277955) (lf 1103463281693196296) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727093284) (lf 16443179102) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3211583) (lf 118759605174308) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 118758262423588) (lf 90117)) (node (lf 1319071) (lf 6715425585324827770924) (lf 1319071) (lf 1319071)) (node (lf 14161600707) (lf 1103469878763061256) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 138004682702958) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 221195) (lf 3309935) (lf 118760410644548) (lf 221195)) (node (lf 15637880999) (lf 8264979113515059462196) (lf 15637880999) (lf 15637880999)) (node (lf 1044953874766004360) (lf 1103472078591655956) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15906676909) (lf 7453115184498247565320) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 12080701492) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 9150611981338590085174) (lf 16040583343) (lf 16040583343)) (node (lf 12396716465226540220432) (lf 134704671178778) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007269) (lf 8560054939110678544396) (lf 2007269) (lf 2007269))) (node (node (lf 6789122479188201341064) (lf 1080989262411497483) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515703) (lf 8855464092651374805076) (lf 1515703) (lf 1515703)) (node (lf 52232909840411) (lf 1130512369261789222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 118759605059606) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597573) (lf 3457357) (lf 7674737338654227218470) (lf 1597573)) (node (lf 11476967587) (lf 7527109346167288709164) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 1103490769484300296) (lf 13758931139) (lf 13758931139)) (node (lf 131407143526599) (lf 1103490773510832196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 139271) (lf 3506553) (lf 1071971072872398928) (lf 139271)) (node (lf 58827831894059) (lf 9150539922645040398388) (lf 58827831894059) (lf 58827831894059)) (node (lf 119860593516738) (lf 134704671129620) (lf 119860593516738) (lf 119860593516738)) (node (lf 131957436235950) (lf 972865489569316872) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12147957909) (lf 12214255627) (lf 12147957909) (lf 12147957909)) (node (lf 12550840499) (lf 954865382698156090) (lf 12550840499) (lf 12550840499)) (node (lf 15101206673) (lf 1130507970812559392) (lf 15101206673) (lf 15101206673)) (node (lf 206716307161192) (lf 8781541968785162420236) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12550627475) (lf 16644104312) (lf 12550627475) (lf 12550627475)) (node (lf 4228341787) (lf 8855464095949909688410) (lf 4228341787) (lf 4228341787)) (node (lf 15101305037) (lf 1130511270018580522) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 909809594409762838) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 972885283060613162) (lf 2483200005)) (node (lf 12148056227) (lf 9150539918246993887276) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172895966150788) (lf 1103464381473275916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 138001997611078) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433735) (lf 1026904286984699928) (lf 7674755370644922777670) (lf 1433735)) (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 134700241125398) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057856721) (lf 5903624713299868942348) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615985504407) (lf 1026932871938015243) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098977826827436180) (lf 9150611983537613340730) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14698569875) (lf 1130494776941264932) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 747678908312502292) (lf 2105581) (lf 2105581))) (node (node (lf 120957017735316) (lf 8412535036313332006936) (lf 120957017735316) (lf 120957017735316)) (node (lf 173726729928748) (lf 8855473106447699329120) (lf 173726729928748) (lf 173726729928748)) (node (lf 141302345441489) (lf 138001460478000) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 1044936278955327514) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3424613) (lf 12348801072) (lf 319495)) (node (lf 10846928735012479320070) (lf 126455380754476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15637995657) (lf 1130507969470382092) (lf 15637995657) (lf 15637995657)) (node (lf 16712016101) (lf 1103509466014089296) (lf 16712016101) (lf 16712016101))) (node (node (lf 5436219409) (lf 1080958476085461003) (lf 1044946171204452426) (lf 5436219409)) (node (lf 1433647) (lf 8412553067204515938358) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1103509462121775126) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 972859992279531532) (lf 2056437) (lf 2056437))) (node (node (lf 84122774184073) (lf 14228185172) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669463) (lf 125358016593996) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 134701181026340) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227907) (lf 7674584207470803320854) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 119856968712216) (lf 10805829783) (lf 10805829783)) (node (lf 12752191648) (lf 1080990361923174502) (lf 12752191648) (lf 12752191648)) (node (lf 15369789635) (lf 138004682096688) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 972888580924456992) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286727) (lf 3342661) (lf 101166210220070) (lf 286727)) (node (lf 1319057) (lf 8412526040109193527340) (lf 1319057) (lf 1319057)) (node (lf 8338874188302428700867) (lf 1103473177297993736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 1130512370872401982) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 936857586492899398) (lf 9887652990688889487364)) (node (lf 15637717129) (lf 8855274923874838855732) (lf 15637717129) (lf 15637717129)) (node (lf 58829979607107) (lf 134700106907668) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929895) (lf 6051207670890045292552) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161240211) (lf 918834388602028086) (lf 14161240211) (lf 14161240211)) (node (lf 1369155862660497452) (lf 126456051843126) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 123709085573325) (lf 1103509462390210586) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 1044912086343614476) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161560200) (lf 126450951569415) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 9150621005030519259220) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224209946) (lf 134704671277094) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326221) (lf 972881983183503382) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3244369) (lf 118758396641318) (lf 1335443)) (node (lf 12013854883) (lf 8412553061706957799468) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 1103496267042521096) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 138003206406212) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647179) (lf 3416479) (lf 127555697705054) (lf 647179)) (node (lf 90068884532267569981440010) (lf 8486484157588052852788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 1130531059751780372) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 8781397851398063046664) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117110136316053) (lf 981886979388424203) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388643) (lf 8265123232001670463546) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1103492970118201376) (lf 1728595) (lf 1728595)) (node (lf 141303956185305) (lf 118756651810828) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 981886983952621714) (lf 8412490000317058220056) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 32439015923739) (lf 8855473103149164445786) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810637) (lf 1103496269324222506) (lf 1810637) (lf 1810637)) (node (lf 3522841) (lf 118757322899478) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 8781541985277836836906) (lf 10000343173)) (node (lf 125906229436579) (lf 981879283881033772) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503777987) (lf 1130491476795719692) (lf 15503777987) (lf 15503777987)) (node (lf 132506789404901) (lf 1130534361642156102) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695919) (lf 1116976279532273688) (lf 972891882009526342) (lf 1695919)) (node (lf 26941055082509) (lf 8855473082258443518004) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 1103486372377247766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587536) (lf 666609713886167052) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 819742003801809030) (lf 1080976069815566412) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 65424633159703) (lf 126456320278586) (lf 65424633159703) (lf 65424633159703)) (node (lf 186922681647172) (lf 137999715532836) (lf 186922681647172) (lf 186922681647172)) (node (lf 1941725) (lf 101165002637332) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 8486340027006813945880) (lf 1302559) (lf 1302559)) (node (lf 1432179319744348190) (lf 9150666047623862812768) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1013430876934635680) (lf 138001997414448) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309863) (lf 118757591334938) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3178857) (lf 118760543928368) (lf 1368199)) (node (lf 11745419427) (lf 9150666019036560490540) (lf 11745419427) (lf 11745419427)) (node (lf 15638143173) (lf 1130514566540247052) (lf 15638143173) (lf 15638143173)) (node (lf 1974505) (lf 16443441246) (lf 1974505) (lf 1974505))) (node (node (lf 10805715081) (lf 837768495797583924) (lf 130856380121182) (lf 10805715081)) (node (lf 7449485359) (lf 102266795671606) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1130493676758532122) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 8781343810401557757964) (lf 2056439) (lf 2056439))) (node (node (lf 101715631349911) (lf 119853881704459) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802505322663) (lf 1117004865827848268) (lf 135802505322663) (lf 135802505322663)) (node (lf 6375923735) (lf 1103512761596231716) (lf 6375923735) (lf 6375923735)) (node (lf 3318163) (lf 972868789043773462) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 1026904285038542872) (lf 12819095703) (lf 12819095703)) (node (lf 17181376672) (lf 131956831289446) (lf 17181376672) (lf 17181376672)) (node (lf 1035953273856082082) (lf 138001998348358) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473717) (lf 7453250307880231714852) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 891813892429758502) (lf 548875)) (node (lf 15100813465) (lf 98967589650476) (lf 15100813465) (lf 15100813465)) (node (lf 55531042086981) (lf 134699301601288) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 134704671473726) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9887797121270128132100) (lf 3424627) (lf 1071965575314260038) (lf 9887797121270128132100)) (node (lf 127554490237064) (lf 8486421107193269551156) (lf 127554490237064) (lf 127554490237064)) (node (lf 99740291233317385788735498) (lf 1103486372243030036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 828744803935240200) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801155093) (lf 1026920779659116598) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369155862660481040) (lf 136351656640566) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 132506252353743) (lf 1130493677161185312) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798647) (lf 936849886958714892) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738707987) (lf 131948912394247) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622745) (lf 9150666041026793046100) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867820241050) (lf 1103509463195516966) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260687) (lf 8781532967083465801750) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1044928579018031146) (lf 1089541)) (node (lf 8338730055520019054755) (lf 9150422824656682041388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931077) (lf 134699301978120) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266394278) (lf 1130531062973005892) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 819738698689216523) (lf 7674737351848366751806) (lf 647199)) (node (lf 837765199746654370) (lf 119858847760436) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1495237412451287052) (lf 1103469879702585366) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856716849) (lf 1044936277747367944) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283269) (lf 1035930177937129530) (lf 117110136283269) (lf 117110136283269)) (node (lf 6863008549520194945170) (lf 119859250413626) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 745555) (lf 134704671227936) (lf 745555) (lf 745555)) (node (lf 9445854497302812229816) (lf 675621311187435540) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403094669) (lf 9150359763266782461976) (lf 10403094669) (lf 10403094669)) (node (lf 102816351084699) (lf 9150666044325327929434) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338079) (lf 134701583679530) (lf 6510338079) (lf 6510338079)) (node (lf 3277083) (lf 720660609083113498) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 118758665076778) (lf 11074117765)) (node (lf 12148056197) (lf 9150593961442522431532) (lf 12148056197) (lf 12148056197)) (node (lf 14564253893) (lf 1130494775330652172) (lf 14564253893) (lf 14564253893)) (node (lf 16175145191) (lf 138003206455370) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214731789) (lf 837764092583575559) (lf 1071975471858434118) (lf 2214731789)) (node (lf 95119232770189) (lf 12080463924) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1103490770423824406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947))) (node (node (lf 13745439023113) (lf 981901273039798283) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 131953878499386) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311307530389) (lf 1103489671851704356) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105593) (lf 972888580119150612) (lf 2105593) (lf 2105593))) (node (node (lf 6375612447) (lf 102264782405656) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 8855473108646722584676) (lf 12819292335) (lf 12819292335)) (node (lf 9445746396616225063072) (lf 138002668585008) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244331) (lf 118759605141536) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9739988966106397196292) (lf 3359083) (lf 14496284720) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 8412535051706494795828) (lf 15503581351) (lf 15503581351)) (node (lf 14564335753) (lf 137998105296908) (lf 14564335753) (lf 14564335753)) (node (lf 1630363545429098570) (lf 134705744511070) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1204243) (lf 981883680853491723) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 116560447045686) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 134702523695130) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 8560027917512914272268) (lf 2056419) (lf 2056419))) (node (node (lf 119309428007063) (lf 123152416636939) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925158) (lf 8412697198885266473044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 137999849750566) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 972870988067061782) (lf 3547567) (lf 3547567))) (node (node (lf 53328528744465) (lf 1035911484293300248) (lf 53328528744465) (lf 53328528744465)) (node (lf 5570601027) (lf 136355548954736) (lf 5570601027) (lf 5570601027)) (node (lf 1603338648727339044) (lf 138002669437008) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522871) (lf 1044925280483147812) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 101166210596902) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8264961094718503436332) (lf 2885984291) (lf 2885984291)) (node (lf 11953868503918561476612) (lf 1103486371437723656) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726957799) (lf 1103509464806129726) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 13758472325) (lf 3408249) (lf 1044946176573243466) (lf 13758472325)) (node (lf 32438747504683) (lf 8265096207105371308084) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982156300482) (lf 1130512368053829652) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13503516619794991923246) (lf 675614717204676616) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516071190675) (lf 1080963973643681803) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 9150503897146556252218) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353741) (lf 1130496975696117792) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781943) (lf 1071957875780075532) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 868363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2039993) (lf 8486511200076538052698) (lf 2039993) (lf 2039993)) (node (lf 14832853205) (lf 134701583302698) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 891795195900248086) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 101166479032362) (lf 4630585349)) (node (lf 55528894275589) (lf 112161729380396) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 1103512759717183496) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 1103496271203270726) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 954846692946640920) (lf 118760007254078) (lf 1302673)) (node (lf 102266259726498) (lf 8855446060660679245876) (lf 102266259726498) (lf 102266259726498)) (node (lf 130306155323595) (lf 1103473178237517846) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792259289136) (lf 8781541966586139164680) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 30238650343447) (lf 12482723851) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 123157785346106) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698586323) (lf 1130531060557086752) (lf 14698586323) (lf 14698586323)) (node (lf 2105595) (lf 720657307461222420) (lf 2105595) (lf 2105595))) (node (node (lf 14832378005) (lf 810731502924365848) (lf 14832378005) (lf 14832378005)) (node (lf 1126002723126591642) (lf 1026943867457142880) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520556818512) (lf 1130534359763107882) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277089) (lf 882790193923751962) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 8781695107665167712298) (lf 13221798021)) (node (lf 125906229436549) (lf 9150611975841031946284) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638077639) (lf 137998104920076) (lf 15638077639) (lf 15638077639)) (node (lf 136905372803301) (lf 1130534361910591562) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288473609) (lf 1035922481355735084) (lf 8781587038866296668234) (lf 3288473609)) (node (lf 95119165653132) (lf 7527109351664846848054) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436465223) (lf 1130517865746268182) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 666609716973174796) (lf 811059) (lf 811059))) (node (node (lf 1261021641035644936) (lf 116557293109332) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091751) (lf 123158993305676) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 1130514568150859812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 972865490508840982) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 8412670144302153367576) (lf 4228112407) (lf 4228112407)) (node (lf 12819308705) (lf 15301689444) (lf 12819308705) (lf 12819308705)) (node (lf 7181492323) (lf 16845094960) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 8560172043696106668064) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122437) (lf 3506539) (lf 104465953439806) (lf 1122437)) (node (lf 12416508069) (lf 9150404814656219037748) (lf 12416508069) (lf 12416508069)) (node (lf 972891882010476680) (lf 1103464382010146836) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16175177957) (lf 1103512766159634536) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 1080962875676033076) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 119858981978166) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 1103490770692259866) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 828755799320117260) (lf 1859763) (lf 1859763))) (node (node (lf 119309428007061) (lf 1035953267681312868) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 119860995244116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 1130507971215212582) (lf 15101272217) (lf 15101272217)) (node (lf 3260681) (lf 82469680709654) (lf 3260681) (lf 3260681))) (node (node (lf 1297089471455674384) (lf 10201415704) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13624713411) (lf 1130484879457419272) (lf 13624713411) (lf 13624713411)) (node (lf 130307497681061) (lf 16845832286) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244351) (lf 7453376408669798318116) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 1044953871812460580) (lf 155653)) (node (lf 15100813471) (lf 7527082324569524437036) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 1130491476527284232) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 1103489673596534846) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 352267) (lf 3342703) (lf 107764488323140) (lf 352267)) (node (lf 15637733513) (lf 8412553066105004310580) (lf 15637733513) (lf 15637733513)) (node (lf 1663051) (lf 1103473178103300116) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 666607514862911496) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 12080021515) (lf 12013723795) (lf 12013723795)) (node (lf 1071961176664260774) (lf 125356540198966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 101553901350691461298487312) (lf 138003206062106) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007253) (lf 8781415867995595816972) (lf 2007253) (lf 2007253))) (node (node (lf 7969714099905612644488) (lf 15301640199) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416639129) (lf 9150611997831264501844) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 1130514568285077542) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 101165136855062) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3490125) (lf 7674755353052736733222) (lf 1204359)) (node (lf 12013838499) (lf 7822257251347178405932) (lf 12013838499) (lf 12013838499)) (node (lf 14295802051) (lf 1130512367248523272) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526567) (lf 1130514570298343492) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 3539321) (lf 14497022046) (lf 253969)) (node (lf 90067113590792198824411146) (lf 116560312827956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 134700107284500) (lf 1679437) (lf 1679437)) (node (lf 1080995317645164718) (lf 828753600028393480) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14295441557) (lf 954865384644313146) (lf 14295441557) (lf 14295441557)) (node (lf 12148170915) (lf 8855392020763685584954) (lf 12148170915) (lf 12148170915)) (node (lf 16174948497) (lf 1103489671583268896) (lf 16174948497) (lf 16174948497)) (node (lf 25233924214) (lf 972888579582279692) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698111123) (lf 16643981323) (lf 14698111123) (lf 14698111123)) (node (lf 3959775259) (lf 9150612001129799385178) (lf 3959775259) (lf 3959775259)) (node (lf 1843421) (lf 1103490771766001706) (lf 1843421) (lf 1843421)) (node (lf 3293463) (lf 972891878788300822) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 7453376411968333201450) (lf 4630683653)) (node (lf 15369281699) (lf 116559775957036) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1130485979237498892) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1103509465343000646) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 1026904284635267083) (lf 972888583474593862) (lf 1695879)) (node (lf 3020251173) (lf 9150611980239078457396) (lf 3020251173) (lf 3020251173)) (node (lf 114912724033677) (lf 137998776008726) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419314385) (lf 6051198665889813790732) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6715326495144419672198) (lf 1035940073541779532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296204436) (lf 125356808634426) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 981901281160872082) (lf 1103475378200330276) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2105565) (lf 972870987932844052) (lf 2105565) (lf 2105565))) (node (node (lf 120957017735308) (lf 8855256894083166552088) (lf 120957017735308) (lf 120957017735308)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 134703328297008) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 7453376403172240179226) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3457381) (lf 127555697705008) (lf 581639)) (node (lf 10847144907794593103878) (lf 1080958476085968940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564335813) (lf 1130511268005314572) (lf 14564335813) (lf 14564335813)) (node (lf 1908965) (lf 1130531063778312272) (lf 1908965) (lf 1908965))) (node (node (lf 9731940489) (lf 11543085063) (lf 1044953874765250640) (lf 9731940489)) (node (lf 3288719403) (lf 8486340043499488362550) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 1130531059885998102) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 6125012663782550487052) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462613) (lf 14227767307) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642841255) (lf 8855473095452583051340) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376022087) (lf 137999715909668) (lf 6376022087) (lf 6376022087)) (node (lf 3252619) (lf 972867689532129302) (lf 3252619) (lf 3252619))) (node (node (lf 12819112095) (lf 8412724187497681911832) (lf 12819112095) (lf 12819112095)) (node (lf 17181425848) (lf 1117019159479009382) (lf 17181425848) (lf 17181425848)) (node (lf 15369789603) (lf 138001461477438) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 972891879459389472) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 891803990382477350) (lf 548871)) (node (lf 15100813457) (lf 8486313016404165951532) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 1130494775062216712) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1130514569895690302) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 118760544862278) (lf 9887797105876965343236)) (node (lf 15637880969) (lf 9150422829054728552500) (lf 15637880969) (lf 15637880969)) (node (lf 99739700883462732043010058) (lf 137998641790996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929871) (lf 6124994647185017716744) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 12214681654) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595533) (lf 1130531060154433562) (lf 132505178595533) (lf 132505178595533)) (node (lf 991351) (lf 882806691430170636) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 126452897759334) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 126458065109076) (lf 1515701) (lf 1515701)) (node (lf 1558295504352788506) (lf 138003206160422) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 7674728322658879438870) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3260753) (lf 891806189405732906) (lf 1597587)) (node (lf 15235080355) (lf 8486340038001930223660) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 1130517864806744072) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 134703328510020) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253959) (lf 3383707) (lf 130854232637534) (lf 253959)) (node (lf 102816082665643) (lf 981883681927544884) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 1103512760522489876) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7453250292487068925960) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 1026922976333217799) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 8412697184591615311930) (lf 12282388627) (lf 12282388627)) (node (lf 696403) (lf 1130514567882424352) (lf 696403) (lf 696403)) (node (lf 136904835801273) (lf 1044953870201847820) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805797013) (lf 8486276976612030644248) (lf 10805797013) (lf 10805797013)) (node (lf 105015911276715) (lf 126458467762266) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338139) (lf 1130517867088445482) (lf 6510338139) (lf 6510338139)) (node (lf 3162395) (lf 1071975468637208598) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 972888581595545642) (lf 11074084997)) (node (lf 12148121765) (lf 9150566939844758159404) (lf 12148121765) (lf 12148121765)) (node (lf 15503843527) (lf 1103472078054785036) (lf 15503843527) (lf 15503843527)) (node (lf 136904835916005) (lf 1103496271471706186) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 927837191354318982) (lf 10200743943) (lf 936857580453101638) (lf 927837191354318982)) (node (lf 3288702989) (lf 9150620987438333214772) (lf 3288702989) (lf 3288702989)) (node (lf 8117504253868195217548) (lf 1130507970141470742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153054011731837136) (lf 828743704692031500) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 819742003734659206) (lf 1080976068271767563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437260579116744491030) (lf 1080966172667363386) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 186922681647124) (lf 134702523777060) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153058959936815324) (lf 1044936278552674324) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 2214846491) (lf 837753100688637976) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 131956428636256) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214430691488) (lf 134703730999344) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326247) (lf 972867690203217952) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3228009) (lf 1071965570347876400) (lf 1630343)) (node (lf 12282290339) (lf 131952938975276) (lf 12282290339) (lf 12282290339)) (node (lf 14564237449) (lf 1103496267310956556) (lf 14564237449) (lf 14564237449)) (node (lf 2040041) (lf 16846094430) (lf 2040041) (lf 2040041))) (node (node (lf 14026940553) (lf 918833285130780683) (lf 1071984269159415912) (lf 14026940553)) (node (lf 3154468903) (lf 112162400469046) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 1130494776270176282) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 972865489837752332) (lf 2023651) (lf 2023651))) (node (node (lf 119307817394327) (lf 1080983766396960858) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802505322647) (lf 13691076684) (lf 135802505322647) (lf 135802505322647)) (node (lf 1540295950055653398) (lf 1130534359360454692) (lf 1540295950055653398) (lf 1540295950055653398)) (node (lf 3350935) (lf 747680007824130070) (lf 3350935) (lf 3350935))) (node (node (lf 855771900802187414) (lf 8855464059666025971736) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1597507) (lf 136354877866086) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 134703731900490) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 972870989006585892) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 909828290939273254) (lf 286739)) (node (lf 15100813457) (lf 6863008545114027376684) (lf 15100813457) (lf 15100813457)) (node (lf 46734412128261) (lf 137997836484616) (lf 46734412128261) (lf 46734412128261)) (node (lf 65428391780391) (lf 138003206357054) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 11611021453) (lf 3506547) (lf 936859785516154954) (lf 11611021453)) (node (lf 127555698213000) (lf 918833287144243252) (lf 127555698213000) (lf 127555698213000)) (node (lf 120410416455883) (lf 1130507970007253012) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 7305586267904576503816) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182836929063844724740) (lf 1035927978913873974) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 8043699252721969889338) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 1103473178908606496) (lf 15101206733) (lf 15101206733)) (node (lf 974903) (lf 118759604977676) (lf 974903) (lf 974903))) (node (node (lf 10404224882845061103626) (lf 131948912394251) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622837) (lf 131955623329876) (lf 16711622837) (lf 16711622837)) (node (lf 1126020867820175514) (lf 1130531060959739942) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293455) (lf 7453376400973216923670) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3424597) (lf 891813892698193962) (lf 872488965)) (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 137997836861448) (lf 15369674949) (lf 15369674949)) (node (lf 8781695141208057757862) (lf 1130534361507938372) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 837753102634795032) (lf 972886383914434622) (lf 647215)) (node (lf 95669055742114) (lf 8412724202890844700724) (lf 95669055742114) (lf 95669055742114)) (node (lf 1495239061920055308) (lf 1130491477466808342) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129454063665) (lf 1071957875511640072) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230218758660702340) (lf 102261695397899) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 8412724206189379584058) (lf 1482805) (lf 1482805)) (node (lf 680003) (lf 134700912590880) (lf 680003) (lf 680003)) (node (lf 9445854496202495295672) (lf 828744804740546580) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14832328853) (lf 94568200896536) (lf 14832328853) (lf 14832328853)) (node (lf 1126004372998078634) (lf 131956025983066) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12913153249393756454942) (lf 138000118562858) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 828753601236353050) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 1044953872215113770) (lf 13221601413)) (node (lf 15369412773) (lf 123156845821996) (lf 15369412773) (lf 15369412773)) (node (lf 15637995717) (lf 1103475376589717516) (lf 15637995717) (lf 15637995717)) (node (lf 16175145191) (lf 138002266046538) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473613) (lf 837764092583575563) (lf 1071965570348073030) (lf 3288473613)) (node (lf 130303739125925) (lf 9150666023434607001652) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 1130512368188047382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931))) (node (node (lf 18143619768329) (lf 1026937272333533268) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503480342) (lf 136351925076026) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 117112149942421) (lf 1103490771363348516) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248952545) (lf 828747003898052630) (lf 17248952545) (lf 17248952545))) (node (node (lf 2080595991) (lf 8412634115505134338072) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 126459138850916) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 16443441200) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 101165807943712) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1188959098322862084) (lf 3391851) (lf 127557845188656) (lf 1188959098322862084)) (node (lf 15503646887) (lf 8486322028001467220020) (lf 15503646887) (lf 15503646887)) (node (lf 15638077577) (lf 1103509461450686476) (lf 15638077577) (lf 15638077577)) (node (lf 1630363545429098538) (lf 138004279394398) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1543675923) (lf 1026919680147488820) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 8412697182392592056374) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 138001058578458) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 828753600296828940) (lf 2056403) (lf 2056403))) (node (node (lf 119307817394325) (lf 1117015861950873696) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653869361651925142) (lf 981901274113589332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 134702523793446) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 101165136478230) (lf 3178761) (lf 3178761))) (node (node (lf 1297054836638023696) (lf 8855473066865280729112) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 6644342851) (lf 1103458883646619656) (lf 6644342851) (lf 6644342851)) (node (lf 13134550210374361710628) (lf 16443441336) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309885) (lf 891813892295540772) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1044936279760633894) (lf 1106053)) (node (lf 2886000675) (lf 8412535047308448284716) (lf 2886000675) (lf 2886000675)) (node (lf 11953940561512599404548) (lf 1130507969201946632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407277777095) (lf 1130531062570352702) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13758734477) (lf 3424633) (lf 118761215950928) (lf 13758734477)) (node (lf 58827026571307) (lf 8412670159695316156468) (lf 58827026571307) (lf 58827026571307)) (node (lf 113263389532354) (lf 1130514567077117972) (lf 113263389532354) (lf 113263389532354)) (node (lf 132507192058063) (lf 8781325793804024987656) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147925139) (lf 1116992772206690358) (lf 12147925139) (lf 12147925139)) (node (lf 3691405347) (lf 112162668904506) (lf 3691405347) (lf 3691405347)) (node (lf 123709085556881) (lf 134700912214048) (lf 123709085556881) (lf 123709085556881)) (node (lf 136356019617974) (lf 7305793435686459179020) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10671579283) (lf 1117024657037197319) (lf 10671579283) (lf 10671579283)) (node (lf 16711622809) (lf 8855446081551400173658) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 138000118186026) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 8781541974282720559126) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1044936280029069354) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 8412670155297269645356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 1130534357481406472) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1130517868967493702) (lf 1908841) (lf 1908841))) (node (node (lf 1433745) (lf 954846689523597323) (lf 7453376426261984362564) (lf 1433745)) (node (lf 1417261) (lf 9150593965840568942644) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1130494776001740822) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107217) (lf 118756383375368) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691192343) (lf 954875280248963148) (lf 3691192343) (lf 3691192343)) (node (lf 101716973625493) (lf 8486529196882861523002) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 1103512761327796256) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 828750302298767380) (lf 2056429) (lf 2056429))) (node (node (lf 14832377997) (lf 8855247886883911794712) (lf 14832377997) (lf 14832377997)) (node (lf 483381) (lf 8855464099248444571744) (lf 483381) (lf 483381)) (node (lf 193520556818464) (lf 16443179056) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326241) (lf 909828290133966874) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 108863999754288) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 125355869110316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027382921) (lf 134702523580428) (lf 14027382921) (lf 14027382921)) (node (lf 16175145189) (lf 134704671621200) (lf 16175145189) (lf 16175145189))) (node (node (lf 5435957257) (lf 94567060553772) (lf 118760812560458) (lf 5435957257)) (node (lf 129753983303844) (lf 7822257256844736544822) (lf 129753983303844) (lf 129753983303844)) (node (lf 6376005711) (lf 134704671146006) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 8559955859918876213260) (lf 679987) (lf 679987))) (node (node (lf 1261025489527685128) (lf 1080980467862077524) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015777091735) (lf 8486529206778466173004) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406036) (lf 1103496268921569316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 720658410059857942) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 8855392002071987912728) (lf 6375596055) (lf 6375596055)) (node (lf 17248542905) (lf 9150666049822886068324) (lf 17248542905) (lf 17248542905)) (node (lf 7181459523) (lf 134705744511024) (lf 7181459523) (lf 7181459523)) (node (lf 3211569) (lf 8781532972581023940640) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187977) (lf 3162479) (lf 1044939579503476798) (lf 1187977)) (node (lf 11208532105) (lf 100067638165556) (lf 11208532105) (lf 11208532105)) (node (lf 1044949476048404616) (lf 1130485979774369812) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175177933) (lf 1130534363923857512) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 1080962874132037643) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 123157516910646) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 1130512368456482842) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 7305676342096147333132) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349897) (lf 125353386131556) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416639157) (lf 8855446078252865290324) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 1103489671985922086) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 1044917583901753366) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884619280) (lf 9150666008041444212760) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 1103464381204840456) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 134705745166440) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277119) (lf 972886382169604132) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 828755801064947750) (lf 286725)) (node (lf 10805780625) (lf 7822230229749414133804) (lf 10805780625) (lf 10805780625)) (node (lf 14161633475) (lf 1103472077786349576) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041038983332) (lf 1130511271360757822) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 614411) (lf 3375473) (lf 1044942878038360132) (lf 614411)) (node (lf 12416491657) (lf 8486340042399976734772) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 1130494775867523092) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080994217999302828) (lf 828743704423596040) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14161207443) (lf 837769590141796359) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 1035927976967716918) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716473473078771728) (lf 134700509937690) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007221) (lf 909804095509233676) (lf 2007221) (lf 2007221))) (node (node (lf 7969822186296669536392) (lf 15301927012) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622839) (lf 125358553464916) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275530) (lf 1103496269055787046) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 1044936278686892054) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3178833) (lf 972888581327110182) (lf 1335431)) (node (lf 15235063971) (lf 8043618180232095678508) (lf 15235063971) (lf 15235063971)) (node (lf 15369543875) (lf 1103492968507588616) (lf 15369543875) (lf 15369543875)) (node (lf 127008828350631) (lf 1130517868833275972) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 3187075) (lf 127557845844072) (lf 647185)) (node (lf 90068884478223274941366282) (lf 8265123228703135580212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 137998642167828) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436039342) (lf 7305658325498614562824) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 99516071190661) (lf 954865381221548043) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 9150539925943575281722) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353681) (lf 1103490771094913056) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924200) (lf 8560199054298754662412) (lf 25233924200) (lf 25233924200))) (node (node (lf 14698373275) (lf 6862963498122637312024) (lf 14698373275) (lf 14698373275)) (node (lf 34638576115755) (lf 125358956118106) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 1130512369530224682) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 936831192174034966) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 7674737340853250474026) (lf 4630814725)) (node (lf 99517413499043) (lf 8265123224305089069100) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736546106338197510) (lf 1130488178260787212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 1130531063107223622) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433759) (lf 1035911486239457304) (lf 909835982688829510) (lf 1433759)) (node (lf 24741897609229) (lf 125356405981236) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 134702523662358) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107210014928) (lf 6124985642184786214924) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 711652314142883974) (lf 112159246598220) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1499191) (lf 1035930175990972474) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1130496975964553252) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 118757188304916) (lf 2007277) (lf 2007277))) (node (node (lf 120956615032972) (lf 7527109335172172431384) (lf 120956615032972) (lf 120956615032972)) (node (lf 11732412989545260630046) (lf 1080987063388291168) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345441441) (lf 138001863180336) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227943) (lf 7674737332057157451802) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122439) (lf 3506533) (lf 130854232637488) (lf 1122439)) (node (lf 10847144912192639614982) (lf 1116987273641803820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638077637) (lf 1103490769752735756) (lf 15638077637) (lf 15638077637)) (node (lf 16712081641) (lf 1103512764549021776) (lf 16712081641) (lf 16712081641))) (node (node (lf 10805715085) (lf 11543830572) (lf 1071975472529522768) (lf 10805715085)) (node (lf 3288719399) (lf 837769593363054646) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1130534358420930582) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 7305604284502109274124) (lf 2007251) (lf 2007251))) (node (node (lf 119307280507029) (lf 1026940568519524363) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841239) (lf 9150621000632472748108) (lf 105015642841239) (lf 105015642841239)) (node (lf 5570617367) (lf 1103509463061299236) (lf 5570617367) (lf 5570617367)) (node (lf 3260675) (lf 828753600967917590) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (node (lf 140750240546976) (lf 15435907174) (lf 140750240546976) (lf 140750240546976)) (node (lf 15504007363) (lf 134703329247300) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 828753601907441700) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 855785095410728998) (lf 155659)) (node (lf 1843361) (lf 8855247897879028072492) (lf 1843361) (lf 1843361)) (node (lf 55530505150531) (lf 1103475376321282056) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 1103496270666399806) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 108863999950918) (lf 81000834017446539126980612)) (node (lf 101166211170440) (lf 102266661453876) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291179273090748661770) (lf 134702523645972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929839) (lf 6272568599774962565128) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 954863182198259723) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 9150666024534118629430) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101206735) (lf 1130534358689366042) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 891813890684928012) (lf 8121147447) (lf 8121147447))) (node (node (lf 50029859659795) (lf 15436144742) (lf 50029859659795) (lf 50029859659795)) (node (lf 12416622745) (lf 1117009263874359380) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 134701315244070) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 882787996645490710) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3342673) (lf 909820588183650346) (lf 1597603)) (node (lf 12013887651) (lf 837764095804915756) (lf 12013887651) (lf 12013887651)) (node (lf 14295867589) (lf 134704671031304) (lf 14295867589) (lf 14295867589)) (node (lf 135805189808295) (lf 138001863393348) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647175) (lf 774702707851493400) (lf 1071984267011932264) (lf 647175)) (node (lf 102815948431523) (lf 8855419039062914973748) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920104516) (lf 1130534358286712852) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913489) (lf 118759604944904) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408773) (lf 1026922978682372154) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 981886980462428218) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1103496268653133856) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360920) (lf 1071975467966119948) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10805797005) (lf 774702705905336344) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276699) (lf 1080983764853407834) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034719) (lf 134704671309866) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 1044917583902130198) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221568645) (lf 3162463) (lf 8560199070791429079082) (lf 13221568645)) (node (lf 11611185285) (lf 119858310889516) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 1130493675819008012) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257893) (lf 1130517869235929162) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187857) (lf 10201653272) (lf 8781587036667273412678) (lf 1187857)) (node (lf 3020201997) (lf 126455917625396) (lf 3020201997) (lf 3020201997)) (node (lf 8707800064226900869260) (lf 1103489670912180246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153054011731804368) (lf 7010429357724455305228) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1253401) (lf 13690830855) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 12483117114) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531270608053633044) (lf 138001058660388) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018097) (lf 7453376399873705295892) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214846487) (lf 8855274908481676066840) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 136354475212896) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214430625952) (lf 138002265882672) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162411) (lf 828753601639006240) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3309929) (lf 118760812396592) (lf 1122313)) (node (lf 15503515811) (lf 136350985551916) (lf 15503515811) (lf 15503515811)) (node (lf 15637979273) (lf 1130517865075179532) (lf 15637979273) (lf 15637979273)) (node (lf 61030076604459) (lf 134705745428584) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027071633) (lf 954862086109429812) (lf 1071984262045827166) (lf 14027071633)) (node (lf 4228243499) (lf 8412670160794827784246) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1130496975293464602) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 7453223273088327909388) (lf 2023635) (lf 2023635))) (node (node (lf 101715094462601) (lf 14630838362) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968320663) (lf 9150666036628746534988) (lf 135801968320663) (lf 135801968320663)) (node (lf 1540295949250248726) (lf 1130496976098770982) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 3482023) (lf 7305676347593705472022) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 9150611964845915668504) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 16107044970) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 138002266783818) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 8560054952304818077732) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 936849888703545382) (lf 548883)) (node (lf 1335331) (lf 7822239236948668891180) (lf 1335331) (lf 1335331)) (node (lf 55530505150469) (lf 134702523547656) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808136231) (lf 134702925856830) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13758505101) (lf 3252619) (lf 118760813297738) (lf 13758505101)) (node (lf 127555698196616) (lf 8855355988668131672116) (lf 127555698196616) (lf 127555698196616)) (node (lf 120410282221763) (lf 1103489670777962516) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143666798638) (lf 7674521149379438624776) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10182981044251920580612) (lf 100064618692662) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3691421747) (lf 8265060181606887161914) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 1130494776672829472) (lf 16174948557) (lf 16174948557)) (node (lf 16712130791) (lf 101164465766412) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404368998033136959498) (lf 136348502524010) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614280857) (lf 136353669906516) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224362949183415074970) (lf 1103512761730449446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 7674737329858134196246) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 936849888971980842) (lf 1409359877)) (node (lf 55528894275619) (lf 918828889097732140) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295801989) (lf 1103509461182251016) (lf 14295801989) (lf 14295801989)) (node (lf 9076843046387410583718) (lf 1103492972668338246) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 837753097467133963) (lf 972888582937722942) (lf 81605370723245044590002182)) (node (lf 102266259734699) (lf 8486511179185817124916) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912724082885) (lf 1103472078725873686) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138960) (lf 8560172030501967134728) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1237015) (lf 12482723847) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 8486511182484352008250) (lf 3557072917) (lf 3557072917)) (node (lf 679955) (lf 137999447474208) (lf 679955) (lf 679955)) (node (lf 2056411) (lf 7305586274501646270484) (lf 2056411) (lf 2056411))) (node (node (lf 14832328845) (lf 8412526029114077249560) (lf 14832328845) (lf 14832328845)) (node (lf 1126004372998078618) (lf 136354072559706) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 1103509463463952426) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 972870988335497242) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 1071975469979385898) (lf 11074183301)) (node (lf 15369281669) (lf 8486529189186280128556) (lf 15369281669) (lf 15369281669)) (node (lf 13356277897) (lf 1130496974353940492) (lf 13356277897) (lf 13356277897)) (node (lf 16712016103) (lf 1103509465611436106) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957261) (lf 954857688062918700) (lf 972891882277961802) (lf 5435957261)) (node (lf 130303739125901) (lf 131953475846196) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1130514567211335702) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899))) (node (node (lf 18143619751945) (lf 1026937269984591883) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 116561923440716) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237781) (lf 1130512369127571492) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105585) (lf 720658406972850198) (lf 2105585) (lf 2105585))) (node (node (lf 4228112411) (lf 9150503878454858579992) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 1080989262411546724) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 16846094384) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 1044936279357980704) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188963496369373188) (lf 3441003) (lf 130856380121136) (lf 1188963496369373188)) (node (lf 127005875298467) (lf 819754095341912116) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638143113) (lf 1130531059214909452) (lf 15638143113) (lf 15638143113)) (node (lf 1630363545428901930) (lf 134706147213406) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812111379) (lf 1026919677798285323) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 8486484158687564480566) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1130507970409906202) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 7305658327697637818380) (lf 2056371) (lf 2056371))) (node (node (lf 101715094446217) (lf 15033491552) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 8855419056655101018196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762026649) (lf 138001058676774) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211529) (lf 891795194289455126) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164884619280) (lf 126454038577176) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033746499) (lf 1130480481410842632) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 16846094520) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162431) (lf 936849888569327652) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1071957877524906022) (lf 1204357)) (node (lf 6644097059) (lf 9150404810258172526636) (lf 6644097059) (lf 6644097059)) (node (lf 11953940565910645915652) (lf 1103489669972656136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777063) (lf 1103512763341062206) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828891648401540) (lf 3449251) (lf 114361558089808) (lf 918828891648401540)) (node (lf 58827831877675) (lf 954862084163272756) (lf 58827831877675) (lf 58827831877675)) (node (lf 119860593524939) (lf 1103496267847827476) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507192058031) (lf 720650710391455752) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295408787) (lf 12214255623) (lf 14295408787) (lf 14295408787)) (node (lf 3691405331) (lf 8265096210403906191418) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579089) (lf 137999447097376) (lf 132505178579089) (lf 132505178579089)) (node (lf 2039929) (lf 7453376395475658784780) (lf 2039929) (lf 2039929))) (node (node (lf 12550660251) (lf 16107044871) (lf 12550660251) (lf 12550660251)) (node (lf 16711622809) (lf 123159932829786) (lf 16711622809) (lf 16711622809)) (node (lf 1810651) (lf 138001058709546) (lf 1810651) (lf 1810651)) (node (lf 3162391) (lf 7674755344256643710998) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 1071957877793341482) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 954857686116761644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 1103463281961631756) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 134704671539270) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 981868287690473483) (lf 7674755369545411149892) (lf 1695889)) (node (lf 26941055131685) (lf 123157382692916) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 1103475377260806166) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192074449) (lf 5534689831825006821388) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691241495) (lf 981896874993221643) (lf 3691241495) (lf 3691241495)) (node (lf 1098979476296319140) (lf 1026922976736215098) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14295916691) (lf 1130534359092019232) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 972865490374623252) (lf 2056413) (lf 2056413))) (node (node (lf 14832279693) (lf 9150395792063801491480) (lf 14832279693) (lf 14832279693)) (node (lf 483373) (lf 9150612004428334268512) (lf 483373) (lf 483373)) (node (lf 193520556703776) (lf 16845832240) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195173) (lf 118759605092378) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73735) (lf 3375461) (lf 114361557975088) (lf 73735)) (node (lf 1368103) (lf 8855473077860397006892) (lf 1368103) (lf 1368103)) (node (lf 15638143175) (lf 138001058463756) (lf 15638143175) (lf 15638143175)) (node (lf 16175145189) (lf 138003206504528) (lf 16175145189) (lf 16175145189))) (node (node (lf 3288604689) (lf 94565113888779) (lf 1044953874362597450) (lf 3288604689)) (node (lf 129753983303820) (lf 8043618185729653817398) (lf 129753983303820) (lf 129753983303820)) (node (lf 7449747535) (lf 134700241502230) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 8781316788803793485836) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1261025489527668744) (lf 1117009264881107028) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101717107859607) (lf 8855464088253328293964) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 1130517866685792292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 828752501456273430) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (node (lf 17248542881) (lf 131956697071716) (lf 17248542881) (lf 17248542881)) (node (lf 7181459491) (lf 138004279394352) (lf 7181459491) (lf 7181459491)) (node (lf 3244337) (lf 7453376406470775062560) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253513) (lf 3244399) (lf 909834889216999492) (lf 1253513)) (node (lf 15637733541) (lf 7527109350565335220276) (lf 15637733541) (lf 15637733541)) (node (lf 1044953874094915720) (lf 1103469879568367636) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175177901) (lf 5460866824533992112136) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 1116991672695062580) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 8486529194683838267446) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192721) (lf 1130514567479771162) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056518695862450) (lf 7453250294686092181516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 119309428072601) (lf 125351439925259) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416639157) (lf 123159530176596) (lf 12416639157) (lf 12416639157)) (node (lf 1117015867454554264) (lf 1130511269750145062) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326217) (lf 882806692101259286) (lf 3326217) (lf 3326217))) (node (node (lf 1297089471455625232) (lf 131951596797976) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15235326147) (lf 1130485978969063432) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229124) (lf 138004280049768) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309887) (lf 972888581192892452) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p38973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf416e806b0e6e1bcc37582bf0536474c1ad827905060c2431887db16c21d743e782a70cde335c03091caa3a7474c14dc7370146037c071829b1a62466469651d385e202148e987db0eba1e346648dfb00c213ac05b51d385e21cdc18686b3199237cc030829b233237ba8e8c1e503d207ac0e58d9d19de33046da8d1b05d6020c03084eb01be02dc3c6875d0fb6367c175828306221ac46dc51cf91021eca14dc2f1010a1cdc272866f14960a9c3e887610f1e02dc06f8ce90b0634da006c02b235a00bc010873d05fe45dc16e91690e761ce439b826d11160f6404f80c9039607ac0f284a509460fac14082830d92003414d8cc5197232c466b8ce1057e19bc2c18a4a853701848e5866f14d219bc272873705360afc6758d651ad2160c3588bae8537347c6788c151bb6055406c829a801b003466051cd8e76039c1f551cb85e202146e78d5b1a5a395415f80df09d645f2006cd1b1b3a33bc6da8da901be0bac04180f909d6160c00651778e72472a8b4c73d0e7245dc8b4917505fe0b748e5c229057545d68b48d6d1b3208640319177057a1cf439c9175014a02c40e58de305ba0bec1ec91bd868e471a8c2d127061145d66f191691b3245dc15e873d0e720b7417d82bb005646b4687808322ea46ac06f9184a3570b9c031917ca2d345a40e591bd22ee0b4c6dd80851bc60b9473c917303d6339c03081e51a7e037c05b878d0eba46aa8e4c2bd0611461e8c387c2a38707540a051ab857a46963ed8308a2d346148b491c9187945a68e182ff1b32030c6f191ab237a45dc6f182d31b7608741728347234a45a28e4c2871c05471e184912704c5471645387c2a38707bc39d873907b247061c183eaa37f22a43d751bda2ee46ee39e873905be46e617082fb236f088c15d51b5894a1cdc5b084bd1c9639a48d78e78a367229c40651af89b601940ec91a7816e1e343ae88270b5a14028d1c7af0ed322a43c7400d832e1ebc3d987610ed21e3c40d80b7001a12328bbd1771c050a6e03080850e72468c05b829b053a2d3a8d1c0f9235d460606f81f5016e45e43db516f8dee1bac034806b06ee45ba8bbd18b1b7645dc03380c3187a0f6c69f91811bc545de1ed8de3231636ec8bb82bf1ada468c69f8287187a460602f80df23020b9404291a703d607a473c8ce71a1e45cc0aa91b181f202dc8d7c78d0f1e1d743b087b70f5e07dc2d68196a34f1ce41ec835d06b6339c6cc8155234d46b60f4916aa34745dc8c58dbb018e0bfc6cc8de3057e35b48d183db1a7e46ac1438c3ca357469c0a7815702aa32bc67391a981f605128d3c0df2302018c0fa87b90eca1de403c51a3a31636ec8bb8de3057e35b41618c7905fe366410e82e3068e0d746738287187a469469f81af0372468a8d2c06304c61f0c3ae877501b646043e48155000a01c23e4c06302aa050413187a311021f228d1cd0f01f207540318caf050e30f40a9803701b646860a08071233f1e7c8c3c8a70ee91e6e454879aa2ef461c8c58dbb010a1ce44728a3514d20a8c6f1917723094676456888ea337037c8be5199897a127a8cbc1af18f146563d2821d04c6464e3b587caa323083c2e74875915621d28c7c7cb016e1dac3ca518d8e721cdc8bf518b8e72462617d82b6a30f46048c2cd3f07b6380a8c0c1cb0e721cdc0e681cf230102b605880ad230708741315169a2d2339a8c0cce71a1e45fe08181aaa2fb0c2405b917b8fb645e6453878ca2ef037c18487db0eba1e3405b91759cf245ce39b84e709c645c67258b611cb545be39c80c101860f62445c739017602f41ec476f8ede222a8b6c25516bd45ae39c8737035545a61ae8e028fe71cf439d83d30d921b4427886aa8ee71c1421785a70ab508b63b987f2845708ac11686fea27f16ac89f51678a9a1dc641c87250ee2228a8b2c89b0fd322ac3f451638e0e0c841a051618e321c043a983870e65457e1128030a2bb20d42a6439782460e5a3f7c8ad0fdd0e5e3808323072e0d028adc6670d8d456609281c2a2af01fc2405155827a0d428a9c70107361cca449c8930dbd20d644f8834a2a3042c08486fea29f03bc1f5514d82be1ea63b887a8a29720c4422c8ad1089452642288ad1131451e36f8849113e224a8a2c831107b22b441e51438e720edc1dc832f0569450611882fd056944fe1058097038944f638a813d0ad944ee37986e5221944e617d82b2a26f0be415a51358b4e1a0421d84ca900b106c00d8805114e1d6a899c5bb2263227444f8858a25f14b42a5512d876e0eec895c223222f0bec15a4b678802445a5b0c4f30802128a5afc707071a0cfa5aecb5d16be18fc3228b6696bf2dbc3208b6496bb2d845af864316b90006003800105ce0994894c30d224f1f0c45387da87771ce41dd47f7914e1fda892c323067d089e0628030844b089411386fea24704042a247358ea61cd2427c8a7109d44862d184d4a23f1a143a6511d8e722d3a88dc80d2233229c413511789e6126a88acc290b0630d2889c3fb096e13b424d511184b6092c018510f8d0a1bd4373910d8b561d32885c2fd056d442611482b2a20f1c8c2f99105913621864558860a207168c3a651018dfa1bbc0f381e906e943fe243858ca1fb18b487950fb8a1e148c06650f98e1a1c9287bc70f0e4943d629e853f006143ce11482f904f143c62d685330b0d) (ReplayFast.packedGroup 6 0x1f0c05b826917a1488639c921f0522367c17d82d3056d487e0f5806906ba052a719c28d08ee37da6c6ce5f0dd61bcc31d82eb0e7a1cec187847508d211cc3648e330d6248643ed875d1b1a1f0c6254e339cbe391c7198d9509d20fbc90ecc4b088e486e3e5885310250c3e0428e5f0dd61bcc31d82eb0e7a1cec366830f18961f0c3e3875d0eca1f6c3c892190d6638f46808e6109d2076405b52198e722f8c5a4829f06190c3e04282eb0e7236246768d9109be1acc0ec8be3169202dc14f830e9cbf018c0328d8297a3064467640a3801a45a405780e301460bac39c8dc717a2397c6d68d8905f6484e13291d1842e0aea72fc07f009207ac034873d0dee1bcc371847508d217fc0a58147068e0d7401580fb04d20a441a08d6f05a60972715cd3707b637ea6e3c0df01460bac5e88c4b1a2e0f6c6bb4c4b843a09925e8c0e301be029c05187cb0ed6204c5e88d2907b637aa5e8c44707de2f4423484731c552f46713846d1cbd02be00691691ae6018c17a91ff189602bc5e881eb231a484c6788d9d043a47446ed920504ca1f2c3b588132432372c22383ef1b8e11b46eb52199ae6481439b86f30dd62d842318dcf0c6619bc2c18ba8a40b183430b8ddf08c6372a901c3f7088d47466b981eb2426367410e918d19e2033c05082f500c6305406c80dd1a3e374c1ed828f052a376c02991d10ec21f14132861708b6372a8e8d1ff0fa220648e891991b9e19bc2c182a709220af4252809ea3331cdc8cc4bd1815e2f4460a80d924092f4600691691896480c90980af019e36fc0248d731b3a08748ff82f500c61cf439d87390de61bac371828d050e1b243198ddf1a96180416e860d013e09943e3876510fe2f446e986af14be1a5490bc29f16912f4626284bd1b8e373c2f7866f17a1480e66280af03ca376c68f80e101b2374c9018c14a41f1cec1f5520388ba47f62b58dca815f45a48ff800d1ae60bd40318739015e031c0e581eb03d207946788083016e1e443b287c71b7e47f46ef860d04ca085c10e91d985763672057cc4b001a35cc8b4920f2426367405791d9240502be10e82f500c61cdc8c68cf1015e099430b8dcb16c2373c3378ddb242b160c5d840afa31a33c48ff82f500c61f1c3b28791015e02da909d1ff1ae60bd4031873905f60adc16983d905760e0c1a38217051e0a4413187cb0ed611bc23188131b8e372c1f792118c2e111a907c739010602146788d9d22d60bec905c02b0575480e8ff82f500c61ce405b87910eca1f1c904834724060f646df82fb1b3a0874132860d1bbe47f6144828d23f94826031873904c6460c10b8d9d240f0bec15d51d9a4164764900c1af1a3d312e8b491ff001a35cc17a80632376316c8c580811b3a481c9049201016e312c906ccc503ba376a905c1cd039e33c48c68cc4a413087404082f500c61cdc3c787910ec21d943e887c704ca183430b8ddf1b962d846e7866f054e0b1c6a582891b7d481e62d80d3240b347c901c3db1b7d480604081cb03ca02dc0698d1ea3ff1cdc27284e923e7373c5b08dcaa3a313ac27684ef1b9e372c33783f70b06124a625d18d19e202be0ec8dda801b45a439c82ff001a46ec8e880af03960f641c183691b7e1cec1f581cb014a0bc4042806b18be0b0c18487db0fba1d743b087cf0f06312c07791e3019a06b4276808b000e00f4153866f1939312e39e873b0d9a29b435986b11cca09fc8f98d5e815f45a48e8800d2376462c17f806b0e7202bc0f283db07b20da46df8c5f2396135c26f84eb019a03bc73040af8e760fac17880852376462c17f873904f60d6c14083d903d602bc8fe91cb1896311462791d717ed47f668f8d4b182a475c66251cb810a0b0c06a800a815f1cdc05784e509d613a48e591fb96c2390a8e8c00d2376462c17f91690e72367c1ad91d107b147e667e8b6119fd47de0388005028147d618780b6a3e7035401f91f181160c248f7c78323db22a43ee429b89da0332006c00d04f61cec14d91eb83ca0faa8f4c8970f41479e3d091dd912e1e4214dc2ff239a00348bb806b22d21cec39c83d9019a0fac1b481af05360af48ee430f8f2a0c3c8f2c76b0fc547768ee91e3a3c234240ee8cb0a3c307540ec8ce0a3bb47746df51df8012111a8eed1db09ae002c8ee84ef04fa353a8eec0db0e7a1cec39b827d04fe09d46008c251a9e1b2461c84ed222a1ac43058baa80170bac39b830922fa1f6c005806100ca1d746608cd50f9e2d84153866f19ad476e041808519dd353e07180db18590a6e11080530e7a1bdc37a86f30dc6027c0dc8341021a0974113827f085617fa006c2ff22ee01ac8b4873d0e761ce437b86f505ba003414d83d906b60da48e683eb019a06bc0dc810d1a9e367c6648dbf19ea0bc40ea808309ae1bd4379806122fa038c06d8df31832012427684ef013e089c262840aa3b333c40ea8cc4a36333bc0ea8cc09a9f36fc6a782bf1b3d123e40c848e8f3f229c3cf429b85fe45dc8b481cb03d607a40f291d1010a0bc414d8d4b197233ac6898d6501be13ac8d881551a9e0a04604429ba2d20bfc8bb91d105e202140f281eb03960a6c68f8cc51bb613ac8eb91d9182946c603091b0a3b30a046df51d780c200e406c815523ab01c48e9c0b722f345e43ba429ba2d20bfc8bb800d23a2086c178808503ca07a40f581cb0192)) (q (ReplayFast.packedGroup 6 0x160c3b080db183211cc6fb476180c602dc3c787610f5e065a30ad169001a028c907848f05f6367c3378d7f09ca021c05782eb0e7a1cec3668df301c61acc30a5239857e313a6bfc00d1afe35da918c03700e147be0ee8d909aff00346bf83db1a2d35fe8b4800d015e028c65e806109ca021c17580df039e02dc3c6875d0fb625a46ca898b8d620c424b4c1cf051a0a2460691d71a85123e39c86f70dd607941ed837707b1028e00691690e7207ac051848f05f625a41ec835d1bd6185c6bb46119b0a185c71c448f814607ac8c69169015e0bac006873d0e761cdc8ed848f0c2248544c58d8516c2397c6c184e9247648c434592390d9a4664276911318a6127c6bf82c30082129418691ef011d48f64548782a4731ce439b8bb516a60a7c0c891f4a4630034057923b22d21cdc5b08d830c16365491c9230a477038c06a8d892332314a918d169001a1cdc5b08d8309d2397c05782eb0e7a1cec91d830d0fb61d749188a4b175e46ec8cc86cca4770afc6a182891aed48e63598d89233246ec62982c314d1262e8b4800d03d646340518611242a123c8ed80af0e6e183491c8b611316396415f8d5b051237ba91cd1690c2e087405782eb1c7248e434982a70f9e1d743ed830b06121acc06a8e3d233231a2349d1690c2e02bc39c87370d261a2c91e9199237631a45278a3501aa48ea91ec0af0e7a1cec39c87370d9a38f45da8b5301c648ee0c891aaa47345a430b860d1c8e02bc175873d0e761ce415f82c31aae31a414591990d9a38f46a784df0d66185414f8b528c2b08740318737175e18543ae92378fb60c4291ac3472305485639b8ced19fe185c5b08cfc8c23123c0f5918d014602bc00691690e7a1cec337861119da183430b8d0d19fa485422d86cd17dd4856359845b1a0118468b4848f001a18443378d910e6e4852919c66b0d9148c63c687cf054e0aa410d81911a8602dc14580db181918468b4848f014602bc16086108c2b1e343e780b703220aaa308c60d0c221854337873d0e6e29a45d8911d05ba09442c283ab046a2f6c8cec5f30dbe467442f4b2f874a2cba247c1eb231a476c0519169015e0bac00687371ade33bc03186171b4e2d849188da91b6a13940ec8583016e1e343ae87db06221a2c5d840a383d646348b480af05d6003439b80a316c2123c4b48d6f1b6a33bc6d484eb1b1b36d42c181d9010e018c6c680b72463038c06d8dad08ba30426c6c08700c61e3c3c887610eca1ebc3e38265002a065a4b4c1eb0e720bec15b82bb1b1a0f64120835d08c60a42247c1eb014646348b480af05d60034247898b0cde477467689691b2147760428063043a312c15387c5175322a43e84969a2d2003405780a303d6123c4c5866f09ca0a6404282eb0e7a1cdc37986eb03b2160c4b48ba9149618cc16e82890516477405b87910eca35dc3e38c4aa3bb036c60c498b810a07ac39b8b61231a33fc6c28e5503b213ac8d580e301b6393c22e8c28891f021439b8b61231a0bac15e82bf0586262c35986b1060e123c67f8d851caa07640318c4b09d6463a34dd1dd0f8d123e39b84e50cde123c34d8063246625a234dc4e50cde1a6c3b287c71896362422d8d9490ff083c1f5469b90fe1a6a247c08518e635946c88e6100a6018c074809f1896129426287c51c5e1d841f8848e93174634175923109ca19bc34a887f0eca1f1c4c58d911327018c625498b8e7a1cec39b89930d9219544c592351751264e39b8993175e48d662592338b0633b2918c2c3010a1cdc5b082eb18d6361472a8063189613ac3e287c70ec21d943d7879110fe1a5414f873716c2463467f82eb1caa13ac0ec80b7032a037c07b8d2d03723272917cbd1053e2f9a90bc739242e2f8a914c1cd016e0234913c78d114e1e026e3c055013d363639c82fb056e489c8dd4bd18e722d2a187c0490096071a051c00d1cbe1bac379863b03d646348b480af05d61cfc39e873b0e721cdc05191bb2316476c1878c571ade369c06a84e90ed630446c686cd1b5a1acc5d58b4917a2488c1ed81c49b1b11cc6d8476b806a38cc03a82650eea00643ae880d088d0c3e0f5918d014646ec00686eb0de618ec8b480af05d60c3c6c6876b0586298a3b5ce5f18a631a45fb8c4b09d238ca187c0db01aa371c5fb40a3801a1bac379863b03d6463405791690146489c8ed92290ed6353c187476b8ed6466627691988ed70bac39b8b470ed6036c6008c29222a19bc5d44b4789ca13a471c476b9cbe1ce439b876b1b0633f471c8c4b0cde1f1c5a38ba90eca0644915476ba45e312c3e58e330ed630a44099202a45f1ce439b8ced1b0a19bc1fb8b471752111c0c8876d902a02dc3b687969c671f0c3e5875d0ed61dd44098e32a45300349138e5f0dd61bcc31d81eb231a45a405782eb1ade369c60884e901b648a491780cb233236a41fb8447101a204c3ae876b0eea1f2c03a800704c948be0f5918d19de476c39c83d9068e09a46da87c703b248b63b2922b8f2202da914c73d0e761b34910522783d61ce417d82b707b20b4c1ae828ea443353c17587390e6e476c6778da71b5a304427486b317562d240c891df816e1e343c8875d0eca1dd44088e33a3be01d2051c00d03d646348b480af00fe028c6c68e332441489644b8810a4470bec6cf4bd183d6463439c83d9068e0c443ed875d0f1a) (q (ReplayFast.packedGroup 6 0x30828f7c06903d647ba90ec6a30d561ab426b91f4a3570c0c17380632356135c35586a70c121ab48948c4aa42f028c1818739039630828f7c35d0289472e45387ce8ed71dac91c8c569c8f1cdc5b0924319aa00d40aa80709be71cdc6d48b611b4d365617d8739056e0af48d54d69816e355e34d91829a27225c3e34c5f998232246088b0782a605024b4c0db01aa2fda3b5c2cb0586351a3b2c7b90ec3225c3bc475d8e6e30a45b08c248d27018c918461582aa07d21a5cd8516c2360a057c56b1b21028e1a5800d0c2a36148b480af01461a4c6898d6f010a1cdc5b08d8309d21bac379863b247632f43b082eb0e7a1cec39c83db1a2e073c4b4800b0d92365414f86b10c162d22349c73716c2360c2748cbd00c248ec175920f091e0bec8f78d6f2396021462980b723321e346c4875d0d6648da1a5c0a322d202bc175800d0e6e018c1a5920f091e032c17d869316c2128c01683ed235a1d9466a8cc109d2185c90e4765a3b61cdc5b0806305d6367c6f58cf5043a13a430b81d504ca472c3e38c5f0eca46643c88df301c602da349c34b0c2a37ba1a5c7610c2a028c8b480af001a1cf439d86f30dd60e641a58289050e1b24319869319ae30a472c86b10c1a1dac4fa469385121ce439b8b610d262c1c53191bb049a46646ab8b49077a2b2a6abc6b30d623992583c73716c21a4c6898beb0d622f4414f8db88d27183430b8e4686971d8430a80a3015e00348b4873d0e761bcc375834b0d9218cc3498d5b1ad2344c358860d05ba351c90b8a628d271bcc371873d0c020a4c58386931a260b746ab86b10d1636e415f8a629aaf29b415f82cb1b4e315c6dc861701ca01245e9809f0bde13046d14d138e721cdc17d82bb005e488a610c38307b11a4e10c806305d61cf43088e590d26099453186b10f860b743ae82fb0fb6123c18680df1a592c1e39b8b611cb21ac43068bd30bde115c712434b8c2a028c8b480af05d61cdc146834b16c2335c6ad8c2901b600e4349830900c61f7c3b2877900e21dae0aa83db1a591a4e15e82bf231636a21a5c28d0c7a018c30a80a322d202bc175800d0e7a1cec37986eb0c76344c3498d5b1aae302490c84e90c2e1dac3668d5f0d6638cc332866d04ca09a45e98be9043e0d2c883476b9812355c03191990ed6313a349d169015e185403182eb001a08643498c290c222d1c71c80db160d1a4e8b480af01461854689800d07321d8439e873b0e6e308430b868b184a48bc36684fb09da490c2518081059600b434991ad242948be91789fe984302bc90c8219001a1bac379863b00c645a417582650f861d743ba8c21184a00e4038922f82aa0f6c694521981b603546a7919917ed30868b484e90f861d743ed8781015e1cdc7199219233213b48898bf7093e308404082cb008248ba90cd169015e0bac39e873b0d9a30b4359830d24320af48c58c10a45f12940474d1380c60bac65c8bff19aa086406d84e90c2e2c1e71982648ec31854051800d0e721cdc3b08b0719ae48bc6604b078ec2185405180af001a45a439c87370de61bac6898b610c762c1c6b7922f85f60aec247802f241e488e2518383236303241ec4b078dee1bac5838377244646c2583c73716c20e641c191b105f6369c30b8b07027a27ca8d8c73716c21ce41ec80c9094600bc15d8d7f9b4e34ee2b58db49a271ce46d48d8505f60adc15d848f057a00ac69691ad01be073c67f8083235613ac72a47618c2a1d846f7800d0ec245a40578d770dd61bcc39b8b610c760bac6f58617245e47723b0c0850c2a028c057800d22d21cf439d87370de61bac1ed8d130d9218cc6bf923f0ec234ec0e78e5901be46c45b084e91c8d490e39b8b61093e31a425e8e3c9aff1cdc6c28d9516c21ac46c1860b17c5344e0428615014645a405782eb001a1cdc6898d85197a345c5b0896909d2360a689c0af051a2d9414480850c2a028c8b482eb001a1cdc8eb82bf1972356c6898b61039e355c27491b096cb037c06d8c048c2b02bc00691691afe18545b2866f2486037c06d83db1a760a346025243a2d22d9433792430c2a35fc2728087015e0bac00691b1039e475c15f83db1a2734ec1448d12a3af08748d2c2a70f9e1d748d24d3b8e7a1cec37986eb0d9218cc3b08d3aa3630b048d54b65a48618546bf806322d2139404380af05d62d948c591b1248a346c0e780b70f221d943e391d718220a341438db91a8e183410c8264a3af018c0e780b70f221d943e3878d0eba1dd48eb81551a8e01c414480071b721834132524587b618528d8d18b01be0f6c68d4b65a48618546bf806322d2139404380a3015e0bac39e82bd23762d9416e8289050e36e460886b101b647d40e791b1035e346a5b2d1bb057a490c30a8d7f22d2139404380a3015e003439e873b0e721cdc37986eb05f60aec247802b235a49148d580df01b6301414686c90c6634ec358860d17562f8c243809d16c949160e781d519d1490e30a8d7f22d2139404380a3015e003439c924319820bec15b82bb091e0af40158cb5235a037c65881cd2355490e39e82990cde48fc1448cb905ba0afc53452418fa247b4186523f8e7a1cec37986eb0d9218cc67287618d6218345f146158146332430a81dd1bf5185600680a3241e123c17d8d7f22d2139404380af05d6367c8e58c5f035e33d407c86151bf6) (ReplayFast.packedGroup 6 0x7b21e5c1cb0f8e225c3fd83caa5a70af415b51d1a3a209a268bcd1725a6080c69152db85ce032406386ab0d4e1824356826523a3449c1884d17818e04dc9698d17091e47441738d1ea3a30324063805f0e72347c06d92db1a7e1aac35386090d5a0c443ef88970f8e099462591d0a5b71a2405152d9801201d2448c8ab11221b7a68bd2d30406345a96bc779112e1ee496b81fca5a74b4c0aa80d9039607d296bc7370b5a0e644f152cb80be4b2a1e3c3a9078d4b563b087dea5a71ee444b877925a30554967c0d9259b017c03c52cb807201c2964c15501b20b9c8d052c78c121aaa962c6ab1bc54b0e9588e38a5830214043856b1be54afe1748d9ca3ef01bc8fb52bd80be475295dc2ef05ca370a8bcc05f22f14ae631686aaa56f00d401b8c530366321a95ac05f007601ca1a5c73706954ace17b8dbaa563145c24f4d47a4fa367c13d8d46a4d71cdc7068b6124d5380e6b6827b1c054abe2dc8506a55b0324063861f0d5547de06c8b651a3d47468e88d1aa343017c3d288530f96098c00a800723411e9602f877d0f4a47da955c4eb22e51a6e34d8268a55316b40fb52a783c207a4952c73b07d14a8e39b84e309ce335c5b08cd4a543370c1a48cc48ed3006c05b87690ebd4a7e3ca82a50faf214c3eb51b78e72352c8db8d9ca53b343c1d48dbaa537128c6e747ff83ae020c3ff4809912e202294cc22305bd4a5e07d91ee902b200440a47ff878e06543ff929590a61ed2913d227016d4a4e3c780b6a34702dc8d18194a23302dc28391190f194a466ce83a91b854a3e2139110a51b1d940fa528980be0344944528b82a63242944c08b00e64a1e3b08784a50b0ea415252838a6616b42c452818b5a2f0293fc085054949f639c9274a3d3017c06c81cf03ea05048f487b899031cfc8b580fd039202248c68c8118fa055c65a527b905e20043c552798fae214c3c452778412070a93ac22905f20aea8bcd17900e5459e2979166a4e744c42de48479156211a44ec89f113949c63ca80b6a4df33dc8c68ccc999333248c68cf4906722ac419526d9c3249ae2b58e0aa4d31cec39e80cd0d4e1aac07492598caa1b42927c28d1c39475e0ee8e18a2ef370c39b873b0e720fa40f081ab035e00ac07e8c63192a020406a803d01161e0c45487dd06120b8c17282bb1b4144761c1837486171cec18583e5071a4474674c3bd15a52a261c1837286172a249278cf1061633b41738063103a46ec051924b0e761ce4674916f239a0fac0f283d9019a0d1c27a84f119fe340404380e323ae0c2467787df0576225c10b87c704c533a667682e700c6492c39b8c2107b603240e58ce92492342406f8b6119fe021c271917c86172074925873d22ee0c2c13d82dca49f492c37b86eb0e72463492c81e9235a3084015837705760c2c6df4a89877e493c9338739071a0f0454452678e760f92932c20f07d1498e15587d30fa2225c45487c70fba4986625925f8c12497618886ad0d41496e35686a2a49f0af439c918b2496496c6778cf507320f6c90b924f139a33a465881551801496e92582bd231607a49238c211b7d495639c9254a4b31ce4925925783d20f6292ac2b9056e00ac063916aa4a700ec03a52518c82441a927c28719e20afc675518d83ce4632926c035006e318c0d98c94a4970c0c051524783d2463437b86eb0e761ce4051830318420f641bb827507d61a8c0d787f304fe1daa640c15502a632040d78c40a3d7131404f51e3860613c435f86a6a22b33bc3378cfe9a634454600481d9a621cec39c80a3060620748f583d8903b462c698830b01460c0c8b786f70dd61cec39e834706ee07ac1f5881d09ee1aac353861d052a1174368481da31a476c9228e5f23c6033c05380d501c6491c92484f509e2353c6c48c6f1a0239847278e3d2306012404f83f70b061f2c2528853103a1232924c6f30dd61aac35386550c6d491e91c8daca48b0b941738d6ea3c7397c8c683090fbe225c3e391e3248a460c6bb52459cbe35bc6d3826904c6183c10c8db90516351a8f1c3090fbe225c3e387791cbe476c8f1918304c63044918c00700e9478e72f8ced1b0648c435686a709ae478c8be5231a462362491fc0ef247313c4066523189b647d48f1c1d91b210c2e05183030e761ce41f581e507b209d41b486a30d561ab43f986bf09ee09fc1428d4f06160c4c3ef88970ec635fc172806106061aac27b84f5010a48748f181dd235a390c61a8d651caa03cc10d80391c8f0fdc00d430b9a9e3304172830b19aa1f7c65c8bff00ca225c01c877900e934c68c5873b0e7a34c4051830307b6485c61080c9039607a435586a723b61ab432a86d109f648c4140862d16ca0c4c3ef88970ef248e46608bff196a3384172805f1c8e47d291ccb6500c248e468d8d371a520b9427391f4a473018491d82e523ea391c91c8c34a4770184608923982aa01e2723c4e709c630947238e38a4631cdc37986eb197a35bc68b8d910c6e018417280df16c247d42718d848697139c271834aa42f1ce40f5835d07b146ae07e91ac9a6348c490b80a306060f6c12f918b0de61bac61091ab051a032407180df0d5634c491bc45d0c6d48c690b80a307b6462c5b291ab86060b9c12f80630de61bac61080c90d561a9c356865503d218dc8ed8445235647d4917cdf32447138c6da4c218e72)))) (q (q (ReplayFast.packedGroup 6 0x18248c752298752160c0c880830016017c39b844509ce47dc8ec84fb01de13c49538da925f2127c0688035019a129404682e3244d476627385830106002c39f87370e7a394c27a849f0946129401783fb09aa47640739243019a0bf46d64e5380be1ce46d48e4f24fa0bf406e8e52a3ef139c22285830106017c39b91f709f613c49538da91a364be424f80d9006a129495f9228a54f13c437986eb24fa0bf435386ab0d7e18da8fbc4e70b06020c39f87370e7a1ce48fb84f5093e128c252802f07f6135404491d924864be4951c2fd0575490e04191af81ba46ba8ecc73905c60ba48ec51f780be1ce46968da901b249f417e8e538576361411182f319a3356c0f6c0b700724a8a005d2a70016036c6788e530e6e1ce459981ed23ee07941d48e1523ee079400580dd19a207b41d48e1108b2382a0f6c1ed00160374668927d1b4e4bdc6d64e6da572372a729c00b01a203740648cd1248639b47298cd10192002c06880dd248639b472784591c7139b666885831c8639b400580dd08b2398297fce790ad6339a97ec5831bb54bee63991991cc139a663c91991cd14bb670c8e1118c6160c97652f99b6a315c6d68583233236a2668d1f703c6002c06d8cd10ad6376a8fbd1f70015122e245920ea5ef11646d847978f2e02da979cce10b06335a962d1ff25894bae02f92dca2e31cdc8b852e18e6e382c70c8b610b06383296bcdf30b0636d2962cda105e23882961c7370e722ccc1d492b39a763302958c4a5093d4ab60a98072a5371294280526d8b0649ae2b58cd6a22b0c2c88a8d0ea41f19bc24951ff85de4aca8fec0b723bf1e34453877500be494a8b9c77524a638ba725c4a31b51380e2dc91189a471d84415400b83da0324063800b1a46370c0f5800d198a376c95c91fc9a4707b400580c9018e1cdc39d873d1a4647fc6f186a7255a4ae43688dcb09c24ac46e74d2383da49f40058d9d05de4a9c67883a923b6072c06480c700be1cdc05b878f11521ebc3e88d231b962d846e792b91bc619bc694c2ab002a0652245c2ef0752005c00c819b09160aaa691d2a703da49f48ed800b1b3a0bbc0e5805f016e1e4444b881101921cdc6918ddf1a52111c1f683f7253534a606480c70c12182c9624d23801607b41418dbe80174a9c0f6927d23b6072c06480c70e761cf400586ab0d4e4ab4304862d0d5a1b4427d8d2305d234a40f18e031a8e4a9c0f6927d23b60ba40e5805f016e1e3c45487af019233f47218da719aa0ea407c819b23ea160c16192431c71380e39d873d0da2032439b8e031c86138c9614e038e761cf436880c90e6e139c27092b11ca934a669182e90e760324063800b0d4e1cf40f692ad0da21aac31686091c964a9c93e91db03961cdc6948d4709c24ac46964d4780be477a691c00b03da032406386ab0c5a392c6a38d231a5234dc0f5856b1969351e00581ed0192031c355862d03c607949368ccc8017392c95381ed24fa476c0e5805f001a48ec0058d2319ee38846d08e1903c6351c66680b701f21e3c93588a90b061ebc1d2819a801707b493e800d24761cec7018d4700160fa26a3c4e5241d002e95381ed24fa476c006923b0396017c05b879311021ff40f183c9001633041d48cb080174a9c0f6927d23b6003491d81cb00be02dc3c988810ffa0f243c688a70fb61dd40f18e030016367c6a3827b00720c24038876b02a606e4644400ba54e07b493e91db03960ea4185829f0015380e95381ed24fa476c0e5805f1b7639e48b980b70f1a229c3ed8e03057e0c22907c73709d64b82725c73b03de07b406480c7241e1a9c72551e982aa47a2907c1ef03da1cec9078e4b801a0fa25a3cb471c96138472d520fa41e4b5c97582bf25e54bd63c680b6a5e707b46b2827b1bf54bc63bc889725df1f7c18852eda3323832975c1ed241e49f46da52d783da483c93e8db50e761cf40f692ad0da249f496b82df2332483c35682e503da032406386ab0c5a4a9c93e91db0396017c7218e5509c247d296bc1ef0e7620741f4520f83da032406387370e761cf490784eb09c6139c8b986ab255a18b496186d0a41f1ab495381ed24fa476c0e5805f241e45ec91dd2bb05d23682907c1ed254e49f48ed81cb00be483c91d82e522f548ee0f681eb24fa072c0378cc102aa4b5c91d520f83de483a974c21d231d47e639b84e309ce47e28bdc0b722f60c42973cddf0c3a372a972c73709c6139c7068b611c154b8e97182f505ee35ea971cd9905e63882970c4e923f747ec72a41ed83da078c0f592a4a5bf204422352dd816e4a8e3c688a70eea01d268bc3a316652cbe30b8c4a83db07b495381cb018e017c39c8cb1197a33840418d1725462cbc66082bb005e4b7c67382f525ba032406086090c2e113c66a52df83da4a9c6588ce10192031c65e92a31a2e020c0e5805f0d561824668918f05ce33128c7d18f04c92cbe0f68ce1254632f468b92a71962020c0e580c9018e017c1768b2f19ce1aac30492dd84ca1f2c4298795016e334606d8cc4965f07b465e82ed19c24a8c9538cb10e6e1ce46688cd70b0619bc5974cd19a2e4a9c65880830396032402f873716c2128c66a83ed07f6185c668803b088e203c40888a9112e1d7c3c8801b016e03dc06c80d118fa32d40dc8c449a2f031c39c8217043a0aec66041ed9a2e0f1409b92a70406) (q (ReplayFast.packedGroup 6 0x395473080bf09ee390c1fb82a11c32063c6da82a9239a4782713d1830f8638cc6b4c8a70c121f6c6b2d2270d450aa60c98e5507ee136406e81910106017c6b484470c121a8c3568d6509b202dc3c6878f114e22a441387d1055135a672a84d901ba020c02f8811112e1e4405b8d6585ca376a0c7c00b0e720f641a38e6101ba020c02f927d0576364410b82231aca00e403a8775114e1d6c00d818f1ad10a860c984f71c860fdc05f84d901ba0644041805f03ae0a846da82ef016e1e343c78791114e22a444b88270fa2204422386090d461ab4154c503094a121c25384a9055238bc63987cf857a371a150c05f0e7249f415d8d9104460bcc0f68d648327020c39b81d90b060a8406582e306020c0c0c987cf25c238346e18d7b0946036c72583ed23fa387430486bf0d411f3e0c984fb05420bf418082e30196160c0ec819101061cdc3e78b61093e466425183ed1c4a4b7c28b805f0d4218248fe8e271b0547f602f84e7245a47f296fc0db01a2316a8fec05f25bd38962c181d90106017c97c8df301a200d427392dc8f9f0bf418082e30196017c6d48dcf1b0a036c10e8e270d7e39647258e3908a2389401d80750eea229c3e791f785820a92725c0db09ce183c6a34e27843a1a8430482650f8e225c3fd83c883270a8418182e30196160c39b819325c23834708849f094a490a0c9c2a106020b8c065858303b2020c02f87370326392c5b0849f094612941fd91f70c121a8435692f31ba638f471380db09ce47f2979c1d90106017c06e84dd24db02dc3c688a72453209c28151f783b2020c8fb8dd31c7a036c8d751f783b2020c02f80dd09ba490c9748d829c97017c7278dcf1b0a037426e821d0fc702dc8c7878d0c12229c35087db0d5a0b0418642a18b060764041800b00be0a8427886a70d561ab430491a31a5a36a46e780db05ca0c443ef87e3112e214c3e38795189602dc6c284e7257238e2696c73724510a86005873f0e6e1cf49368e4b24da1aac35382a123ee160c0ec8e0d25ee4bcc07c87c980161ce41ec83470e761cf43688dcf0c3e0b946c2848f043a1f24696526d8542160c27b84f51c724bdc93651f78b06076404187370e761cf498186a70d5647dc24f9301094a36b46f992430da2367430f9244a3ef38347278da901ba13748fb53038106135c27a8e0d1c9e36a406e91f7a4fa36146ca8dce854347dc1505229894600a493451f7801613c498180cd00d601b492451a38e720aec01392288543002c39f87370e7a0a8427a8e4b893e128c01491f68543064c1778e4b0b0607640c8808300be4bcc72780f901ba13748d141938b060764041873703260a8427a93058052128a725c00b00d2392c27880cd26070f1439d80ef07d149a639b9309093d48a639e8739056e0aec06682232605392e034819100161cfc39b873d05420bbc72584f5093e128c8fbc3fb24d213528ecc5ad0a0d392e04185831c9e03740ec805f09ba02dc3c788a90f5e1e34453877500d2002c0ca80f3000a391e0398def829e051a150c58303b2020c0c993011be647648fb41939c9e137472941918322064c1508def1c96030c1818e471c31392e670800b0e72392c70c83d9068e47a471552278d5a0c42725c7390752391c6da8027057537be0c8808300be392c6f784fb24520b8c18182fd25da36849728dc301a200d41619227011548a66f784f100161cdc3539229093e128c28f8029019948a66f784f10d56182472585830542064c0c8808300161ce49798e0d1b9e0f6406d834723d234b4247927d257236a471c82e5235f139c6a34def9c96020c39f87370e7a37bc27a849f094612941fd84d5011248a4171830325da46bc97052298e7a37bc39b84f5093e1cfc25183fb09aa00a400592689bdf392c2c182a10326002c39c92f31c1a0c0c1ec834723d234b41ed8dee9c97160c39b8739075248a401380290186031415d8e4a8543064c0c880690542391c70c8303239b485c6fd4d699cc2020c26c91cd1b6a0bb46b451cd9cc213640418d951bb5391e041800b0e7a1ce41d48db524fa0bf415b93010576364472a821704460bcc6b280391c8e398427893049c8f017c06e84d9231e02dc304878f0d5622a427b875f1c8e390a150c0690016017c39b87390b0648a415092e106060f641a38369239a13c498786a70d562d8435686091b0a373c06d82e723a14736034922905424b84181800b242e160c39f87370e7a4bdc27a849f094603341fd91cd09a90a8603492290b06064c0c880830016017c39b844509ce4c1c98684fb09e24c3c9768e0d01a200d424f84a3094a0fb404687850f06225c45487630f1e006c15080b6a61f13c437986eb0e720c0c8f183d90d560da431b530d8b0601a4914873f0e6e1cf497b84f5093e128c25283fb09aa022498682e30606490c976530d8e7a160c97b84f50e764c2e35392590d554bde706830325ed4c1e034800b0e6e4c1c27892a71b52368424f83030d4e4c2628f80cca60f01a4005873f0e6e1cf498384f5093e4c042518da107f60c0c90b84d5239a0332983cda91c1a0bec97bd2171bdd48a62c181910106002c39e8739075248a496b927d05fa0adc15d821704464c0471c92f709de4c16066930381d20b82980c73905fa0aec017873709ea128a97bc05f1c72393c6c284f701ba137417986ab257f) (ReplayFast.packedGroup 6 0x17c95f4e6980be4b62308c61125d138ae355861f0da138968e482b89a53017c6944cd186924682634cc691c72369c26c92a71c7931a622284e109b636a49538e4e97a30ba41798d72965f1cec39e82fd0d4e1aac30e91a30da11ff602f87391b06369c17e9212832311146d492a71ca5063e39b818f03221ff45b08e43165e33445e88e1918d207347154c699cf231a417884e90106017c10e8d298c2e463a5e8ccd10106075c1d48bd099a3034406e92fa97a339e4178873716c2390c274805f016e1e3445387811bb62f44730919909da31e46394bd18e761cf439c84fb0d661b345a94b2f831e064473c87370ffa2d8472184e9010636d493e8d9105ea185c5e88b2f1c32075c6684bd183222f42668c73716c2351c72147fd83221ff45e8c0db1bb51ff60c88e550ffa2f4470c4c69801a36425e8c18f01452cbe005805f0e7249f417d918b1b220aec1ec82bd05ea085c1a382630f86229c3ed83091bb51ff60c781911cf21394041805f03ae0bdc05b878f11521ebc3e887fd24fa36d433783a91a511ff60c88d91031e39e4272808303ae017c6ed87fd0d661ac47308e75165e116c7214b2f8de61bac22286170c760e8c5e847fd85ee45ea0c8c18f032231a459787fd19a2034406e800d25d93346634818f03222cbc3fe8e2105e24aac0ec808300be1cdc05b878d0f221e54453889710a61e044138811110600346e192e10d2e384466892ec98f30b0c63c46978d661a5c696868b23b134b639b8d2c8ffb076404183a923be0bbc3fe4d6d8a320332696c2a907da16b494d84a099a30b0c2768c79a56246d2597c19123be063c0c88c69165e31e439b80cb09460fb417192ab03b2020c02f80b70f22225c40880a3031e388402f92e1242235ea63cc299078a0c12597c19123be31a40c78c790e6e06445b08cd12556020c0ec8e2105e2017c05b8791112e1f1c59780a31af533460518e0a98f3063c375873703222d84379863b18d20764041800b0e720ea41778c7916962d3c3458b5319a21ff406e8e248ffb4aac02f87fc99a313b46964c7998f2034406e8e6898f3366410e82ef0e6e4aac02f80b70f1a1e3c45388a90eea1f441528de31c5e0b0c1fd8c7909821282634c18f19a231a493e800d1b4131a60c78cd11c424aac0ec80831ada31a417182fb25c235ec6e186172237036c6a34c699ada063c6688e210322446c634911385d60bd46b94c698e6e1ce415d802f0942129415b82bd16c24aac0ec808318d138966c486171c7938868b48e209adb334439b819116c236846b6818f1b7635bc17a92d703221cdc065849f094a490c7124d6d9afe330490b8d9e99a306440c792ab03b2020c02f873719a2032c17184a307f635b493e8da31b3a00ec06d92dc9adb064439b8cd10196128c01782e30e7235b415c911323bf036c06e92df2332374a889c18f0dd61cdc0c88b610de618ec25183fb093e4aac0ec808300be1ce405b878d114e1dd4717911307462d3c5a5868b16a6146c2d68b3aa2271cfc39e8e35813a1352717c05f24a638d26b6c18f1ada36ea668c191031e4aac0ec808300be1cdc88d8cd124fa47fc05b8e2f2226477c6d14e2fa4fa36b46dd873b0e7a1ce41d186cd1c5e367288dc00b0e72033c06d80d101ba4be415d8027019a13b46e94cd1831e0f14971873703222d8495581d90106017c39c80b70f1a229c3c08cd11ada0adc15d802f223612828dac035011d446e25282bd18d3017c05b878d114e1e04048809d18a631a430b8d469adb063c375873703222d84379863b0e724b5c6b7861707462d2a668c0830e6e1ce46dd82b705760af40178223094235b425291b50072023c63c41918b06064488d858319a236a40c882e3031e4aac0ec808300be0ea46e780db0ffb02dc3c988810ffa0f22668c19105c6063c2c192ab03b2020c02f82fb1c1a373c06d80b70f2622043fe83c90322160c17d83a31c1906460c785831cb633446d482f125560764041805f032248b405b4191831e160c72d8cd11b520bc400587390f22225c3e381911c1a0f641a38193001a36120c8c79311021ff40c84cd1831e160c72d92ab03b2020c668922d81b6373a88dd24b1c1938be3598b5299a3017c39c927d0576361411182f519a1064e02f91828323396c1d481d905e20f220c7c0830016017c39b81910326063c5b084f5093e4c042518e43094a36d41f683fb1c5e00ec88d8e61233231cc068920305c60c046ed8d910586087415280750ec21f4a901c4f50e6e128c0149173a4d21a9a88dc08300be037426d911b05c60c0c70c81d725b9446e26d80dd0d4e1aac35686090a06446c154418f83260644041805f1caa063c278920305c60c0418182fd1bb6364470c8db501b608740eb922d1c8645cc2449262a2e7017c05b878d114e11448b9522d89e213848c786090c1e1a8435f8e74a407063c27881931caa0644041800b00de1ce435386bf1bb6468c6da920303ae478470c921707b20da414a520385ca036c355860900be1f8c72192b91b220874625918f0f8e122444b87d305551f8e06d84e11a8d063e0c98e550106017c73080dd09b2063c06582e306020c0c17e8ddb1b2238646da821d03ae1f8a8fec6a10d5a0b048fa418f831e0a82893c311224e460a8e6c4d900be480a154c05f088d0a8635386ab0e761cf492c418f8326))) (q (ReplayFast.packedGroup 6 0x1cdc6b28e0b1af62d8459782e71c1a368405b821d0f1e472445486ab0d421ebc40c80bd0d5a47d415e82c3057e318c6a88053013e1294248829f033135960c787370e724b646b24869912221a26b2c08300be06440c982e9016e1e4444b87c71a861ff66d1800b05fa2cbc35586090ff9350e041805f019613dc9738d831c160bcc05b878d0f22229c44b87db0f8e350c3048d649a87360c02f8c4b0ff9064e0c7800b0e6e1ce46e584f7165e36c20c8c4fb031e1cdc37986eb0e761cf422281910d9a064c00691750c7646dc6f78d7283274b9c0c88e5324fa4b140c78e150326020c02f8737016e1e343c788a71152209c40c8d431c42368435992f30a064ac47064d438322394c93e92c50106017c05b878f11521ebc3c688a70eea063c27d873b0e7a1b3470a8d430752444a6a1c7371a85394e27d873b0e7a0644366818f0106017c9718e53016e075c71091b71b85394e97184fb0e761cf4366878d0f22229c44b87750f8e38ac8db92ff00d2394a8dbc6b31c5d394e005805f1b324bfc03a8079000e053c1318347029538ae22286eb0de618ec39b8d731bc637be30b8bac8323064c27d873b0e7a0644181930a832313ec0c98ccd25ce0642666c73b0e7a38aa0c8c1930106002c02f8191257602dc3c6878f0f22229c45488970eea1ebc3e39113075235ec931918300f218241a3814f0d56030c09e814b19991de6041805f257602dc3c788a90f5e1e3445387750532063c00587370e724a44494819b01e6001407c80731bde33120c8c77903222f441738d7a83231de40c9808300be02dc6d1930105fa4b1c0c84da38106017c05b878d114e1f6c6b7925f24c51de66e18d9d26020bf47298dda8327064c3bc800d25ce368a5d7ce0d0cde2eba6d1c18f032649f43bc800d258a020c02f80b70f1a1e3c45388a90eea1ebc6d183a52227063c041805f25d1385639b87391b634a445994da389f61cec39e86cd0e6e36746a1cdbb0d662ed23bcc1930196002c39c877925ce484c8f0477989ea064c93e80cb00161ce43bc83d906b60da49598d4305ca35fa6a1cd7f1bf6350c9354d7f9bb615ac6624d699afe33023bcc4f5019613ec041805f0e761cf43bc92bb016e1e340c888a70c12209c35186ad0da2140c9708e151c1a129c2358e068ef313d40c9927d019613ec0c7808300be1cec39e8da11b3a36a417483f7016e1e3c0c888a90c1220643518db1091a1b44253846b1b45064e27d818f0e761cf40c986cd1a521de40eb8e211c5e1acc6b48dc29c5f1cdc5da4d6980be35cc6b486171c651de60c980a3032634a43bc82991a52063c71792dd1af538be041805f016e1e3c45487af0f1a229c3ba818f031a498c03a8617000a388494e819a9c4f4b746e14d29a5c6444c8ba47798e7a032c39c818d09f6064c69482b70576088c170802f088a020c02f80b70f1a229c3ba88270ef213e439b84a1094a130428186b31c5d34a622286eb0de618ec39d873d0d9a477c6dd47799ae646dc6f182191a51064e065800b00be1ce40c980b103b24b9c6c88ddb07b20d1c0f68e271b6907b6065873905760adc10b82bd238d064e06580830016017c39c81ed07b20d1c0c98d911bb60b9c05b8d572411064e3bc82990326485e92287cf85da35ca0c9c7790016032c39c81ed07b20d1c27a808300be02dc3c888970f8e1f3c6a181931b09350e041805f016e1e4444b88110f1e22a440c818f07ee47342498609101b487414f92ec8f9f032c6df856b242e33123bcc739019607b427a808300be1f3c15d82b70056085c11182bd241248b41738d851a8600e403a87750ef2229c44b880d0fbe4734189925b8c12496a916c0cb018a020c005805f1b9e46dc1fb803900ea1dd4453875b003615ac07b8cc51bae32340b38146a413032c39c87cf056e0af402f80b70f22225c3e3917d1ad3002c065873907b20d1c9048d728f9f017c6ce8d6f05ce02dc9318d690f1907b6065808303da364470c82f324c6182430786a30cd639d20f6c4f50196020c02f87390f9e48b415d82231ca635ec6e18d5105ce07b2729c68909f6063c041805f0e6e1cec39e8bd11ca602dc1fb878f032222a4304856910321a8c24986d10bb618f433a8873115a199c44c8721176d1f3e27a80bf0196020c02f92bb016e1e340c888a70c12209c35186ad0a064b842528e0d1b8612a425391f518c61f3c703522d831e020c005805f1b3a368417480b70f1e22a42b587af198248b46d852f989e213dc71e52f789e239826f5c4f71bd54bce1fb920ea5db1cdc39c8b329a2f1cdc39c8d16a5d3066c0028074a5cf075c0ec8e18a5c3063c96ec7370e724b661d48b3283231e4444b88110f1e22a43d791cd05520644706529b89b64a6a34dc69b016d4b5e1769182a57f22a440c4e699cd2123294dc73709ba13648fd526981060bcc931c05f016e1e34453877500ea001c8c7525987520662921c017032d48b606286f70dd648b40a6814702e60dca916c1d7010603cc0cb419183ae063c041801707ee066c1d48190a3a3002c02f873b0e7a1ce418183d90d4e1aac1a386ad0da2182431e861d25ce47446c152218de61bac17186a70d5618dc35f8d8905ce374a909c36907b1484639b84a2a2df45bc06651df80be01bc6ce8d6f0c2e4882715c3011c561a9a8ecc30125711d963b281fca393) (q (ReplayFast.packedGroup 6 0xd245854d2d816e1e343c888a7112e209c4088d2c9a3f0bcc6b74d17806e4ab2494c18f0ef213d426b892919fe39548c6926a98c746cc3ba4a89831e002c39b873919ee2a246d04adf831e002c39b873919fe36a4544d20b035524a60c7830b090e0a823bcc1db03be33848c68d088543021c02f8191016e18243c686a3114e1ab4914419180be021c3b691cc831f002c0c880cf01b2036c06e818f1a3e374c051830309e20f6c8b7418f8322036c0c78e270541122e0b5837a8543063c0c880db01ba0a846e987371bc6367493e8d731c56372c2458bad0c1a116c6ef448b8322036c15080dd031e374c6ce927d1c56345c6e542a1854213c40c880db0016033c39c8737031e03742458dc3075224a406683011ae61cec3bc8adf07ca35a4950477980160a84278819101ba036c2458dc307521ce40c78737019e24a4066830115110a860c8819981ba036c6e9419198c6028c631819909ae0644005873906060f6435586a7068e1ab43bc82a1240609d405a8d431b1a0d2c6c84d8d80be449a6a1cd431b9d0a860cc8c6309ae0c0c15047798606135c005848b10321de490192231b51318e0cc8c6325ca38626b4c3990295318e9708c6295131bdc3758a889abf0b0c5134d4389c6376a631c19918c64aac73c84e909ca31e639b91fa98d30e241b94c638332002c40c922f09ce36d240cc4d726022cbc634448b9ba6367417e91a28333122c0cc80a283db017c0f647799b5a0bec40c419989160644005873906060f646318c7909e21aac13a848b06060644005873907b206643bc82e518c631e427886a70d5a020c02f8d9103b245ea63ccd8906d2333466d92f90ad64bda631c1990ef20b94005848b0e720c0c1ec83470322020c02f91830f961f0c42988a70f2a1f6c05b831103b21ab497b86a68ef3002c245873906060f640cc8191103213c43bc8c6325720da46b44c638332002c0c8848b06062064278877923c61aac30492031b521bcc3758d6f0c6e49146c6481980161ce41ec834700be36b493e918b0576362415e821705ce471a245c199031e020c02f873725ce122c93e923b016e1e3c45487af1032357c6d38c6318f238847058b611c1a490c9074c79a5ce368a631cda71abe0644973808300be0664245927d247602dc3c788a910321e344538781031e1cdc6a18e111c424bcc706919909da31e46314d439b4e4b9c041805f0332122c93e923b1a85369e6af81910332122c93e818f0e6e1cec39e8dbb1b5a367c6d88da708b61b246dc86b1176936c6245927d1b4201ac0c7800b0e7636c41f492c302d6052a6d8d27d06be4aca6afc19125ce020c02f8199091649f491d80b70f1e22a43d783011abe36c470884f10d5647643048d471c1536c60c78da3810649626afc30124fa36b427886ab23b218246a38da69a2f1bcc375845b0c65122e973848b1a2d214605b878d114e1f6c39c918f042e38923fec2b9057a47d2245d2e70106017c24587fd257602dc3c688a70eea21446af8e0b08a2494c7034d5f8106017c6a1c0b70f1e22a43d7818f24b121460c892e70106017c3fe92bb016e1e3445387db09164be40cc8d89043a472492e47fd83224b9c24592f900161ff47058b2f1b411ff60c892e709164be40cc808300be0ba405b8791112e1f1c3fe448b8916214495d8199031e020c02f80b70f1e22a43d78d4324b235ea6a1c791112e1f1c3c688a70fb613c402f926090a34aec0cc81910106017c39d8d891c2208740eb8851231e0afc3078d5f1cca0a241f2448b888a06640c8848b09e24a9c9108da103ae368a245c19903221ce46c48dad1c220bcc17e82b703ae350a0ccc1990916028a3bcc2fb2345122e0cc81911ba6020c005805f0e7213c418191a307b21aac6ce83470c12122c7368d7305da376c0ec869a8917002c18184f10d561ce41ec91e30de61bac222863706b636fa0ccc1911ba6063c041805f1b86075c0cc8de305ee02dc3c788a90f5e1f4440c87791b96064c6d8927d091636726d8cde3031e1cec39e8db108b61b226d8c73717621bcc3758bb50d16116c6abc63317591de66e181d70332063c3bc8e2a8333370c0eb81990ef349f43bc41998322374c2788dc303ae063c041800b00be2f4405b878f11521ebc6ab8dcb165e4a440cc4d579b86075c0c88dd3088a4a9c3bcc7791b39064694d8190975f0ea41a48ade8923196431b41938e6e47ca0c8c193014613ec39d873d03261b340c8818f09222ebc9738d569acb1acc1884d578326345e971808300be02dc3c688a70eea01d4041805f016e1e3c45487af031e00140cb4bafa4fa345c39b8e211c1636843598b61175d345e0c78d169a870af4428c0830f9f017c8be449189f61cec39e81930d9a06440c787371b86372c6f18b611b9e376c24881d70106017c17b80b70f2a214c4418793110221443c788a910321e344538775031e16d434c84fd1cd112465d8868b1769064e0c884fb00161ce40c9830307b21244666835b1bd51246248800b0f9e474492282e7165e360a3e7c00b0e720c0c1ec83470106017c27b8d831c860b9c0ec8d95016e355c6d344918016372c27b8b2f23b247443e78d9c8327064427d818f0106017c0c9849124fa333491d84f725ce382c6d380b707521e3c45487af0fa2066c00a91f689234b9c0c881931a86063c041800b00be) (ReplayFast.packedGroup 6 0x1a5e0c7800b00be463467891db1a1e036c27480b70f1a1e443ca88a7112e214c3ba88271022220c34b9211005a0fec67c803b1c8d1a5e0c78d0f09d233c406d873b0e7a13b468086cd1a121a5c8db461180d613d41809173199906660c7877917a21cdc0578b61090a063c00587390332064c67e8d8301b646340d580fd193506660578bd103221cdc0058739033246340d5802d094634b427682a199b615ac730419997a20644242818f00be343c6788ced242a13a406d92631c66004413241918e6e2d840c7800b00be13d49809211005a0fec8b58cf919e233f467691db19de00ec06d80750eea229c3c687c3016e312c26d86090c1e340435086bf1a1902be0c7830b032202bc93e8deb231a369c0c880af24fa37ac39b8739001606ac07e8929231a47fc02f819919ae32746d4803702a602148bc80b7255639520ccc191015e49f46f587370e72002c0d580fd125246348ff805f010e06643d280b68333063c185927d0332017c3c688a70eea0a843378d1719110a863c688a70eea017c68b8cae815f063c3bc8191015e4b8c15087370e72002c0d580fd125246346d8819125c602bc15086110f461e9627184e51cf11e8e92a80870e6e1ce400581ab01fa03cc494918d00be02dc3c888970f421e8c04387ce8f47017c6628c8d160e35ca308c7370e72002c0d580fd01e646343d18d1a8543063c6878deb19e233fc67e8ced010e13943bc80db031e0c2c02f8739016e1e343c888a7112e1dd43ed87c7054232c41a4869b04c61a2c10b87fc8543036c39c82a100563892150c06d031e017c15092cb00e233ac019803b044600c41fc8cf88543002c036805f029e05141a3923104c502be0c880af24fa37ac8c6818f061618440cc8d3b0cde4bfa0cccd4319cd02be0c7877903224b8c0cc918d015e06449718199231a1e9437b86eb06f624a42228b47054235fc92a87cf857a1f3a3d2c0870c23335c2b58e54854306648c68929088a2d1c02f880d1ad234fc0428610833311145a3818f1a1e33fc67687790c2e021c0c7911b19e106460c7800b0e6e1ce40c88199054201ac666830123b233f40d580cd01fa372a150c18f0ef20a821a5c66b0da10a860c881990542463400589290e6e1ce40d5802501fa311c17e8bd100be1e946b792b7197a321c6c8808502a60d2c8ea47a583220664150918d001624a439b87390356009407e8c4705fa00b45e88b2f1936113c6c4821d010a017c30491c91896138c3e58ce1194e214c1a481530f49311e5e8800b0e761cf435586a7019a372c368861d1b06311c64dccd51942326a6e5c73f1b952cbe6448ca119810a865e8818f19fe33b40c7800b19fa2cbc677821d010e33c406d805f0ef234248fc91c923f906660c8800b0e7e1cdc39c82a10356009407e8199199a0c040668dcb81de03a40e4419983220a848c68c4712521cdc39c800b035603f45e8819905fa20346d8cd851b13335c64e8ca18692054c8d04c47831e1de2494c0d901b6480496f480d87ee13840438bd1231a017c05b878d0f1e1e4445388a9112e1dd43af87c7101a24a4057c0af197924a639b8739001606ac07e80f3231a017c10e801b006e31f41a49182901b1cdc39c800b035603f48c68c89198220346b742a18322063c6788cff05d2021c15083010d5618243bc87e28543063c678818f19da066417e8cef043a138404382e901b6017c3bc80b7231e1e3430488a70d421f6c9134199888a49220c8c18f0016017c39b87390196135c27884f703321de40c8918d035600ac07e82bb18be0a8471c8cd51936021c6d842a18e72032c39b800b032206ac01582bb18be03f48c6818f0ef213c406282a1125218246234c5fa57648ec6ce4c479b9636b47278dd3010a1f8a494c6f70dd61cec39e86a304f21b44141837485431ce40658737001606440d5802b057603f4079918d031e1de4278819909ae017c5e88c5f010a02dc3c688a70eea0a840cc8d8919b63284406c1530d250a865e8818f0ef213c40cc805f0e72032c39b800b032206ac01582bb231a03cc07e8c5f010a0c2c6e589290c1220346bf4191831e1de4278819909ee135c05f80cb00be33c467f8d0119fa0ba404382a10322129425384a90c1233e46238055013e0af490e4d1b80be339c6dd8d9903b60d248ca8dde8f471cdc39c800b035603f4079918d031e0c2c02f808709ca19bc6b78c891982054c1a481410f4622043c980b701b2034468d81af18ad34fe0c787790e6e1ce400581ab01fa03cc8c6805f1b7639e46ef808525561e8c4408793016e03640688d3e9bd7063c88a4da3998247a468d4d698dd61bcc222863b1b4635a26efc05f19ce32bc5838d9898bf135c065805f00de2b7c6b78cc1010e0d2405b91e718bd372e06e84d70196017c0c88adf19ae32746dfc0851b6300dc0a991d49b4f076c6738cd71a8719bc6604b0786922c1a696d18d0dee1bac1bd84450de618ec39c80cb0e6e002c0d5802b057647fc01680dd09f6135c0c7830b00be1de427c84a1094a350c69692b3010a02dc3c688a70f02209c28185010b724bb414f80911b4e1a2c69fd1971a7d369e39b8bac9a87111437586f30c7639e46c88ce10c2e350a696d1ff01ba017c6968da3010a469a6d1cdbb0c2e35ba696c4450dd61bcc31d91ff01ba017c6b480851a5935a66b78cc11a87))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc375873b0e7a1b4405742a180c64b6a0c7c28d24cd02b605680c9018e1a9c35586f30dd61cec39e92a503c60a840cc818e8543078c3048bd11ade33040318349079609a20ccc655246e1b42056c0ad1b520ea49528199075236145e881d7054222a43fc800b1852019c0eb873b07ca0f1c0be83470692052c66b42a581c6137405b42a181061ebc0dc82a1193906666d48dcf0e7a1ce416f8c6b058628d2056c6f30dd61cf40cc84f1254a03bc28286970c2202b4024869324cd02b60778bd103ae020c0058c0d031e34c461a821d24ce02b40b588a90ff201a41d481d70106002c37186f30e7a0f1c1a381450056007c079819b0f6622043ea82a5057a0afc04f8c09098a0a241c685ff04b918461d48bd103ae020c39b873d0e720b7c3c886110586035451388d3145e160c2448d91016e087494f479180161cdc39c8d311abe2fda34bc00b182a11cc6eb450581de13c45e881d700161bcc375873d182236746b78db500c6138c2c192670a0a0124349c28708ba11d416e8637013e145c3504505801630440418c5701aa02dc3c6878f114e22a43c087af01aa020c0cb8287000a1dac045448f8f2602da0ccc1991ade0ea434b8d9083330664952806317a2075c247850507521a5c73084d90d251a5e2c192ec8d27020c6ed80e3016e1e3c45487af03720a846534505809203ac5e881d701061cf46ce8db51b5a038c27180b724ce1e3414388a705ba209c146809f1b72129435a8502891f1cfc39b873d0e720b7c268848f075218442828dd31cc20b0c2c18a268c231cf416f87370e72316c6398583144e1dac14392668a0b1cdc39c84a914462c5416192fc891f1cdc62b8db51b5a160c2548b5883332f440eb8083001630346168c11182a018c07184d90752087405b878f11521ebc3e882a505862fdc0cc81b917f60a8607b819483330ea40cc429d80161cdc6068bff1a620d2457d41ed8af6174a0ccc73b0e7e173c00587370e7234c461a8c2d180a16e4595419389de03320c8c6eb0de618ec0058737181a30f46128d311bdd063e37b86eb06f6002c39b8739181a2ffc60e8d31175d02be31b86a2815b1ebc2c1800b24b23072006c00d05de0bb46bd400d9a3e3682005c0af015a002c39c82ff07b20d6c93e873b031e0fac0d791bb0f2a02b4057800b05fe1ce41ec8369241a00320c7c0af0a0a02b6057800b0e6e1ce4056818f231a06ac01684a3019606420c7c0ad001a029405880af031e002c39b873919da33c40c98cef05f60f6415d8347005e07b42514193831e33c467680ad015e028c00680a5016202bc0058739060613d41ec86a7068e1ab46c640ad815a02bc05180af0016463439c830303230f6424783470e6e1ce400581ab01e64634006819123d2077469b4191996a074c67040ad801a029405880af031e002c02f873919da33c4056918b05f60aec15e83d9042e46f2056c18f19fe003405280b1015e002c39c8deb19de0c0c1ec83471b1a02b435687cb0d4e1a8c42984f109ee18244098d01239a33f2006c0af0016064c15081910c2200320c8c19300161cdc39c8191035600b425180cb09ae13d469481988323064c057818f19da33c417381910145064e15080af0326002c39c82ff07b20da41ad927d0e761a4c34b91ab07d606bc8dd8791053a1e56923881c853b02a40c7830b191a367462d803702a60a749444791998a0b946604697831e33bc1728cf08d2702bc0c9800b0e720bfc1ec835b00d6017c39b873b0d2606ac8d580f307d6082c06684d70d2e02dc042808715bd1a5e057800b0e720bfc1ec835b068e017c3c888970f421a5c94581408d2f02bc005873905fe0f641ad818f19911a4e05781930a0b002c39c82ff07b20d6c0c78cf48327064c150c92901b6063c6784193815e002c39b873903260b8c1ec8347054246340d5848f005603cc15d92171b450a860c78ced05ce33c20c9c0af00161cdc39c8193035600ac90380af01460a8426b87370e72064c00581ab01e6009405791ab231a0c0c35586a707b2123c06683471b96368c8e884e10f92335a150c0af0326492c0ccc7370e72002c0d580f300564634057805f07b2123c15d83471902368c04280b70f1a1e4445388970f6e1e840fa81411969064e0c78cf119fe33b40c984e31a11064e0c78cff010e02bc005805f0e7202dc6ca87911bd633bc44b83030f8e48d41ec40af831e002c02f87370e7202bc67b8dc324de46340d58929005600b40c98e0d16c2128c2508e0b0196135c27a84ed094a2a2415d92c51c42386404281dd054202da0c9c18f015e49bc67b87370e72002c0d580fd192a054c494924d0616021c0c98d7b24fa368462f866f1c4206648eb92bc8333135c27091d91c15064e0c780af24de475c0578dc3031e49bc67b87370e72002c0d580fd192a054c49486930eea229c3c682e7010e017c05b84e31c3102be0c7800b015e0664035927d18be18443bc873716c212140c7800b00be1cec39e87390d2e45c40c98cfd1be6036c0d58085005a128c25084d709da129405b8e3d0d9a31e43c686b3236e229c41385ad0a091a5e39b800b00be1ce434b8795035624a401680fd0946128426b84ed094a35fc3d182a1016e1f0e0428cc1258236d2150c78d114e209c15087a58d66140a3d1c05f1b76339c6df8cae8f2b063c658856b1a11) (ReplayFast.packedGroup 6 0x140244ac4dd255d224e1748310911f021c979488d81024a22442c73922591e560e78794815f032c057481985322062440c1cf25910aa626d82a890fb02048da487985da477203ac05f00e901de02f807680e7017c039419581060652131c06304c5023e040808e854f021415341978106065a0cdc0830335111e032844681170204045426780c6099a134c06304d105060308140891b021c246408d81020232048c08101210aae04282aa8927021c249478d82d61e32439c89f1125210644f884090c7227c4314821915620823ecc8ab0fb11d8e44b876290db225c436479d912e1e7242ec8a725e91d6e453875a902f229c43e4803914e205a3d5c8030f55216e42e885a909b2174426484390ba210a41cc85d1071209642e882490e3223443c4823911a208a432c88d10c91d9e456876690df22b4439480190022212429c80110e120be400882e9017200440543c390a60f0a403c85310dd1eee44087ba8ebf22a43af47f59152201a3dfc8a90f7d1b7e44a86de8ecf223c36f43c38fea0f0a00dc76700351d8e3b1801a8ebf1d7c00d475b8eb6006a038c0d900be01c250ec05f039a036c0ab803700e1286603192d692d303e403091c29253492c61047358e021cd2300c7030c010d0e383834291a701ac87e427980d609e21dbc739076d1cbe380872e8abb1c142ae45938e6e164a2cac7370b29165e39b85968b231cdc2c8414580d205120a5c06902950536034814c829301a40a4414780d2051a2ffc7030bfd181e38186068c071c0c30146058e0618122b1c7050ac5157e382855e8ab71c142ad45618e0a15821a0c70706810d163838344867f1c1c19f47318e021cc2399c7010e650ee639c83b8876b1ce41da477983ae1de23aec00b0eb9220e0b2929690a31c1c892481f80d643ca40ec00b187920460058c34901b002c61847fd801630b23fdc00b18511fe60058c248fa3002c60a47cf801630323e5c00b18111f260058c048f8f002c5ff47c1801630023d9c00b18391ebe0058c388f5b0c0c91c47a38f7207d23d0c06903c605ac0a24071a51a01c23c7c1e300d205848d4416980d2078c0b481448f131a1416e478385d2037c184444fa3da1f4203cc0db00f10f1e036844e86170bcc03181d7078e0c2c8c1476ba52a1f2a244c74507c90c2e3e388970ff50996400881e816f145c26540ad914e1eb2049d183053e4612006d267015a4634005800d185238346e78cd705020a1c5e880611b0a356c1a4821904c61f2c4298789254a06bc635804381020354165803f011500360c6830b231a1bdc375873d010e02dc140828d050e0dec14e92a5035e0b840d69255001a0994021876b22ee021c39b81db012645f427184891b220d2450c40938de61b8c39e860101c603546298c6f18ee313c1a48469143a17bc6324043801a1cf4170829d0dee1bac1bd80870e6e35cc6468c5b1a9636749508043058e08641318a190f96121c42987890125099614e8cbd198a339465c8c4518fa1dac10c80d5007a022c3c28783112e22a43e087c70fba08fc132863f061902de005873b183a0fa404381ad035e46340058c1517fe25a45fb8bfb05d201840ed803d0f42022c3c188a90f1e02dc2718c348f43002c15e82c324aa30423cac0f502a205023c9c02d08851e460058c188d271cfc37186f508d204d4239855a879703f4018429d80c2018c65e40ad801602b414e8c01050233d214ec0ad00160a74056873b07960a041f243cb8d260ea4056927d00161a5c1e5827b18310f2e0058c150e6e1cf439c8c0905ba0f2a3c6c06b03c60d7c0a24697801634c2349c0ad24fa002c60882811b3d18460f180cc854b00bc221429d983a0a046f240ad815a33fc043829d001630042398d04853b33dc6768bd11a0233dc3bc8cf100c63424152878d114e1f6c071800b18021cec1f283110d6a0a3468640ad815a38343088d7b01064b9c70c84e30b0637940058c1d0dc61bcc39e82870d2611a47038605053a35446e1800b183a1cdc39e8da105ba0afc52485ef249d1a4e6e1800b183a0a1c6a8821905ce018c39d873d1c22038c8c786090d260bf414686d10d451a4e6e180e31aa2002c60e8da1057e47d435a924e8c23002c60e8e190b0618441468de48c2338846e1873b0e7a1b2470e86b11c5d141617e86aa853b117495341918d6a141a056c0ad00161bcc375873b0e7a0f940c88c291b0a373c72d828d0d9218cc14e8e5883231cec1f292a5015a002c37986eb0e7a18440c88c0d1b220a3436486330d25064630885050de61bac39d873d03220a3436486330d2639d414ec6b10c1a2faa0c8c19107060a740b581e300da052a349c7370b0638bc5d8868b1759184600586e30e6e1bcc375873b0e7a30f46cc8e7902fa0a1c2c1828d07061b2431986011cfa1a4c1a48ce703c61842349caf715f218fc57a4611801630f4033814a8a0b376c2c1800b182a378c6b987370de61bac14692051aad0f2e15f8a26833317bc5e9418f80c60992056c18f0e7a02b417e873905764a9410b8bd10de61bac39d80c90d561a9c304819903c6002c6068bff00c609941a483ca831f1cf405682fd0e720adc15d822305c24a94073802705322f440eb80831032033427884f71cbe02bc282818f0e720bf415b82bd001630346a7885124b647d2282c00b031e3052057c4f709e2)) (q (ReplayFast.packedGroup 6 0xbd40c7489f8a022a2441547b585fe484a24dc3fb09351e1e07b8196802b0ea41618787032a001400a8e608f0f1ed48e787d70f0e227c003808aa3ef443404f51f38b06066a730c2e51cc147c61ed83b490f3102437f416182c2051a400c0590886156424046cb8d961d0c3674695820e0532183c617010e19bc10e88ab031e21e43e6830710021a5288fc707223d085610a851d0b9d47b627a8409093947ae28e820d0fd5479e438884aa3c70e0c1f351e1913621842f851df8e721d328eec70b0e41308623f8c2109051b6e36d8338a2cb17642f847eb8b4a173a1c0c38122c51b5e32286d710ca17cc36986db0e46459419c46d78fd6228419c86d70e45476e0f28e54a2d345a418186a2a3b30e6c8dd51d78e9647460e281c300a2027a8d3c5e1234d377e2ec8ddf0ce5472634585db0ce5471e342809d05bd470e213843900611e4e00f8792a37b1c5c8ddc7530e6146de12682daa36b09341a24cc1998201d28d4d03d1e320b0c83251a58b5a46928d3c64f0bfd469609e8f84a3471d4c3368730a343084c1f5519d8826466636f91979072152a8cac48721e113462d584d0a31f15c42ad518b8e1e441a8c1c74b05bd45ee2ec85f2a2f31bec1a151778a5e15328aac71522a945d62438678a2e714ec2cb51718e9607128b7c0351a0b1384682515d8e1e0d44116c725045a2292896c8a321ed44a610483e68283467c0a05127845e08c437f5125a1e2446e2d6884710ae16f288ac08505ca49c2889c06304321d6a87ec08709c62172093c38f024e0d12879c1e50199438611182b2a1b30eac44850c38bf23e8e88287228bef17642fb4fa18952129c7684f958d721dbc4504e7d913620cc2a6435581de039c76b434d869a1b5c1aa4e79857e49fa73ac66f182139b601a84a9011939a62c1848c9cc30b0c7304e6580ae04d2730c08b24f249fa72fc62d04f1396e8e787870119396669185029cab0bec0664e5381b601ca727c0f501f23b02725c4c7013e19fc2944e478ebe1dda721c05b006138f62f3871b0dfd113e1728309089e49fa153c2e504360afc1534e3989d2182c2234e3383ce040c0a64e2f879a0ca41da4e2b8b5602740e44e27951e0f0451a4d31878a34c2712c5d70be53886296854c9c3b175c8ce4e198ea60faa70ac39b0e693846126833e9c17048c7054e0d8256382e1c783409c0f0e441a04df38df217fa3b9c53b0ee537be29d855a9bd722144284de58ea61d32399c753073a1cca6f1c20f0b99377e2f88ddb90c621da6ebc74f0e99374e33d86d09b9f03a404f4dcb8b3614ec2ae4dc3906621842f886d90a9536fe29d85609b7719742ff4db987b60eda6dac7570d9136c612a83449b5b1d543a64da98eaa14842e94da7887618126d1c7070e99368610783e69b3f167c6cc4d9d90ae16ea6ccc1a70b2536568ae88489b231d5c1f54d8d91361c926c4c7570e99361609785609b0717942f180309aff13ec2dd4d7b8a9a152c087840d039213540f784fb0b7d35ce29d85908cef021c0428676841b083410280cc9adf095419f4d698ae217226afc17b0385356e17e8d5784460ad26a8c0870102350a6a7c087010a34a26a5c89d10ed350e27e84b09a7f4a0c69dcd2d109134de2cf874c9a6307bc1f34d2d913a1c92293c527019934a62ec86789a3f1d643a64d1b8a5e163268bc2fb0762495a686c063102648948c9922b0022063a434c0e70199186643486189a13127c25183fb224134161fb8d01888e318c03a4cf9807633de06d807499eb16940e44cf19e52185c78f4ceb820605a2673c68509a517462bd85cb8ba21d142e54ce583a201c2670c1db0692050266dc0d7008212b40474c11857e086c6084cd79f423e8c27384591f29335666a84dd09ce430a66ad0d909b6431a666c02d01fe04041e38cc98c4618a437f4cc58b521d32202c35906c6100e20284030dfd33068c3818e997b21cc42485869973461c1314cb589ba2172658c06903d60332657c035095a01cc653d2870119184603486109943034401a8072993b16040cd4c9b8752075c0ca4c9587a20332646c0fb02991eb60f580690f5932260c78019088d321e01d80709903438427590dc8d8b12b404646c38d8a1b0c3a64c7d85b21d3263cc6b518ef4bc403a4c73a5e24b32637c2e70c1a1ac4894818e98cb0c0c3544c5f8e860faa62dc02b04b9314e08e82430061313e35a831098970fe41e34c478c120f1a622c3a1032930f61ee874c844b089412e4c3980ea30d68c38a18986300e403a4c2d8bfa0a52614c60f184b0fbc2234c2189de0f1a60ec5d7220d306629086d0982b145c3684c1185ca49041534c0d88621a0489d85fe9087210c36f4c0981d247aa602c761259930060aa807097ff07340ab803700e1289e16182e5010a22b40038a2697f7021415f821b144d2fde8cf807297a70ffc1fe86fe97a3014c16c84c9013d2ebe0ec885c92d301cc8cf8968968f036c1728039057e086c1538a890fa52cbe1ef874c96570b9c58ac0d5007e0b2c4564b0786122be654487de95ef05544b44af584d20de68c9877d00e90dc61b886f106f12b7e90d844695131d8403a407980be01e2049c0630125289e17291a4915b02048f848ab80c6463a34dc0630d351a4e02586928f4b038c3d247e3810e1f8a454c2e71c95229e0328e32913f0214942489781ba) (q (ReplayFast.packedGroup 6 0x1802884c2510c0d376e6ed85f29fd720cc43a854b0db219e2794c25105c13c9e17e86ca9e0f197c3034f0588ae0a4a77fc3c507d13bee87b8a7c9ddf34cc2dc8e6a913f037444f430785ca0c1a00ac2e900293bae39c91f698a7094c62948ad81aa22b2774c64123c135960718d64999b13dc6664a2781aa289a3d2c4df0f493b9e3869278807f00fc9174ee580c6490a756c1d923e5392e0748e4a8d8b035c3624e83807a022a60cc7551831305633e8c14995f035c657489581c22252740c0df1125223e270888e9cbf16848c74e358b3e3faa6d8c59b2565366626c92589a1f00f49204cff8b5638d20b0c1e302c11ed60f587b499fb040c8fc4cf18c7e3892677c3011cbd33b61c68db08f2b01843ca487d81a221f24d0c0830e6e021c67f8b6119fa0214677927d19da4c0468786f30dd64b223fcc06700da1fe491b88108703048c1c048d585f24422367c67f0cfa170c36780bf013e4b7401184a08d9f19fc33e85c325ba127a2e1d2d72586027a054c05304b902868c88905258e3ab446a85c311c6020404280871dfe4ac4050800301520af434182d513063bbc7838d4f061a21ec3ef88250ec212cc2f78f2700ea3a0c23b8f248b873ab4040808711aa021477f89050cfe19ec2e180cb056a088c4d08eee8b873ab446a8081010a021c77f867f226e170c482874b0e8e1cf4050801119e21b3c35e86c31e523c9c78383c118dd33c60408085010e3bfc33f80831dd21d0c05e82b70762082c1f449a1931208e447446cf8102021c4d08f1f00da1d0c6cc866b0d9d26860408085010e3bfc33f9137088a170c043808113423a0c0338d9919e2264432a86349b3319fc0418081010e3ba40428eff0e86442c17e83b1019a07841f449a1814202ac05480870102229c307866b1e4d235648291911342238c482919113423ab495884a50e9602040428d9911aa13b427a84f31dfa02040428f051d02028400980030102021403a87750cd646cc71c8f0291ab3ab43a58905256212948c889a11b32235424f4d998106020489b8d99019613d427982b5056e00bc11884a1034e164c7728eeb1dce1bbc9644d99893e127401784071b320ae2740ce811df60a3436552c38042008c827c2b501961272817c617114d3ab6482919125be4b1c75692c29fd7069c2ca4eada5621d2c3a387430e7a028400180a9010e020404282bd0d0619fc63e82d713063fac8178d4f10f60c3441287df09661d842f78075209e3ab423b904ca5bf24148c892b1094a4b7c05f849f012a4b5c46a52dfa56212944d0809f0042008c250849d01960ad446ac8d525bb1d2c96dc1a70b261bf41dd52d98cd611f24d0c67f13414b1e1e092c6a5af02f405f82b5005e1272964c6170c762642963c9950cfe237a962c4fd0b7525ae04390f112d54646482919113354b0e1e088e891ab0ef41e088d4a5831d0c1f452bb8e1a1dc63b89200a573237c341897ea3234ac40438081078223a434192b910f620946a884b109f646444bc52b99a9e262295bc20f0fd54ace0d39260a3231d2c3a1919091c70f0447152b1878223a43428950a55f0ca41b94e158cda3852956c6450e4d4aae38687209a7734ec878472f8ab61bbc39751d98cae1c5c8ec52a58da619e2950c6fb0c6d4a7e37e8376a53b055c01b8ce4a5370c8c1db5297829632340c55295857e1e0a948c4f525170bf435248a7924a229a944c6450c862cf284dd09b215e19bc81e5285882617da93cc52d0add49be2d0855ca4d71c443868bec911b00d4446526784320bcc13152618a76164a92fc5e9006149761de8b42a4b71d5c366525987e2129c246525387760f6289bc229226d493e89382baa49b040c8f74e53806e394a351c22104f11a8635080cb0d45446617480e30d6a44628f0c70b0bae47843914a898c2e2a22924c7510e99491e2d581c8a22b14bc2a54ef9a4fe1f5c88a45c38102021c77c45c18b8617043a64cd183b63342921c085043a1d7a920c0d3011948ee37c8560a46f01a4033856b0f8d48d62d58560a4631d94039522f8596023a916c8a10e4d48a610c8262a44f0874455499385da264a911d1e5061107f60e781fca3f7069c8fd52218bc21802668c2f319a118e63ab91de8c6b18e43768634a43b00d48ea5213a06a0b0c82e4e358d0a38d28a2c21923fd340606280291a013d662cd874c9d5305442de4d018cfa1272492c019000e3402463c39b1d521d4c909866d0e621c5c463892500d6487480d48c78afa231a3b4c5d70be104e609d81390ed13aa6336875324263d6427d806d00ce486c2b9847d081a0e6c39887090e2e24947549145243b183c8555145922a2564296813d2289486e38c83872375485e341874ca42b044c2a852139eb213ec03680670cda1202907d2d506193d661cd8f58a11f1fd420d4ebd80ce3af27acd08f21493a4e0a88e929e7b3cf40aa81571e693cf679e81531eb1427e0aa8fd4a11f0e6c8478f4380d6019c14a4ea9829e01ac0348067004a00747548f6d02a6406c7a183910269423e3968471213d2496036908e91d7167c0d381c2916b24944758113116945162b691450a954836035806906420dda905c06d00d648262f08636a40b20f442a52038a5a48048a2913ca403044c71051ff85ce22aa453c8a7031d47f615d91fb86520eda8fcc1e702e2051a730c2191513) (ReplayFast.packedGroup 6 0x4aca167c3c11355080621f82010cfa127c27a82cf09da199c36542cf840219fc533843f040219fc367867b0cfa1d2c24282cf093e032c250802f056a38bc99e889d0782288438792fe859f2a645638a131566104c297854b059e20dc6948865058a4a12102c1130a990806102820114cd34262f2924094a30f045284a6795a6146e1e08a6889730f045334205840a10fc39c84b90a351b1e39c910c8a37456c24f4205887e1b1c684851b040934262769338840b1d5499085a324b24c7497d84a31a12008c0738eeb035e1ba41dd83b7040a47aa28dc6c70eaa10fc990851b0d9a13d404e8d08a6431d5499946c7887e1b1c3819321094216ac31c46c7887e080436353418782293299fc31711223632995c4131b8529261e08a48a63f09d499546c7a63e4cf4363889d878229ba363c52f090a1b1c99f889d209f0f0452a489d8bb21d5c1e090f11092212c44e8871265219cc8278a628d8f1d5c242933f07821b1c51d533f8782297299ec3c1149d4c7e3ab8485158e2acc56c8abf0bb214bc3638a99263e2124425889d10e24ca43398acf209f1a24827531f9566121487846c788261b1c41b854a840310fc3ab931f0402127a28fc51f238d080610091c6a677032c01782b4a673146c24f5337944204f44da53358dc21b943185333a63e127a887c56b1db510fe887867f0cfa10fa998c2991a514c9e4038812a5bb14b43b352dba64e219a928c3291c5e0f3438c8387226e0dca167c413059d476e2be8e14887f1d2c2e192dc840f175c3859250835316740d48495034e28f42c986f90dfa22141db860505f6130421f82b5038a081c01391daa5871bec442525b8e360dda103c097038a081c0e3504f8a2e496a1c5c38b0e611b1e2ec8865104621c48b284af0d8e19ca54fca3f07822a7a51ec59f25b521e620388788b87413c96185c3034e07140e38209026921de1e08a3c859f21dc43d8863104a4a1416784b2a65f167c0d391df0dce164a996c329079a0eda995c71b255d456e3a784ed09ea456a827c02b005a413a994c64123b91b1e34484fb0c7a1b1a993c8390aa14c9620485eaa64717843258600a64310241fd8dbaa63f13b498ec4f50d9906a62a181a90b254c6e276849ca633104c7745317882644ba98ac40109e61272983c6fd076d47ce23c804f0901443e39c859f23e5085612882dc8403443c9838215221e080210ad10f042a443c28f53138b4e12dc276855b0a7a14ec2515311a1ea156c2ae83fb261f047c018530d827a4572985c4a309da1352898d1310e410f2e2ad855d07f60f2a6c2c5a7087a3612984c38306e14c1e04e85ab255a4bb40d581c7038a082473282e0a5db00ac01682bb0196128a974c2091c554ab606380c925d946e63ac914b841e14543f54d9d908e3672794c02d004604d2593c3bd164d2cce1de8b329af74774567450d90e234a210ac09d0b561d5c28682e1094646e401683e90412080c73281ab038d080698492ad25d20ab404e92fb0532121410a82011e52027414c8b7b1af62e1c2ec86451a5221dc43193069af70a645c18b7d1a5221ec42690f08403027497d821525f212146bd82011a5219e43699237229608244f84d7b813a2ed42d58ba7173e1764322867910ee21ec44e883510b61c8436a8d7aa6134c2439c85ab1bca2e5a984d2ad055a027414c8f292611452e297809d0b5638ac0e2810f031a15348a58d1aa6131ce42d58de5090a4c2410086790bb22f82984c7390b5637945db5303862e0ce2956d303055a2e4404e8f2925594be604e8f28a55b02745d892ad25f14bee01492faa5f3266410a8bc8a55b14bc97c8bef255a2f6a983c5f3260b08d417052498e024922981c7390b5637945f8451f855a147a97fc52f25fd48de08991668a3f147c91b850d26094ba6156829926062b4c5598aa5090a080433c85db25d14c0e1568299090a2b4c559930304022a92981c6790bb22b1a443c86f110d0806297809d0b56121443b887b106a213468d818d038e043c2a7840d19fe13b42518029005a008c10042158b56083c3ac8215038a1fac0cf829a8403071c0e2813501de0804066530188d6172228fc739013a16ac27a84a300520fec67f851f0d8203343a6819f0dd207140f283b6840f081c09a52ff8e4a226c41988470a9a346c087818d038d4bf60cf81c49b131ce43818d88a5f7031425152f98b56226c451883310b635ea97bc0ef0389496e32a86c6a46f02742d5925b0a1a12dc28f9237033e033297ac83910cd4bce11882230c014bb615d802f09454ba69718acea5cb190c8ee52e38862469a36ec6dd0a994b8632286b8a5bf13d435352c991361c9a963c5ad24050f5e1eb8374a56714bc68d914b0a954ac633586caa52f038c93644b98e9e19a46eb84b90da1215642288549baf1c046eb52598eaa173a91bc7391b121354374851f192a0eda286c50d09ea496a8f5c2fb23d63952887c4970b3a02748879259038e164c2a182e10446015c91b5259a21e125c0d29258a4f34a5c0c45259813a496417049cd8226273292cc223049e48da6f2c7011bc9443e04e859d034e07142c986fd221e0f7c1db51f3834e47ca921c87310ee19e2920c2230c0948de15d80c3006148be2188604a3f319443004433886613528fbc51901e147ce2c986e71b1147864398876a3230784066518f8cbe)))) (q (q (ReplayFast.packedGroup 6 0x2b5c27e88e68c7306349ad41b18e0619ec3ab86390362240c53e832f031a3e9c58545af84962a9220ac11322ed0cbe32e867b155634ec1978331238506c699683cd0361006e00d889c832b09bc31b401b80364cf2088c21b0ec61f4c93f401b818637cc82783c10a5e0e848ca8d090a36121c4728a21062e1c3c6968725113620cc448854b0a9a17742ef88e910921054088801b14d2161c8e785af032929a61e0852f21fe29a28cac3c10a5e4cb4717818d053229a451d848721fe21244258d2d10e24a928a4c5e10c0544ce33d93229c0f19ec3034df384963e8a6bdc823106d34261e08a3a991b44cc3924b0b9a362a642438ad29593070c9b681c6955b14bc87f41b183620fa2555c1a9110a180254bc2570c0d15162f285e326c10d3e18b870f069d06a637d85e52639030e12580c30d0206a471a40c38862030a100c02b0a8a3232061c5ab0d02092c3958aab2616026c0618a971c5e15fc38e820100ce19946104a978d022aac2d5930b152e1cac1048d090e3a0804646806700d24bec26583990312060c23881b30bfe1bec98e4aab8bc64d32100c5ab0d024c2c54b809b191a4d8205bc201016d2a9e387870b1615147e99683cd033e0ac60a383708187147c06182b126c12a5e37c86fd0a8a181453bc1a31109092e21a824a8e5f16b447385bb090e2164420872e937709541a1472f937629dc3978a938a6644f242ac5db0d1619d22c5c5bb10aa162a397c5ad1559092e6d8824a879718dc31882730d4d092e12583cb064604c470343cb849616a41e5863d0ae61cbc2ad87431be50f2e1e5824b157e26e42b9866121d126e62d68ab284970f2c9b28d7b04960494097813115b22afc55386fd0de21bec1948665018a17fc3a192c1152e190c4dc83c507d207bc0d6936326d62b245558a9314eb121c89249b986521bec37883150dfa26e49b5934a937326e49868a74952f29e454b8fa7a29243da54bca97155e46545684aa7a6ca35ec125812f023e47c433280c5154e0f3c1e68fa70e061ce437f86030e3a0914018844b0816127c96f84ed26752a9e097811f076e06b49a48aa6a3e30f2c12581311af647c431e92c0818b019c03680b9018a4da29b5c44b0c6e18c4205827325bd4d262f285e30bc23e9c11383c700ce4daa8f8c6f923e2180c0c68884a5832b6455f92ab1136211c5698ab3232a2a628f8c24b079604c456c90f926922afa553d2c10bfd092e6bd85a90ac21bf429e853f26de0634553834306824444125825b0172030c04f82b523e207229b7d31d0386071c010936d8416027a553c3cb0b5215842958d7b154e43e456c4aa79136211c9a48aa7152243fc55c536b81724da6294847ca6cf07940e153499136211c9418ab29af716a43408d7b0cca17fc30386fb0bc622140d9930a9af71a041e585a90ac6158429586f90dfa14f429f872b1b4e17fc442863d08e20634265848525f6444456c8d7b11364d245594d09870a34229b2c3cb0b5219ec32e85ff0df217942f18561023e04bc098890300614d8e9a583b6a6c34d2c018935f83464c729abd28314994d2e197833100614c2e98584d2a68f095c3015343881600c2989d1410dfd0f2e6d883ca9b7719ec6dd531187f61272646c7030e720cbc2f286fe8e5f15cc330872e8797413c1e59311191a4cf26cec5a9268d323664683c114d236745364c8d8b521ce433d8c8ca6230f2c2d487390d0232361e08de514dd0f2e21a851b191a0f2c1e08a6d149e367651d84fd1aff121c473c5ad1b3a43c21e5c3cb0b521a04269809b0782239c5278fa70bfe18f439388a310b616b46bf51358ae638526bfcd7f22694b8e2d481250aea158a84cd099210a12ac78b52c38e3609d42f086510c65375e33d8dd6a55f0f34194837b255e0e140a34fa78b521be42f285e3261e15826c4c18d21fd34ee2ff92c30c0d342699683cd035e0f8a646c5a90cf636221e5c33507951cae34092e28aef1c0c34086c68797456c2d48db125f6413c1e083cb0e56127c25080c909da00bc011840708120fec98885611a1215dc6468a6d149e4cdc51d85ad09fa3e9a1e5c3c1209e36c42428a6f149e0f2c69d8a208e5716a438187390d0210ec9a1874d0bfe1cac989855b0ac613540d99356a67711f413e8634879738bc1e5849f267612829a1c6f926950f2e21d868125f616a49968e2f0346147c06582b10946008c203840907964d0c23885fea6bb06342c653478aee4d1a32bc65723794d6e0f781c2a6b3167c51e85c30d0206a29abc6f90dfa101c44284a10d0218129aac849108244f29a9c39b1f094d461fd84a094cb0f04532534f90822122586c70f161934ee3878d3aa69b19942ff534b8b4e10ec2b0868125f61bec2f28409263a128c07e84ed26854d26423858c914b229487b5347824a158a9a2c67d0d8d4d0e2d38d8500620fec26a81b30ac14c761dd9117076d456e98e820122b64ce6382867d0b4e18e2990d2730e494c766d88200a5ff179412286008c9719ec2f0864b0bfd4ac620685f6a4b315d42ae51eb8b3614ec02d919780ae1582684c7010e720ca438c86fe8a3f342415a4201a32e08048f5443f8eae1b42100c43f0a3e08047d15241819a0ad41e883b48a3f19f428f51eb84022a928cbc43f22b7127c27684f525613e8e1e08a449dd73e8c8b246cfa2ca465c43346678826) (q (ReplayFast.packedGroup 6 0x19f428b843e8d9f1d5c1f2468f83521a3444e8ad88d1b02dc27fc13123e110ae1298243063e43d42128560863f090c129803084631c6c13a85e70273112c31b40b7908a4cc48968231016e4cb40cf818d1c5e44dc1e68a490272293c2979309255e04dc3849172827302dc996819f031a38bc89b83cd14920f04559852f26124abc4dc81370e1238d205bca670bb2221c21583c1156624044828a7d1df614bc69f870f1136228444c88a30d9e2a643b391a5106621d43b787ef0f52103420884190b560c7418f82c9058a153405b875f0eb6479c56b87770f8a1e64346868f0d161aec27f8075031e045409c929302ba07441a6442b8bb2221c31e8645078210aa443ca4f0a5e451a215cab315ae34fc3ab8c15153108c68969331034e0edc1dd8885263a009c1188a671b3e1bbc373852b226e0a641e881a7265a21142ec842b0fa6451c1e08a9925ea44fc4438e550cb2113431b514794264904510442b908a18f432291e1226e4bd42158290a25b4cc442292d70a3e44b45d88b0d2646459a896c51f0bb244b48a3910795f61c3c99b9106a25b147c322933f0a5e2d7c1c688850682043c0d6854d1b2220e48968b10a67f19143838afb176a43dc97a8b5f11362d6411a886125094cc642293311f462a92998cb910a3e2bcc38793312677469499bc23516bd4cc63228b9516be0e344428341035a364205bc67d016d211600d81a9108a2f82986c75707d121160d4884514dd4b7e1cc8d90908b21140d483c115b1147e1918e0b1492147a422c1a9261a4b7c4225323821e47c2422c32317e22edc5af8885108a47c419e81ad07c521160cf8235064634fc5b889a3079e35b442291f1871a0d02422c18d0b5606cc99188371062219442285f723e2346a991c10f22ed4c360d48b968a3f38bc1be91370a3d4bd63ab9344a5bf0c8c96bc1a7110a2d7a963d13705254b061e08ac4a31749ec28051478a5e462c11a9146a45b2194916518b86460d0c0878e7d0e4d22262ec918a8d731ae4444886110ea45ec16291e6a28f451c3934ef985ca3be2928c3c11545294e52983c115794906387933ea45f149436551a58e42451e882917a95a31914390889b10c220cc8bd8ad10a9943c689e883d11313aa633582928dbf1c5418b86de9c6b3aa42c44aa9a5ea17da0d4c1a9245e2aa26cecb9f16b634fc5bf4aa994aa0f0455f4a4980564d7a472c8e517990e5e0c681c28353006c0d483970e5d218e5248aa88e5f29741e08ac6872f494400d839707221cbc43181a7174e2c148d289f08353494471a92c1245e49040d448639c6605240158331263906a653385d90352218c1e08a3b144214cc24383170e2a451c87848638bb2284c54c848721e22124425886310e219e416285f7250a10346ce8aa4835316b40d483c1144226d429983170e2a210c89e41a9953214cc24381b50351316e02b8c5aa4834b0491785ad118e476c92892c726a638cc0a4814b227e00ac19880c701924902963d337078229f409e89c0a58338d4917928ea54b08241f5528f949e49fe1e08ab2a45f1d4c19183910e5e0d040d683eaa3e3103424284cc9c6b069c6cf872f0dfa14ec2e1c3bb076e4c7401385c307a2069c89f8e55092a38d2443d1e1110e299a8f0cad71bb70f0453648878bb2221c1e08a6314421c4c345831723c2479a443ca13159e18fc34586b9110e479a568c10f046a0d0a532ca6515a11ae62ec86b905820b246ed91e78bb219d22e1c59f034e170c2ca51d7892e4d2a8cac4c3038945ce2d692831d534d3c2b64d6d8a1235b26f5d1e70ce5375e2d481a722e535be24384ae9a7f121c2099115256620dc0c6887126620eea684c5ad0b79266629985ad26aa4a0a4cbc403078d1f4e20986ce8ec7008401587d28e5f0c8c1c88dea8b5f070c2bbc1c50a8b014409a439d9b9e027c072847c840300bc10041a9938229f44dc913c803706a43b1801a835306a400d8323034e221494d83bb10a21c0c21541a98036069c191888503520e72215c59f034e0f741ed91df23ae4b5c71a439d8d0248ba1cac70d1a7d0cbe2dc84b08497041c0a441b5a69e43c20d8ce211d5215b200dc01b0e3e092a00dc1b5179206d40d885770ea6006c4cb842a836306d45f88bb10cc206c41ca8999065e2b4a1cac66103620e5454a8ad109fa49441ce872e836b06d412581b1072a2aca215c665085506d60da824b03620e5455f41b5836a15dc3a9824a836b06d4125c01b064645b20dac1b104961984928839d036a26e4552852f153229f44e08487232906d63a9873906460e44398833f06821c5c442810f031a06d46eb92831092212c41a887122ee34221cac32307290cbe19185af0a8a19ec1978dbb23e218021cac3951add47c60d1928e9f4f09543014aab89da127a215c3230d022aac0d185af0a8a17fc300842b222116be096825b068506c61258335036216ba3e9c135159116be1e0824b066a16bc3e9904f073a3e9c5225195a6aa43c27d3d21b149e288496389b48e6b0e6c6c8439d8afa0e7439a4df39592357e02a81c69a7714cc2d6913c9a5b09ec31b4d0996ae2dec5c68b95090e4722585c4390c0529a60bf8d5e91cb1a2c5e247d38cc616ba3b1c24b036116be125801b0363069c2cf93590b29030e14c86748037006c559801b15b2030c00d8abf15a616bc0d88a99090e) (ReplayFast.packedGroup 6 0x4d8a12dc25b1a7d3cf61908e3c9d270d8c37f4e879e7a3a847498e869fdb1ce45324f098cf6463a780d03920c20b0c78a4ef19de240c478482c71fe13bc677882bf05963c02778cef105863fb24b6c1a512d9454e0f381468d8b0104362514b84460ae28a3c323068144fe0f38103028944b60f481aaa2231fe40e281c921e203f48d58059001a3d6e1fd80309e7f12842f183fb0c0928a61e083bd14513ce61df83bd14253a267518f3f1d12055479c4ea39d463a640ab8f5a9d4705440a98ea299ab138c66a51078eae0b7490383e8a1e300bc0158737035646b406492110019413e1bb837303d6051a4bac2ef075225d277dc3030d552c365868a6e9cab150c6f1c59f143e164c24e81a5044d2de6299852d16f136b60d0859291033e0c7579061203222047e94d3fa2222af469f4d9d8e362a7c37f4d3f823a0d02673c53b143d32561bb8c09820e1bfa586cbf1053e2d52568c6010df6178c2f28343159704740184abd864a0c9c0184a9f86562a7a55cc05518112ac605e80bf0d552aa652a85ad149d2a7e1968030952b406c75890631f0a22047ea4a7b92ee16b44b74a678b5243d4018811f0ab929962d28dac94a72ca41de8aa489a302742684a518dfa0dca526c5ad13c5291e38c8a4681ff03fc08086fe949306344cc4a47865a0dca520c5ab19cd28de3a281c2943f167c2c84a1b81fa07124b6c5430b2522461e78c94910f169468f40218042006c2b8801b110b16943ac8de28a3f1bf46c281a70a3d21ce3878b1090c738cc0e148458c82191456547638b4a10bc28a85630ea21d0c26a81b90b951d462d285c88a4f0a64293468f834e165a2f4c2cb1119149e24286788a3f1bf48eb85968a27129c44f450b8bb219ca010c021003606a63ac8521256d008639a81a90042144c5868a650c8a1c8444d8a9f0a16370c2098a3707822a52289c01b0eb2169439c8da323721a1a27fcaa70e4106a62ec801b0eb200840d486fd062a1ba419183290a3e367c27f8891268a49fc1e0852f0bb229f42898a9889ff0cc419185a50eb2083c35684ff0d1e16bc1d7c3af07d1147e39c801b0b4a1d640d486e90e9a0ca419186fd0bb2083c01086870bd222441e084a50ea113fe3568759041e16941e088ef225a16bc0cf83e9079e13fc95b41a98352147c2ec80210e6a149c443851f0e6a149c00d927f1a7e0f043a8c75922962a62293c5d90a4e224239ac01b0b871d6410783cd23c5149e1e08aa48a3f069c2e141a98036083c0d4851b871a36420d4d2d70036169439c87591b460084343851b0a3e06a457d852f16221c3456841a98a361c1c00d8759041e06a4387873922ce043c39a92468353147c2ec81a90c8a441a0d4c01b0eb2083c4b681a88a37147c579801b0eb2083c387851b12ba06a65af888507d2067c1e781a88a37191499d45138e1e467225cc13d1f05008600d80210dfa1ba419185270ea21d549a2851b1b3e2b6425c93410ec6144c11c8a6e8ec7104c5b8475180421ba400d85a50e72142c3438d1e8e6b16943a684c70fd517a60d391950b2d149e00d86f10ea215e48a9451d94d608e456a451ba4a2290a289caa92229008628585130a3600845f88bb71a7e2dc2010c01b0a161d6410785a5034e008228dc50b0a262e5a010c885263a4dbc0e280211b9e0fac2e9817b16be1d8a289c01b0b4a1ce49248687041e1cd2285d1b9003513fe2898526835306a495b41ed8a2a07b20d8c63f0d161ae20d4c51d0a16033205bc5a90ab9006e00d80b71782006c0d48323036106a60d4801b036302dc39741a989fe06a405b801b0a3606c428f932d031a0e5443141b1816e006c397851b003602dc0d48e0b160a1c3c5c38ba713e216b429981b121f1146e00d80b725ae1cba0d4c01b016e06a452d92c1064613fc42240b7816e0c8c28d85e914a22ae22f4c873143e176428d80b70652286c2f44a1f8352146c05b832314a521ce28d80b706462afa28dc8730a3602dc439832315a5286e05b86fd1b3d25d607b87fe90e725d405b832906461bf46cf88730782293c2ec8533228d22464438a4490e702dc19186fd1b3e26e4448832912ea176418a8ab30b521c3453e85331caa21cc092820910923bea4dfc20925bd224605b86fd1b3e25d41948323062a26e42ec8ab30e1a29f4552852d1caa2244104889b25be1c843228ad692eb21142d485d9016e0ca418a86fd0352367c4df8a1f149a1c542d68533112221cc41f8849227a4d5c4ba89b2937f06a405b831506460ca42ec88450dfa367c1e085a914f61c5455885ad0a662244439883f109244f494189bf12eb063409292768bd30f045238a1b0a664902215c5e724bd02de21580b7209d06562f481948f33069c1db442b816e2f2405b842b09fe2afa346c4290ac110ae2ec868d0b0210ac05b8d9d157e1c1c5af92f5046a2f343228a668d1b02dc55f92d7173d10ae05b81a9157a02dc0d4884502620d0c2d48975149210aa05bc68d0a3602da347d2df14811a362ec80b70f321a3c34683c10a6643c48a3512da5be2a8277dc397250506c644d8899114620cc41e885b036102de3cc868f016e3bec2d48209024a38d40e14efb8f321a3c77d90f19c6a4cb277dc68d14fa1a3434787990b5a39564e08efb0a6643c271ac18d0729299e91685f2913b0e0c36747998d1a02dc6d8928e887f))) (q (ReplayFast.packedGroup 6 0x37829dec2e7031d4eee61b93b98512305a9dbcc6300ed4ed62608442a767037495a53b18952227a593c7030e021c145c24aa3964e2a8a5c5c64313d92e165c28b930c7e2e2a9d7c145005609e29d6c3990529062e1cc820903154eae38187052756190c3228b80a7571c0c3828b89970619045c453a98a4a1b429d3c69f0d91293652689e6a74b1c6c1bd53a3871a1b3a9d0c39b07c933163828cc4a73f03fc018539d8e0a32561b9837703d632540a3539b91421c8a9ccd12705694e5e15783baa61f0144987539584a21c66341860087171c641c55393806a4baa7aec1d5039a07647ae539180be01840328e94a6ab036c35a935483f716e40fd538f80be036c172848ea6c34d849654f598e0a1cdc7ac4f318b523cc2916c04924594e360298dcea717113c8f353898d02181a9c3c4bd00a2373a9c2c0fd0202164a9c1c5a90ac14e0617e923ea6ff1d240e1537d892e102a528c6ef14a14dee06f84e71a194de63078d0c9f7302140418fb8a6ef13a4817537581a201d29b9c38304ea0a4256fc4e915bd4dc6274821915bf0fbc56f536f86061a9a9b6c1fb0f761f829b5ceaf02aa3e0a9b4c0f9032d4d9689382b29803073c60052c18b424b029b1c2c305ca0c2211ec3bd04794d8696a8308a6bf183c4534e9187ee13842234e8589da4c420c2c1851d223a129add1e51d01113e10d82bf089d2fee7658ec517f63b229acc66f144d4d5e04282e5057e45f29aac2e50621174e234846d0ba5202e405878aa6a7078c0e151538206454a9a7c04b02694d362798401078d39863068e610f9a214c3234d0d9a1a111c009801911554d2627584df0b7547e62f091f8a68f01840318352a68b19fc16e533f8b32164a983c16525e703ec0a452af83d6052a930c833240130763858c1ca4b30e0c14a51d781b6483c03a516386021a8a152c05b054a097289ec4d90a05436e02d825c82372af4018811b068135a631a845d05291d562d085210eaa35a279ec12b0aea157a79bc6f90b253cd63838f3c9e67169c26a4f31a1ea156a75ec3d507c5340612a8b5e95271d5c899865f0da21b2430384f10d560c0453dc469052525be1cd91d912dd263e316847e92df486c40f829092c70df48b1487181c613748be48658bb2219443892f30be524e602d8f5a9243138c26e84eb21b5240e30b860d2121231e156801a8f2b06f43a6473381c60c34281882f0fc912ee01b80f701b2065c8eb8072873f0be4066418582ae055479940c58b364982060c903030a0e7c06280c109760e0c490472d886a1ca634191a6897f03643ca803717ed12ee0628185073e030425d8399119d12ee87c8899107a1c3438f814f027a15fc25d8d0114f62a4c4b744bb8a5614ec53d856c818343e444d88330e3e01a406084bf0aea233c09e89391f090306060806b004a2484957933e873f240c394839f030a0314036806b00d212ec38a8317027a268c2b989630a5a044c9008f351e6e3cc4418872d0ece17543098637131d12ee06289a312420e1c25d4729873e053c0c28025003a04d42b989a2897701ac034837706524cfa1cfc8cf134615f40c2c729030a01a4033818724ee233a0c2c72900d2019c4818733030a07bc25d839f134512ee4bb806d00ce43e444d88a31066216c2de8a7b1b9612ec4b1473392ee01a403388cf1d1207bc1cd89a321f2226c451883310b648044b18dcb14f616f2394c9030e66049446787291346231c49cca7b1b624cfa394c97700d20ef487c8939114636c442d8a7b1d7a1ca47d54733821e0314012801d12c604d47108839114643e439989a2a13f367c0d3930694d3167c0d38a68897744bc25d85be9bcb03d429b856c9bc73e1484f8eb0818b25dc06289031bca378c92c896f119e14cc87c83951132063441e913d12424cb499f52599bca03143849259268a1c9444d883307321c7c25f53458732429292cc6ef24b123461e088d0a683073c946d28d259949662d4812524b14cfe1de89389bcb29ec6f1c9030dde34061de8d9f127112fe03480670afe258c25f8e208e5305542de44bf821e08240c140c5818a268a25dc40d09f611ea062c6ef0ff200a400e8027118e38543948a7b0b3e287c6f280c5097e378a062cd0100da019c23e84bb01894cee1cc81889e8719ac7a15337a0264cc62b5901aa6471bec376837696bf0c845af531d88d61582723ce4700e94bd6336921a9cfb39f439052f3a3ce08d414c82dca5bf19fc6da52b78d0648ec3025247886a469a8fec2fd224e47f26b2c2eb1ac9465632a924694830274520468f8b3e1a3a118c659046110fe335843ea1e31d6495b4da78d02369a01fc0d5007d3a0e0698e8292db167c4b64def8d064652267c59b1bdd058607d816085471ce487840938546024a266c4cf0e96133256fc61715be2a2296bc073000e063a7f6cfed00354b062b885cca51f17fc97f91c2a4ff0c9c1a0520b865a0cac38d920b0bc208c48e19347153d49de7a48eaf02a63e0a92fc09505c1494606380c90d4d49262b5908ca48f1a7c365522d81ca027a908c20f1b21005606a80149d23055c0a88e90a3c707047198182a3c31bec3768374a3af46fc3bb51ad8c561bfa67ac20f19e946ae38d8636a33b14ec29f81aaa32b17941248600a31f4bcc15d517383c206aa8b3c1c9038a03f4732503180b204d269fc0310346) (q (ReplayFast.packedGroup 6 0x3b6c2b58c9ca82346bc17b8ec70396509c769860f1a1a0bcca088ecea33f467c966542d83ca07ac76181551d7d4aa617a92a8a35f3b6c2738c9da84e3b4a57cc2bb09460e8464e4969a69a3b5217bc1cb05ee3b0c91f81e103ca39fc76c8ec11db63b3c0418ecd04f63b2c76280db05d200e4a0c896885ef0bdca2949699dae116476984e725d50bde4b481551d7e3b341af827b1d8a00e40f38ec101063b2c0f58ecf05d23b6c17b8edf01b2072c57c92951d92207c4698609235e3b4a4b4cecb12d24d8606f80db257b3b0c91f8e7e92d3031c766828104f639fc76293610efa4794a168ecf12d23afc0f18ec3252a1e0c76482bd289525a67668281285a3b3c1748e7f26c21df48f28edb12d209ec76292bd1dbe0c242b582bf1da6234c764542d92d207aca088ebf1da64af476f943f19dd50460f5942c93170bac4c5536180f23b2a4b4d3ff1d8a3b2c7308e7f00720d1c06d80730eea1e7ca268ecd06be3afc4b4936128223b02a26c1e503d607a4761944d1d7d506626e92ea85ef3b6496994551dba0bdc76181e31d7e516476d42f7a5a6515476e8ecd05ee0a0c76342f7a5a6515476e81551d7e117c76980d90396017c0f58ecf05ee079c760808324564894a2b846b2832111aa2bc61728ad51662b5945788be3b4aa2ac1cb28aa3b1c17a860d28ae3afc76c81551d8607840f28ec11db63b3c04183490d36037476b856b08b23b4aa2bc2f50396078c76180d92551515602f81cb257a511c75f81e703c63b04761808301b2512642e87db2891514622c8ed6a57b51440f28ec3257a0554a29ce611cfd51467308e7f28a2020c76081e11d8605549b054519cfe3b3c17b81cb1d9a09ec7658ec51db6036c01c84eb25d5513e06d8ecaa57b398476d84eb03d23b040e58e7f01b2511c95e544d95ee3b029b0c0c71d9639fc76782e901b24ffc7629361057a0afc764944b84520ad2a24c98b1d954af62b592bd1da5511e1758ecaa57b020c95e803b288b3b642298ed0a8870374975543fa87e5106316943ca87f00bca1c943da21e3b4aa1dc62d287313dc1e3543783d60532a1ac30109ee1a929fac4631db94c9e76883ef264d48fe3088e6185023b32308ced90c22118476946119db23b6c2368ed11cc23b1c9fb8edd01d6019c30783ef09ce111c4099225232620ac4c98ec905fa443c75f81e30c2248fc27a8ed71daa3b2c9ebc0e30d6a44f2730ce6108da3b62730d3f71dba3b1c76f93d7280e39829ebd3f727ea3b72730cec527ae3982a19c4611db147fe042821d23fd4a5e3599296a8633afca17c3691d9d50b68878ebe98130414604542b829e05540a28ebea83b15aca0e4ceb83ba07640e98ebf1d823b0c67580131cfd380e26e8e02a8533b5ca13c4591db15096a038ec4a30f461c76c542383a20ba442e542182d63b328c3c1731d9909a68c38268a7d70b9c7654e4389ba3b6a5e9cbd31c854ebe766835f1d7d31de10c82e709b6019407184f51db63b540438c771d86074c2dc91ff10ba183c4138edd09b614042378fa098ef021c26d806518ee204c91291932456098c0ee81d9068e3afc6758ec098ef0fdc9fb84470c1e3b72009c0651d96038c01c80750eea47140098ec705ce0864a0682631dbe0d1c27a8edb1daa43f40ee81d91d7e38cc76040139d96038c01c80750efe20bc3ba91b309ae004c3048c771dbe13d476d8ed5010e15ac75f8ed902da4ebc8a983691d823b3c0eb93ea8027135c07191cd1daa13d476f86b30026141aa0fc039282d50760a68ebea837139c76d541987de3b42a0bc0dd00e906460718190a7fb1a6476e93f727fa39faa0ac2bf0619504e1af8ecc80270aa400985b31db54c9e30593d71c724c9c323541183c23b0aa07c35b1d99489e0429226a8135034a04401980322a22a06c0e328170bd49bb4e85896e3a12969c4eb1db5445e358860d1156021404180111d923b0463783b105f64b4a455c2e700c622ac8fa8217043a0af488b8ec8a553183466092a8a81339fca03c2871d995016760940383b23b6a660c00300223302a00d2cd1cfd205e9fc8ecc80270fbc76880090026136c07182eb1db211b49758e7e8d33359430582eb0d66136c3ed88170d3131de76582eb01c64ddc7638c7727ff09ec7664c779d960bac35980e31d8a00e463b53fd85d6038c9bb8ec727f70a0c76653f9a7f23b0c3d081031d82075c1ed8ecea7f307347608399227d4fde1468ecca7eb1ac4765536d8f0607449b653f38da203b414b49d1877e27429f8c67f27a54fbe3518296a7db43dc582461581b218526d6c59f1b594fae17492eaa7d30fbc71c53e79cf6391430b8d92a7cb016c22153b580aa1c0c38283fb276944f6253913ca5530bd4931527b83aa473c3dd92a9032d36066c0860d0c1e39226c0cd970c1636026cad27b0a05161e2978d950b0d4f8e13a8294a7c313f42df53df8ae249ba6f5c4871bd6161a886c68522194f7637886fb0c613aee3078ebaa7b71bec3015213a4263c3a9ecc2810c6d4a8637892a0a7af3b142f78ed0a7ab00bc0168332a4771a042ff4da78b4e10ec91d8da6a7a7093416e53d1882645929e7c4f518c944168828cf086971d043a3834aa79b19044fa53cb8e061c1c9e4c8451582190c56153c781ba036c6e842678432099a9e2c1a726594f0e1e093c181c60c229dfc2f505ce) (ReplayFast.packedGroup 6 0x3b2c9b082650196020c17780f3005a1f1468991bf033648aa1d2c01905563b7c1808ec705fa3b2410e8ecb26c20c0c76780cb02063b04083810505de310461f860919923b4c670876b031d0aae76582ab1d8e0e9473f805f02063b0400c82ff1d9e0be476483a926c2099404182ef25a649c48f29361089e262c30e43a582063b0400c82ab1d8e0bfc76782f91d920ea49b0844f04fa3b12155d36104ca040c76080831db613ac1558e7f091e3b4c1d2860d27e90e969b083a4891f4d8430b83a5a28a5092155c26500c6040c760808305de49c48c981e105563b4c30b8a890d36001c1a391d5029e052a155c26502063b0404182ef25d64aa401d8edd08aa3b42132c103280900660818ec1280600940f08019019a0e94761835504ca3b7c76586b309be033c1558ecf0c4a3b1c0818ec10106124c45543a584ca3b7c96981031d82073424983a51daa00940f08019019a033c3128ec700c6020c17780f3005a00ac24791cf244e2be4764449389263b4c1d28ed50c124d32249c2651dbe00940f08019019a033c3128ec702063b04177861709d2124c76181cd1a19124e067923f26ee39fa1d2c4931da6099476f84e5004a078400c80cd019e0aac76786251d8e040c76082ef01e600b41e38609074a3b6a249c2651dbe18947638617004a078400c80cd019e189476381031d820bbc2708d0d039a3b0c91f88a71cfd0e96031808303b21a6c2478347239e0f641d08eac84cb00940f08019019a033c3128ec700c6040c7608083020e0bbc079802d00563b6c0ec881b1daa138c87e848f0fb6473c75683a105763b2491386090d4a1ab41888eca8033189476387d500323b2426b806302063b0404182ef074a3b4c27984f71db63b5476f81d90b0619bc3cb826509250e963128ec70faa006476484d700c6040c760808305de03cc4078edf09ea3b6c76a81d9091e473c1d28eac901f135c0818ec105de185ca0192268fab040c3ea944f1cfd1f5691f81c080330aac76780191d9a0d749fc401989ae1894763806302063b0404182ef091e49c491591cf232648944078edf0faa13cc76986170032135c22347d582063b0404182ef09ae18947638063091e473c079802b0fa9124e26b849307ee0fc4a228ed2911f114c76c480f81e600ac27a87d59db6203c76a42ab82063b0408280f300560f1415587d5239e2ea427a888f1db533860eb82ef01e600b41d492270337066c270858109463b525d4c1031d8200b408281070faa473c1e280f300563b6c40d888f9daa3ab41d48ba89037128c24e859d0b251f5615587d502063b040eb86251d8e018c04182ef091e3b6c26e84e728523b4a3eac02503c2033c4b480cd09e23b5a155c1031d82075c1e2810501e6009401581e11dbe0aac0678969019a3b5c27784ed1da63b6c76a85830faa206c4478ba999c23b223eac9691dae3b6c2768ed50b06473c0cb42ab9dbe1f540818ec101060bbc0eb86251d8e018c969879704ca3b6c15586170c1a3b4c76e934d08b63b5422a8ed70b06366476847d59dbe1824155c1031d82075c1e286251d8e018c08282ef00563384764821d07521f54155866f1daa489c016802503c2135c26f849d1ada3b5a3eac08305de03cc3ea8ba9239e4a4c0cd84e909ca16047698b611da933861db82ba8c4b504c312462f80724baa312c107020a00ac6208c3f04f2189476986278c4e18bc37f4625820e0414015827902063b041778e611cfe513ca018624901f3ab41d082ba8c4b30fc62086251cc239fc76f84e90c12020c6a3461d9dba09fc762436f804a03b40c942ef85de511c76f42ef99c213dc7698edb1c9e00ac9f582e305de09e46208c3f0206041c1b783691d9e47f430e42ef99c213dc76984f51daa0fdc76d93eb016a03cc016801f004a310461f8609088e203c8df82ef07424d2c756862502163b02177cce11db613dc76993eb05c600ac15d8ec905de3b3c3da8e4f8ad63afa670c2e30056338415d8ec905ca3b2a670c2e3004a4fac016801f188230fc9a58ce10d56189631291ac99c34fac17181071d7e51043554c2987b63b0a5fbc1d31c0500160aa81cf000a01c230ec2ef1d91184619681071d250bde30e934c84c3021415f91f483c3504476b8e4303c239fc61494331da507860f08ec328223b5c4b482f71d8e09840418003001e3b040f381e91d7e3b3c0aa8bf719c109860f08ec328223b5c4b4826105ee3b1c0e592631db60bcc76781eb03d250b475f8ec11c9e4b3493d877a83c3504476b896904c20bdc76381cb0c2207840f28e7f1d8249a4767496981ba038495e426198523b4c13094331cfd09864b482f71d8e0bcc1308ecf285a467ca2649698c123b646148ed30396114c768803b25d6021c4b44c2985ee3b1c8878ebf03d63b3c17994111dae078c76180e1185239fc26d88a70c2e3b7ca088ed7221e3afc0f18ec301c2079c760808303960bdc763806303d63b3c1798edb1c061ab406480c70c121aa2614d4111dae136c8878ebf03ce3b0404181cb05ee3b1c03181e31d8603840f58ecf05e648ac9128ed908ee11b476e8c291da14fae9f58ec6a8233b2ca2b8edd282239fc91f8ec305ee3b1c0e582e701be1174769860f28363432933c34924cd515ea089455a7ee39faa25c56b1da55046a08943f9dba11c476c5411a822036476181e31d7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123e01d941684c3004c64e41939db2004c7698edb09ba5142009c0130166064a009c0ab1d8e004c76b82611d960b9c0498e7f26c2229a155c16d028d0986307943e83273b2c0558ec705ce024c73f936103261824a0d88a68327004c76b8ecb01563b1c0498e7f287e183c4c888a91db5004e2228ecb01563b1c17380931cfe4d840f0940d0026136c76f88a70c12183c76e81931d920bf406680691d7e0aac10e80871daa19ac948421d80be217491592eb0eea344c00392cd027a098a0c9c0ab1d8e024c73f8ecb281a3b7c222801303263b3c181821d055632c475f421d81563b1c10e808509b6024c73f8ecb05ce4d8402f801903c2217491587751a264b34131814f027a09820c9c0ab1d8e087404284db012639fc76582e726c2017c00c81e10326217491587751a264b34131814f069209860a38ebe8327024c73f8ecb01563b1c1739361003207840ed8ebf0326098c8e28775259a053c0a3419383b63afc1a388168157064c1808edf1d96098476b86b309be0be4764808505fe3b3c171806b26c2024c73f83a71d8a08849fe8ed31db6024c73f805f0032077ca0c885d0066209c05543a780720afc583426183260be476483011dbe3b2c9b080931cfe4fec76e86b127fe3b1460884930cde1f7c76a87611d0a123a0c9c06b03c2098476b829b1daa064c1d38ed28327098476b806b03c2064a1d3cedb04c23b5c035943f1d96024c73f81e1019a13c476f860b05d60a9c3f1426180d63b2c0f093fb1dba03341d387971da61a6413082791db615ac9d743a7812639fc76e8ecb26c200640f085651da618b42798edf1db63b5413a826f029a0e9c34d45658c12024c73f8ecb0d6a4d8434c8edf09ea3b548e6881323ca4d541898ec9057a44da277c2bd0619124e1729414874f077475f4267a8563b0a0b7c26700720de2055c03107f21004768913d1da9024e765940701263b7c03380ab1dae03b40f083a709de0334762862527ee3b7435882e326c248fc761860d0432063c6378d13057e1f7c7648e8105f63b3a049d3f700ce02ac76b80ed03c20e9c27780cd26c2006418082fd06063b1c7648ecf280e3b141488bfb089e024c1a383491d7e05bc0a243a781563b5c076923f1d86019c0f08ed3074e124c76f84f1019a0c0417e83031d8e3b2476789931a261f7c94a942489273b4c0558ed727ee3b74358940708d24c9a1d3c0ed27ee3b7403381e10c1e182c7638edf060248e2055c62527ee3b7435a923f1d8602ac75f83a70fca20bc44a8eda874f48fc76180191d023b3c766816f23dd0bbe17384db0c1e064441592251a263222055c2e726c24fdc76e923f1d86073c0558ed309b64de2055c2ef015648fc76181cf05ce018c9fb8edd0d6a4d847018eda81570b9c9fb8edd010e02ac0088ed5080213cc0c8882b1a26311c0c743a59a2e0f8a177d23f1d8616e476d410989b63092009ced31d8e042476280131dbe503434c82ee82130b9c032896909ae00640f094091dbe13d476a8edb010e0a9c686927110ba183c8c987751dba50741a383a502110a9e0e981dd1d86124c75f401385ce13d476a8edb010e25a426b80cb03c231dc73f803900264bac0e98ec284c33b7c27a8ed51db60fdc043821700ca25a426b801903c2097c11082291d8a3b2417282bf0ed60984938922b1df21ad43eb9225054e111c338941d0ad215942b586191d7e0e9ca17476b819607843b58cea8f2f3b2c35a936109ee13cc76f8ed50f2e08841148ec51cea3b223cbc4f31daa3b6c27b8edf26c2006413c876b0d36514a3b5c1dd03be50c234dc05f010e0bac26b929725d63e8401983f9044d189e06780748c3b05cc0a3449380320784a10814686df33e43be91e51315006600c8eda85df515476e4109851639fa00cc0191d7e0424a254265989e3b72084c0191d7e01841778c41187e124c30e82651d8e18b43108edf1dba0424760808303aa512424982651d8e09cc01281e1019e25a406684ef1dad0426084810b0c4d099613280191d7e0d241b78ecf1d9a073c614436f9d960dbc73f861d0926182417793611982498a1b7c26500323afc34d862503c2124c30e80191d7e48fc76181cf0ed60dbc76b89690c12310461f8ecd050e0a347658ec51dba451488b80831dbe3b04314862322a11dae304827305f63b2c7638ec926c247fa34dcecf069218967308ec68c3b509c7218ed6892700b41e384ef1dae25a400c8ebf00c2135c76d81dd05de13cc76a808710ba1dd4132813d1db2114c2308ed1256a39fa132c0191d7e0184177826509ae13cc27784f71db63b5476b8edf03ba021c4b48797105e3b64229845f1da23b74357913c891f33e476843a5874a01d21d4ccf7074b001c131426580323afc13282ab83ba3b6a132c2ab1d9e0bbc0169433078e39fc3048ed908a6116422f8ecd1da23b5c76e803b12d2390c76582650d6a3b1c975862d06b61b2c48d42ab80323afc177802d03b60f1c30494331cfe3b64229845908be3b4476b8edd1c8600ec4b482651d963b1c35a862d25d61b2c13a891a84cb330434d419b8692098a00cc02d05563b7c1d2801928723b4a00cc01905563b7c1808ec703360bf4764821d05de3b2c0c7860f1dba0c0c7678ecd02063b041d493610512113c762419b80320aac76f83011d8e018c0818ec106063b3c17e8ec90752) (ReplayFast.packedGroup 6 0x111a73ac689258539a633f8cc48d8f006c34286c69cc316a48ac4797827a1e5a72dc20307d1393e10583ea989f4b7c627888e9bcb49cc87c47a38e6e34da2ddc717244209ec904456d8a5a1c343929321113622644518833107a216c710912f0ada37942dd8045039e054408a80e10f3a1e8a241c483189612022afc129086e157a119c2770465390e2bc8e149c070c6c8aa48a78cca229a6d1cf950e450e5e08783969b43199488444318cca10c26ccc275261135ce9c6916699d7133c7428d7299cb1c0c90b4ce189e2078260cc66b183108563418214998330fc40f83b4997340fc78d82c320cd32d65f68bf30d162fc2658cfd91f12055475a4c9d8102017c068921c99130b2c06a918498f314842bf4c778cfe09448998505042931be0df8da2989f13c43678d9101de0782623c5a70ab5198e331921a98833f3c7b381551d4930fe17f82789853175c2f84a33877a28ca108c21107d5304626d85029017010420d880b01191db6032876c97f70ef45a84bd3825e15649a144bb82ae12ea218c43127112ea619e8e6496b71d648ef4b0b870a44a2583c4e31cd12be60e2805103852a5e02b8053038d2a0e02f82e723a928de2828efb076926ee2ff85e32615262e33f8f5892d301fc32c8296923700bc15c476da7d213a43b640d38082034c72d819691a7360c30148ab89fa1ada36dc8610fd21b6c2f948a9879a4cb4081911c914f4a3c97f8d8323862a5a1ebc14306520f5a447c7570cfe1b42431d16d0cca4f6a40bd1790c0517c620985f0901f17843278b0a8fc71d1426a47d796be015c4b147d5879a189a3cbc72702b21ea445146d58cfe30622a6c6d50a991dae1268b5e8e531a14170409381263c2c77982bf1e051a6e3a183e48d331454890467196a60ef456b462f8dde1bf41ba46278eb23682312c75307c9186604082e5058647d2130c06b04c118569b58fd28bef1a0c30245698b52157423293828acb19fc268c75719890ea651b83ea86c30efc541435590c6060a153c2a7157e0d8438486f10e4a226c41989bb021e04c47108b7e854f1bbc1aa82a686c31c6c57e8bc106c22dfc1d48abf0a5a2f242ec924087531c6c57e90f717820d845bf82a70e121bc444d886107522f3432284d122f62f22268c6450a5a08d41a1810f1cf90ea643a8b7f0a5a0ea45e0859f081a104c5ad867d0a2e132c67f8bc9090a29540108d29053e2cea1d4c8330a962dfa1b0d0f91136218437786f1054e0d5455f8131068608d49c1840d0bee2f221aac3bd1b3e2cea153c35517820d841538abf07821ca452a4355854e2afc38d8afd173e14cc38490f911320c5c1aa876686c32e7c299870921f2226438d8afd054e2afc18b8767113620cc206911516fe10d41aa8bc086af0ef459d43558bb22f22153d0f9113620cc15386f123e10a9e5cf810f026245dc5bf42678d0a006a132c68509a1098e37d86ed06e50886341825123f1087626e81df10b9078618190f281e3019c2368a66815713049a84093812640cc1638ff281270b2c1618fee803312f46e780232635004e0708cb4802301547ad400f9d9602ac75f943d001e0ba476782e51d920bac76f82e71d8e503c469400f8026003c0088e4306a900460078093002646bc078400f801e024c73f80ab1d7e004476681551851004600780ab1d7e024c73f80110ef600643dd8ec30327073c30a401987b63b32008c013019e024ca00400f9d96004c06780931cfe017c0558ebf1d9e076c008922b1a2621743ba800f1d8e0d241d4400f801e02ac75f8ecf03b6024c73f805f0026033c008885d0eea064c76881e1006600e47628221002602f405c80931cfe006413c860900623d6c1fc8ed50fc63b4a0f0c0ab1d7e3b3c0ed80931cfe017c00980cf002221743ba82628327024c73f803b03c100460078ecf01563afc00980b900320214043800300223b2476a81931d8a088c49c8ed103c21dd48e2819b27fe3b1a0f0c013019e024c73f801903c2123c039835504cd064e0558ebf1d9e076c00980cf012639fc11a821d1d860d541328ec706923b640c9829308d63b42132c0131d9e08747618355012639fc00180cf1d9a0a0c63c8edc843b024c73f800301563afc0aa8ce4801f3b3c10e8ec7001e3b440558ebf1db2114ca1e4263812639fc3138012801f3b2c131800f068e02ac75f8013012639fc132835523d23b0a132c013019e3b34153877d23ca0a0c13242a78126123c73f426381563afc0ed8013019e024c73f805f10ba1dd43db82a704c6123c76842a781563afc0ed8013012639fc1aa86151d85098e0558ebf03b6024c73f8013019e02e400c8c41187e3b341ab836104c218bc762426184422f4a10ec34701563afc76781db0026033c0498e7f1d9608740018011197233da0c9c03b091e4bac3ba8011238a098a055c01903c2461c0a3401380260a9c76d401384c23b5c0c980131da601b476580ab1d8e0b9c0498e7f26c207842b48ec90aca3b4401d848f25d61df404391e51daa13cc06682fd1aca3b7a2b2c5691d92064c0098ed300da3b2c0558ec705ce024c73f936100be07842b2922b010e3b5427980cd05fa3b7c30c8609198118660098ed301563b1c22a89910c1a3b722b4c1931d9602ac76382e7012639fc9b0805f010a48ac2b2c0931cfe098476b8761091e3b44009888f1da5)) (q (ReplayFast.packedGroup 6 0x72205cc429188d01b600e812d159501ae07d814680d330240a3401d803a01a46af8e1480d30074336844e80cf11c4878402985ea3d62013c3ef083500963ac821307cd007608d801d00d6019c9d6401d823601ac033829500520e0c00e891d0182046c033806b052608d444288cb005223fc76a895f02264c0c3f68839240100761c1811b00ce01ac1498029004e01a476a80c10eb21714386872511321fbc00e88ef1176243418b8eff22a900760138515003a00a40128ed5026a1fe405c8cf5013e0b642e086e10e1a1c9444d87e910c2009c28a8521005208d408d87f900da01ac2e086e50e0618dc1c7854b11ea23e49e58e248a974c0c08988ce871f242c48993191229046e0138471005201a644280c0805307fc01389a312ee113c31e8067071a13ec0348471005244c42df81ef26d64cec46740278236009c0ffc38d03f1046e01389a300da01ac033897703fe11ec240840d0c7a0e34332866b051e08d4014838f085e046c03480670e42226c451886110b617e44c088c312824dac9f0438f8cca0e3431e838f0a96430c4aa454b80d2019c390889b10c220cc2a585510db2043c2fa9277118500a6384920d005107fe01381ff08d6113a36bc7571ba5113e0358067071a0a520ffc02703fe0e3e1c7893283ff15fc013838d1c1900a6387870b0cb22452013c9a3004e00a40ff83991daa43c42bf41ff80da019c23d8481081a199432c88f51dd223e2014c06b00ce0a541478f430cca196411a88fb11ea307447c4027934600a4035806900ce009c1c19309052a0a3c1e686650cb208d41de892e804f009c035806703fe3b54486844f052a0a3c7a186650cb208d448c8913183a2452227c06b00ce0e644588113089e0a4c447823504a2246436b8912889f18f4332866b0cb20ef44898919122a113c48b41ff80da019c23d8481081a199432c89131dd22452013c02707062342013c06b00ce00740138295051e199412e4029934601b4033802909021994033806d0902196431e847b081a1c3c392889b10c2261c8b28769131900a64d1870f0e4a226c3f4806d00d6019c0148025003a009c76a887f03fe11f41498295088608d412e83991752027413285ab077a4c0c0e388b5034e4bea0ffc70f0e4a226c76a81ff11421dbc43a88610c7a196423588af12aa25744ac83c119e2175c46b8ee9046a1ca449e910712b522be38787251136196431e81ff11421dbc457894519fe236c1e088d891b70f0447088db077a113c46e4945929625144a083bd089e251a457c6590c7a21d4419932b130225ec457828903f20302457c06b00ce0a3c1cc88c3022608142a886d9220e25f243fced513461c3c392889b0fd201ac033866505260a5411a825107324c0c1e088d7022622ba0ffc06d00ce009c96c866b1d52223c86d41f98eb221fa09dc13b03be4572052c1ff014a07e2499c06900ce0824887459b8b3636fa497c92f040e24ca88bd1c50eea33da754c06b00ce3aa2394c09d0e51444632c847ea21f048c0c14f3d83a607da76ac5710181383609893830dfa0d026afc579018130763218c1c8abf01646af43b38dfe0ecc9b241878aea046a095c3990421046e095838f0236019c03481868237383437e838f221e046a17dc2fb1da9046e2af811b084a3cf2887c3251c19042e0858ac8a21316a42b151078d1619ce33986b6a1f300b4012896318a62d7a879c4a910f942ee85590910ad63e1a85ac6af0d6a41da841d27505b926e64dc8abea0e31d043a485c8a07f1d041f54a25877a2892819c4870ccd40362b885a10ac5402687a85609fe742ec2b590b49fdf1cdc7f74f3da1ea3cf27f7c6ff1f67150c2a080309e6b101c79a4fa18d0a1a627cac137039e3d740ee8fb29b47137c35985068a9b20cc2a6444f8e161a2c9948d4b183a368c450844f0ede038c35b487183ba21c264ec15319393e2627a849c9eff150c0864baf81062eba7afc0db241e33e27acc0d126ed19ce25386729a974b946a588549e8f019c025939e9e8b003c7a282c31e8d3c6e87386b120e13bde5f68bf30c7e2f82530cef7201a0b0c8044a5b94c229ac31f8a5a9e1700dc06c815700e53c1e04282e5245513be8548ff9213a423427790189e07104c96d85f09df31bc437d86329de713f435d4edf8482093c0184edd9f0e3d7c2f78f7e9db749d416d4ed984a23c1a76bc6c908ea1b3276ac6f10dd21bdc37e924e9da70414a1b4ed18df61bc437b86fd224e49d4951863299d71c545894ce18b3633aa454c0ef19c10cb619688a890c7095443144bb839a12ea0cdc2f303353b3e06a93629d9b02149c74a938cf62a4a72ac02b1ca93b2e39c9110804317b401047638ae21d8a00ac1d70029157e2ba855e9d931a1497c498b8eae262a763c62d28690aae0f182aa8d1b169c3464b27a7562c9a762c03526e93b0e335922e873f01ac1cf4ec18e3e49aa0f3c1e722fd3afe37586f30d4218dc27b873716c24dbc0064eb58cfe441a72ac01f1ca9147e2d3851e860f13a41834c8981b634120f6c5a303d92a269f782948f9b015c8af461780ae00c4732825d085a3cc2277c2191512344c3ef87cd102a185c17a84e9046a097c084908319123c5422383f7212e13042774c8984322a2417a8c8920c113be830828f01c61acc277922c9d5b1bbc94f4e93825e047c2154e7f8822) (q (ReplayFast.packedGroup 6 0x256c303844c82430954090495b82861b5c026895b0c8610d4303838f0b520cb42b88a2c865b18f42cc832d0ab5256e36b804d028610d43038dda8ee315c472f8599065b14f429f86dc8287013468087710c86050c1968ace913b2d2c50683bf07061f545434771809a340436b814315ad113650783bf0e6a2a2a196c6d7071e01320a1c44d0286190c1968b8d1d821dc2303c6831b410cb6196844d82860ef41e086430dae013431e838f135a11344a38a2c889b094444e438fa58618f438d8275241213dc9b78ebf241631a422641438dae1c34026863d0286181c4ad83c1077a48dc604838e92b71b5c5ca460782860cb60a786d7009a1c0c31e871b0bc209d496192091d7e494427b806926de36620a1c3c1077a0cb436b804d0e06050c4d889cb139d0cb636b804d0c7a256c34182510c0e0ef421c889d065a273a4e5c6830b4a2d6a4d6c9ad04a2272a604c70b0e4a226c4198113242a0ce420682350c0e1a0c5364be78d06347a5a5ca0d077e006c54349cb8c7a1a0c3038439065a272a516c3c1077a006c5164a7592b6283c00d8a31877e2a2a4adc3c1077a006c51846dd84ae091401843398e4a226c41987e90dba0ce2226c5e10e361c0c9048633089a29d240bc1012061166630186070df2256a090c63d0c06205c2f185e502410cb631e86831bde1c642cc86ed06592af605e80cb0a5129d638d925126de01a49d24a63a29e14a236bc6d70099227603f8389052d1b5e31e83830dae2af436747f39e4e0ad22ccc63d0ff223642ff454b9b1a20cc2a88a528a3749dc1feca4d21490c1e7e590d121ba40ac839905321d63d7418343ab9b2218f496f888f11521b3a0c4c4251169061e2cc874c809b06240268129879a2272026c189009a0e0c908404d83121d5c026863d1812061c1e9812912c6146c0d681ef11521b443a5867d0d5613d42ca813107562f6c5d38bc114ea2d8a1d5cec10c822d2c5c68b69175a0eac5f3426194c60efc5a541298c7a06241c188ef030e0f4c604804d0252364435581ef09ea339c3978641178a152c5d641298e3e06240268c090252061c31e838311de0f4c3ab857f04c21b443a5867d0d562ac427b84f523e611e4240809f0f26110c1fe934f0b220302130c3830eae084645483ea830f22740c44129981206243ab863d070a09840c38c4f07a60f544778129042213dc2ba9156825318f435e84f11152033407693f3052a0da4136818302520972130c385181201340c4863d189e0f4c1ea8abd042213dc21f807f0fe60d2c14a92d9052e0d941b5879304c1313e0c483850d9d30260c4863d18122af43654ac1958227a495d8b80988f05841b84c098706302260ec2030b3e06848e84c09831218f45684bd384060f9a568c7570d361b22108c757042203322bbcf290b3e39540d0857695971d5c72d437782660dda54dc7570c7a4e9c0664a9195362ad49428a90957b0f541e9898691eb1be447a8568930f144429280cc92bf16443a486fe82670c841ae814701f60d02090c13302411a3e04b80cc86eb0ca41ba83b68ba31d2c3a286c8809b01340c4420d8b4a08346d4404d8c7a0e0c477937327c601341c182750e3608c403f895f0ba20972338c53b130d1746015832b209d0e3e5d593c51691062e242868e8313062c320864503122faa1bfc1ef07c506260c5864506fe25dc3384121824200c20a1c383042615ec03f818902860e3c2fa85d0871f0f4c1c74a9f8d123be2533c6f90c65062e0c58a3d870607e2505c3d50ed717d4878418b83162ef43218bb906fe2ad44bb83bd166906960d28f7e86ff1c6c1c0832121f20dfc13a904e83171dac5ef412580fe04942ba818a92f706340d3839517451dae4bd864312c61dac5af87690462295c1df801b251125ee4bd89a3958e26361de8b44930f1c1439b91eb0449260608f801c92fb2a141df8a0a92f70f343218977065247ec1db8e35174125de1e68383263d257e1908963063e03ec1bb495d87aa033218fc31f16bd256e3a5855a928f0e644a3432386460e34708438f84260e3a4acc09d0b5607124aac75924c9252e1c691b4928f1d648d049458b46447a227c5ab089d250689382b8927b0e64477429f853e490a49cce69003524ce14f91e6925f078c0a5491d923a24bc25484a71e1924be83f84ad1e21247678990950956420248cc2e5200d245e0aa81cf190d030606081c6922b0bac0f881f322f9244e0988962921b07a49b3401d803a4022485c01d232123fe00e8fee91f700747d947cd803a1f3247cc01d1dbd23d600e8e929153007445448ef803a313a30bc01d0c2d238600e8bd291a70074469442b803a10aa14dc01d0535004600e801091bb007449c41e1803a078246dc01d1b39236600e8d8291af007498748d1803a3cc2467c01d2701229e00e88a69197007469f48c3803a2b4245dc01d1eb5096e00e825a9123007444848b5803a299a458c01d157922be00e8a9e8a3f007428f487f803a35b218fc01d063d21a600e934a8ff300748e147ed803a21a2106c01d04191da600e8c52819b007406645f5803a43ea018c01d0061170600e90f486eb454c1ba454b8b5a3792286c5950a824c6a227c09d1482071c242935c87571764243852f082640cc98b9199106e0eac2864429a6564b221c7c39907c5046e00e8a3d1b3e0abc7d940c1a2e6) (ReplayFast.packedGroup 6 0x2782061c1390bba1d9c387872511321fbc30487c5113621d44c1823b00420c5c44e80c3163e0f0c55a8b76818704e406183c31b622ed21e1c70f054f1c9444c883d1a75030e18b870f0e4a22643f7889b10ea04e431e8bc7054e176409e915524820d4c1e2853304be2e740618dd70f32147c98a402180420af41d081390e1e1c9444c883d113620cc55d89bd0786204c09e8d3b155e36c4550856d225e3b9c2d88e7e847704e4387872511321fbc44d87e910c218244d18317077a4d1c4e78b4d113a176459292410a6e14cc59886a7260608ec29a49a382722b5a3e2c1390bba1d9c304870f0c7a2f5c5de89ed0c8e2b0c87b886b062e0ef444d8899238a2d0443a87ef027a25ec8aa8353078a097c179818f13260edc10f8a9f0ce91d9e4d186090bba19143b382bd0f8a1c3c39288990fde26c41d089b7062e226c41989ab15222ad68aa83c5213d2a4695d8b72936f1c3c3928899107a226c4198ab5136e2a741e1813d0ada44bc4098ee70b6230924d8cac7077a2c8495d89c89357191420a8b868f8b17743e289a38c8a27c23e2c70f0e4a226441e87ef1136211c322863d13461f1418b89ab027a45541a983c504be26c46eb87990a3e4c5495049b1827a26c422292a1076e06349418ba6936315bc2998ba693571c3c3928899107a1fbc44d88750c7a2eec153813d22aa0d4c1e2825f018611142b785331b622e62061d2a10c6a18dc1da86890baa030a3e2c645158d1d9e00d897c8bbb18f438f870703520e342bf83230bba19143b3813915de26c41df89ce86470c8c00d45dd871a1c1c31e85dd0ecf2a444a58e110e863b441f581b9236d177657789aa86ab0e6410483548a6b1fbc09e915506a60864179818f0f8a1d7c2ee85350ecd2cd62f3844b084615049be418381763072095c20923c6060c04f8e3302561d145644b1f978e2ef45be8abb0bb20c5c96e43939c160e4c091807f04120f8c769818295df01342a584b9005a052253cc04d257629e252ed2bb2791260e4ca8d4f1305218e37d8325064e1fe47d3412d99da45b4431812d14b92ba6878846511092b460a492f30a7e49ba565c14b255e078c1f34a9ba79a27b2548c38d0e0e09341918e111da20b7253dd27903d64cea52ec4271161049e129812692d30e4c126896891eb14cc5da48c384ae203a0f6c759042607b2422cb83257627b236bcbbd0c822f0a353c10f066e4ac42cd44d18602134234fc845158514360268af10c8a2bba268c4f10d4d065621a8e068273067431e888f0c7a067409c81950cfe145c288898b25be1d5c5558cc51df600321d5c2e723ad0d0e21784d48273067431e888f033a065433f863d0a4a13441a183ab0dae1d5c54d85a911ea331456586eb121a047c3498ab704f604e447c44d1833a065433f873909a106560ca819d0a2e18f444741958a1a06540ce804d0c7a09349f8881f071a0a42286c19d0c7a223c0ca819d0c7a0c8c1a1c67f049a0b849f88707156e49d4768845d0c6a0d0c95386c118dd06560ce804d0c7a143456881948a1b19fc11082511db2085440f8a7b111d06560ce863d111e067431e86d5009a13ec28892df032a14345538efb0e4a4c3445181ef10b616fc46183bd14b9143633f88910a0a4c341dc81af05bd06560ce863d25be1a7c0ca859f0a190656288819d0cfe2a6c101930d112201340ca8ad3151e2acc54c8aa514fa2b1c2ec90f7090e40cc209852f0e1e226c86c8fea832b067433f8a9b04064c340f585111122072c1d5863d0daa182436b84fb032a2ba4143870d0e3e15fc5488a4d1d460ce45294ae98cfe4d1455b927508e611747f48ff11f9a3ff480182e726f506560ce85110cfe2a6c101930d112218f436a86d709f608d475a8ab708ba1c340ca82a7191a268c52683bd113a2ca2548c725191a226c4308ae9077a2a445694ad18a4a223a55bd0830525297655a8641156d230e59a8641166d06760ce87030cf63fb4453801f140618f412a88c283530e3459c419d8352067400d8ad114ba0efc5a24ad18c8209824d5c9c9077e26aa558cab11d85083614b82950d460c0417f8ad0833b067431e8b1f0a4215c41064b39826238341a08437084a22c258fc04d162e006c31e838d04e52c5e00d8a039e72389a49ec93d077e0ef4501454b8c96094c121854a8a1b261c0d0850d1b59299e1e08ad28d3b18d498a8a66841b4654106869d0d9506760d4819c8c970cfc1a2812d1161152e03688b106810676026801b0c7a09cc21f838d033a1c34392889b10661cbc2a5931714a5152e51d83bf163906760268a8b0c7a09cc1c6867b0c96229c54d840d1b8e067410181c1021e1c342a54a9b8c7a2a6c34e8db484e71d5c36783eb03ca0f6434f82731ad24652533c5910dde299a574cb17163e2cd49428b3892fb11344be4a8b817a02ec10583d92619174602b80308423174424482110da129c61cc89689463261c365429f86360a7a515cd7b096528560d188cb07be070a507ca2d169508b6116834e941b29e41de8ae8939728c450749ad8b5a2e9a4add25107b124f653883c11429227608987250672226c2f7883324291b5e31e893c889b0ef41e08a2a871f083c00d4143852e0d6c1494121887648ea026c04d0dae050c4ad84350c0e04841c7844d0c862272196c4350b4215c4196444d809a050c21a81210dae)))) (q (q (ReplayFast.packedGroup 6 0x218e5c78be510c62f62162ca570afe1a848769055200a32d4162839c825b4d340964a5780423bda0a2c38d067e1bc48d18b5f064a0d140878297051e18f432c8c3f103e09e41f1869b05ba06a40638145037215fc7788a6f073b1c341ce852d1cf925a64b48a6a944b06ec59742f5877e2d0a108c75704210bb617a82ed20b505163c7927f0289286e39c8955142f256c05147c7839a073c3e0918d0f8d19be86f866f20a9283e7ed8eb702aa3e42454c3eb11520f92503c45b0c7527e60d6929a93c34cb41e689dda2a60dc22a5c1d50a950c8613a8320939f1a6c1f581b905f60b6a4e2c5a709a500a680c8f15211a00a485449bda8864bac0688f128c1b26f4306860f212526f6809860b203d26de4db8ea70c163aaa4ddc2fd05650e461c88e18936f183475d49b194f60f9a4d5c28b214d19be33790ec86ef036c17383090fbe1d8468992d686430c8438d837307aa0c8438d837692b70c0c4ad400f806e00d400749a9852a30fc1f249a3a1de416433790e292f70ba464e43c3878643b483a86b321c924e649c8bcc92d30efc5a8494b899a1a1a49cc5ad1769238606591b09187481469d48bba126407c30790ae8ecf32d43b3489d9c4216b45ba48638c7e1dc62eb8f028d771cdc2cf8ce48a17199421a8770885738f421588da84cb1ca48e38cff04ca088c02d83fb11ba232c4b692ec864713f445593e1258a1aec9a482eb03a64602178d177222a043c19141238bb23bac091917a8223353c2858d2905e20442422c1370219165e24b8596902f1b6473e47998f3237da409c12f023e23623e2ccff117609923ccc79108ee37fa3c4c22104a21a0c16e881f0cca0a423b3c6a121511d4634588aa8e3f207c1474123846a103409146dd930e1b4236bc14b1c664bcc9a946a78cca218a34fc73912711a3639c8d368ca3038c6d1464b8e1a33aa1d7c6f9075d07ee07081fa832b19740ca46358eb21d422aac555102d189633586d48c331d4c9d04603805a39522fdc73f1d950bee1d682fa8bcb0d9c76945dd8a7a1a322ddc55311c10e1e1c386248adb017c723454b81aa186229ac0db150503c607c927a809f013c07843a785ca0e9a293c64d0b75143634089ba8973037ca11401383a6004a227c0df26d90ebe204881a83f7074c0fd425b8cb2482a093c25b0c95048e3c485271481030e1d78381075e049c1c6896900fe048c06143af835207fc1c6865900421c7c100439d942e12e44d4432da5e649fc0a442738ca24522122d2a30c69016602c8442847712642c8422d8caa09ca100c57f214d04e632c93d908f904b6555847882332a841de8b248043008431e820100fe0e640958947023104ae1288296823308041cc8021025a082403f8139009a29d43218a0f0e56230c095811918be229a100c0210c7a08042d28759048a18f4010812d04020cb411d804d0eb21c7c38e844f0b4a083c5748c0d073a180c37d85e5045a280a1cec20f0b4a095c286916684030804010812d0272013431e8a751bde4e5476486070bc6103421a87f91caa1c34392889b113220cc41e912f16ee2bc44ee8d3b16f90806010863d0a6a16943ac8201048b4e543798ce4840308ec38f863d004204b429a804d065a1c7410785a5089e229c2d78ae90402069c1d7824506660e721d7c759181a180c37c85e321e24c6c50f439d8e06091412b85fb11fd080631e8021025a14d4196823b009a1d6438f871d089e169410785af15d230342a58201075e08b6453873d198208b4469807b052508b63818257045a459c201839c8a97008409685350b4a0cb4107863d089e16bc8968954889f1d64606801f089d14d6321823b004204b409c804d0c7a283c1288607042a207c149846d08d21a841e1d0b51e3508ee010823b0786230c110872b025a113c09a850d19e9113e227850d9b9e43c2227c20f0b4a286c67a43c3804208840968b1682171d2c39e86ff01fe042a1aac355140e0efc54043558782289211dc021044204b41968b16845b29dc36e40218042251c09c83c3047600841168a9b14ba0d545c4423b8042251c09c8021078607fc10787590e1a0d5429a850d0e4a226c43a8983089e08ea286c04d0a1a29e44e24535908a2b0a1e1c0210786147e1078759089f25541e783d10bea1faa1e1c645045a00844a389b106ab15c4442422d83fe008609c804d00422c440108645009a2c12061c3550b5604aa010c021018608243878139009a18f403f839307320a541f1825f078a08b456b4323881a113a061c0c30c8a0084387863d00fe0e6410483e3052a0f1412f822d158d030e010804d0725008609c802107861b5c54d90f711362264419883d018619045f185d906464f241de9241169214ac69d8d9f17550c8e32081390a3e0c8c5a4451f8c821c7c1df8a5f0352252c1268b89021e1ca42a8841316b9030e09c802107862a6c36b90f7113220f40618b410a3e4f244228d3b12f603145d1451f82720f0c01080c306462d02061c04d0c7a0efc1de8a5901861a7a1e1c1390042191432189e9177243dc44c883d07864a2469d8ba10a3e36c4560451f804204e41e1832325110f0e3218645009a18f41df83bd14ae4f24061c38d049a152c148802f103e30fc34d93d28043182438781390bba1d9c3e28725113621d44c1823b0042030c4fc85d9248214b429989dd1b62) (q (ReplayFast.packedGroup 6 0x4c02347c5a90bee204c95b466f976a44545ca46578d06236404c82e08c3f006c10785a50c06069c2d7917115f2373c0fc8a690c6916661de8a2e8237167c0d38f370bee10e408d4597940a0efc53f4397955a0e5c8bb454b841e1c0c44381870de63cfc302800d0bf6222c6e3451b8cba4b7c44784f10a09135633d870314ca1bcc784436186c22822261d2150645125633284350ae21662248c2cb1e1d019e0338884830f1d640c3448380d2454c064849d0b29025604a92f6890321fc26a447b8c3e263a225c4cd092a0332205ca9715910f2e38a83ca88072b9c5708adb0ea22b921fec52d0fa50f2e4218d3a87531c543888b0884a711e423f84ed04a50e762b99160872723ec24b8a1e8723166c2358dca871b10dc2cd4185830a3cec74f81531ead0e064ee83b6868b0d14526434184fe1b2219fc46f0ab50cee1488477051d0cb6580864315fd0c9e33e8517064b10bc7994245a4ea0912190d13f03850c7e500813d16250c1e34a8cc885eb00b440d429f8806089c4cb41ab8182027c05d81aa84ab2d541df8a6e84a703b4294424d817a02fc3544243804600bc47f849e84770cfc5e2422d96fe239c5bd420d97122e4a0ffc63f13f9061e39b8186834344dc14a4015802a0e040d041bb996a42b20d0c393002906769408ba6828b0c9449c411d834229ba014c1dd1f8100560ff838d028a090c1268253002a258c1a091470de2468c014866b087e3644367820b22722384116809f03c208343658473214e06747808a6e80530e3400a83410de2468c1938145049a258c12988b10df61bdc37e914704aa090c383832d005244e4470811d187e319459c857f03760a5403e823b08ba10041e18a1f12d224e401090e8847708ec50f83fb092e14a4096423ba25a0ea41ef823b0b5606f4531849f073a0f0c49c423ba25a2b240608b2f0846130a0ddc57f046a18f41459277136a0c1c4e8411d91c21bec378844b0cb20f2a014c38d002a258c19683410de2468c1938145049a094c45886fd228e090c59c857f00520474200844905721a841f184890406082c06683050b2209f428d411d8afe0f8c244820304160ae4350811d01960c1413f827d090611fc2118abc823b15fc066833b013e08ec06040298df61bc4225865927ba00a41e584f104fa1202014c6fb0de2124200ac145049a090c1c6801525ea00a4356866b1b221b3c0dc83cd07aa0f4c89c81ad053e047409881bb0afe051c853819d130e033436584d709ea165446a90531f563f2c795907300c2152a14fc66b00fa4f8c5584029802a0e3401483cd10a100a6098801525ea15fc014804d071a0c8497a8766805305140878015023a04c41c6832125ea15fc14f83d5049a0f4c12a831f067600a40a28255071a00541908131021e08d417a433b884621fc096934d08921a3c26643079d821c8444d88610d4e27c217acec10e42226c41988610b2e388440b8b86853f0e34853827f04c3311c1f1412d88f20a2c23d40c3996a45a2014c771196a29bc014865680db1a8405140298d720bd200ac14506760934121838d0e0e00543358d910d9e06e40f2806d00362a2c0dd81ad227223841ec822d03c2492c10686cb08e6385438e88790b2a0e7446a819d20ea4154796866f144d00560a2824d00360514121806d01860cec1298707002a1cdc2cf88fb0b2606b41c8871d10f2287a00ac38d065a04740a2824d048601b4061833b021e095438382611c2a1c744d680150846246c0968c3f11c244b41fe8c650146100c43c829f03de06e40148307073b41cc86e8f2b21d64d64829430791aa0c9427f914d11450a7e1838615064a26aa096c3e5053e1cec43c40158e0e0e340a2824304aa0cec061824d00da0cb413089ad1c2a1c7408e812d002a238489683fd18ca028c3438a2507d618543a2922d0389005638e8131065a01b419d810f0e0e0f8c00681ad0372100c15c80151fe63e2a00ac01511aa0c94780839c802b414c8398fcb002a3caa096c3fb10f22034145812c853f16ac34d83e30372134a130c38d02620514126824300da030c0878255046a15fc336875323460e444d486ef0dda1c240f7846d08c2102c2428769053e1a74130833f19e2217c433886f1072472444e429f97822cec5e48b7f15fa295429685d9053d1da653683bf16a51a768928ba684c316f442b826110c233c232bc86316d506a651c83bf1635060e236846b0529030e0a2824d003605143b48659049a0e34061859f0a82060c59a8593035a0f8c4ad83d905fe1a72061c1a9071a195c0a2857f049a030c8a588d5161a414a4e7c8d5214926b649c90a490a327e41f1477196de2f745f487711725205e67885f3102e2e322cbcbeb1c4a2f7a0d0ccb51971060e2a0859f0342165c0c144c38986102a353d1a51c4a27ca1a2ceb31fae05547c34325864a0cfc31f89ac867f16b45d64325978a18fc5e04145871a2d7c428833f064a05149d1866b052208b461f4145871a0d1419f8851028a296414886a7210523565e785ad176d1a9e3a189ce858b06b42c94145871a214452c829111aa06a419f86f1234615fc5af832d028a1a9c1a2810f058a0e34428829111aa1c1c1a2833f0dee1bc437d832516be3d1c8d1844b27ba256c06183e303723bc45374a5983520e3419f86f1234615fc0a28659050a11d423186a109dd) (ReplayFast.packedGroup 6 0x2c5a04bc09723ed08568dc813a83170e64952413b8276151c0c5894f15322bb44a8870f07e62db20c5c13b042a08cc39388a310b622643f788a10ede226c41083d9057a062c139832307420d5c96293e11de6354445584eb03a60bac06f830922fa1f6c0308063123e1fdc1e4834c86af09cc2d4872711321fbc450876f113621d415e8afd0e1e0c5c5e485550bb23bac3399241081a239429581250cb2158419b89e725e604f43cb9155089e3df2191c21504660f6409d818b04e61c9c451885b11421dbc44d8821057a0c8c96293e11de6354445583bd09d6074c17580df126e45f2191c21504660f6409d8357031509ce393889b10ea0af44398b11133e0ef45a98bef0bb23bac8d29241081e105c47a85370a9e375a0c5c7271146216c450876f057a24144808abf15ae09cc96293e11de622ac4e084eb122904ee10a82330e4e226c43a83d9057a135409d894f16ae2bb46e1870f082210641de8b1d070a17648d292410a5614bc2988b590316044209dc7271146216c450876f08522e544b0896516fe2bcc96293e11de622ac191831709d604ec29e45f9877a271a1f9c5d91dd646949208047046e0fcc29b88048a3f228c42d88a10ede226c4108d5106450f6658b82338eb2083c960895507b208cc4a385a5041e25540fc8403078a1d648788ae9110a019c23987af0e4e22643f7851f0bf20a4c12f84d5077a0d3c57545f998fa459a28fcd391c6230dc48b8ce28807220c92681c28467147c11943d987a20f3c3b54233841e1d649608955128e083c2d2888521e2019c2918473080607a41ec82ff1ae60a4a10ac2150b521d5c4df85f9046618044c5867f1cd24ccc00688e12496028c1ec86ab121a195408f888f0d261eba300c2150bf208cc50145f98eaa08522fbc86122f610b210ac2150cfe19ac96f86890bee1c3c1c2886527350e161c28b6c8bef2bb42148af2842b085426a45e3a20a47722ddc6e70b2115ee1cc807f05ba29c438f455595fa22245e4454f890a04422a5c4130a9d0cb6026832c8a7b0bac8cd451b8cd6223a109c21307321d6403f857b136113565528429153104ce0f58132875f13d41d740b98a7a02e2261c06110e112d608f85ba844b005411243b3a4aa0eca24ac0e117ed04ce09992ae89071cdc4af43ad84fe3b6a069c1cd01a5013e212804e874f036c1d34395838a072407e912c870b10a45c84273920224140a782091cc21c340c68723072a22844518ab30ede216c4c5832315ad08561e0821484671d5c34f4215947610a452241ab882617e208cd3d510f1042e08c8015042a1784139864f101e47e438d8719075a006c0d591890466109c38188af02161fe213bc385254906ae3a587430e7a109c38d85e10e062c2c46d88af0aaa042c6f981ab0ff2120c13b837a875b2ba413942c58a760b142cd43618df2204c9c14215823219941c184950d06181c10a8def06c206dc1d6449582320054010849507a60f54549876b055d125608c83830c4e006c332829709121a6c03d8495114e478430180fb03ce2b2224ac60508de1802220d275057600ac15844398b52007c09780c0885b2b4c1de8b4e8807083c2d291d087030ca41e68e2f226e0e021e1c1e306e108ce1958232875b49d438c8def240e098a1cbcf3f00190d861e983cd07590abe00d872711421dbc1b08a74830f0f34903411b84063af208cc0150232046c1cb818714fa0ef457541878d061ce4157411b802a04640108187085a046c506872714fa0f0c45083bd081a1dbc139840287871c9c44d88a1114620cc3b7885b14fa0ef456e890715b62b8448484c2823704640c3842d0786046c588801500421c9c44d88a1114620cc3b7885b15fa2bcc53e8aed1246247c57d8415064510b628d83c38232061c00a801b1279061e38185a509aa1d640c383970d06347c8ef8f3f0a950e5e08c801514420f0453e41878eb2046400a8703030e1aec30f893c836f10e421388ca8233125408c84350d1d04660db84950d060e5c10a8a93075a2af417e81190c0e1a0c3328ab708da0f0a08cc0210e1e1c8c44d8833002a0464303840d225d0eb6332918e836f12543418739036e0abe662868f085a110435382af05b906de0db8397092a195c1108215103e181c34182e10112085414c822100421c3c39188990fde226c410840d075a352c5b484b3096a121c27e8b9a875b1a0c1708099042a0abc39c870f002a1c0c56983170cca229c213871905220cc40d188cb0df230f41e281bf108a0d420dbc4950cae1ce434187030442085417082af103e02640db91df075a17dc2f188cb187a1e221d6c665084e0a441ee88ca836f1a0c28d82e101320854010870f0e4622643f780150e8a06fc0de81b707d20f141d6866f0bee1be446c810d026e0d4418b8ad68cdf1c3c391889b1066103433746a78b5222d401885591429146e899851b2689195e24a86030cae199438c469d8036165e00a8a0286c30d841de83c1145228b451787511445125600a8397162d0d8656983610b2e1d445a5439789aa169438183970d06125479f8d1f16b6152e50b800c892b0e5c3418703030d0e5e24a820f00421c3c390889b108e20cc2d280150a961a741e0820f0b4a1a9c5278a3b072e2912353ca4b147e48dc4a389ae8d3b2b4c5528ab3072e2a622a5c54b002a187c501469588ce))) (q (ReplayFast.packedGroup 6 0x43c11290e10e1205040628097072606cc054811c82830e0c214804d0e4642ac44d89b90db625f204dc477067d013e1c1800500fa16a4014870500f609b4138828501360f541e6836506d61ed4066811f009e0624018829f08e621e41f992f5070610fc6c881b9058a42ec02688d521322dc2054c04d055d026e142826d00f64bd41c183e302c206240d686cf08c2031404d810c80531c1403d801f04da017429b401f8b820074236855c800b0e0c20c92f507060d1c00f83d307aa0f34002828f005215fc8308eaf015201ac73288811f0600ac0dd40a987063abc83083cd07a605047a4836d006e0cac67b92d5015100a697a8383000a0a54335863d051e08d400f83cd07aa0f4c382805d03aa043c03593230b5200a462f8207018a025c0d981a90a660aba0d4c2950cd60a3c50086150306117c2388227096a247412081a8844f4f3c65a8cb0840f0d1c1138a951d821c8c4dc889b0db62632014c06b035a082c0dc80c5019a135c014822d11aa08ec4dc8207131908b6758901b20c63c5c17380db01024e4a0eac5a90459017637784d4800b007c1e683d507a64bd41c1834704da1ed402e857f20c23abc7c18141037600147e941bb81b606b40dc820b1f7e3c54066808303aa00d426b92eb05d60b9485492a3207105068308f8302820774852405d803e0f343da836b06ca09b497a83830e0a017462f833b037604bc08f81890062156443c824f052e105c2998ce703660434014804d068a180a127d27504fe0b74501422791aa378c50041bb803e0e0c02e83cd0f6a4bd474385a903860f0c11693830aba114c500809b809a42ea02ec705003e0dac1b2826d079a0f541e992f507060f7c02e81ad018a026c0dc83ad052e23bc02b85c10dfe331416a86a1264a0434026909b0859043635088d50375026e38281b9082e0a5c3358cc5025e082c08f8189019a089c238855910f2252a02ec01f07be1c141b5836504da0f3466285a9013601742e0801d0dfe10942f5409b84da0e0c04d82970ce20f9a04dc5a904da19ac1c8822d0a7e1704060809b0d0d007e97a838307c6122400f8a5106e20a3c14a915302c208d431e866b265a164c116857f214a3d2446a8a4d047626e449c8113077a178c590401f87060f8c97a8271003e04342bf907920c23abc7c180db05d2076c0a0820b035a3efc08d80cd0372020c26b93931e2905067c18eaf068e49dc7a48e5301ea0502086c383023610e41c182710d360f8c08681ad03724cb422082de821b10e41c183e30d361224138801f0c5e120414b824f0d9e15742b0842508a623e4457810d035e082c0d280cd09ae193c0a28eb120f63e148318f4b1e2e076c4bd464fa0fa4194759909121563c647c38f4d05d2139c0ef8c9c890309fc11681b905c110e61c1811b07060f8c244801f0c5e09b421c8297045a06e4335863d04e21a6c97a811f035a04bc9968031084a12041578428845b4c742ae401f870612241f192f522a605840f18147020e164c00f857f214a41e48308eaf1f7e3d240ef8a4d1372036c1748083006e044c97584e309ba08b200fc3830912454c1f181e3028e041c2c9801f02c209b41a3855d0ac211ac14b825d0d9e071c169864f028a40ec83d8fc112ea3d2a327c34720fa40f47a689751f851936015801f04b9187e80984e7203502a680c906105ce3abc14780db06120af487080a91e01180e75890851faa378c64346018c9a1cc22ffc43506c217fa002c00523d117ee394810a84b71994381825a8a9f4bd42a745e18cf61b3c19dc75707a60f5419d425b8e36096c13a85e125863afc64a45f7870210a22b1c71b04b6491c13a85e10e7a4e7221cc25d21b6465a1f3c25d015210e2158c75305620f9a208c71b0821155688d9282878744048ce42b187860ac22a7c7d5085114f63358a30870f0f341c345378aba11b42b0453385be0b841118186867719ac36e42258a661c14195822506760622299c12f086e4e0a158ca470561112e37c932322a6164a1c9d36f09ea16444b681471d59025e217853b072609b41b883d307aa21fc2c982c50366025c225453187aa2f4a1c6c12f0719135637c86fd1929113e8a980c48727166c29d8d85023e0e4c018443d8a6632f205cc0b9116a10f4097856288672b5431f8acc885310a450883bf151910a61e08a32883319649f1441780ae0972208d25b01f6413a1f9c6a109f10f6613682410521026606380c90d55017604c824f00f610dc097805c865700ac195826d209d06260c488d0864702742d58e2b064607121e4c5ab013610ca1c2c5ab1c56071407e90311f410d5e0d183ba869b0904127898111f10a6e9438ec48467005409d4215813a1a143ac8945041e17ec34c413b804204ec10a876302760854217834d0416080c09d82330e4e226c5208cff0536471c39488c7046a17da1a6c13b042a10bc09d82330e4e226c52084851c56043c43a91c70e520a6411a8d290db62b4a04bc07d012d00a61a680291ea90d360ea81d91f090c8e07e9030842b04ec10a8233064616ac10482030d0a027417091c7046a093c1208727113621848bd8ad30db6043c0e3834d0346231c43f87c4869b21848bd8ad30db60ef44e68b22864704ec119809d0b560714191813b046602742d5868505c20f8c1cc91668647345c8e342738cfa1d5c89d4233842a) (q (ReplayFast.packedGroup 6 0x1ac80b84dd019e02fc6ba80030a02141c0c88651094a1ab480e901f0486401c7838343244a0932121d1ed1f124a4430d824286870fbc80882f788d64062126c06b202e402c328901f09ba033c28386ad01ca3a9415486090499000e0738fcf01ca3a94032806b202e1374067882b104e4894001900b01ca3a940359017017e0bac172901f200e0bdc24e802f07da4a8c1548609146d0bde0728ea500d60d6c80b407d80d6405c80d84dd00fa0d0c80a840106d63bd40728ea520160bac17b901f10563e243b0835b89820d6a1b5d01b00fa0d0c80a806b202e13741b5878b105e0bdc805436ba03601f41a1901508020dac75280eb20163f3c17582e5203e401c7c484a516c200fc687859d1fce3d049c282230ba10dae1a1901500d6405c26e836b20150dc63b28ca086d70bdc41583658ec23b121a1c06b202e13741a1882b10521d8491e900b00d6405c17482e5201e0d9477a86c520223b1422b8ea486cb401c035901701ca3a94a0f8fe705a644aa1adc48f20210d0e0359017019e140425390110686402a03ec06b202e406c26e807d1dea03940738ea520160d6c0c882f7203a405422a812b20210d6e752805f1f9e01ac80b84dd019e209c001c003175e053c6208345a2a63ed2001c05f1056209c3b08013000601ca17bc06b202e19440c8901f05ee407203ec06b202e406c26e80cf00fa3f3c0758ea5201600d403a889f0efe12b441790110687064422a901c867f3a9401a806b202e13749d8407d810201ac80b901b09ba0cfc03e8012867f01ac80b80cf104e1404195c4ad2022114c80c407d80be01f475240ed82e23d9a035c0e901da3bd4752832b00d6328219dc161200d01ae80c80ef1f9e03a477a900b06763d0422c806a86771ddc91e82cd1d0501ae80980bb203615ac7b3816700d50cae0768ea501de3f3c05d82d5829e31040ab82d485db1d8467c42d580d63d0210ac1d32035057610a815c83db32ac654874c82bb083c04e86850b4607b40ae838484231d4c3308c0c80db4764108806d0c310b16128810a855f1f1c3e4429f8e724ab48b54285855a0b7a131c68510fe0f243e242618cba17fa12dc01515a509662ac903084af0d6c40f424f88662b12124ccef005e50ea11dc0d9251908c6357850282772c3c09d8b0084174c3410580cc845b04bc2e042278e2e1802112c2510bf508461cd866911dd081e12c8249006108060078072825b139c09641d580ca021c270922a83930b9c91441bb8e861f8a0d4c63f083906960e481c501fa4d3a0d0c4730da106560268232830f19ac0c3418991aa08cc0ce41878446061c29087f2830f006c8a541618446005412e40a98eb21c0c054415d8a2a0d0a0a0c0210e4504b606d82e726bd04ae26c84a7112d047601b8d048237038c8fa926d057a1294916410198fa102a054c681220500a627886a8803b0e0c0278703003a01740fc8028812f10c40854029870600a42f083830cc61994100804d0afe096c3b340298cca0e0c4f08347086a158c30381010d4200a4054804d203a42bc81e8a191a261f7c14a90650b5235942ad8473214100a68a58290803b013c1c1826d04ea00a4142827d00f610c4085801d03f209d433183830afe02a44778766803b10c408586630706142c21a81950b8216a400e88d3021a03f42c94029809e198c1c180290cca04ac08d8097009a07e410040978706153c331857f0202025a08dc3830cca04ac13685ed0a8e10d40d080a9009a3acc81e90870076419406d80750eee1df43fa91e5083e3b3c1f688d71e3104061c185e08153198c1c185f6812f0e0c13a86630ecd00a613a8271009e198c1c186650256025c054804d04021d6401440a98706153c33183830afe17843b34097809e09b421a80a9012e095c2e09382815310d428586650b3609d4136866307060a5c12b801d0e96084408640979b4e042a027c005009e0f4c505404f8706189c00240298a621daa002d2f507060014014857f009e4d3c08080fb01fa3e0c04b89cf214a013485384632491025e2cf8592809f0e0c97a80290afe3d24002807b009e0e0c97a857f015237d438d823104ea0cac45788ff0b3e112a027c38325ea00a42bf8f491bea001403e806f009e017404b83d307aa033408d866b087e23bc29e898705220a9427b812c82374bd41c1857f07aa02a403e83d3019a046c02690a7051611d423184ef09ea287a08dc3830afe1d9a054d0a5149a26e40898b7b0b5a2dfa04bcdf500ba12241f1837104c607bc09b915303c6164c03489cf0e1242940268721149a228c3d4815c809f0e0c97a80290afe3d246fa800500f609b4138828504fa429c026811b009e0f341b2836b0f6a273c0d288ff053e00c41ff8479130e1d9a027c3830afe3fe4830834720f20f8c1748b151e2a06bc7df80f707461ffa014c00500f60e0c027823104ea22bc20885a90051013e1c1800525ea16a40148705009e278402e826107a6026c14880970eae10fc6c88e69245a06b487080c50852013485591a91551025e1c1800525ea01f42d48029023e013c382805d01360a4413083d500d64c8c1e980cd13c201ec04b82bd07b223e40c4844908e6061c35084b5093244b4086804d203a42ac8328f871f72428417684c2812f013c1c1800525ea16a4382805d01360a4411a802904c20f5403583d313c2) (ReplayFast.packedGroup 6 0x406402e8471203a15cc2ba8021140102f602e80bc819f116499b40bd949a406a02ed019017a017480b8471052902f602e9017013f11cc80c405d8566404c26d8065019e02f47e7814f1aea35dc0dc81af037a3d047da80e71d4a054c01b8f672032078c04f81d9020204cc0a5805d05620bde2b0857e8267078c0a7814b026600720ecc1d92035040675280dd010635d46bb8101165e403c80582e9288504060018bd109923f9c6e382d720164d5c803409f819e02f47e780e71d4a406406e81af1f6a06f4159901309b601940018d751aee171c80d874d03b20404808805517a2132404f834320160b5c3b08f07200d040606780bd1f9e06bc7da81b91e82039c752901b03b216dc0a98f6703c600dc15980f70106404c1f780dd09b601d4975889f0ada1dfc17184a7124a20bc3f690150a0e13d4348901e81cf033c05e82b301ce40747e7901309b6019480581af1f6a020c0de81b90c7a1ad408083df201e075c174811a82030a4480580e31e823ed407b8d751aee0404252901b03b203aa159c2b305ab118480c42b3a0320a6e22f829484b3052c00a801c845f03ec12c4183a02203e6236901881a7035c6ca808c819f406406781832021033e77a80d31d4a123c067877681a7034c073c4772031034e80e8ef5095a035c80586b501a6140c26e901a81a720a4067d23d0d8902f60a780bd1d4a033c7b3815120323d04230846d009611cc8099011202e0fbc26d8477002a038480e80e71f6a03e41178ef5095a093436280e501a616e43c585870463402c41793d6845f033c7b3814f02a23d0405e8ea500964064236901108e6405c230901307de005407080e71f6a03e4041847709b6073c03080eb03f7000c252809f203a402c14886b502360b4c48c40eb8106407480582910d6a046c28182e905ca20a48079007237e088c1698c452271039e07e81350366151c77a80e5895a202a067c14f22a602f4752814f019e406405fc0bf08c2404c0328473202e136c23b901d020e3ed40e681ef203616e4072900f255e0db423684772706070c3a285a50e6215fa072c0832232402a067c0fb029e02fe00a8d77003a052205ec06f03de310405e81eb06fd02f603781ef05a902ee00a813480d7017c0e984dd1e0e1d8496740038006039477a4003a036000c7e7806b202e16e426e80cf0176140441687bb03f502ee0359017095a4044073806b202e02fc25284a909364052001d01b000602fc05d80bd0fda3bd4805829b1e820bdc3d880eb057a0b0c11890071f6a076411782b301ee3112075c2f70f0a02ec05e80bf0fda3bd40758ea5006a039c0359017019e336c879808f20224054252849a85ef0a6c7a080bb017a02fc3f68ef501d63a9400187611942054c7b382f720310a6e80d81ad1f6a076400180bb017a02fc3f68ef5010203ac7528035201601ac80b901b09ba26f417482e5201e0bec80340e78b02000c0728ef501ce3f3c0758ea520320a6c17b8f67067e4da41958fb4867f0d943d8432ba01603ac7528231035a22340a98f4085ef0414155429ba036000c0ec81dd03be3ed47b3900f06ce38ca126c4ad23161b12073d01b00d6405c0fd901b03a601ac80b85b909ba1edc42785b481cb000c07380e50bca0f8a072c06b202e406c0738fcf0b7203940678f67188207f43dc876103cd090e23090128463000c37d86f10dfa02f46ba82bd05860ecc80341e7a59e3a920c8c647032a192203ec4df0461000e0359017017e02ec05e901b09ba000c2dc8fcf203203ac3f68ea51dea402c03e90130322117c0359017019e407476286b51cb10646001807d202602ec05e80bf00d6405c80d85b91f9e1fb41958ef480fb02ec05e80bf00d6405c80d85b91f9e1fb477a8191202a079c05d80bd017e01ac80b85b91f9e1fb477a900b00fa02ec05e80bf00d6405c2dc8fcf0fda3bd40758ea5053621f20c8c06b202e16e47e7900b017602f405f87ed1dea03ac75284dd07ee12a40c890f30f02200c2d6848c832302f403ec2bd05960b0c7f38d57200d000e80d807d2026000c77a81911f9e03ac121833f2029090e0758ea5006a01ac80b84dd113e079e0359017017e1294256931120210646040806500d6405c26e80cf03a6064424a80132456209c17b85011d4a12b4808900b0d6a11bc80e4191849a01ac80b84dd20160ba4172900f200e064441492bf247a090c80a83f709522c1c246856b1f6a16047b383b103cd090e0359017019e02f4121803f1fce355c15e809084871294256835a832301ac80b80cf017e35d428085070322129425486ad203a090c80a435ba0220fec7c442f780de07bc05d876105aa3282126d01f20160204032806b202e137406782eb0d66194424a882b104e3f3c3b0885d175e03ac0ee8fb51d4a3d9c650814f22a5000e03e901300ca406c035901701ce402c7e78003202a021c126901f05d61acc24a424da02a0394752806b202e406c17b824d20210bde26e803b0a25093680a808701ce3f3c805806500d6405c126900705ca125435a82f72039093602a901501ca3a940359017049a0d0c1698c2d02c10d0e752941f1fcd0936035901709ba033c05f80bd0eea1dfc8d9882f239a141c30486ad0d49000e805806b202e137406780030eea1dfc8d9882f049a140432883ed094a3e2480f400381ce3f3c0e9900b00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4044022c0452031009e00190152036005c80b85b900ba027c0138ea4808b005c80d90170b7203840e9805d08da02f43dc81f6804f009c80d40119d0212e43ed400380063f3c022901701c2017480d81d30b7207dc0089011203201743dc876127663a94121805d002240443dc876127663a9480d80031f9e009e80c802701a2033c2b580bf1ecd01160018fcf002f035480c4003804e3d040089011008a40640018d751aee005c77a804909da12f42e284590a52404c2398471203a01cc80f805527d101ce36086bd0f290156752805d276d012680c90170092015414d901280ab0174008901100923a949d9876101ba017c80c93311ece01540f18fb50106076426d800324560b8c06684f5203e0bac8054049802e3bd400890112032000c23084772026407403283ef09b601240ff80e5088e183427a81e1201e402c07181af1f6a075c0754049a032005c77a804908c2404c26d806508ee06bc7da808303b207ea00bc027203200447a08073002e11cc7529011008a01740a584a501d901ce80c80551ece406c03980bb0ad6404a05dc459203101ce80c80551ece406c0ee80271e820184040801120220114001901701ae15ac26e901309e6242c23082e323a604ca008c0111dea02ec00b405582060aaa008c3fb2032009c7a0805d0982015407c8ea5006e119480b80dd00e61ddc3cd80110886151c2ba811701ea03dc1a28f668023406423580030982371c6f78011098225b49a8401781ce0a5480580e71d4a005c080805b00ba17f444682bd05860cea080c10101cf009c7a080e701ee3ed407a8f6700fe454a073d01902123a9480b80d7004e3d0401e808900ba0804073888c821311b400bd01720221b143c2879d00ba32bc75280271e8200f480c80170a92039408a82430d8a1e1440492250f0212b40408065024e0fbc084841d0eb61c4411b863f06323872072c0271e8203d407b8f6719fa3ed200bc6c50f0a1e7406b803d01ca005c08b412789b612b406941019d4a3f9c02e85e9201503b60138f411f6a3a9407b805d000640446579017203213b422c85c50a52404c23883ef194240743ba91b3015a38e40ec901f032e1af436085812665039e3bb879b0782045206ac0d508e63a9206ac0e70ef61eec02e821501a9039e0138f0b1e81035680580df03e903462b580cf22a63d9a067c56b01da406204fd3b31a4604aa013c0270b6e01740688ef500a206e40d98fcf1f6a020c0e680d52022027c80b80e103ee1ee43b093b31d4a406423080cf202611dc7b3806509b6039a04fc0d52022034477a81b91f9e06cc7da81cd004e16dc02e809f1d4a00ec06c923081ab034477a81b91f9e06cc7da81cd004e0354228810108d23a92080c5b700ba03640fb87b90f761d8408092cb1fcd040655c82d32016401c30f8ecc81ab034477a81b91f9e06cc7da81cd004e16dc02e901701c207dc3dc876103ce034477a81b9004e11b42e540d1804e16dc06a8ea502023f3c068805d19421dec80d87bb1e790406107802681ab060c08080d52015040601385b72032049c7b3810108e6118480b901309b60932080c5b700ba3a9465790170b8a3f3c08081fc824f406401385b700ba406c0678ea5195e405c2e28fcf03a60dc2080c7b90ec23282067c5710095026e0809012804f026c02e80cf094a009c25e8ef5024e4044020814b013e3a920a5cca101a2329a067c09b004e13b40018529019e3bd402e901908e63a9444682bd20160b2c1618fe7030e401a067c6ad0136009c2768127202235d46bb8051037e4e1c0dc81b31c960af47e786c30e9a3ed40e6901d0d82402c041901f01be0bac7af876d0295009e0939011004e033c0258ea50076405402e81631dea328406884ab194d058e067901901f6059c01380150a89033e7b39019019e026a099cea500ba01da093c09b0177119480c409b81364062025c0fb0096058c05d409ba02e026c0ba817902ce3f3c7528f67024e404c2299011203601749d9877b0f7603842dc81fc824f026c0b38100817b3a9402e8c048137405c01380bd01363a942309013002a4d3c07d810081cf038402e81fd049a1ef477a882f03f6140204dc05d01ce40440378fcf195e3bd40d98fb5039a026a073cfcf01ce3d9c00a822e81cf11b475280e100ba4d0205ed017017a4044236845308d6405c75280dd202601740dc8ef5006a32843bb923d011a39b4252901507f62004093822f020102f605e8ea508c211dc809901d07de136c0dc8ef5008212b436280d303fe1e140848809035102f602e81b9195e3bd204dc05d190e3a92013d0190a8e039c80b85530ab2404404d84a5004e3a9423090130aea04cc05e41ffa44a20ac80580e30d6a304203ec07d171627ba03ec64103fd009e02e8d751aee037401d93b30eee1dfc3fa882f004e106c210901307da0fc422f9015203a4d3403e85ef203e3f9c66686290f99026e2ac901101ce405c2a3805d0566404c1f782fb01363a9401d82b12765026e02e85730aea275c2ab85530136008480e42fb8ab24044159901309b601942ab8553095a3bd40dc80511f9e06cc7da8083039a0bec752809b03f50bee0e6805d190d0ace2b985750ab2404422f901d056612b42538ef5202a2d9c0d980c48567017401089d68563423c3bb414ba02611747524133889e04069988f6681cf) (q (ReplayFast.packedGroup 6 0x21c040808505a21acc1e084b111d9085610a88de83ff23c468d88f281ff226c43a81ff1a9e03fc10ac3c104b503fe44d887503fe353c42388df01fe4f142e1896b12e503fe44d886103fe03fc106c8751a9e07c207fc027022a0134041808701021f5c1be8b5f12c6091c11a8e250be626442ea80ff1f7a06cc78840ff8e361c1c07f8f35006107fe44d898903fe266a100c25102cd07fe43a8115010a352c33b8e75132107ee25e8dce83e333a449a41e792620ef447b41879a36255a065caab2636150499f4027810e020404287390e6e26840138c57030e31aa013c9a105461cdc39c809d03ce009c15d800d0196127a0f3c9a1231a1f0a08ac1151c8626920c3d2ed030d04560f38979134a005470a91db03e207ec08a8573117904560fd81ff077a38540438573124e0e1c08a890e83ff38542b988f083f7241404380831a36212c4118849106a4acc206884d0a5e1d4c3808081082a0ef445b83870d8e22cc45c86671a8623144648dbb0baa1b7a0f8c8f303e223cc8ed88bf03f6254c3a98739014233120fdc7530e02021c040811324020ef441b883b1256208c3d58387122204f490186c702b20cbc49f41f1877a24aa0f3c9a50ea61c0400a80a10f45076615e801b002a0af450141d1993e322c3598cac839b1d5c72d820a83930f4c4ae4185a5320b820a8c03110d24e5a0a2cc8f19221d32095c891076d049e12580f90dfd038616c8794819317c436c854a816f4f94610407b85b649d41494069802a2b5a00fcf931d7205547ee4005821e01f400a809b022604ac00f8021000a01a42d481c3031a01ec5e58555176623ac5fd407b8b52070c8a9807a80d304ac2d48bed00fa18fc0e1818d22a601a45df807ba01a15c431a84691d1101a65f6863f002a01f42aa8ba50e6e166c02780691605001603e810f002a026c089801f004204ac03e8bed002a026c002807b17ba175c1078317179602dc5d98db117f502de4cc81150b0a0f2a03dcbed025601f431f820f177e01a42cd8127174901a65f6863f002a026c206842f16ba4f8427e885710b220841de8841095e2d0c69d84851bae2e92002cbe117da18fc5878383002a083c00287370219007e03e80150136044c0958b27021e07bc0a8815700d2007c02685a900f6372c05b80e080f707bc026807b0e1a005404d807d0192166c0a286410c860cb45de82a7174505162cd85a901c301f40ca832d17722e8452481c28193114c232846d1d2a3a5c26d80e1032a0cb43928317113245743f781d106a6183c1798d0c80f716a4190401f83de01a45f685a9019202dc19081ef0b522fb403e801f0a76166c2b4845308da3a5c9c88e9501c2136c305860f1d3a3a3440f9163030a3a3c74586b526ae07c45e5401f97da076403d846d08c211cc00f81450c7a09ac14086a31eea3e0476e86b517b902de05b910904960732064cbed03de01a403e80c9039244240e6ce991f060a040e641c98b522fb40e4807b08da118400f859b04da05160a28f9b0c1e3db20ecc1451d3507261c18e86819316a40f79153038501a69ef900d086e15c437786f50df217040e4804d04da2fb40e68069018e03242e58c4b0d5211a44db41cd9d323dac22b860f1f3107262b885a115a23a643ac85d2825704ac1068b850466190c5c0407d80fa27d44f4864517d90716569802122f506d6172821b1cf106a633d87031fd9065e0a984be829700d40a541878e6e0a7a05cc5a90171060e32286b681f3041407c41798e1a0ea20bac039222e07220b6c65f111e4b7c2788c76817720cc42380ba82cf4cb41e683830d360f8c0d782e08267013404d812b02662fb20b1c9b31422044c5214133822601f2095c04d1709049e4618d088243006c21440d78cca035a08ac1b51a75042608485750ae62802084c575022a04244ff4115804204842ba811513e10486119857512260e0c3358dff0039045633d8260821315c42ba89e70aea1c340848121022a15d4010872111421dbc00a89c10ae20ef435b84fb024e27642178cfe824f27041e0801b134d04562ba810902290486010870d0e4222843b788ab022b27ec34589f68213008438687211146216c450876f113620842b88575022a3bcc9628a4d0212339c3968485136a0b346a14109894a1ab42ba89f1021208ca08ac0210e1a1c8444d88610aea04544fd89f1046645ec11a812116be2702090c3bd12ee274a08ac5710aea1cac39680151382006c2fc41098ae215d44f3857513b204542ba8108822b15d44ff4109809a1c9c466851e8203040427184eb2191040686384e521a901ce1c5807281f30d640a440f787a20fa2075c75701d503b63a686e9076903ae075859d0cfa1cdc3a6870722b503ae33e859d0e6e1d342ce85ba81cf0ab413140e5a5e6092c91a40d7824210ec1b040d58e062f9a068c2ad079e0ee2067cad300423baa05fca3d046502f610485ab013a07141cc83a5238d02ee29782f0813f00bc011825c81374f2412740738d460c041a0405da27e092c2c940558afe39ba024cc351d89011602289031175005e0b28ba8800740640228ea5002e000c80a805d08b2117c2299017203a40449d982310efd011680c8461002f406400b8fcf0136078c6bb816d04b1009e1d89206802f406c00b90170b72000c80a805d004e404c0229011013e0b547524027804e) (ReplayFast.packedGroup 6 0xaf481a9213057e00f47fa4017802e1164844401782e61164834801701e60414083810301f63f147a7802306c624bc5ff8fde804738dc00582bd0dfe450482282c31e3e03a455c87ad217a42c464d82ed0f61005e005845920d238dc0b982bd23de42c400b802322a603e415581491f8a3f7c1a3835f06c6408450e830b1e9e41145d491411ff61bfc16591231e3e06fc2ca402388b20af40b991ef216238dc005915301f20aac0a48fc51fbe0d1c1af8363204228741858f4f208a154c989401782e6002c22c8e37005e008c00b85c101f2051c0a4842b0131005e22c82bd004600bc0b991ef2162454c15581491f8a3f7c1a3835f204228741858f4f208a04d494d89ba801f002c27184e7014e0af40a0800f212e394483780711e4a03a405687ad1ea642dc94e8fe3002e413415f8fff271a06f426383e10e9902b615e80711e4a2ae4728800b110601440df81b31b9e131c3a686c11d8e409c0568fff057e413417e9143221502b60b280fb218200ec19e8ba90c2e0394111834718724132038c2bd05960b0c7ff8d5b2099005e0f188ce801f139c27181410166003c6ea8df5057a2d8400c8e8518e20b2c00b8d5b1ac1003e27384e302824d3415e801909ae100400580b30c52003c37e881b01c23c041cc9152801f3a1498a845b0c4648ec31484a516c2338415e801900161bfc083858f0a321eb400783b72215003e15e8f011de2003c05a814703c60702007c14f02d60594007807102963bb2016c4eb09ce017402984e302020af400c802d015a116482b8f2f058641da056c05d00a600b415e84eb09ce138c08080191e46412c161906c805b135c27584e709c6040405682bd269a424c8698115005e00b415a80c70c39045627584e700323c8c01a80a700ea1ddc91e84d7093a129404641019902116408040ad857a03fc0568e7108b2392207fc6ef0e3638cc40d802f005a0ad4063814c815b0af489b80ad0df2281c31940ad857a44dc07f800b015a250207fc401081218ea056cd9f0945014e02e84e709d6014c7d684591f39014e02e84e319ae017427380ad1eee0af402940ad80ba01bc15e845b08b202b47bc40e185fa4e6205acba9067a316a02ec4e309ce137427580a7016a0af402e8fa51f3e3ea47cb934d01c200ec2298f8c81c318243168f6906f203fa02ec2bd00ba139c26e90cb09c6435c2008e5d09d6439c84e800b014e02cc9a68115287618243148623217240a4070814f02d608ec7f240e19cba002c8a981271f920d1c185816f20a2356c800405d857a139c26e84d7030e01748458cd502e6063c90f915321663f1c070834706be1414811830b208d03868a980e11f8d064601d8c38831f05cc71d800b22a60ebc0c7902306be18ac093418f8cb2097c8a98fc723560386983892f1ea22ffc7f0405d830e138c26e80a7016a114c02e9095210210049a6803b2876182400180750eea47140c78993043240dc6ad8ff680bb114c00584e309ba029c05a84d702e6038430486290c4618b402e8e4d217e4094093803b068e2bd202ec4d709ba138c00580e10c5a05cc22f8b61262a167402e806f24b1061e00584e309ce137427584d721462484867817301c2100422f915310361bbc37c824b06be18ca056c1871ee60b0c15f8ee3007a3d92029c0531ede356c00c8f6105963b82029c2bd05860afc7708f61007b014c0fd401781123bc41619043099e33e43ba80ad007a3d1407d8016807b16043c38fb722a6053c0b5803d1fa1061e6ad92c682830af4862906b02823c8416582c31ffa356c8244141857a006208ac35d03d6179418340ff831e264c10c8f711ab63d8a070c173269a0f1c726802d080a0522050c6ad0c12064201ec03d03a601c2043c35f010b05cc89f404f802a013a022c75307d60214050804512de0b6a022ce15010e46f4477827d08e61184350804517d6038483386b52145038635786b120bd02868dd86f10dd6486c3a980a107c9021e0428e1923761bc4375921b1c2a46f43a9846d210e0f940508f190082021a050c1e50e021e5407081af05ae0a4417f9252810f419415e8f19010e30fc114827d05b5021e00182e71159021690d91bd0ea62a244d4826b0529020e87881a916a2083c3ac85230a1e22441f44081879e17d2013c115004e050404080151209020608a870f12460ef408a870b132225dc49d4027913621d401380811306020c00a8085041a04549e28232810b1d5c0f380a1265d020e44d8847022a020c0438015010a03fc0948233030e259a042c89b108e21d400a8115010a07c41194085810602144b381e712fe4ce44a190ff0db245d20f8c8751a9e04a40f840ff908e020c04380ff042a0ef40ff4215908e249c1de80fe83530ef40344081802a085444d88751042045404082250351020647e88e30d06021c04080851d9225344ca84b30cf210342ed91a71321085649d8015077a24120ffcd1b125503fe041808703fd009e07f889b042a08bc08a823312fe04541198215057a226c11792b90e06009c443889b1042021c04089731a863b244a4422f822a08cc43a8821010e020404286790db22624117875912f2350c7648950845f005448283bd12761a0c38188470106021c2c6868d12e1085608a8233113608544c48875010a21544c8872b022a042c11a801511d221d433b88210fb2))) (q (ReplayFast.packedGroup 6 0x341c719915304e2056a076cdd901b6031c27486a11ced03a60ef8dd51c7e036c17480cd89ce031a014c077019a2af4014815308e230bc23887411baa036c08e812a819b01dc3a380cd05c20b7407484c50dc21a8403b850902a6116c2388c2f01da04ac06d81171bc103b61cf9275103e0a0c1eb8374819b1d0403b87490dc61d1c28480cd01da4a2c0a9846708b611c404a8c2f1baa036c7098e7105d2050406d913702c9054e61b8ddd1ace386c7398e7b01b600e4174814183be13ac06341179b8a37246a493711ae1033603b86a1019a045c17c82b9042e0a4c233845b08e230bc09580db1b8a37246f08adf1ae104ae350845b08e239c471f940b1b15045e3a086a100ee0c1408b811d85060f92066c509056e146403b80cd0396045c233845b08e202546178dd51c26358406d82e9018e04746d284e71b65047606d80750eee1efc3ba91cb057e086c11e81b4822f30dc6ee8d67074e36da04ac16b183e011c6034077823a01dc13d86e105121b9422886370e0202545f686a101fb36049f34095823a01dc13d86e105121b9402d84510c6e064401086a11c8a395c61b8ddd1b2639ec9df84e101b640ba03bc1c1028218f408e86e50dc201dc696811d028201dc0f387010e0a09ec04a804d17da07ec5d480fb022d025608e870102821c0c13d8707013606fc03b81e7046a1d24374870503ca2fb46c081fb09e22ea405a80fb01fa0af404a8bfd1986333c0958152837f04740a080770c7a08d437286e10e0204dc0df8c2304f618dc1068c0a83cf18f4381870103ce00120dfc137037e388c31e82350dca1b84380827b0c6e35f4106c11703ca07fe3078bec837f18f411a87490e061c0438287070706079c13d8005013607945f681fb175202d407e82bd012a06fa0fdcc990c1e32120f2cb270e0e1c0c380809b000a2a9c19c41bf8dd21c045f68d8109e204ac0a98dc90c1e35c20a9c7030e02036c67c877d23ca0c4c31f925c822f013431e86e50dc21ba4380827b0c6e0dec5f68d8109e2319203bc141023a1c0c3828459185e375471480db19f21df48f28077194609ec05a8d8b057a0b9c18440779baa33e43bb879b0076017c38187010e0e001430481bf19ba054c07a8a011382045c02681950a9201dc4e141bf9baa1d2413d86d71b160d1c0df41c1873204720a0c14108b611647374141823a07040f2847f1bba38c4722803b07de07ec671817304f605043bb8cf68283377406d8e450e921b9437087050e0e18dc6c9940b1cf607fc6db8c391dca0d1c07987a1028107fe278928a83f739140f8c56b1ce5079e37286e11a590796144811c838304741448c3683231c0c38283fb096e110a08ec191182e379c0e0827f1bfa11446f4811d0c12182c700816f89e20c04352411d9bce11446f48dbd01b61d2438187410e0a1d1c383816f27ca0fec6f6811d1d22051440a8f290efe053c03c416f9b7a036c6f384b702de45bc6f641c18322379c2338294837f0b9c1348cf68323061c6de8c171c0206446fe8cf90eea46cc9f481a99bd211646fa4191982e061c13f800308b636f406d8e01281637a20c7c0db06dd061e3a088a882df379c2628c5c82d700ec01c8d5282cb39dc6c7940b1c81056e37086e909160dca02ac7010e0a01520a6c0130ee9052e3508e0082931c0c3808188828f1a8465a8e00828344fc2d7412797b61a2c5ef411b8b3e1a1404e84970846134a05bc2831be9027e04f80b6822b2b8c5428b2d164227243879236820f45dc54e4105846625f2081d31504a5040608083bd1c0629ca080cb41167a472459f40998cd623ba03bd24107ea00ec03b87750132177c4f540738e9e196c33d86d11c2a11cc70a867b0cb61d3c36884590cf6196c3a78101073601ca080c527044d01ce3a7829500e60a5a07fc02709fd017607184dd00b9009e02692aa8023009c00840f9804e046a075c0270a690396013876c8027009c00940e1804e087206cc0270929031e01392ea8167009c88940ad804e49b2053c0270ebd0266013875a810f009c9494085804e2172038c02724550176013927080a7009c8fa4049804e45f201ec6831d920e5a016c0350755008e0118bb71c2a009c00a8ab3005a2bec18b8023176e15e42be8573173e278c5bd92010e2a04f429681132406498441c85b30b621e9c3f8883f0dbe05640ad835322aa15bc06c82f30c26351a016c0151566008c5db83871665008e011933d004200b45d38ec9005a0b145d3402d805a08d41198167166500b6964886122f62ec2011c0151565006600c84eb09ba433a00cd0cd09be4352007c00f058e0b2c6cd400f9a8a0b0c6a4400b80ba014c016800b001d005e3a083e88017139c26b84e3002e1164011817300161bbc1b1808505ea0522005c4e709ae138c00b8459057a008c01e801900e205cc0058049010e0d7c1d781268093135c00584e709c6005c22c8023057a00f400c807108e205cc0248637024e184404c861c8093139c26b84e3002e116415e8023007a00645308e85014e0ebc0428347016602b4024902c81673bf40c88f1c815b135c27384e3002e47b42528459057a00f474280a7006a0b0c8208ca719f101c66338da50586372201ec45922820bf488582b5226e00bc2518f8901d64a44238803c80470af482e80231ab600642488ff4807b03fc31b4023a0ba) (q (ReplayFast.packedGroup 6 0x1445fa80710012302c17380291856038c3818705061a1f7491e80770482000425284a90f26237461340018e8e01440148c2b001e038c01f8bf500b601c40048c0b05ce0c343ee923d0fca20bc03b82df0e66023c3d284d9000230ec6138609252101de38387030e0a0a94252809080e31c0c15e82c302c2303a028c03f277601440148c2b276a309c26c803f001e002460582e701c61c0c38286b50e660c3425287df27ca48941fc8c230c1e3a4202cd3b9007d014601f805b001e1c0c15e81610582303a01fc009052611ac617400f8052374460993c7001e1ddc91e8775001235c401f8051021e36f402c80711a920a4c01c8dd50e0a1c1c235845f1b8a372436283ef18b202cc079854480e31c143808a010e0e27046de8703046a0a246ee819513b61c3419c405982f63752028c0291ba2304c0048d71278e01441cc8dbc80a300fc007877b0f761dd402f8051198633446e08dd50e0a1c046de857f0b6e07f41ed8d1c80a3454c6de805126fd00fe0078777247a1dd402f8dbd007e322c0ab8d1d00a30f6c6e082f301c2376201fc14f0e061c143838f29007e316401a86c5011a37142528058807f053c38287070a8a06e407d8d1d02aa330a007c7030e0a1c1c2478dc518623b1403a92cd1a92316401b814f191636f405a8f29013a0162004c0090052003c6e8808b00ee00fc15f80511b5500fe014803f278e00243818701001e01c4731808b00ee30c43be91e504f6374438287470e0e025417082dd103e050c1c481331c1e327c3c181b91a5d022e014800f1be101c61418df0801f00fc00480710116024c00780518706207a007c283001e033404d83990e061c04382870700fa001464181b900a204d468880fb02aa32da04dc0210e0e1c0c380809b0e0a08e45ee86b501ba0e241af8133016e01f206ec0210e021c0c383809b04722f7435a86af1bc20c0413c802b07321c0c38087050e0e00142a28c8a819b37746b382bf1b6d024e045828300e200a401f93c700121d1c1c1881f05ba02546ee8d67012636da05bcc8b198606e40aa8d1c812b1c0c380802114b5024e61882e50efa47949e0408b80e2002401f8029278e36f46a682c918621df48f28dbd062636f4359814a80e3002413d827f1bfa00843808146807f00fc13d8c16807f00240748c3700421c043818c13005230ac35a8bdd133a1c1c04d80e30e8e0a5c60380cd0a3a08e417082dd276a207c613814306be136460d8bfd05d2076c0294009801203b432c8029011600fc00486090e8e398c04a8e7b0c5a391423e8dfd04f601c2045c03f001200a404580930c4218b47318e7b012b02546b3827b1bf9025601c86b305d60b248eb40938052022c9e3826f007e002430487030e0e19647318e45266a11f426d8689081a436c4928d67007233dc3ba877723661efc7488e57276a44dc6db8093168e377c11f408b801203b2038c2e11ace4ed401c8cf71cae318c8e6403f801219646ee4009807e002413d8dbc807f00fc0048c13005237443048d49283e1df413a8807016d00fe0048c130052374406e863d0c121d1c3578de10c5a372423e803f04f63524a0f80390eee341491e8dcd276a31641709137001e022a01fcdbd00131824014807100121ac435a8e670c5a00a431e8e3b08fa4f1c03b8039186234143bb8e4d247a13d49da8c6d007e1294988400980e218240148275012a0bac08b827b016e4f1c304886b10a646cc3bf80751862002403b8d6b055218b46aa4117812a0bac3048071005209d46f881171c0221ac429862d23661dfc6f4941700120aa204ac60900e200a413a8094822f182405b4095a78e025405bc6490466191a04ac86d25dd01de6ae827b1be101c613a8707005230ac35a8ad701c6182412f870300e221cc1198647160221b439287df11321fbc449834e80e330bc0148c2b0d6a1c0c38087470e0e19245ee886b2366305c13d8c07019a147422982e118464ed47488c26805302dc61780b71baa01dc08b809501b600a403a877d100e479405b863d08fe358471485ef00e2047409586b11d8e39c2095c7030e022f74249804d103e36ba08ec60908f6191c3588e70822f02dc7428e51016e30bc6ea80771ac200e467b87752366114471f807100520fdc6448e390c1205bc73840cd980e17bc60f40b780e2134405b400f801e316462682bf18a902de22c80290c7a1c0c37286e10e0218c452b4071805218f403b8292805301c42388c3700ee119404a8ddd19ee1dd48d9802908b211c472284651c620fbc38087051ce6139c223856b19c607ac05b83030bea15fc0b98dfc816f07ac30486e901fa0bfc1b48e33103e494a038cc2f005201dc7378d6108ce116c7148071016e362a038c0391baa33dc3ba8e3f07de1d8406d805f05ce05d4059834701e639ac273943700e204fc66e4029819a00a42388c3681db30dc074c283182d00a606680290c1203a422c846508e239147188ddd07de036c61887752366111c2738e7281d3033403b84711acd03360148077019a19646b340cd8052033432c8c36819b03a401480cd0cb23912066c03901da119c6ee8e1b01b60ba40668e7281db00a40749110819b077c06640e988b639ba014c077005203a4350815281d31d0403b874908b611c434a85cd012a30bc70980e91bb2390417480ed0396076c0eb85f519be) (ReplayFast.packedGroup 6 0x38a4777846f0da239bc35a804d04662ef2004c0010e921d042e784730b99001e00087010e0a001c6fa807f0afd001e0c380010e921d040038dfd08ee1722003cdbd030e37c400385b700021c0c38086b5001211842368de91bce0bbc001827d1a9a17bc0108bdc8013061c83840078e8e3062000c00f0012017c00380010d5a1d0438087050e8e1494005847108b2119436480111bb238b47208e7301b600ec1f78cf90eee1df43b091e5100e02840148cdf18f205ec0bf8ca51a6a03d40cb81cf1d02029c1a38e170e2a159c10b831d060609e44c38d8f03d20b9c10f8d0703aa32f425d40299bb21eb44498e1680231c043828c790e8e1d0423886c908b21ab40a7817302fe004406d802900f21dec3be91e5100e02840198cd31a4e3a047048303130e07a40788cfa806701e43be91e50ec2036c02f84e7025a15ac65d8cb303a63a047838ccb04ae32fa014c0331c8900466e4856b1985002e014800b000e000428b800f0012017c35687030e0a1c1c7358dd51c2638fc06d82e903be139c0428775006a1afc23f8e6f0f2601e409680750022053c6c580370ad634cc818878d18f500d600087410e8e48ca014c00b0002001c29287410e8e00a433586c91c8a39cc3d680338ad6338a014c00b000e000429287410e8e18f436487ad002f337473580138ad638fa005c009000e0004228800b002638a43a3874108b61b2418185110a4a07844c381cb03d2375428b87490dce164c5b3803b0e8e1d0422d86c919f21dd43cf8cdd1cd634cc7288d0302aa138c57b80eb068e09246c540139c26001c2288e29000e116c7378dd5001200ec000800708b639ac0ef86e70a2e148435687490e061c1438380db05d233e47af80c70efa0af427188070142027c9a68d590b2217bc0ce400b80021d1c3a0800708b61b24228852500121ab43d6800b1bb238b470b80db05d24bc467c400b80021ab400380090a4a1d1c3a0845b0d92004c2288511001638146e08d2101b633e40f1877d041647941718310801700043568007001204dc0ef80170076375406d82e923ae002c063401788a238a2009c4511c52375467c87ad0efa4d6c709400f800e0004007903f0412144481f80ef0e820f940e48aca801f37e466380070ad606a2004cc2f186600245fe800708b215ac6114009800e00043808705001231e46174009982e05cc61740078696000600083990069000601a8007005200049e3800f001200fc009803700ea1df48f28017052618f432c93c7006e01d43be91e50066345468882e700ad00ce381870102ae280407f889b10c227c4382870713820f044ef89f7136a30a439489d8802f1c1c14480170d6a34e46c9815705ce4f0c4e040178e061c046978e6302ae2804026823313e1004e01f8035000e00a400093c7001e1c1438380130512005c6978c9f1cca03ec66c81cf02aa08ea00bc7490e061d0438287470e0e1ad469c81ed1cca02d48b380fb05a6338c6db815500d639ca009c03f006a001c0148001278e003c00487050e0e0a4c32c80131a2a00cc6a08c8500ea1ddc91e804318a2151407d8c011975004e17380390d664f1c3a0801307d2344402f8749080632dc6b1814d25a1004e173805f0e9230c459587750ef61df43dd91e5002e100c18482bf0026064c69e8c491a324a446958d3521fa31fc0d98f94802732cc0098cde80731d246978d5d0072005c2018c0119b100fe014803f0e021c14107857f1cb900fe003800f0d6a00fc32c820f00a900fe00780070d661ad401a802900024f1c02f8009008200fc03a87750d42365c17383db1c3e038473b405785920c22020c7490e821d1c1448d9300821dd4762807518ea00dc0dc81ec80830b9c144805f1ce613740708baf010a386c68581dd249a338a01ac02900024f1c0078009005a37c400182e70e921d043a3903f1bf2137401a87751d8a01d462e80370372051201ac05f175e021467981dd22a6331a016c7410315001e016903f005a1c043838ad7005200049e3800f00121c0c3a08705006a0b9c1c1839907d20c4409d83c50fbe0c5c3b08d13186201d4003803700764ef498187130fce1fbc1a892d11a2231fc6928f29016a0c8c9f24035a78e361c68a8399006601d43bf882f112a363a019c7030e0a1c1c0198037007600d401c8c851afa31446a08135036602d44ac8792805b00a400093c7001e002438187010e0e00b41c183db0276016415e80571af20ba418887df0ec23b1403a80370081015e381870705ce0c443ef87611a2630c47628075000e00dc02b8c83192619341a487a118f501669e3805f06261f7c3ed87611a263b1403a8007006e01041738057193e324c0708ca480af1e3c0dc8c4303363182020cc510372321201fc037006a00e464181b9189900b60148001278e003c004828f00060b9c016814f18e500b63838ad70e921d043a3802d028a00dc1e083aa805b1c0c382870700ae04d432681b9057a00b462e400180b22fe401f8001183e003c0048c0b05ce018c0148c2b1866137406c8c0303722fd4256804101a50166383803f15ae1c1402c89ff02262e5202ccc2f00b205fc60b4059807e003c0048c0b05ce018c0148c2b1806036461940518e0e0cdc54c403f801e00a461586b5186e196435986a1187500060148c2b001e000435a8059186d0006007803f00b6)))) (q (q (ReplayFast.packedGroup 6 0x5740fc895508060e6c878806715d2148c287936f112201ec149808905fe17d492b890d0aee043c0118019005228045f0808316e22a8c209801f1f76160c01a402980460084119870d0e42226c08a83bd1066041a00cc15d21e22554291850f041e1d648e08891006e019c2d28947002a189450d801705260bfc92b80cb003201ec16b936f0052008411989a317b500a64aa862521e2143c9b7806715d200dc0fc89470b4a083c20180290eb247041cd831e806f221423990f0806b28ac2a8401f941e1ac400f40338eae19fc0004031877a001a017c547005e0e1c5e08be116c61c3427e8c8d278a0672017c011170d005e00b9166800b4b144558ef309d60bac002400180021e8a016c0010d8d0076000910c8033000468f4017800231f2009c0010e99004689a876301ae169c21780190ac214fc2958011002e004c01181890182027412a823327da226c451884710b62f042c486390b79006606b801d026210bc00b8011003200b4082842f003a00640168131002e10a2016c02f0b4e02741a682e0803304c400880170d0a006200ec42f002600b42d3801d01720c94238850d026204bc08f89c508e611640188017002200d40c48001002e004440881190e3a09148e3401d802e1a140988681003900b60988011002e02740168681003100b604e8017025e047c0188131045a0044199842f002600cc01683610bce44ec13983dd020a0432019c0010262027400b81b9002210bc1f4873b00661bfc1b08035820a10a2019c131013a004400b871d0e5604140988120805b04c400b811f013a08b405c80110666004c0168cc50066235411980d7033900ce4088dfb08ee0a040d08ebf014500b6000801700221cec37f871d0e56006200bc0130ec6005c21782670b4e177401640178ec6005c2d38763002600cc08f801b006a0024131403584ce231c16f4033885e099c2d3802f005b4c2c00bc09d0035004e009801680533a6c7d88faf1f1e063c7bd40178ee615c400d842f0b3604c400b872b003b004400c40178ee615c4008801501ae005c04e801b00330414090401781ae004438e8773021200540bc842f0b3615c41938013003619c400b80c5037613340d6848507d20f1409087250466226c44c88750fde040200bc001085e166c08f838d0ee614ec39b847308e2339c1498497045600c2009c09d0d0a10bc2cd811b071a047c0c28030802310bc9718011009a00541c187990039004621792e3073a1d8c00a8383003a1cdc46a8dfa801f044c2a68338800b4b149f0800503a60122005c8c113aa147c4f2400984064bf2003c015158d001607181f30b7d000600380010e821d1c76b80090016001c00087030dca1b843808705001e39bc03f804b1bea328c14086330009003e0008011050e003a008c0070002118499a81710e921c0c3a087010e0a1d1c6fe800500960512007c00108c211b40038011001e39ea008c0070002118499a846d08e605c438187010e0a0014140804b01fa07446418199192d003e0008e451c62359c14093711b25002e000800b08e600040058cdd1cd61174009400b8002002c0078477000e000423684611c4639146e48e4919a6390471d80190d620bac03081dd01c602b425680f918cd003e00580070e821d1c36686e100021d2437286e90dce39c46ea8cdd0b9239ac72e8e3f05d613ac03081dd0d66038c49c848308c6115c05684a50205002e005800f19b9002e00480010e021c1423680110afe06040054011800211b400487410e92173c0058445000e4cd40008701050203f45f68ec10e4a228c3d4801103e2338a005c0071c02331c6fc8df11bfa379c6de82eb03ba038c0724009800211dc000828d1be9001e0008007050e000400584770e821d1c23986d108da11840038181002e00243a487030dca1b8438087050e0e04e40028ddd1ace00a40b180cd25220b2c265922d18e900a6000800b08ee1d043a384730da2005c3818701000e0604372846d0dc2118409c80051c62398c6b382dd19fe4a4402884a71cad002e014800700160002014c009000e000431e8029050200b2014c0090002117422b863d0e821d1c36887030e0237540198d60802f002400380010e061d04380874700520a0400b8dd51ac239bc016845d08ae1b44019ce5d1c521ad42f78bdc805b362c73786e50dc21c0471f863703fd005e00380170e0a1c042bf800108e6083c3a087ea802f00040c080168053001c14680008013001c000800903de05f40148705000201bc3818707009a06545c389f1158e2c14089815f0f562292014c001000e00241468e7300520f6c70d402983be0004143828d050239bc6ee8d671b2611b4239846105d2018c10c8e311cc6391402380e309ba01741f780872326029c933922901e6338c1a3816880230004236863d000205f40f7806f0e061b9437087410e021d1c23984610da204e4002815f00f9002e1468e6e8013001c00087010e0a002400580110e0a00043a487070dce00b40d28ca303660a342c98e6f1cd601340a4401782ee328a005c0090e0a001c0008701001600460c0857e80171d2408781c300121c1438187070022002c6ea8d331cd6397407181d309ba3bbc5bf8abf022607dc3de882f0a02104c5e04011800211d422e8e6f009a38cc00b400f8ad639aa005c0010e061d043a38dd51cba) (q (ReplayFast.packedGroup 6 0x64023858a801300ac2d5809d001200b44ac80d107be21fc1324029808200dc1008607008610340b686090052001c2ed8ec900921fe401782990cea21ec4128d6f0041010e7648427008605b430486a10d0613ec128925f009206dc4488c3f09f211547824027804e13f400c40498cca37ba020c039007e010400280230df2101c3418151040e157c3024041807e00e4020403192aa43c43ac804900620202024ce43002e005401a40478b5a0062021c5810941008e2c9802280831654011403f834e008a01ec541004500ee2a180228073167c01140338e6e008a018c20301ed00be1988356804b001c012866b25bd0096012851b0eae19fc2888efb261a00340098e5b037a233c8c1402582da00042ec87570ca61b5496f8c150d1200940198023005e00c46f58020806f088401b400180022f8201bc00117d900d60008428806300045bc402f80022352014c0011969009e0008bf2804300045b8401f80022d5200cc001179d00460008b12801f00045cb400b80022b62003c00117e100164b68022800714ec01140018002000c00282250a16006a002c003000200143ab87550d3d00160008007002e0af400c80110e1a049439288a111461dbc42d89f1004226145e08b63000a2f7a003c01500321cba001c001000e000c2858036800f1a74001c225003200c41128019168900060178225005e001c00c80010e5208d401087271136000c0078b868007000c00c89f0800300640018029000200e40268027003e002c4f6401f807200a40008035005e0af4003803b278a007a01dc0271146216c450876f009a006459d8b19125a00145a040398072006400193ed113600f401d89f0807b00645c3403b9066001c089820522ee14ac6cf8022807300645a28035877a001a000c019000600bc00380150cfe1d5c00080990cd6146c1c193a90a2200d41de8114806b19fc0068757002622441f481cd037a0a12014c017005d000e0178225000e0ef400c839904120f8c00183cd1689000e01783990412317c4df8021029e0af400c80bd0af601fc01a865904fe03fc35080031146216c0149067024e2f52014c02f057a006417380291fb23a840938376805300bc15e801901be0c243f087bb014a07d40e98028806b3acc8328fd7259e08ec06d877d0162488a017c69d000e165c01783c10e6a2882017c02f004200d4003870f012e1c8c11a889b0fd20f049818113128e26d201acfa3000d00be003801910ee001c01780350426006495d82ce806f005400c897c806b001c01780190b861132017c0070032006c2264007805e169400a8007044a280c39c838f0152042c4a39167271a43c2017c015000e089458b40078032001a014cb63258a2f7a00fc019002e008c5ef8bdb004e226c1de8847168a4cb4017818d170e2ab405d8b62803300640068233003e17b4092804e804b00342b2401f84660094013889b10662184026801f0192104c2f881ab021e1b4c19b8963019d007e014801f003200d40b38b1c806b007c02680271136218411a917b16d900a600f8025004e226c430804d005245ec9e8823516be0ef454c4029804e226c430804d00522db411a81aa80532d7c6744025804a007c5ab4025804a00a49e280228053009419483a1004e226c43a884710c2013400c82bd005225845c885d922ca121c8ba8047081e0a6408883bb0a723622014c02711362184026917b1721009600a8a52803f009400c92e90032007c1198027113602740268685021e4c1436d4025803e08cc013889b009a00640128035021e00a436d40358b5602740e3802b833e068c04e8685238e06140734029846a1ca2012c01f0466009c44d8019077a274c008887510c2013459481130a9a048c5a7401f802a08cc013889b10c2006439482350389006600c8233003e009400a81290b322b4a012c01514ce007e00c8233004e226c430804d22f608d45af8129017e07640148a128033007c1de82330706006434e8a35079a00941c04029877a28d200fc0151426006611983c10032007c00a8ad30d162b3c4bb8a02803f0f040344019878201a400a8233004e22843b792e10306038c44d83c110ea218456981c512664e2a006c7390e7a1cec39b873f0046007c39482dd001a082413b83e907d6238468b849f038605dc34b400d803e1cf416e927d05c21ca439d8017003201b4014800d07ca026414880a30cb21a82006c1b90e7e1cdc39d873d0dea0a341ed800d01564ccc17b81028053007c39e8019002a0b7439f873b0e720fac1f491c1051a481c051892912b6223c01586931219006600f873d05ba49f417087290e760af43e887910f961f3c03182e70432006415783e916ca028c02482a11031006639b83db035e00343e0849f24324b9c00c401f8e76062c39d801f04fa0a1c1f583e51c9e028c14580af03c1007e3c8801f0f660034242875d00ca1cdc15e87d105d248640148aab093e1ff426b84f50ef2014c359881c80531cfc39b8739002202748e392ed1752030200fc73f0e6e1cec39e8739057a0f6c1ca827b08060abc04e82d30fa20a7492280a316ca204400f86ad2666014c27187fa803f0a749b7801989ae012200bc759002e1aec76485a501aa05b43418e43003247e408580c3007900661288017841e1d6496085a50eb2083c4a380150c4a470401b8a1b002e) (ReplayFast.packedGroup 3 0x5453e400d8002003400a87531c8600b421f89cb002a00345098001002a390c108800d0ea600b44be8001002a390c3a9802d15a606c41df91d9150d00360008753001a0072005d1350001001e0008715027a0c5c3a9811324c21e9c3f881591a620d42001c66d0003001c0018001077a007a001c3350005002601c8012800f00540054003806a00c400d8001802e009400880390032002401080290002001c01186fd000600f401d83b7001e05441fe8a9715f20c3c31e83db052d008e01c80228023006400480210052000400385d9090e4cb4008801500160c5c023864b0879006601f818d001200840038487004e))) (q (ReplayFast.packedGroup 2 0x2b1a004c009000200547218b1680130004002801515a6390c55f875300d213f46bf8ac700661a0c0044005802a002c5528001002a2b4c2ec91db1382390c55f852d08260ff498b863d106220f400787151a76466418a831b151e000400a91db1c86002c01c8005003600fc0228db90b5d003e000863d2436) (q (ReplayFast.packedGroup 1 0x497a80010cda0004022800b002a0d540008045000a0ef40048209000a00544e980071279002670c8000800b00540068a9900020054002800900e6) (ReplayFast.packedGroup 0 0x20e6c0008003008a00141c78008800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38973 : (runProg 6 (evenMask 217) (s38973,get4 s38973 0) p38973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h63 h64 h69 h78 h84 h88 h96 h100 h111 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u107 := (R u43 Z2189 43)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s38973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7557 u44 44),(R u1 Z3 1)⟩,⟨(R u78 Z785 78),(R (R Z4903 u63 63) u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1698 65),Z5968,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z6566 u28 28),Z2608,Z2608⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3823,(R Z7743 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),Z5330,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1869 100),Z6112,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u126 Z2815 126),Z6719,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4309 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5496,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2052 u36 36),Z6276,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6978 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z592,Z4682,Z592,Z592⟩,⟨Z1423,Z5774,Z1423,Z1423⟩,⟨Z2295,Z6422,Z2295,Z2295⟩,⟨Z3372,(R Z7252 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3672,Z7612,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z5221 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u36 36),Z6000,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2649,Z6600,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z302 7),Z3862,(R Z7761 u28 28),(R u7 Z302 7)⟩,⟨Z1034,Z5379,Z1034,Z1034⟩,⟨(R (R Z1922 u69 69) u117 117),Z6152,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6783 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z476,(R (R Z4366 u63 63) u127 127),Z476,Z476⟩,⟨(R u121 Z1265 121),Z5545,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z2073 100),Z6314,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7018 u44 44),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4727 u63 63) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1447,Z5823,Z1447,Z1447⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R Z7279 u44 44),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7660,(R u1 Z42 1)⟩,⟨(R u84 Z891 84),Z5274,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,Z6032,Z1758,Z1758⟩,⟨Z2668,(R Z6642 u111 111),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),Z4025,(R Z7804 u44 44),(R u71 Z327 71)⟩,⟨(R u30 Z1078 30),Z5403,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1957,Z6188,Z1957,Z1957⟩,⟨Z2912,Z6885,Z2912,Z2912⟩⟩,⟨⟨Z514,Z4530,Z514,Z514⟩,⟨(R Z1337 u94 94),Z5574,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2126 121),Z6350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),(R Z7097 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4798 u63 63) u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5842 u63 63) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2491,(R Z6498 u88 88),Z2491,Z2491⟩,⟨Z3491,(R (R Z7359 u28 28) u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R (R (R Z7693 u28 28) u44 44) u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z5305,Z935,Z935⟩,⟨(R u100 Z1853 100),Z6066,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2706 100),(R Z6680 u111 111),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z343 7),Z4242,(R Z7839 u44 44),(R u7 Z343 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5424,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u7 Z1990 7),(R Z6224 u111 111),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6910,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z573,(R (R Z4585 u63 63) u127 127),Z573,Z573⟩,⟨Z1376,Z5741,Z1376,Z1376⟩,⟨Z2187,(R Z6386 u44 44),Z2187,Z2187⟩,⟨Z3320,Z7208,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z733 71),Z4880,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1651 96),(R (R Z5862 u63 63) u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 Z2535 121),(R Z6530 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,Z7469,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3635,Z7571,(R u1 Z7 1)⟩,⟨(R u96 (R u78 Z796 78) 96),Z5201,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u65 Z1704 65),Z5976,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6574,Z2613,Z2613⟩⟩,⟨⟨Z247,Z3827,(R Z7748 u28 28),Z247⟩,⟨(R u84 Z1011 84),(R Z5336 u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1885,Z6124,Z1885,Z1885⟩,⟨Z2825,(R Z6744 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),Z4315,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5501,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2057 100),(R Z6284 u111 111),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3018,(R (R Z6988 u44 44) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z597,(R (R Z4691 u63 63) u127 127),Z597,Z597⟩,⟨(R u84 Z1428 84),Z5780,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6432,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,(R Z7256 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R Z7623 u44 44),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5228,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z6008,Z1743,Z1743⟩,⟨Z2656,(R Z6614 u44 44),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z309 7),Z3868,(R (R Z7765 u28 28) u44 44),(R u7 Z309 7)⟩,⟨Z1047,Z5391,Z1047,Z1047⟩,⟨Z1928,Z6162,Z1928,Z1928⟩,⟨(R Z2876 u127 127),(R Z6815 u111 111),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z481,Z4390,Z481,Z481⟩,⟨(R u121 Z1274 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2080,Z6324,Z2080,Z2080⟩,⟨Z3105,Z7026,Z3105,Z3105⟩⟩,⟨⟨Z644,Z4774,Z644,Z644⟩,⟨Z1461,(R Z5828 u117 117),Z1461,Z1461⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6472,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3437,Z7286,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R Z7669 u44 44),(R u65 Z62 65)⟩,⟨Z897,Z5286,Z897,Z897⟩,⟨(R u100 Z1792 100),Z6042,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6650,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z331 71),Z4039,Z7822,(R u71 Z331 71)⟩,⟨(R u30 Z1087 30),(R Z5408 u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1969,(R Z6196 u28 28),Z1969,Z1969⟩,⟨(R Z2926 u88 88),Z6889,(R Z2926 u88 88),(R Z2926 u88 88)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4539 u117 117),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1358,Z5578,Z1358,Z1358⟩,⟨Z2145,(R Z6358 u88 88),Z2145,Z2145⟩,⟨(R u126 Z3205 126),(R (R Z7133 u28 28) u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4820,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2501 u111 111),(R Z6506 u88 88),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3503,(R Z7388 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R Z7712 u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1857 100),Z6076,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u84 Z2710 84),Z6688,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4251 u63 63) u127 127),(R (R Z7849 u44 44) u111 111),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z5428,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6236,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6926,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z577,(R Z4633 u117 117),Z577,Z577⟩,⟨Z1384,(R (R Z5746 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u43 Z2206 43),Z6396,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3324,Z7222,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z745 71),Z4889,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5866,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u121 Z2548 121),(R Z6542 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z7497 u44 44),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R Z7589 u28 28),(R u1 Z13 1)⟩,⟨(R u96 Z801 96),Z5206,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1720,Z5984,Z1720,Z1720⟩,⟨Z2626,Z6584,Z2626,Z2626⟩⟩,⟨⟨(R Z271 u14 14),Z3835,(R Z7752 u28 28),(R Z271 u14 14)⟩,⟨(R (R u84 Z1018 84) u88 88),Z5366,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1895,(R Z6132 u28 28),Z1895,Z1895⟩,⟨Z2832,(R Z6753 u88 88),Z2832,Z2832⟩⟩,⟨⟨Z450,Z4339,Z450,Z450⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5507 u63 63) u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u100 Z2062 100),Z6294,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6995 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z615,(R (R Z4707 u63 63) u127 127),Z615,Z615⟩,⟨(R u96 Z1433 96),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2342 u111 111),(R Z6440 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3385,Z7270,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3707,(R (R Z7639 u44 44) u88 88),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z856 65),Z5232,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1750 100),(R Z6016 u44 44),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2660,Z6622,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),Z3990,Z7776,(R u7 Z314 7)⟩,⟨Z1060,Z5395,Z1060,Z1060⟩,⟨(R (R Z1948 u46 46) u54 54),Z6172,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2885,(R (R Z6845 u28 28) u111 111),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z485 78),Z4399,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1280 121),Z5563,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),Z6332,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3119,Z7040,Z3119,Z3119⟩⟩,⟨⟨(R u78 Z682 78),Z4781,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1487,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1487,Z1487⟩,⟨(R u43 Z2406 43),(R Z6480 u44 44),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3445,(R Z7291 u111 111),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R Z7678 u44 44),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),(R Z5294 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1845 100),Z6050,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u84 Z2696 84),(R Z6658 u44 44),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z335 7),Z4194,(R (R Z7827 u44 44) u111 111),(R u7 Z335 7)⟩,⟨(R Z1099 u54 54),(R Z5412 u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1974,Z6204,Z1974,Z1974⟩,⟨(R Z2930 u88 88),Z6893,(R Z2930 u88 88),(R Z2930 u88 88)⟩⟩,⟨⟨Z547,(R (R Z4551 u63 63) u127 127),Z547,Z547⟩,⟨(R Z1364 u28 28),Z5584,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6368,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z7153,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4824,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1582 96),(R Z5853 u117 117),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2505 u111 111),(R Z6514 u88 88),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3519,(R Z7430 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3800,(R (R Z7723 u44 44) u88 88),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),Z5313,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1861 100),(R Z6086 u44 44),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2738,(R Z6698 u44 44),Z2738,Z2738⟩⟩,⟨⟨(R Z386 u88 88),Z4275,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u7 Z1145 7),Z5470,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z6252 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),(R Z6955 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z581,(R (R Z4647 u63 63) u127 127),Z581,Z581⟩,⟨Z1388,(R (R Z5752 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u100 Z2279 100),(R Z6406 u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3337,Z7233,Z3337,Z3337⟩⟩,⟨⟨Z765,(R (R Z4893 u63 63) u127 127),Z765,Z765⟩,⟨(R u1 Z1666 1),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6550 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3574,(R (R Z7518 u44 44) u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R (R Z7593 u28 28) u44 44),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z5214,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1732,(R Z5992 u28 28),Z1732,Z1732⟩,⟨Z2635,(R Z6592 u111 111),Z2635,Z2635⟩⟩,⟨⟨(R u78 Z290 78),Z3858,(R (R Z7756 u28 28) u111 111),(R u78 Z290 78)⟩,⟨Z1023,(R (R Z5372 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1908,Z6142,Z1908,Z1908⟩,⟨(R Z2850 u63 63),(R Z6760 u44 44),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u78 Z467 78),Z4358,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1244 57),Z5536,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2069 100),Z6302,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z3048 121),(R Z6999 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5817,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u126 Z2377 126),Z6448,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,(R Z7274 u44 44),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R (R Z7648 u28 28) u44 44),(R u1 Z38 1)⟩,⟨Z882,Z5266,Z882,Z882⟩,⟨(R u100 Z1754 100),Z6024,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2664,Z6632,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z319 71),Z4007,(R Z7787 u44 44),(R u71 Z319 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5399 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1952,Z6180,Z1952,Z1952⟩,⟨(R (R Z2900 u54 54) u64 64),Z6862,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4418 u63 63) u127 127),Z496,Z496⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5568 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2102 57),Z6342,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7049 u44 44),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4794,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1497 u94 94),Z5838,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2463,Z6488,Z2463,Z2463⟩,⟨Z3471,Z7341,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R Z7685 u111 111),(R u65 Z70 65)⟩,⟨Z909,Z5300,Z909,Z909⟩,⟨(R u100 Z1849 100),(R Z6058 u88 88),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6668,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u7 Z339 7),Z4230,(R Z7834 u111 111),(R u7 Z339 7)⟩,⟨Z1121,(R (R Z5417 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z6214,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6897 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4570,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1370,(R (R Z5731 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2177,Z6378,Z2177,Z2177⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7192 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4858 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u127 127),(R Z5858 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z6522 u88 88) u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R Z7452 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3806,(R (R Z7737 u28 28) u44 44),(R (R Z166 u20 20) u36 36)⟩,⟨Z969,Z5324,Z969,Z969⟩,⟨(R u100 Z1865 100),Z6100,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6708 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5485,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2024 u111 111),Z6264,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2961 121),Z6965,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z587,(R (R Z4671 u63 63) u127 127),Z587,Z587⟩,⟨Z1392,Z5766,Z1392,Z1392⟩,⟨(R u100 Z2285 100),Z6414,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3353,(R (R Z7244 u44 44) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R Z4898 u117 117),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u65 Z1689 65),Z5958,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6558 u28 28) u111 111),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3608,(R (R Z7527 u28 28) u44 44),Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R (R Z7561 u44 44) u111 111),(R u1 Z4 1)⟩,⟨(R u96 (R u78 Z787 78) 96),Z5193,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u65 Z1700 65),Z5970,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R Z6568 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3824,(R (R Z7744 u28 28) u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1005 84),Z5333,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1870 100),Z6114,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u126 Z2816 126),Z6725,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4310 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5497,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u36 36),(R Z6278 u44 44),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6980,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z593,Z4683,Z593,Z593⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5776,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2310,Z6424,Z2310,Z2310⟩,⟨Z3373,(R (R Z7253 u28 28) u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3675,Z7613,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5224,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1739 100),Z6002,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2651,Z6602,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z303 7),Z3863,(R Z7762 u28 28),(R u7 Z303 7)⟩,⟨Z1038,Z5380,Z1038,Z1038⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6154 u44 44),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6789 u44 44),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4367 u63 63) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),(R Z5547 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2074 100),Z6316,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7021,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4730 u63 63) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u30 Z1450 30),Z5825,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2388 126),Z6464,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,(R Z7280 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R Z7663 u44 44),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z5275,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1763,Z6034,Z1763,Z1763⟩,⟨Z2671,(R Z6644 u111 111),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z328 71),Z4026,Z7818,(R u71 Z328 71)⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨Z1960,(R Z6190 u88 88),Z1960,Z1960⟩,⟨Z2916,Z6886,Z2916,Z2916⟩⟩,⟨⟨Z525,Z4531,Z525,Z525⟩,⟨(R Z1339 u94 94),Z5575,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2128 121),Z6352,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z7104 u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4807,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R u30 (R Z1521 u14 14) 30) u32 32),Z5844,(R (R u30 (R Z1521 u14 14) 30) u32 32),(R (R u30 (R Z1521 u14 14) 30) u32 32)⟩,⟨Z2497,(R Z6500 u88 88),Z2497,Z2497⟩,⟨Z3498,(R Z7360 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R (R (R Z7694 u28 28) u88 88) u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5306 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1854 100),Z6068,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u84 Z2707 84),Z6682,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z344 7),Z4243,(R Z7840 u111 111),(R u7 Z344 7)⟩,⟨Z1129,Z5425,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6226,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),(R Z6913 u44 44),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z574,(R (R Z4586 u63 63) u127 127),Z574,Z574⟩,⟨Z1377,(R (R Z5742 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2188,(R Z6390 u111 111),Z2188,Z2188⟩,⟨Z3321,Z7210,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4882 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R Z5863 u117 117),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R u121 Z2541 121),(R Z6532 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,(R Z7475 u44 44),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R (R Z7578 u28 28) u88 88),(R u1 Z10 1)⟩,⟨(R u96 (R u78 Z798 78) 96),Z5202,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1706,Z5978,Z1706,Z1706⟩,⟨Z2619,Z6576,Z2619,Z2619⟩⟩,⟨⟨(R Z268 u14 14),Z3829,(R Z7749 u28 28),(R Z268 u14 14)⟩,⟨(R u84 Z1012 84),Z5337,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1888,(R Z6126 u88 88),Z1888,Z1888⟩,⟨Z2826,Z6750,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z431 65),Z4326,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5502 u63 63) u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2058,Z6286,Z2058,Z2058⟩,⟨(R u57 Z3020 57),(R Z6990 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z598,(R Z4693 u117 117),Z598,Z598⟩,⟨(R u84 Z1429 84),Z5781,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6434 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3380,(R Z7261 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R (R Z7627 u44 44) u111 111),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z5229,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z6010,Z1744,Z1744⟩,⟨Z2657,(R Z6616 u44 44),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z310 7),Z3875,(R (R Z7766 u28 28) u111 111),(R u7 Z310 7)⟩,⟨Z1049,Z5392,Z1049,Z1049⟩,⟨Z1931,Z6164,Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),Z6817,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z482,Z4391,Z482,Z482⟩,⟨(R u121 Z1276 121),Z5559,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6326,Z2083,Z2083⟩,⟨Z3114,(R (R Z7031 u44 44) u111 111),Z3114,Z3114⟩⟩,⟨⟨(R Z651 u69 69),Z4778,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1464,Z5829,Z1464,Z1464⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6474,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3439,(R (R Z7287 u44 44) u111 111),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,Z7672,(R u65 Z63 65)⟩,⟨Z899,(R Z5288 u117 117),Z899,Z899⟩,⟨(R u100 Z1794 100),Z6044,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2693,Z6652,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z332 71),Z4042,(R Z7823 u44 44),(R u71 Z332 71)⟩,⟨Z1088,Z5409,Z1088,Z1088⟩,⟨Z1971,Z6198,Z1971,Z1971⟩,⟨(R Z2927 u88 88),(R Z6890 u88 88),(R Z2927 u88 88),(R Z2927 u88 88)⟩⟩,⟨⟨(R Z544 u107 107),Z4542,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1361,(R (R Z5580 u63 63) u127 127),Z1361,Z1361⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6360 u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R (R Z7134 u28 28) u111 111),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4821,Z705,Z705⟩,⟨(R (R Z1578 u32 32) u63 63),Z5850,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2502 u111 111),(R Z6508 u88 88),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3505,(R (R Z7392 u44 44) u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3793,(R (R Z7714 u44 44) u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z944 84),Z5310,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1858 100),Z6080,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u100 (R u84 Z2711 84) 100),(R (R Z6690 u44 44) u111 111),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u71 Z365 71),Z4258,(R (R Z7850 u44 44) u111 111),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6240,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6931,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z578,(R Z4635 u117 117),Z578,Z578⟩,⟨Z1385,(R Z5748 u117 117),Z1385,Z1385⟩,⟨(R u43 Z2207 43),Z6398,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3326,(R Z7223 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),(R Z4890 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R (R Z5867 u63 63) u127 127),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R Z2556 u117 117),(R Z6544 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3568,Z7506,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R Z7590 u28 28),(R u1 Z14 1)⟩,⟨(R u96 Z803 96),(R (R Z5207 u63 63) u127 127),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1729,(R Z5986 u88 88),Z1729,Z1729⟩,⟨Z2629,(R Z6586 u44 44),Z2629,Z2629⟩⟩,⟨⟨(R Z272 u14 14),Z3837,(R Z7753 u28 28),(R Z272 u14 14)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5368,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1897,Z6134,Z1897,Z1897⟩,⟨Z2837,(R Z6754 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z456,Z4346,Z456,Z456⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5508 u63 63) u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2064,Z6296,Z2064,Z2064⟩,⟨(R u57 Z3033 57),(R Z6996 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z618,(R Z4709 u117 117),Z618,Z618⟩,⟨(R u84 Z1434 84),Z5786,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2344 u111 111),Z6442,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3386,Z7271,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z7641 u88 88),Z35⟩,⟨Z859,Z5233,Z859,Z859⟩,⟨(R u100 Z1751 100),(R Z6018 u111 111),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2661,Z6624,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),Z3991,Z7777,(R u7 Z315 7)⟩,⟨(R Z1070 u69 69),(R (R Z5396 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6174,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2888,(R Z6846 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z486,Z4402,Z486,Z486⟩,⟨Z1282,(R (R Z5565 u63 63) u127 127),Z1282,Z1282⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6334 u44 44),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3120,(R Z7042 u88 88),Z3120,Z3120⟩⟩,⟨⟨(R u78 Z683 78),Z4782,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1490,Z5835,Z1490,Z1490⟩,⟨(R u43 Z2408 43),(R Z6482 u111 111),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3446,(R Z7304 u111 111),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R (R Z7682 u44 44) u111 111),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z5296,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1846 100),Z6052,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2698 100),(R Z6660 u44 44),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z336 7),Z4197,(R Z7829 u44 44),(R u7 Z336 7)⟩,⟨Z1108,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1108,Z1108⟩,⟨Z1975,Z6206,Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z548,Z4559,Z548,Z548⟩,⟨(R Z1365 u28 28),(R (R Z5585 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2166,Z6370,Z2166,Z2166⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7159 u44 44),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4825 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1584 96),Z5854,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2506,(R Z6516 u88 88),Z2506,Z2506⟩,⟨Z3521,(R (R Z7449 u28 28) u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3801,(R (R (R Z7727 u44 44) u88 88) u111 111),(R Z163 u36 36)⟩,⟨(R u84 Z950 84),Z5321,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1862 100),(R Z6092 u111 111),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6702 u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4283,Z387,Z387⟩,⟨(R u7 Z1146 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z6254 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),Z6957,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z582,(R Z4659 u117 117),Z582,Z582⟩,⟨Z1389,Z5762,Z1389,Z1389⟩,⟨(R u100 Z2282 100),(R Z6408 u88 88),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3339,(R Z7234 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z776,(R Z4894 u117 117),Z776,Z776⟩,⟨(R u1 Z1668 1),(R (R Z5872 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6552 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3579,(R Z7520 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R (R Z7594 u28 28) u111 111),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5215,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u36 36),Z5994,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2644,Z6594,Z2644,Z2644⟩⟩,⟨⟨(R u78 Z291 78),Z3859,(R Z7757 u28 28),(R u78 Z291 78)⟩,⟨Z1025,Z5375,Z1025,Z1025⟩,⟨(R Z1919 u69 69),Z6144,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2851 u63 63),(R Z6761 u111 111),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z469,Z4359,Z469,Z469⟩,⟨(R u57 Z1248 57),Z5540,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2070,Z6304,Z2070,Z2070⟩,⟨(R u121 Z3059 121),(R Z7000 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,(R (R (R Z4719 u63 63) u117 117) u127 127),Z625,Z625⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5818,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u126 Z2380 126),(R Z6450 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z7275 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R (R Z7649 u28 28) u111 111),(R u1 Z39 1)⟩,⟨Z884,(R (R Z5267 u63 63) u127 127),Z884,Z884⟩,⟨Z1755,Z6026,Z1755,Z1755⟩,⟨Z2665,Z6634,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),Z4010,(R (R Z7791 u44 44) u111 111),(R u71 Z320 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5400,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1953,Z6182,Z1953,Z1953⟩,⟨(R (R Z2904 u54 54) u64 64),Z6868,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4419 u63 63) u127 127),Z499,Z499⟩,⟨Z1322,(R (R Z5571 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u121 Z2115 121),Z6344,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3195 126),(R Z7071 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4795 u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1498 u94 94),(R Z5839 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6492,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3472,(R Z7345 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7687,(R u65 Z71 65)⟩,⟨Z910,Z5301,Z910,Z910⟩,⟨(R u100 Z1850 100),(R Z6060 u88 88),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2703,Z6672,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z340 7),Z4234,Z7836,(R u7 Z340 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5420,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u7 Z1984 7),Z6216,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z6898 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4574 u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1372,(R (R Z5737 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2183,Z6380,Z2183,Z2183⟩,⟨Z3317,(R Z7198 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4862,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1638 96),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2518 57),(R (R Z6524 u88 88) u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,Z7466,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3808,(R (R Z7738 u28 28) u111 111),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z998 84),Z5325,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1866 100),Z6102,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2809 126),Z6710,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4302,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R (R Z5487 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z6266,Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R Z6972 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z588,Z4674,Z588,Z588⟩,⟨Z1393,(R (R Z5767 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u100 Z2286 100),Z6416,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3355,(R (R Z7245 u88 88) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z4900 u63 63) u117 117) u127 127),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u65 Z1692 65),Z5960,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2593,(R (R Z6560 u28 28) u111 111),Z2593,Z2593⟩,⟨Z3609,Z7546,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7562 u44 44),(R u1 Z5 1)⟩,⟨(R u78 Z788 78),Z5197,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1701 65),Z5972,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z6570,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3825,(R (R Z7745 u28 28) u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1006 84),Z5334,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z6737 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4311 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1177 u88 88),(R (R Z5498 u63 63) u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2054,(R Z6280 u44 44),Z2054,Z2054⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6981,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z594,(R (R Z4689 u63 63) u127 127),Z594,Z594⟩,⟨(R u96 Z1426 96),Z5777,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2313,Z6428,Z2313,Z2313⟩,⟨Z3375,(R (R Z7254 u28 28) u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,Z7618,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5225,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1740 100),Z6004,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2652,Z6608,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R (R (R Z7763 u28 28) u44 44) u111 111),(R u7 Z304 7)⟩,⟨Z1044,(R (R Z5381 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1924,(R Z6158 u111 111),Z1924,Z1924⟩,⟨(R Z2874 u117 117),(R Z6808 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u78 Z479 78),Z4382,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1270 121),Z5548,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2075 100),Z6318,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7023 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4731 u63 63) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u30 Z1455 30),Z5826,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6466,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3428,(R Z7283 u44 44),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7667,(R u1 Z44 1)⟩,⟨(R u84 Z894 84),(R (R Z5276 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,Z6036,Z1765,Z1765⟩,⟨Z2677,Z6646,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),Z4027,(R Z7819 u44 44),(R u71 Z329 71)⟩,⟨(R u30 Z1081 30),Z5406,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1963,(R Z6192 u88 88),Z1963,Z1963⟩,⟨Z2921,Z6887,Z2921,Z2921⟩⟩,⟨⟨Z540,Z4534,Z540,Z540⟩,⟨(R Z1340 u94 94),(R (R Z5576 u63 63) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2131 u107 107),Z6354,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3202 126),(R Z7114 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4810,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1553,(R (R Z5846 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2498,(R Z6502 u88 88),Z2498,Z2498⟩,⟨Z3500,Z7377,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R (R Z7695 u28 28) u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R Z5307 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1855 100),Z6072,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6684,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4249 u63 63) u127 127),(R Z7844 u44 44),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5426,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z6228,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6919,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z575,(R (R Z4587 u63 63) u127 127),Z575,Z575⟩,⟨Z1378,Z5744,Z1378,Z1378⟩,⟨(R u43 Z2200 43),(R Z6392 u111 111),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3322,(R Z7211 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z739 71),Z4883,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),(R Z5864 u117 117),(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u121 Z2542 121),(R Z6536 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,(R Z7479 u44 44),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R Z7581 u88 88),(R u1 Z11 1)⟩,⟨(R u78 Z799 78),Z5203,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1712,Z5980,Z1712,Z1712⟩,⟨Z2620,Z6580,Z2620,Z2620⟩⟩,⟨⟨(R Z269 u14 14),Z3830,(R (R Z7750 u28 28) u44 44),(R Z269 u14 14)⟩,⟨(R u84 Z1016 84),Z5338,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1893,(R Z6128 u88 88),Z1893,Z1893⟩,⟨Z2828,Z6751,Z2828,Z2828⟩⟩,⟨⟨Z436,Z4330,Z436,Z436⟩,⟨(R Z1205 u20 20),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2059,Z6288,Z2059,Z2059⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6993 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z599,(R Z4694 u117 117),Z599,Z599⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5782 u63 63) u127 127),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6436 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,Z7267,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R Z7636 u88 88),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5230,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z6012,Z1746,Z1746⟩,⟨Z2658,(R Z6618 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z311 7),Z3881,(R (R Z7767 u28 28) u111 111),(R u7 Z311 7)⟩,⟨Z1051,(R Z5393 u117 117),Z1051,Z1051⟩,⟨Z1937,Z6166,Z1937,Z1937⟩,⟨Z2878,Z6823,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z483 78),Z4397,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1277 121),Z5560,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6328,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3117,(R Z7032 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u78 Z679 78),Z4779,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1484,(R (R Z5831 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u43 Z2402 43),Z6476,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3441,(R Z7289 u44 44),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R Z7674 u44 44),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),Z5290,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1797 100),Z6046,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2694,Z6654,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4045 u63 63) u127 127),(R Z7824 u111 111),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u30 Z1090 30),Z5410,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1972,Z6200,Z1972,Z1972⟩,⟨(R Z2928 u88 88),(R Z6891 u28 28),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R Z545 u107 107),Z4543,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1362 u28 28),(R Z5581 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6362 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7135 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4822 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1580 96),(R (R Z5851 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2503 u111 111),(R Z6510 u88 88),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3506,(R Z7407 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3795,(R Z7717 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5311 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1859 100),Z6082,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R (R Z6692 u44 44) u111 111),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u71 Z367 71),Z4271,(R Z7851 u44 44),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z6244,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),(R Z6942 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z579,Z4638,Z579,Z579⟩,⟨Z1386,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1386,Z1386⟩,⟨(R (R u43 Z2212 43) u44 44),Z6400,(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,⟨Z3328,(R Z7224 u111 111),Z3328,Z3328⟩⟩,⟨⟨(R Z754 u111 111),Z4891,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1659,(R (R Z5868 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2560,(R Z6546 u28 28),Z2560,Z2560⟩,⟨Z3569,(R Z7508 u44 44),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R Z7591 u28 28),(R u1 Z15 1)⟩,⟨(R u96 Z804 96),Z5208,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1730,(R Z5988 u88 88),Z1730,Z1730⟩,⟨Z2631,(R Z6588 u44 44),Z2631,Z2631⟩⟩,⟨⟨(R u78 Z287 78),Z3840,(R Z7754 u28 28),(R u78 Z287 78)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5369 u117 117),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1899,Z6136,Z1899,Z1899⟩,⟨Z2848,Z6757,Z2848,Z2848⟩⟩,⟨⟨(R Z461 u14 14),Z4350,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1235,Z5534,Z1235,Z1235⟩,⟨(R u100 Z2067 100),Z6298,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z6997 u28 28) u44 44),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4711 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1435 84),(R (R Z5787 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2345 u111 111),Z6444,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3388,Z7272,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R Z7645 u28 28),(R u1 Z36 1)⟩,⟨Z864,(R (R Z5234 u63 63) u127 127),Z864,Z864⟩,⟨(R u100 Z1752 100),(R Z6020 u111 111),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2662,Z6628,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),Z3994,(R Z7778 u44 44),(R u7 Z316 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5397,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6176,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2897,(R Z6847 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z490,(R Z4407 u117 117),Z490,Z490⟩,⟨Z1288,Z5566,Z1288,Z1288⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6338 u111 111),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3123,(R Z7043 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4783 u63 63) u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1495 u94 94),(R (R Z5836 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2425 u63 63),(R Z6484 u111 111),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3447,(R Z7322 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7683 u44 44),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),(R (R Z5297 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1847 100),Z6054,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u84 Z2699 84),(R Z6664 u111 111),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z337 7),Z4199,(R Z7831 u111 111),(R u7 Z337 7)⟩,⟨Z1109,Z5415,Z1109,Z1109⟩,⟨Z1976,Z6208,Z1976,Z1976⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z551,Z4566,Z551,Z551⟩,⟨(R Z1366 u28 28),(R (R Z5586 u63 63) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2171,Z6374,Z2171,Z2171⟩,⟨(R u126 Z3304 126),(R Z7178 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4853,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1585 96),(R (R Z5856 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2507,(R (R Z6518 u44 44) u88 88),Z2507,Z2507⟩,⟨Z3522,(R (R Z7450 u28 28) u111 111),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3803,(R (R Z7728 u44 44) u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z952 84),Z5322,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1863 100),Z6094,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6704 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4290,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5482,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z6256 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),(R Z6961 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z585,Z4666,Z585,Z585⟩,⟨Z1390,(R Z5764 u117 117),Z1390,Z1390⟩,⟨(R u100 Z2283 100),(R Z6410 u28 28),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3351,(R (R Z7238 u28 28) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4895,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u1 Z1669 1),Z5954,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2584 u58 58),(R (R Z6554 u28 28) u44 44),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3603,(R Z7524 u28 28),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R Z7595 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5216,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u36 36),Z5996,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2645,Z6596,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z293 78),Z3860,(R (R Z7759 u28 28) u44 44),(R u78 Z293 78)⟩,⟨Z1027,Z5376,Z1027,Z1027⟩,⟨(R (R Z1920 u69 69) u117 117),Z6148,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2857,Z6763,Z2857,Z2857⟩⟩,⟨⟨(R u78 Z472 78),Z4362,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1250 57),(R (R Z5541 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2071,(R Z6306 u88 88),Z2071,Z2071⟩,⟨(R (R Z3069 u107 107) u127 127),Z7009,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u78 Z626 78),Z4721,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u96 Z1439 96),Z5820,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u126 Z2382 126),(R Z6452 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,Z7277,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7650 u28 28),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z5271,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,Z6028,Z1756,Z1756⟩,⟨Z2666,Z6636,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z321 71),Z4011,Z7797,(R u71 Z321 71)⟩,⟨Z1076,Z5401,Z1076,Z1076⟩,⟨Z1954,Z6184,Z1954,Z1954⟩,⟨Z2907,(R (R Z6878 u44 44) u111 111),Z2907,Z2907⟩⟩,⟨⟨(R u43 Z503 43),Z4514,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1328,Z5572,Z1328,Z1328⟩,⟨(R u121 Z2117 121),Z6346,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R Z7072 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u78 Z693 78),Z4796,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5840,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6494 u28 28) u88 88),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3475,(R Z7356 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z87,Z3763,(R (R Z7690 u28 28) u88 88),Z87⟩,⟨Z915,(R (R Z5302 u63 63) u127 127),Z915,Z915⟩,⟨(R u100 Z1851 100),(R Z6062 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2704 100),(R Z6674 u44 44),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4238 u117 117),(R (R Z7837 u44 44) u111 111),(R u7 Z341 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5421,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u7 Z1986 7),(R Z6218 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6899,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4578,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1373,Z5738,Z1373,Z1373⟩,⟨Z2185,Z6382,Z2185,Z2185⟩,⟨Z3318,(R Z7199 u111 111),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4865,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1639 96),Z5860,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u57 Z2524 57),(R Z6526 u88 88),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3546,Z7467,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3818,(R Z7739 u28 28),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z999 84),(R (R Z5326 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1867 100),Z6104,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u126 Z2812 126),Z6712,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4303,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R Z5493 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6268,Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z6975,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z589,(R Z4678 u117 117),Z589,Z589⟩,⟨(R u96 Z1421 96),Z5771,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u100 Z2288 100),Z6418,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3357,(R Z7246 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z783 u32 32),Z4901,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1694 65),Z5962,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z6562 u28 28),Z2602,Z2602⟩,⟨Z3610,(R Z7548 u44 44),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R Z7568 u28 28),(R u1 Z6 1)⟩,⟨(R u78 Z795 78),Z5198,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u65 Z1703 65),Z5974,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2612,Z6572,Z2612,Z2612⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3826,(R Z7746 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),Z5335,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,Z6120,Z1879,Z1879⟩,⟨(R Z2821 u117 117),(R Z6738 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4313,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,(R Z5499 u117 117),Z1198,Z1198⟩,⟨(R Z2055 u36 36),(R Z6282 u111 111),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6986 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z596,(R (R Z4690 u63 63) u127 127),Z596,Z596⟩,⟨(R u96 Z1427 96),(R (R Z5778 u63 63) u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6430,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,(R Z7255 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R Z7619 u44 44),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z5227,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1741 100),Z6006,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2655,Z6612,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R (R Z7764 u28 28) u44 44),(R u7 Z306 7)⟩,⟨Z1046,Z5390,Z1046,Z1046⟩,⟨Z1925,(R Z6160 u111 111),Z1925,Z1925⟩,⟨(R (R Z2875 u117 117) u127 127),Z6811,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z480,Z4383,Z480,Z480⟩,⟨(R u121 Z1271 121),Z5549,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2076,Z6322,Z2076,Z2076⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7025,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4770,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1458,(R (R Z5827 u63 63) u127 127),Z1458,Z1458⟩,⟨(R u126 Z2391 126),Z6468,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3433,(R Z7284 u111 111),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7668,(R u1 Z45 1)⟩,⟨Z895,Z5285,Z895,Z895⟩,⟨(R Z1788 u36 36),Z6040,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6648,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z330 71),Z4030,(R Z7820 u111 111),(R u71 Z330 71)⟩,⟨Z1082,(R (R Z5407 u63 63) u127 127),Z1082,Z1082⟩,⟨Z1966,(R Z6194 u28 28),Z1966,Z1966⟩,⟨Z2925,Z6888,Z2925,Z2925⟩⟩,⟨⟨(R Z541 u107 107),(R Z4538 u117 117),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1341,(R Z5577 u117 117),Z1341,Z1341⟩,⟨Z2136,Z6356,Z2136,Z2136⟩,⟨(R u126 Z3204 126),(R (R Z7124 u44 44) u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4815,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1574 u32 32),(R Z5847 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2499,(R Z6504 u88 88),Z2499,Z2499⟩,⟨Z3501,Z7378,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R (R Z7696 u28 28) u88 88),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),(R Z5308 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1856 100),Z6074,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2709 100),Z6686,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4250 u63 63) u127 127),(R Z7845 u44 44),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z5427 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z6232,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6925,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z576,Z4627,Z576,Z576⟩,⟨Z1379,Z5745,Z1379,Z1379⟩,⟨(R u43 Z2204 43),Z6394,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3323,(R Z7217 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4888 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u121 Z2547 121),(R Z6538 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R Z7491 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7588 u28 28),(R u1 Z12 1)⟩,⟨(R u96 (R u78 Z800 78) 96),Z5205,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1718,Z5982,Z1718,Z1718⟩,⟨Z2623,Z6582,Z2623,Z2623⟩⟩,⟨⟨Z270,Z3833,(R (R Z7751 u28 28) u111 111),Z270⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5339 u63 63) u127 127),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1894,(R Z6130 u28 28),Z1894,Z1894⟩,⟨Z2829,Z6752,Z2829,Z2829⟩⟩,⟨⟨Z440,Z4331,Z440,Z440⟩,⟨(R Z1206 u32 32),Z5506,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2061 100),Z6292,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3022 57),(R Z6994 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z612,(R (R Z4706 u63 63) u127 127),Z612,Z612⟩,⟨(R u96 Z1432 96),(R Z5784 u117 117),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2339,(R Z6438 u111 111),Z2339,Z2339⟩,⟨Z3384,(R Z7269 u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R Z7637 u88 88),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z5231 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1749 100),(R Z6014 u44 44),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2659,(R Z6620 u111 111),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z313 7),Z3982,(R Z7768 u28 28),(R u7 Z313 7)⟩,⟨Z1054,Z5394,Z1054,Z1054⟩,⟨(R (R Z1945 u46 46) u54 54),Z6168,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2884,(R (R Z6844 u28 28) u44 44),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z484 78),Z4398,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1279 121),(R Z5562 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z6330,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3118,(R Z7033 u44 44),Z3118,Z3118⟩⟩,⟨⟨(R u78 Z680 78),(R Z4780 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1485,(R Z5832 u117 117),Z1485,Z1485⟩,⟨Z2405,(R Z6478 u44 44),Z2405,Z2405⟩,⟨Z3443,(R Z7290 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,Z7676,(R u65 Z65 65)⟩,⟨(R u84 Z902 84),(R (R Z5291 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),Z6048,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u100 Z2695 100),Z6656,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z334,(R (R Z4046 u63 63) u127 127),Z7826,Z334⟩,⟨(R u30 Z1093 30),(R (R Z5411 u63 63) u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1973,Z6202,Z1973,Z1973⟩,⟨(R Z2929 u88 88),Z6892,(R Z2929 u88 88),(R Z2929 u88 88)⟩⟩,⟨⟨Z546,(R (R Z4549 u63 63) u127 127),Z546,Z546⟩,⟨(R Z1363 u28 28),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6364 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3301 126),Z7152,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4823,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1581 96),(R (R Z5852 u63 63) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2504 u111 111),(R Z6512 u88 88),(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3517,(R Z7413 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R (R Z7719 u44 44) u88 88),Z141⟩,⟨(R u84 Z947 84),(R (R Z5312 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1860 100),Z6084,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2735,(R Z6694 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z369 71),Z4274,(R Z7852 u111 111),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z5467,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z6248,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z6953,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z580,(R (R Z4646 u63 63) u127 127),Z580,Z580⟩,⟨Z1387,Z5750,Z1387,Z1387⟩,⟨(R (R u43 Z2213 43) u44 44),Z6404,(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,⟨Z3335,Z7231,Z3335,Z3335⟩⟩,⟨⟨Z758,Z4892,Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6548 u28 28),Z2576,Z2576⟩,⟨Z3572,Z7510,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R Z7592 u28 28),(R u1 Z16 1)⟩,⟨Z811,Z5212,Z811,Z811⟩,⟨Z1731,(R Z5990 u28 28),Z1731,Z1731⟩,⟨Z2632,(R Z6590 u111 111),Z2632,Z2632⟩⟩,⟨⟨(R u78 Z288 78),Z3854,(R (R Z7755 u28 28) u44 44),(R u78 Z288 78)⟩,⟨(R (R u84 Z1022 84) u88 88),Z5370,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z1902,Z6138,Z1902,Z1902⟩,⟨(R Z2849 u63 63),Z6759,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4354 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1239 57),Z5535,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2068 100),Z6300,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z3046 121),(R (R Z6998 u28 28) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4714 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1436,(R (R Z5788 u63 63) u127 127),Z1436,Z1436⟩,⟨Z2346,Z6446,Z2346,Z2346⟩,⟨Z3390,Z7273,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R Z7647 u28 28),(R u1 Z37 1)⟩,⟨Z873,(R Z5264 u117 117),Z873,Z873⟩,⟨(R u100 Z1753 100),Z6022,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2663,Z6630,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),Z3995,(R Z7783 u44 44),(R u7 Z317 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5398,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,⟨(R (R Z2899 u54 54) u64 64),Z6861,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4417 u63 63) u127 127),Z493,Z493⟩,⟨(R u30 Z1305 30),Z5567,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6340 u111 111),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7046,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4793,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1496 u94 94),(R (R Z5837 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,Z6486,Z2454,Z2454⟩,⟨Z3469,(R Z7339 u44 44),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R Z7684 u44 44),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5298,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1848 100),Z6056,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u84 Z2701 84),Z6666,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z338 7),Z4214,(R Z7833 u44 44),(R u7 Z338 7)⟩,⟨Z1112,(R (R Z5416 u63 63) u127 127),Z1112,Z1112⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6896,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z557,Z4567,Z557,Z557⟩,⟨Z1369,(R (R Z5716 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2175,Z6376,Z2175,Z2175⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7191 u88 88),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4857,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z5857 u117 117),Z1591,Z1591⟩,⟨(R u57 Z2509 57),(R (R Z6520 u44 44) u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7451 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3805,(R (R Z7729 u44 44) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z958,(R Z5323 u117 117),Z958,Z958⟩,⟨(R u100 Z1864 100),Z6096,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6706 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4291,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5483,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6260,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),Z6964,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z586,(R (R Z4670 u63 63) u127 127),Z586,Z586⟩,⟨Z1391,Z5765,Z1391,Z1391⟩,⟨Z2284,(R Z6412 u28 28),Z2284,Z2284⟩,⟨Z3352,(R Z7241 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4897 u63 63) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1672 1),Z5956,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6556 u28 28) u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3606,(R Z7526 u28 28),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),Z5220,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1736 u36 36),Z5998,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2646,Z6598,Z2646,Z2646⟩⟩,⟨⟨(R Z296 u69 69),Z3861,(R (R Z7760 u28 28) u111 111),(R Z296 u69 69)⟩,⟨Z1032,(R Z5378 u117 117),Z1032,Z1032⟩,⟨(R (R Z1921 u69 69) u117 117),Z6150,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2858,(R Z6782 u88 88),Z2858,Z2858⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4365 u63 63) u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1251 57),Z5544,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2072,(R Z6308 u88 88),Z2072,Z2072⟩,⟨Z3071,Z7016,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4725 u63 63) u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1440 84),(R (R Z5822 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6456 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3422,Z7278,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z7651 u28 28),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z5273 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,Z6030,Z1757,Z1757⟩,⟨Z2667,(R Z6638 u44 44),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),Z4019,Z7803,(R u71 Z322 71)⟩,⟨Z1077,(R (R Z5402 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1956,Z6186,Z1956,Z1956⟩,⟨Z2910,Z6884,Z2910,Z2910⟩⟩,⟨⟨(R u43 Z512 43),Z4523,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R Z1336 u94 94),(R Z5573 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2119 121),Z6348,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),(R Z7078 u44 44),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z696 78),Z4797,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5841,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6496 u28 28) u88 88),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3489,(R (R Z7358 u28 28) u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R (R Z7692 u28 28) u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z5304,Z917,Z917⟩,⟨(R u100 Z1852 100),(R Z6064 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u84 Z2705 84),(R Z6676 u44 44),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4239 u117 117),(R Z7838 u44 44),(R u7 Z342 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5423,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u7 Z1987 7),(R Z6222 u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6900,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4582,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1375,Z5740,Z1375,Z1375⟩,⟨Z2186,Z6384,Z2186,Z2186⟩,⟨Z3319,(R Z7205 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4867 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1642 96),(R (R Z5861 u63 63) u127 127),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 Z2525 57),(R Z6528 u88 88),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3547,Z7468,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3821,(R Z7742 u28 28),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1000 84),Z5329,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1868 100),Z6110,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 Z2813 126),Z6713,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4306,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5494,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2050,Z6272,Z2050,Z2050⟩,⟨(R u121 Z2964 121),Z6976,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z591,(R Z4679 u117 117),Z591,Z591⟩,⟨(R u84 Z1422 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2291 u107 107),Z6420,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3359,(R Z7249 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4902 u63 63) u127 127),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1695 65),Z5964,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2607,(R Z6564 u28 28),Z2607,Z2607⟩,⟨Z3611,(R Z7553 u44 44),Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38973 ok38973)
