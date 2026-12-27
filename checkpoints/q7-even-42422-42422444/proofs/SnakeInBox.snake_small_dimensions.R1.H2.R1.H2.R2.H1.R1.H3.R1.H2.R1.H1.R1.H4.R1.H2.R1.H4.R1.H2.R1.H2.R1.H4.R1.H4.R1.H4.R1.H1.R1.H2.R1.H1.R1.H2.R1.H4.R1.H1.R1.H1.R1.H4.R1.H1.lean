import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s28949 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263642062906) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 1035926877187637300) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921925) (lf 1103472078054785036) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 7969930296323065118788) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 139647305891960) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 8634112154473037873206) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933445) (lf 1103489672254357546) (lf 5704933445) (lf 5704933445)) (lf 3244303)) (node (node (lf 1204243) (lf 1080949679992766492) (lf 1204243) (lf 1204243)) (node (lf 4228309043) (lf 1008911876358930496) (lf 4228309043) (lf 4228309043)) (node (lf 15101321431) (lf 7969786148149640167432) (lf 15101321431) (lf 15101321431)) (lf 3162443)) (node (node (lf 1286173) (lf 1035922479141126188) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 131949449314388) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 972865486348337184) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 837755301926486044))) (node (node (node (lf 1138823) (lf 105561169854471) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 7896044233139708969014) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062962225558880396) (lf 1103496267847827476) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023543)) (node (node (lf 7527046280383705464964) (lf 810733701544968220) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 864793391090106426) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881991) (lf 134704670638142) (lf 122610110881991) (lf 122610110881991)) (lf 3293473)) (node (node (lf 10537312403) (lf 8855473069064303984668) (lf 10537312403) (lf 10537312403)) (node (lf 8120705079) (lf 9371999937318829768768) (lf 8120705079) (lf 8120705079)) (node (lf 53332690018337) (lf 8560262102494514708488) (lf 53332690018337) (lf 53332690018337)) (lf 3375461)) (node (node (lf 2214846491) (lf 8855256909476329340980) (lf 2214846491) (lf 2214846491)) (node (lf 6912925767) (lf 8634112177562782056544) (lf 6912925767) (lf 6912925767)) (node (lf 1925227) (lf 891803990382592038) (lf 1925227) (lf 1925227)) (lf 85769960259595))) (node (node (node (lf 2483134469) (lf 131950724382804) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 9371810780636921724982) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1103473178908606496) (lf 13893198023) (lf 13893198023)) (lf 1144050110474928310)) (node (node (lf 1695889) (lf 9371765730346996776988) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 9371954898024021098554) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348821) (lf 1103496271471706186) (lf 53332287348821) (lf 53332287348821)) (lf 3178801)) (node (node (lf 12282224791) (lf 6863008545114027376684) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 1035940071327170636) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 666609718046916620) (lf 6778806339) (lf 6778806339)) (lf 3260783)) (node (node (lf 1318945) (lf 8486367063997741006900) (lf 1318945) (lf 1318945)) (node (lf 7047094343) (lf 1144042956669141092) (lf 7047094343) (lf 7047094343)) (node (lf 16175177933) (lf 8560172049193664806954) (lf 16175177933) (lf 16175177933)) (lf 819754091852234763))) (node (node (node (lf 319495) (lf 1080987064931844192) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 8486466144289054965814) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 1103496268921569316) (lf 123709085556881) (lf 123709085556881)) (lf 3260675)) (node (node (lf 3288473609) (lf 8633941003393546321948) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 9371864829330008408128) (lf 12550856883) (lf 12550856883)) (node (lf 14899822746) (lf 7305586267904576503816) (lf 14899822746) (lf 14899822746)) (lf 3522875)) (node (node (lf 118757994446996) (lf 864785694508711980) (lf 118757994446996) (lf 118757994446996)) (node (lf 12953452704) (lf 1053965465221333076) (lf 12953452704) (lf 12953452704)) (node (lf 61029942616135) (lf 891795194289569814) (lf 61029942616135) (lf 61029942616135)) (lf 3424633)) (node (node (lf 12953329809) (lf 1080962874132299828) (lf 12953329809) (lf 12953329809)) (node (lf 12101532535097922191368) (lf 1103472077786349576) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 110621361574202983892762670) (lf 107759522054206) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 98964099989515)))) (node (node (node (node (lf 155659) (lf 105562445086784) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 1144013269855141940) (lf 12148056197) (lf 12148056197)) (node (lf 5167947789) (lf 1103489670241091596) (lf 5167947789) (lf 5167947789)) (node (lf 2023669) (lf 7969930297422576746566) (lf 2023669) (lf 2023669))) (node (node (lf 42334217805837) (lf 774704903452196892) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 1053942376416755766) (lf 3288719403) (lf 3288719403)) (node (lf 5973385237) (lf 1103509463463952426) (lf 5973385237) (lf 5973385237)) (lf 3162391)) (node (node (lf 10403094675) (lf 963856090218020892) (lf 10403094675) (lf 10403094675)) (node (lf 3691307031) (lf 1008911877701107776) (lf 3691307031) (lf 3691307031)) (node (lf 123710025162959) (lf 972852292208803848) (lf 123710025162959) (lf 123710025162959)) (lf 3342667)) (node (node (lf 18143888187405) (lf 1053936878858616876) (lf 18143888187405) (lf 18143888187405)) (node (lf 5704884293) (lf 117655798054998) (lf 5704884293) (lf 5704884293)) (node (lf 62129454243941) (lf 8560262115688654241824) (lf 62129454243941) (lf 62129454243941)) (lf 85771235786780))) (node (node (node (lf 1335435) (lf 1144019867529101376) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 8633913996089433210934) (lf 11879637129) (lf 11879637129)) (node (lf 5436465223) (lf 1103472078725873686) (lf 5436465223) (lf 5436465223)) (lf 8121147447)) (node (node (lf 385041) (lf 810733702887145500) (lf 385041) (lf 385041)) (node (lf 62126769446929) (lf 963872580610719802) (lf 62126769446929) (lf 62126769446929)) (node (lf 122609976631495) (lf 1103492972534120516) (lf 122609976631495) (lf 122609976631495)) (lf 3211559)) (node (node (lf 12147990677) (lf 1053928082765594652) (lf 12147990677) (lf 12147990677)) (node (lf 1531963) (lf 112156897607756) (lf 1531963) (lf 1531963)) (node (lf 123710025179345) (lf 6051198665889813790732) (lf 123710025179345) (lf 123710025179345)) (lf 3506533)) (node (node (lf 2080595991) (lf 837768492375031860) (lf 2080595991) (lf 2080595991)) (node (lf 127008023044291) (lf 8855491120846208843872) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 8560262118987189125158) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 819749699509993516))) (node (node (node (lf 10000343173) (lf 139647037456468) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 8633995060882726027318) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223439) (lf 1103490771094913056) (lf 6510223439) (lf 6510223439)) (lf 1999084)) (node (node (lf 1302663) (lf 837755299309240348) (lf 1302663) (lf 1302663)) (node (lf 16174817457) (lf 1035930176930496570) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769431) (lf 1103509466014089296) (lf 66526963769431) (lf 66526963769431)) (lf 3309873)) (node (node (lf 10805764245) (lf 819749698234925100) (lf 10805764245) (lf 10805764245)) (node (lf 69823216705591) (lf 1035940072535146572) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 7969759128750899150860) (lf 15504007363) (lf 15504007363)) (lf 3375473)) (node (node (lf 10625756967207516225552) (lf 9371810779537410097204) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7047012361) (lf 8855491124144743727206) (lf 7047012361) (lf 7047012361)) (node (lf 62129856929895) (lf 972874282441359408) (lf 62129856929895) (lf 62129856929895)) (lf 98965375320116))) (node (node (node (lf 1368199) (lf 123154631426144) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 9371909859828724056118) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322190992) (lf 134701181157412) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3482023)) (node (node (lf 5436219409) (lf 918820091528314908) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1035933474257272896) (lf 12550824083) (lf 12550824083)) (node (lf 794701) (lf 738665109840494600) (lf 794701) (lf 794701)) (lf 3350935)) (node (node (lf 1269787) (lf 8265060173910305767468) (lf 1269787) (lf 1269787)) (node (lf 12953452704) (lf 126450683117652) (lf 12953452704) (lf 12953452704)) (node (lf 108203214782563847118798918) (lf 7305793441184017317910) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847)) (node (node (lf 2617548835) (lf 963869283015376948) (lf 2617548835) (lf 2617548835)) (node (lf 12175202411205714526218) (lf 134699301715976) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454063665) (lf 972888576092618814) (lf 62129454063665) (lf 62129454063665)) (lf 864791188308672523)))) (node (node (node (node (lf 548883) (lf 1008911876090232843) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 9371981916323250487348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 1103500665357533196) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 8560262138778398425162) (lf 2023651) (lf 2023651))) (node (node (lf 95118293082253) (lf 774704905868115996) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 1144014369366933558) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 1103492971191943216) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 14161207443) (lf 8855446047466539712540) (lf 14161207443) (lf 14161207443)) (node (lf 100617260679318) (lf 1080969471202197568) (lf 100617260679318) (lf 100617260679318)) (node (lf 140202833862815) (lf 7674728314962298044424) (lf 140202833862815) (lf 140202833862815)) (lf 3359063)) (node (node (lf 86322065875085) (lf 7084369478396991160372) (lf 86322065875085) (lf 86322065875085)) (node (lf 13691822274) (lf 1053959968602800214) (lf 13691822274) (lf 13691822274)) (node (lf 7584161895) (lf 7969759141945038684196) (lf 7584161895) (lf 7584161895)) (lf 1008892087766876188))) (node (node (node (lf 1597603) (lf 123154362794068) (lf 1597603) (lf 1597603)) (node (lf 15637815461) (lf 864791189650931766) (lf 15637815461) (lf 15637815461)) (node (lf 6375989323) (lf 1103489670912180246) (lf 6375989323) (lf 6375989323)) (lf 7986798679)) (node (node (lf 385055) (lf 7527091322972686172188) (lf 385055) (lf 385055)) (node (lf 11216124835161333678096) (lf 1053944574500307002) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804653068439) (lf 1103509465208782916) (lf 135804653068439) (lf 135804653068439)) (lf 3326247)) (node (node (lf 1237015) (lf 6715425585324827770924) (lf 1237015) (lf 1237015)) (node (lf 1414164371814563866) (lf 112158239785036) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123709958062288) (lf 666609714825691148) (lf 123709958062288) (lf 123709958062288)) (lf 3424615)) (node (node (lf 6375596055) (lf 8633913994989921583156) (lf 6375596055) (lf 6375596055)) (node (lf 1035945575395639430) (lf 9372026976508780085344) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 129758144512202) (lf 7969786166841337839658) (lf 129758144512202) (lf 129758144512202)) (lf 94567060373548))) (node (node (node (lf 11074117765) (lf 117657073287254) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 1008906378532257846) (lf 129205167038635) (lf 129205167038635)) (node (lf 7583965261) (lf 1103509462792863776) (lf 7583965261) (lf 7583965261)) (lf 1720444884563640382)) (node (node (lf 1695903) (lf 837755300651417628) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 1080966173204283450) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 134704670818392) (lf 8120901717) (lf 8120901717)) (lf 3178809)) (node (node (lf 14563942551) (lf 837764096744439852) (lf 14563942551) (lf 14563942551)) (node (lf 96114251527134608588390430) (lf 1008923970718318676) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 55531981545509) (lf 8560172032700990390284) (lf 55531981545509) (lf 55531981545509)) (lf 3482023)) (node (node (lf 12953329823) (lf 8486421107193269551156) (lf 12953329823) (lf 12953329823)) (node (lf 7047159877) (lf 1080992561483350122) (lf 7047159877) (lf 7047159877)) (node (lf 69826572574767) (lf 7969930285327948841008) (lf 69826572574767) (lf 69826572574767)) (lf 1008905281906409524))) (node (node (node (lf 1122437) (lf 9329115236) (lf 1122437) (lf 1122437)) (node (lf 97318390292645) (lf 8855446061760190873654) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1103489671985922086) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 14026940557) (lf 8633995046589074866204) (lf 14026940557) (lf 14026940557)) (node (lf 3557072917) (lf 1144019866924777536) (lf 3557072917) (lf 3557072917)) (node (lf 630813) (lf 747672309095251976) (lf 630813) (lf 630813)) (lf 3211591)) (node (node (lf 10671595675) (lf 1008900880974118956) (lf 10671595675) (lf 10671595675)) (node (lf 5033746499) (lf 139646433263700) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 8560262110191096102934) (lf 128108608643271) (lf 128108608643271)) (lf 3408255)) (node (node (lf 11476967587) (lf 963869284357554228) (lf 11476967587) (lf 11476967587)) (node (lf 129206509478091) (lf 1103496267042521096) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792259289136) (lf 114356591919166) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 100062269456395)))) (node (node (node (node (lf 1138821) (lf 1035933476472012864) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 1080962874669400116) (lf 12282355879) (lf 12282355879)) (node (lf 130305886822541) (lf 1103472078591655956) (lf 130305886822541) (lf 130305886822541)) (lf 1859763)) (node (node (lf 112710479093893) (lf 7084360458003596869660) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 8265006138411358617658) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 1103509463866605616) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 1220629) (lf 1080949679992897564) (lf 1220629) (lf 1220629)) (node (lf 135252212498582) (lf 1035933475465379904) (lf 135252212498582) (lf 135252212498582)) (node (lf 17114587343) (lf 7969885227341442498568) (lf 17114587343) (lf 17114587343)) (lf 3162463)) (node (node (lf 87971467575436) (lf 8264961099116549947444) (lf 87971467575436) (lf 87971467575436)) (node (lf 112163408068740) (lf 1053965465221365856) (lf 112163408068740) (lf 112163408068740)) (node (lf 8121032805) (lf 7674728330355460833316) (lf 8121032805) (lf 8121032805)) (lf 1053928083772227612))) (node (node (node (lf 1409359877) (lf 126450682986507) (lf 1409359877) (lf 1409359877)) (node (lf 127555161342116) (lf 8486367065097252634678) (lf 127555161342116) (lf 127555161342116)) (node (lf 7449862223) (lf 1103509462121775126) (lf 7449862223) (lf 7449862223)) (lf 17114783927)) (node (node (lf 1187979) (lf 819740900799725596) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 963872582892437562) (lf 16174686383) (lf 16174686383)) (node (lf 9076770979996205891734) (lf 1103500669249847366) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391789)) (node (node (lf 10256777044239291965446) (lf 810742497637990444) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550815898) (lf 8634085144969901506636) (lf 12550815898) (lf 12550815898)) (node (lf 123709555343520) (lf 7674512144379207122956) (lf 123709555343520) (lf 123709555343520)) (lf 3441003)) (node (node (lf 14966595743) (lf 864790090139303988) (lf 14966595743) (lf 14966595743)) (node (lf 5973270597) (lf 126451891093604) (lf 5973270597) (lf 5973270597)) (node (lf 129207784521898) (lf 972870983906476074) (lf 129207784521898) (lf 129207784521898)) (lf 94567329103916))) (node (node (node (lf 13221798021) (lf 1035951068658057312) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1080963973643927606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 134701180764196) (lf 123709085573325) (lf 123709085573325)) (lf 17114775774)) (node (node (lf 1140957193) (lf 7896071240443822080028) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 918839883811356736) (lf 12282405043) (lf 12282405043)) (node (lf 14966939803) (lf 5460866824533992112136) (lf 14966939803) (lf 14966939803)) (lf 3359035)) (node (node (lf 14563844233) (lf 7896071249239915102252) (lf 14563844233) (lf 14563844233)) (node (lf 4362592289) (lf 117655797940308) (lf 4362592289) (lf 4362592289)) (node (lf 13134550210374361710628) (lf 8560262109091584475156) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424627)) (node (node (lf 12953329821) (lf 1008905279020630068) (lf 12953329821) (lf 12953329821)) (node (lf 5973352457) (lf 1103458883646619656) (lf 5973352457) (lf 5973352457)) (node (lf 69826438291535) (lf 891820483057057854) (lf 69826438291535) (lf 69826438291535)) (lf 1053941277911760948))) (node (node (node (lf 221195) (lf 126453166309478) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 1053942375477182518) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1103500667102363686) (lf 14430134419) (lf 14430134419)) (lf 3195149)) (node (node (lf 11879587985) (lf 1008892084881096732) (lf 11879587985) (lf 11879587985)) (node (lf 134152566751380) (lf 8634040102376557953088) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825364418591) (lf 765686707604766728) (lf 69825364418591) (lf 69825364418591)) (lf 3342663)) (node (node (lf 102815008776339) (lf 1144008871808499756) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235326147) (lf 1144040757645852756) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 8560262112390119358490) (lf 135805189808295) (lf 135805189808295)) (lf 3539327)) (node (node (lf 1351717) (lf 8634085131775761973300) (lf 1351717) (lf 1351717)) (node (lf 129206509461699) (lf 134699302109192) (lf 129206509461699) (lf 129206509461699)) (node (lf 132506990739664) (lf 7674737355146901635140) (lf 132506990739664) (lf 132506990739664)) (lf 864793392096739386))))) (node (node (node (node (node (lf 155653) (lf 102263910498362) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 1053941275965554740) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 1103473177566429196) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 8560226106682844512324) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 6715389547731715719196) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 1035927977907241014) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933397) (lf 1103490771766001706) (lf 5704933397) (lf 5704933397)) (lf 3260687)) (node (node (lf 1543675923) (lf 85769960718364) (lf 1543675923) (lf 1543675923)) (node (lf 3691405335) (lf 8486511185782886891584) (lf 3691405335) (lf 3691405335)) (node (lf 15101321423) (lf 882780298319216648) (lf 15101321423) (lf 15101321423)) (lf 3195211)) (node (node (lf 18143888236557) (lf 94566053871660) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1144046255204073556) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185733798) (lf 1044923081460006944) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 864776899422322716))) (node (node (node (lf 1204359) (lf 105562176946240) (lf 1204359) (lf 1204359)) (node (lf 11879637157) (lf 8264979114614571089974) (lf 11879637157) (lf 11879637157)) (node (lf 1062963875027648652) (lf 1103500665894404116) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523817079)) (node (node (lf 7527046286980976582794) (lf 8486313007608072929308) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 918836584202731578) (lf 1450033) (lf 1450033)) (node (lf 135804653084887) (lf 134705744511038) (lf 135804653084887) (lf 135804653084887)) (lf 3195173)) (node (node (lf 12147925139) (lf 1035913684256079900) (lf 12147925139) (lf 12147925139)) (node (lf 8120705077) (lf 1080969471739166784) (lf 8120705077) (lf 8120705077)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (lf 3391845)) (node (node (lf 2214846487) (lf 819754096281436212) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 8855473106447699329120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 7305793449980110340134) (lf 61030076604459) (lf 61030076604459)) (lf 85771236081692))) (node (node (node (lf 2483200005) (lf 9060679764) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 918834385179476022) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1103478676466827296) (lf 14966972619) (lf 14966972619)) (lf 8121032793)) (node (node (lf 1302667) (lf 7084387479601361141788) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 102262635266106) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973401685) (lf 1103500669518282826) (lf 5973401685) (lf 5973401685)) (lf 3211569)) (node (node (lf 14429708439) (lf 7084369473998944649260) (lf 14429708439) (lf 14429708439)) (node (lf 69823350956091) (lf 1053954470105088076) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806307) (lf 738667308863750156) (lf 6778806307) (lf 6778806307)) (lf 3285391)) (node (node (lf 53328528777233) (lf 8633941016587685855284) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436399625) (lf 131949449314404) (lf 5436399625) (lf 5436399625)) (node (lf 16175177901) (lf 7674737340853250474026) (lf 16175177901) (lf 16175177901)) (lf 864790093561856052))) (node (node (node (lf 581639) (lf 123153356161031) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 8634040096878999814198) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 1103500666968145956) (lf 132505178579089) (lf 132505178579089)) (lf 3293443)) (node (node (lf 5435957257) (lf 8855301932278463594524) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 963875879145603136) (lf 12282388643) (lf 12282388643)) (node (lf 14094516378) (lf 7674521149379438624776) (lf 14094516378) (lf 14094516378)) (lf 3162431)) (node (node (lf 118757323341960) (lf 9371810775139363586092) (lf 118757323341960) (lf 118757323341960)) (node (lf 1581232) (lf 1080987063388209236) (lf 1581232) (lf 1581232)) (node (lf 61029942616103) (lf 972859988790198294) (lf 61029942616103) (lf 61029942616103)) (lf 3449251)) (node (node (lf 15100813457) (lf 98964100251700) (lf 15100813457) (lf 15100813457)) (node (lf 12101532535098593296392) (lf 1103473177297993736) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1974385) (lf 972886377069330494) (lf 1974385) (lf 1974385)) (lf 98965375615028)))) (node (node (node (node (lf 286731) (lf 963875882433953856) (lf 286731) (lf 286731)) (node (lf 810742502000967812) (lf 8634112153373526245428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082885) (lf 1103490769752735756) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 8560226107782356140102) (lf 2007267) (lf 2007267))) (node (node (lf 80999653353768227677749252) (lf 8264916049926136627228) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 9371999931821271629878) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 134701986070576) (lf 48933972254741) (lf 48933972254741)) (lf 3211543)) (node (node (lf 14161191059) (lf 1008892085149630492) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 9371954901322555981888) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862871) (lf 1044909887320473608) (lf 140202833862871) (lf 140202833862871)) (lf 3342673)) (node (node (lf 1946329101) (lf 1080958476622889004) (lf 1946329101) (lf 1946329101)) (node (lf 6778626117) (lf 8634112172065223917654) (lf 6778626117) (lf 6778626117)) (node (lf 66527500755045) (lf 972865487824945184) (lf 66527500755045) (lf 66527500755045)) (lf 1008892084880637959))) (node (node (node (lf 1597579) (lf 112159514853452) (lf 1597579) (lf 1597579)) (node (lf 15637815463) (lf 837769594302578742) (lf 15637815463) (lf 15637815463)) (node (lf 6376005711) (lf 1103473178237517846) (lf 6376005711) (lf 6376005711)) (lf 8523800679)) (node (node (lf 647185) (lf 9371756723147742019612) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 1008908577555513402) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118211661586583) (lf 1103496271069052996) (lf 118211661586583) (lf 118211661586583)) (lf 3227943)) (node (node (lf 12147925125) (lf 9371999917527620468764) (lf 12147925125) (lf 12147925125)) (node (lf 34638576050203) (lf 1035940071327039564) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 6124985642184786214924) (lf 123710025179297) (lf 123710025179297)) (lf 3539301)) (node (node (lf 4228112411) (lf 8264979113515059462196) (lf 4228112411) (lf 4228112411)) (node (lf 127008023109831) (lf 1053965466160939104) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 972868786359828518) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 864785690750451719))) (node (node (node (lf 11074084997) (lf 139647305891924) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664867) (lf 918834387595395126) (lf 96218878664867) (lf 96218878664867)) (node (lf 7583965263) (lf 1103496268653133856) (lf 7583965263) (lf 7583965263)) (lf 2089087)) (node (node (lf 1433735) (lf 8486340029205837201436) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 9371981919621785370682) (lf 16174686353) (lf 16174686353)) (node (lf 8120901719) (lf 134704133947472) (lf 8120901719) (lf 8120901719)) (lf 3375413)) (node (node (lf 10134659209) (lf 9371765739143089799212) (lf 10134659209) (lf 10134659209)) (node (lf 69823216705583) (lf 1053954471044661324) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007331) (lf 792710504392294412) (lf 15504007331) (lf 15504007331)) (lf 3408241)) (node (node (lf 10625756967207516209168) (lf 918833285667848244) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5973352517) (lf 1053968764695822438) (lf 5973352517) (lf 5973352517)) (node (lf 69826572574827) (lf 1044931877553029168) (lf 69826572574827) (lf 69826572574827)) (lf 963869285364187188))) (node (node (node (lf 1630343) (lf 1144037459715145824) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458404) (lf 1008906378800791606) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080978823360118928) (lf 1103475378334548006) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3383707)) (node (node (lf 9731940489) (lf 8265060165114212745244) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 1053947873035190336) (lf 1482805) (lf 1482805)) (node (lf 794653) (lf 7231862342004387381256) (lf 794653) (lf 794653)) (lf 3522881)) (node (node (lf 10404098780955983101962) (lf 918828888695078956) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1597507) (lf 128649974808660) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 7674728322658879438870) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479)) (node (node (lf 2885984291) (lf 8486466143189543338036) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 1103489669972656136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662138960) (lf 1044946171204288574) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 100064618512438)))) (node (node (node (node (lf 548899) (lf 1008911878976176192) (lf 548899) (lf 548899)) (node (lf 10847144912193109417990) (lf 8855491096656953032756) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323589) (lf 1103503963892465676) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 8560262142076933308496) (lf 2023635) (lf 2023635))) (node (node (lf 112710479126669) (lf 9371720694350722990108) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 7527136375461634375738) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721043) (lf 1103496269726875696) (lf 52232775721043) (lf 52232775721043)) (lf 3326231)) (node (node (lf 12013756563) (lf 1008892086491807772) (lf 12013756563) (lf 12013756563)) (node (lf 135252212596902) (lf 105561170149440) (lf 135252212596902) (lf 135252212596902)) (node (lf 14967038159) (lf 7969876220142187741192) (lf 14967038159) (lf 14967038159)) (lf 3408215)) (node (node (lf 88521223348365) (lf 7527091336166825705524) (lf 88521223348365) (lf 88521223348365)) (node (lf 112163408068740) (lf 1080981566367072342) (lf 112163408068740) (lf 112163408068740)) (node (lf 8121032807) (lf 792723698531827748) (lf 8121032807) (lf 8121032807)) (lf 85770967482396))) (node (node (node (lf 7158066364012550996100) (lf 123154631229524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 7896071254737473241142) (lf 15637717129) (lf 15637717129)) (node (lf 7449731147) (lf 1103490770423824406) (lf 7449731147) (lf 7449731147)) (lf 7986667575)) (node (node (lf 647199) (lf 819740899725983772) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 1080966172667183162) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571270) (lf 134703328641092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162411)) (node (node (lf 10256632915856606773254) (lf 810742496564248620) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414162721943142426) (lf 1144026463994544204) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709958062240) (lf 7231790286609372577804) (lf 123709958062240) (lf 123709958062240)) (lf 3457383)) (node (node (lf 6375858207) (lf 8855274923874838855732) (lf 6375858207) (lf 6375858207)) (node (lf 1035945575865442438) (lf 1144037459111116896) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 129758144512170) (lf 882798990016888874) (lf 129758144512170) (lf 129758144512170)) (lf 94567328809004))) (node (node (node (lf 13221601413) (lf 1144031961552699403) (lf 13221601413) (lf 13221601413)) (node (lf 129205167055019) (lf 100062269702198) (lf 129205167055019) (lf 129205167055019)) (node (lf 7584096337) (lf 134700912721952) (lf 7584096337) (lf 7584096337)) (lf 1720444884563509310)) (node (node (lf 1695919) (lf 9371783744745506291740) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 1144016568390189114) (lf 3691421747) (lf 3691421747)) (node (lf 8120967257) (lf 1103509466953613406) (lf 8120967257) (lf 8120967257)) (lf 3227961)) (node (node (lf 14563860617) (lf 9371783753541599313964) (lf 14563860617) (lf 14563860617)) (node (lf 96114251522628260181950494) (lf 117654455763028) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731139018789) (lf 7969903243938975268876) (lf 57731139018789) (lf 57731139018789)) (lf 3539313)) (node (node (lf 15100813471) (lf 8633995059783214399540) (lf 15100813471) (lf 15100813471)) (node (lf 5973254153) (lf 9372026982006338224234) (lf 5973254153) (lf 5973254153)) (node (lf 69826438324327) (lf 8560262124484747264048) (lf 69826438324327) (lf 69826438324327)) (lf 98965107015732))) (node (node (node (lf 1187977) (lf 1053968763756265483) (lf 1187977) (lf 1187977)) (node (lf 97318390292621) (lf 1008906380142968886) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 1103490771497566246) (lf 5839167571) (lf 5839167571)) (lf 3260681)) (node (node (lf 10805715081) (lf 8855355975473992138780) (lf 10805715081) (lf 10805715081)) (node (lf 1387137825643986964) (lf 8265105220901695832128) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 102814874558611) (lf 94564711563308) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 1053968763756265556) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 972859990266806294) (lf 135805324288199) (lf 135805324288199)) (lf 3441023)) (node (node (lf 11476983971) (lf 9371909858729212428340) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 1103500665089097736) (lf 13758980291) (lf 13758980291)) (node (lf 132507057856721) (lf 1044953867785797694) (lf 132507057856721) (lf 132507057856721)) (lf 100064618807350)))) (node (node (node (node (lf 1204357) (lf 1035933474257109003) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 9372026952319524274228) (lf 15503581351) (lf 15503581351)) (node (lf 1062963875027697860) (lf 1103478675661520916) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1728691)) (node (node (lf 112711552966797) (lf 7527082315773431414812) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 864793389747929146) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151174) (lf 134701986463792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211553)) (node (node (lf 46732801122323) (lf 85769960849436) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107986125593821334) (lf 9371981922920320254016) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9371954918370892693662) (lf 8560181037701221892104) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3277151)) (node (node (lf 86321998758028) (lf 819754094939258932) (lf 86321998758028) (lf 86321998758028)) (node (lf 13691822212) (lf 1080987063388242016) (lf 13691822212) (lf 13691822212)) (node (lf 8121098345) (lf 7674737337554715590692) (lf 8121098345) (lf 8121098345)) (lf 1053928084040663068))) (node (node (node (lf 2483101701) (lf 126453166162004) (lf 2483101701) (lf 2483101701)) (node (lf 127554490237064) (lf 8633941017687197483062) (lf 127554490237064) (lf 127554490237064)) (node (lf 14027448523) (lf 1103489671180615706) (lf 14027448523) (lf 14027448523)) (lf 16577781975)) (node (node (lf 1187975) (lf 8633895967397272535068) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 9371909862027747311674) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061472918) (lf 1103503967784779846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440941)) (node (node (lf 84023517546408279781031942) (lf 8633886968994110799916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550750362) (lf 8855446073854818779212) (lf 12550750362) (lf 12550750362)) (node (lf 1859683) (lf 7969660049559096819724) (lf 1859683) (lf 1859683)) (lf 3457387)) (node (node (lf 10671579287) (lf 7896071253637961613364) (lf 10671579287) (lf 10671579287)) (node (lf 7047012421) (lf 1144040757645852772) (lf 7047012421) (lf 7047012421)) (node (lf 16175177963) (lf 1044928579018145834) (lf 16175177963) (lf 16175177963)) (lf 1144008872681259052))) (node (node (node (lf 7231862348606289805445) (lf 1035951066443415563) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913991695816810634) (lf 100063611879478) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132505178595533) (lf 1103489671851704356) (lf 132505178595533) (lf 132505178595533)) (lf 2089182)) (node (node (lf 2214731789) (lf 8265006121918684200988) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 8486421113790339317824) (lf 12550840499) (lf 12550840499)) (node (lf 14161633435) (lf 630578718783406088) (lf 14161633435) (lf 14161633435)) (lf 3391803)) (node (node (lf 14563942537) (lf 8265006130714777223212) (lf 14563942537) (lf 14563942537)) (node (lf 35738356162593) (lf 1144031961552699476) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 747680005676646422) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3252619)) (node (node (lf 15100813469) (lf 98962758074420) (lf 15100813469) (lf 15100813469)) (node (lf 7047094281) (lf 1103463281693196296) (lf 7047094281) (lf 7047094281)) (node (lf 110620845065368920025317422) (lf 936856480001851454) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1053941275965161483))) (node (node (node (lf 352267) (lf 1144040757645852683) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 1080963973644058678) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 1103509463195516966) (lf 1728707) (lf 1728707)) (lf 3244301)) (node (node (lf 14027071633) (lf 85768618541084) (lf 14027071633) (lf 14027071633)) (node (lf 1098977826827436180) (lf 8855401031261475225664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12913288357932668928030) (lf 7305676339897124077576) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3408201)) (node (node (lf 12550660251) (lf 963864886311043116) (lf 12550660251) (lf 12550660251)) (node (lf 13624729795) (lf 1080992560946430036) (lf 13624729795) (lf 13624729795)) (node (lf 1108013067185963206) (lf 7305703374689027883040) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 774704907143184412)) (node (node (lf 55528894341157) (lf 8855446060660679245876) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772246211) (lf 1103463281961631756) (lf 15772246211) (lf 15772246211)) (node (lf 132506990739632) (lf 7969885260326791331908) (lf 132506990739632) (lf 132506990739632)) (lf 102263910203450))))) (node (node (node (node (node (lf 286725) (lf 918839886160166976) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 1080962874132430900) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 1103478675124649996) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 8560262135479863541828) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 6862963500321660567580) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 9371981917422762115126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 1103496269324222506) (lf 46734814781461) (lf 46734814781461)) (lf 3293455)) (node (node (lf 1812127763) (lf 1144000075715477532) (lf 1812127763) (lf 1812127763)) (node (lf 4228309031) (lf 8634085138372831739968) (lf 4228309031) (lf 4228309031)) (node (lf 17114603743) (lf 891787497708175368) (lf 17114603743) (lf 17114603743)) (lf 3244363)) (node (node (lf 15944730714125) (lf 8855473077860397006892) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 139646433427540) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 882793495277371424) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 918820095219302428))) (node (node (node (lf 1597575) (lf 105561169854475) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 837769592960401462) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 1103509461987557396) (lf 1695823) (lf 1695823)) (lf 8121147495)) (node (node (lf 139275) (lf 8633886960198017777692) (lf 139275) (lf 139275)) (node (lf 62126769446957) (lf 918836586618650682) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881943) (lf 16442572862) (lf 122610110881943) (lf 122610110881943)) (lf 3309861)) (node (node (lf 99516339626131) (lf 9371981903129110954012) (lf 99516339626131) (lf 99516339626131)) (node (lf 171528109342772) (lf 1144019866925072448) (lf 171528109342772) (lf 171528109342772)) (node (lf 6510223393) (lf 5682263784414951669772) (lf 6510223393) (lf 6510223393)) (lf 3424613)) (node (node (lf 4228128799) (lf 9371765743541136310324) (lf 4228128799) (lf 4228128799)) (node (lf 118211393151171) (lf 1035951067651424352) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630363545429098570) (lf 7674728331454972461094) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1144000076588236828))) (node (node (node (lf 4630814725) (lf 8053751819) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 8265060179407863906358) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 134700912328736) (lf 14966972615) (lf 14966972615)) (lf 1693419988264484952)) (node (node (lf 1433739) (lf 837755298235498524) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 1144016568390025274) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 1103509465611436106) (lf 66526426882133) (lf 66526426882133)) (lf 3244337)) (node (node (lf 14429905047) (lf 819749695819005996) (lf 14429905047) (lf 14429905047)) (node (lf 69823350956087) (lf 112158239916108) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 7969732107153134878732) (lf 7181492323) (lf 7181492323)) (lf 3309935)) (node (node (lf 10625612834976808796176) (lf 8855301945472603127860) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7047159879) (lf 1144046255204073572) (lf 7047159879) (lf 7047159879)) (node (lf 15906480301) (lf 8560262121186212380714) (lf 15906480301) (lf 15906480301)) (lf 864790088797028363))) (node (node (node (lf 1122439) (lf 123154362990688) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 8855401025763917086774) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 1103503965503078436) (lf 132506252353681) (lf 132506252353681)) (lf 3318163)) (node (node (lf 3288604689) (lf 864776898415689756) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 1008911876090396736) (lf 12282388627) (lf 12282388627)) (node (lf 122059885199514) (lf 693629113566707720) (lf 122059885199514) (lf 122059885199514)) (lf 3277119)) (node (node (lf 118757994446984) (lf 918828887621337132) (lf 118757994446984) (lf 118757994446984)) (node (lf 1581216) (lf 123153356161108) (lf 1581216) (lf 1581216)) (node (lf 57731273252903) (lf 1044917583901868054) (lf 57731273252903) (lf 57731273252903)) (lf 3473785)) (node (node (lf 15101075617) (lf 1144013269855010868) (lf 15101075617) (lf 15101075617)) (node (lf 12101532535098593280008) (lf 1103475376321282056) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 62129856913457) (lf 1044943972181000254) (lf 62129856913457) (lf 62129856913457)) (lf 1144013270459334708)))) (node (node (node (node (lf 548875) (lf 963875882702389312) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 8855473082258443518004) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 1103492968776024076) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007251) (lf 8560262136579375169606) (lf 2007251) (lf 2007251))) (node (node (lf 81000833945388945089052676) (lf 8486276978811053899804) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 1080963974181027894) (lf 4228259887) (lf 4228259887)) (node (lf 5704818709) (lf 1103489672657010736) (lf 5704818709) (lf 5704818709)) (lf 3227927)) (node (node (lf 10403111059) (lf 8486511165991677591580) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 1035933474257403968) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162911) (lf 74774173171720) (lf 123710025162911) (lf 123710025162911)) (lf 3391829)) (node (node (lf 88521223397525) (lf 1144008871808794668) (lf 88521223397525) (lf 88521223397525)) (node (lf 6778691653) (lf 1035945570093285462) (lf 6778691653) (lf 6778691653)) (node (lf 7047274597) (lf 1044923081863004192) (lf 7047274597) (lf 7047274597)) (lf 1008892087498440732))) (node (node (node (lf 1335443) (lf 1035940071326973963) (lf 1335443) (lf 1335443)) (node (lf 15637733513) (lf 9371783759039157452854) (lf 15637733513) (lf 15637733513)) (node (lf 7449747535) (lf 1103478675795738646) (lf 7449747535) (lf 7449747535)) (lf 8523800663)) (node (node (lf 253963) (lf 6863008536317934354460) (lf 253963) (lf 253963)) (node (lf 11216124835161333678124) (lf 102261292957754) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 135804653068487) (lf 1103500669115629636) (lf 135804653068487) (lf 135804653068487)) (lf 3260711)) (node (node (lf 99516339626117) (lf 1080949680529866780) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814629418) (lf 1053954470104957004) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025113761) (lf 6272559594774731063308) (lf 123710025113761) (lf 123710025113761)) (lf 3359079)) (node (node (lf 6375596059) (lf 837768493448773684) (lf 6375596059) (lf 6375596059)) (node (lf 963883583311200390) (lf 9371999954911015813216) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130307900334283) (lf 1044926380397887526) (lf 130307900334283) (lf 130307900334283)) (lf 864785695515344940))) (node (node (node (lf 13221568645) (lf 1008923973335646294) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 9371864823832450269238) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 1103500666699710496) (lf 62128917192783) (lf 62128917192783)) (lf 69826438225983)) (node (node (lf 1695879) (lf 8633913981795782049820) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 8855491099955487916090) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288981) (lf 1103503968992739416) (lf 6510288981) (lf 6510288981)) (lf 3391797)) (node (node (lf 14563860629) (lf 7084387488397454164012) (lf 14563860629) (lf 14563860629)) (node (lf 96111964126363120197550110) (lf 1080976068808933452) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 7969786150348663422988) (lf 15772442819) (lf 15772442819)) (lf 3441009)) (node (node (lf 10805829789) (lf 8265060178308352278580) (lf 10805829789) (lf 10805829789)) (node (lf 7047094341) (lf 1080990362460094566) (lf 7047094341) (lf 7047094341)) (node (lf 69826572574823) (lf 882802291370393648) (lf 69826572574823) (lf 69826572574823)) (lf 963869285632622644))) (node (node (node (lf 1122313) (lf 126450683117579) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 8486511180285328752694) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080987069898670224) (lf 1103478676869480486) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3178761)) (node (node (lf 10805715085) (lf 918820092602056732) (lf 10805715085) (lf 10805715085)) (node (lf 3557187621) (lf 1080969471202066496) (lf 3557187621) (lf 3557187621)) (node (lf 696397) (lf 7305649318299359805448) (lf 696397) (lf 696397)) (lf 3547567)) (node (node (lf 10404224882845061103626) (lf 8633995055385167888428) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4765294659) (lf 131948912345172) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 7674737329858134196246) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359103)) (node (node (lf 2886000675) (lf 8634040095779488186420) (lf 2886000675) (lf 2886000675)) (node (lf 12175328513094792527882) (lf 1103490769484300296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792662138928) (lf 972891874627551294) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 100064886947894)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176782400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1053941276905127988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 1103509461450686476) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 1044953868188581976) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 6715425576528734748700) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 864793388674187322) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 1103500667773452336) (lf 52232775721031) (lf 52232775721031)) (lf 3195163)) (node (node (lf 14161240211) (lf 9371954881531346681884) (lf 14161240211) (lf 14161240211)) (node (lf 135252212596886) (lf 1144019866924908608) (lf 135252212596886) (lf 135252212596886)) (node (lf 17114587351) (lf 8560172030501967134728) (lf 17114587351) (lf 17114587351)) (lf 3424599)) (node (node (lf 720662262378037388) (lf 819754093865517108) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112163408068740) (lf 1144031961552978006) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642341) (lf 7969786163542802956324) (lf 66528037642341) (lf 66528037642341)) (lf 85771235917852))) (node (node (node (lf 1089541) (lf 9060515924) (lf 1089541) (lf 1089541)) (node (lf 15637815433) (lf 8265006136212335362102) (lf 15637815433) (lf 15637815433)) (node (lf 6375989319) (lf 1103496267982045206) (lf 6375989319) (lf 6375989319)) (lf 17114783975)) (node (node (lf 647215) (lf 7896026204447548293148) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 102262635135034) (lf 106114751783085) (lf 106114751783085)) (node (lf 8191327264458147414166) (lf 1103492972668338246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195179)) (node (node (lf 10256777031044682629126) (lf 7896017206044386557996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 102816351084699) (lf 963882478497087564) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709957996704) (lf 7305577262904345001996) (lf 123709957996704) (lf 123709957996704)) (lf 3359083)) (node (node (lf 10805829787) (lf 837768494790950964) (lf 10805829787) (lf 10805829787)) (node (lf 8486466157489704943750) (lf 1053968763756265572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 129758144315562) (lf 891806189405847594) (lf 129758144315562) (lf 129758144315562)) (lf 1035922481624170540))) (node (node (node (lf 11074183301) (lf 123154362826848) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022243) (lf 1035927976699134006) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965201) (lf 1103473179177041956) (lf 7583965201) (lf 7583965201)) (lf 17114775774)) (node (node (lf 7600842271574581133446) (lf 7527136358968959959068) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 918839882737614912) (lf 3959857203) (lf 3959857203)) (node (lf 15101272279) (lf 134705073471582) (lf 15101272279) (lf 15101272279)) (lf 3277113)) (node (node (lf 10805747849) (lf 7527136367765052981292) (lf 10805747849) (lf 10805747849)) (node (lf 1581121) (lf 1053959967663112276) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339076) (lf 8560226075896518934540) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359091)) (node (node (lf 123708011454623) (lf 918833288083767348) (lf 123708011454623) (lf 123708011454623)) (node (lf 7046995977) (lf 1144042956669255786) (lf 7046995977) (lf 7046995977)) (node (lf 61030076833871) (lf 972874283917967408) (lf 61030076833871) (lf 61030076833871)) (lf 98962757812235))) (node (node (node (lf 1138699) (lf 1080990361923141643) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 9371954895824997842998) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761491) (lf 1103492970520854566) (lf 1761491) (lf 1761491)) (lf 3293449)) (node (node (lf 11879456905) (lf 918820093944234012) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 963875880085143616) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 7305658325498614562824) (lf 69825498701911) (lf 69825498701911)) (lf 3260743)) (node (node (lf 10537361555) (lf 1035922479140995116) (lf 10537361555) (lf 10537361555)) (node (lf 13624713411) (lf 1080990361923141716) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 972862187813453850) (lf 128108608413863) (lf 128108608413863)) (lf 3473791)) (node (node (lf 12013887651) (lf 1008905279289163828) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 1103503963624030216) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507057660081) (lf 118754638495806) (lf 132507057660081) (lf 132507057660081)) (lf 100063611633675)))) (node (node (node (node (lf 1335429) (lf 1053947874981527616) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 1144013269855305780) (lf 15503646887) (lf 15503646887)) (node (lf 936861435992506508) (lf 1103489670777962516) (lf 936861435992506508) (lf 936861435992506508)) (lf 1108019663920054450)) (node (node (lf 6346382602072256233604) (lf 810733700471226396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 8486367067296275890234) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151126) (lf 134703328297022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244321)) (node (node (lf 46732801187861) (lf 1144000075715608604) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362526773) (lf 8855491103254022799424) (lf 4362526773) (lf 4362526773)) (node (lf 1843297) (lf 7969930263337716285448) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 87971467526284) (lf 8486322028001467220020) (lf 87971467526284) (lf 87971467526284)) (node (lf 1630279) (lf 123153356193888) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 7969885242734605287460) (lf 16175145191) (lf 16175145191)) (lf 1080949681804935196))) (node (node (node (lf 4630585349) (lf 128651921014868) (lf 4630585349) (lf 4630585349)) (node (lf 127555161342088) (lf 8855301946572114755638) (lf 127555161342088) (lf 127555161342088)) (node (lf 14027448519) (lf 1103509462390210586) (lf 14027448519) (lf 14027448519)) (lf 16577781943)) (node (node (lf 1302673) (lf 8855256896282189807644) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 1008908577824047162) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 1103509465343000646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457325)) (node (node (lf 12282159251) (lf 8855247897879028072492) (lf 12282159251) (lf 12282159251)) (node (lf 102816283967642) (lf 1008918474770874444) (lf 102816283967642) (lf 102816283967642)) (node (lf 6913040483) (lf 8191020978444014092300) (lf 6913040483) (lf 6913040483)) (lf 3539307)) (node (node (lf 14966579355) (lf 8265006135112823734324) (lf 14966579355) (lf 14966579355)) (node (lf 4765294601) (lf 1080992560946430052) (lf 4765294601) (lf 4765294601)) (node (lf 15906726093) (lf 93465870843946) (lf 15906726093) (lf 15906726093)) (lf 819754091852234759))) (node (node (node (lf 73735) (lf 1035951068926492768) (lf 73735) (lf 73735)) (node (lf 8633913990596238000266) (lf 1144014369366638646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353743) (lf 1103490771363348516) (lf 132506252353743) (lf 132506252353743)) (lf 3187075)) (node (node (lf 3288473613) (lf 864776897073512476) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 8633995066380284166208) (lf 12148170915) (lf 12148170915)) (node (lf 14899888330) (lf 675614715057192968) (lf 14899888330) (lf 14899888330)) (lf 3440955)) (node (node (lf 87970997764232) (lf 864785693166534700) (lf 87970997764232) (lf 87970997764232)) (node (lf 4362477601) (lf 123152013983828) (lf 4362477601) (lf 4362477601)) (node (lf 1603338648727093284) (lf 8560036930209727168534) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3375481)) (node (node (lf 106113677893777) (lf 1035926877187506228) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047159817) (lf 1103464381204840456) (lf 7047159817) (lf 7047159817)) (node (lf 110621361578709332567638062) (lf 972885277557686334) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 1080962875944468532))) (node (node (node (lf 614411) (lf 128652189565034) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 100063612010550) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728659) (lf 134701315375142) (lf 1728659) (lf 1728659)) (lf 3162383)) (node (node (lf 14027202705) (lf 1035913683047972892) (lf 14027202705) (lf 14027202705)) (node (lf 134152566636692) (lf 963875881427320896) (lf 134152566636692) (lf 134152566636692)) (node (lf 105785658228184424395685918) (lf 7674611221371986198536) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457353)) (node (node (lf 12550627475) (lf 1008900881242652716) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 128650914381908) (lf 14161600707) (lf 14161600707)) (node (lf 1108013067185963174) (lf 7969786161343779700768) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 819740903148535836)) (node (node (lf 10773132750418740527108) (lf 1008905280631341108) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634004080183119200394) (lf 1103464381473275916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506990543024) (lf 8560181070686570725444) (lf 132506990543024) (lf 132506990543024)) (lf 1008908580441292858))))) (node (node (node (node (node (lf 548869) (lf 105562176651328) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 98964100382772) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 134699570151436) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 1044942873072304196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1155085) (lf 7527046286976412385308) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8855491097756464660534) (lf 1433647) (lf 1433647)) (node (lf 5973385285) (lf 1103500667370799146) (lf 5973385285) (lf 5973385285)) (lf 3326223)) (node (node (lf 10134659219) (lf 8265105201110486532124) (lf 10134659219) (lf 10134659219)) (node (lf 4228309015) (lf 8855446067257749012544) (lf 4228309015) (lf 4228309015)) (node (lf 15101321375) (lf 909801896486092808) (lf 15101321375) (lf 15101321375)) (lf 3260747)) (node (node (lf 1946378261) (lf 1035922480349102124) (lf 1946378261) (lf 1946378261)) (node (lf 1613893) (lf 1008923972329013334) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 8560226086891635212320) (lf 1908841) (lf 1908841)) (lf 85770967351324))) (node (node (node (lf 1204363) (lf 105562445381696) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 8486340043499488362550) (lf 15637733541) (lf 15637733541)) (node (lf 5436465227) (lf 134700107415572) (lf 5436465227) (lf 5436465227)) (lf 8121147479)) (node (node (lf 253969) (lf 8855247889082935050268) (lf 253969) (lf 253969)) (node (lf 62125695672337) (lf 9371864826031473524794) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 1103490773510832196) (lf 119311441649815) (lf 119311441649815)) (lf 3162407)) (node (node (lf 10537312389) (lf 8855491083462813499420) (lf 10537312389) (lf 10537312389)) (node (lf 171531867521078) (lf 1008918473160163404) (lf 171531867521078) (lf 171531867521078)) (node (lf 53332287299617) (lf 5903624713299868942348) (lf 53332287299617) (lf 53332287299617)) (lf 3457381)) (node (node (lf 6375612447) (lf 7084387492795500675124) (lf 6375612447) (lf 6375612447)) (node (lf 127007486173379) (lf 9371981940512506298464) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545429098538) (lf 7674737338654227218470) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 810742500255236140))) (node (node (node (lf 9463472261) (lf 9329115220) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 918834386253217846) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1103489671583268896) (lf 1712209) (lf 1712209)) (lf 2007277)) (node (node (lf 1695883) (lf 8264979100320919928860) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 8855473085556978401338) (lf 12953460881) (lf 12953460881)) (node (lf 6510288983) (lf 1103500669920936016) (lf 6510288983) (lf 6510288983)) (lf 3260721)) (node (node (lf 7896026205551422750854) (lf 819749696892747820) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956063) (lf 8855473095452583051340) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772475619) (lf 765688906628022284) (lf 15772475619) (lf 15772475619)) (lf 3342703)) (node (node (lf 10625756950164884652048) (lf 864790092555223092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973270537) (lf 139646433427556) (lf 5973270537) (lf 5973270537)) (node (lf 1080994218401956012) (lf 891809487940730928) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 98965106884660))) (node (node (node (lf 1237127) (lf 123153356161035) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 963870383869182006) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670284) (lf 1103509463061299236) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3350935)) (node (node (lf 5436088337) (lf 9371810766343270563868) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 105559827841088) (lf 12550824099) (lf 12550824099)) (node (lf 794709) (lf 7305604282303086018568) (lf 794709) (lf 794709)) (lf 3309887)) (node (node (lf 118757994430600) (lf 7896125292435443646508) (lf 118757994430600) (lf 118757994430600)) (node (lf 12953452704) (lf 1144037459110920276) (lf 12953452704) (lf 12953452704)) (node (lf 61029808136231) (lf 82470754566166) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 8265006124671624773776) (lf 8265105214304626065460) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663051) (lf 1103478674856214536) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 108859033698366) (lf 62129856716849) (lf 62129856716849)) (lf 864791193073483830)))) (node (node (node (node (lf 286739) (lf 1008911878707740736) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 1035926878395613236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 1103496267310956556) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 1044943972583931974) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017446539126980612) (lf 8855211860285916020764) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 9372026953419035902006) (lf 7449485359) (lf 7449485359)) (node (lf 12544182333624451366932) (lf 1103490772168654896) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3277079)) (node (node (lf 12013723795) (lf 8634085118581622439964) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 1053947873035321408) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862863) (lf 7305793433487435923464) (lf 140202833862863) (lf 140202833862863)) (lf 3490133)) (node (node (lf 88521223397517) (lf 6863008549512073887796) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 9371981935014948159574) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 765702100767555620) (lf 66528037642343) (lf 66528037642343)) (lf 1008892084880637963))) (node (node (node (lf 1597587) (lf 112159515148364) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 7527136373262611120182) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 134700241240086) (lf 5302214727) (lf 5302214727)) (lf 8523800631)) (node (node (lf 385035) (lf 7084369465202851627036) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 1035930175722389562) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 1103503967650562116) (lf 122609976533143) (lf 122609976533143)) (lf 3309863)) (node (node (lf 810733704834072708) (lf 1144000075715772444) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629402) (lf 1080976068271833164) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622460577) (lf 6493920523659648335884) (lf 123709622460577) (lf 123709622460577)) (lf 3408231)) (node (node (lf 4228112407) (lf 8486340042399976734772) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 1080987063925211232) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307900137643) (lf 792726997066711082) (lf 130307900137643) (lf 130307900137643)) (lf 864785695783780396))) (node (node (node (lf 10000375941) (lf 117656804851798) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 963870381587464246) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223437) (lf 1103503965234642976) (lf 6510223437) (lf 6510223437)) (lf 1720444884563640414)) (node (node (lf 1433759) (lf 8855274910680699322396) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 1053944575440011322) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 1103509466550960216) (lf 66526963769429) (lf 66526963769429)) (lf 3473717)) (node (node (lf 10805764233) (lf 837764094328520748) (lf 10805764233) (lf 10805764233)) (node (lf 96114251527134608856891438) (lf 1144026463994839116) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15772442787) (lf 882782497342472204) (lf 15772442787) (lf 15772442787)) (lf 3457393)) (node (node (lf 106113677910173) (lf 918833286741590068) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436383241) (lf 1144040757646000230) (lf 5436383241) (lf 5436383241)) (node (lf 69826572574799) (lf 7969885249331675054128) (lf 69826572574799) (lf 69826572574799)) (lf 1008905281637974068))) (node (node (node (lf 1188959098322862084) (lf 131950724382820) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351106279510409228) (lf 8634085132875273601078) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080987069898653840) (lf 134701314981926) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3211529)) (node (node (lf 11879456909) (lf 8486421093999130017820) (lf 11879456909) (lf 11879456909)) (node (lf 3557187605) (lf 105561170018368) (lf 3557187605) (lf 3557187605)) (node (lf 696349) (lf 7674584199774221926408) (lf 696349) (lf 696349)) (lf 3162439)) (node (node (lf 102815008792731) (lf 918828890037256236) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 8053882964) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118569510) (lf 8560226081394077073430) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3383707)) (node (node (lf 11208532131) (lf 8855401024664405458996) (lf 11208532131) (lf 11208532131)) (node (lf 13893214411) (lf 1103492968507588616) (lf 13893214411) (lf 13893214411)) (node (lf 1657386792661942320) (lf 1044949469739221054) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1008906381149601846)))) (node (node (node (node (lf 1106053) (lf 105562445217856) (lf 1106053) (lf 1106053)) (node (lf 12282290339) (lf 9371999930721760002100) (lf 12282290339) (lf 12282290339)) (node (lf 130306155323533) (lf 134699570544652) (lf 130306155323533) (lf 130306155323533)) (lf 1859795)) (node (node (lf 95118293049477) (lf 6862999529118679597084) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 7896071256936496496698) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 1103503966308384816) (lf 52232775720983) (lf 52232775720983)) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 1035913683048103964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 8634112159970596012096) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967038111) (lf 7674737322161552801800) (lf 14967038111) (lf 14967038111)) (lf 3490135)) (node (node (lf 87971467575444) (lf 7896026217641687826484) (lf 87971467575444) (lf 87971467575444)) (node (lf 13222035588) (lf 1035951066443448416) (lf 13222035588) (lf 13222035588)) (node (lf 7584161893) (lf 7305793448880598712356) (lf 7584161893) (lf 7584161893)) (lf 1035913683047514123))) (node (node (node (lf 872488965) (lf 9328951380) (lf 872488965) (lf 872488965)) (node (lf 96768164659336) (lf 864791190724673590) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 1103500666028621846) (lf 7449731143) (lf 7449731143)) (lf 17114783959)) (node (node (lf 81605370723245044590002182) (lf 8264961085922410414108) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 1144016568389894202) (lf 12953460911) (lf 12953460911)) (node (lf 9076798002144061571222) (lf 1103496271203270726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309867)) (node (node (lf 10256777044238822162438) (lf 8264952087519248678956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550815914) (lf 1008918473428697164) (lf 12550815914) (lf 12550815914)) (node (lf 1013431976446263456) (lf 7453151215494289850380) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391851)) (node (node (lf 10805829783) (lf 7527136372163099492404) (lf 10805829783) (lf 10805829783)) (node (lf 5436399685) (lf 1080990361923141732) (lf 5436399685) (lf 5436399685)) (node (lf 1062978719843958954) (lf 936842186350641194) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1053936880133685292))) (node (node (node (lf 13221666949) (lf 123154631262304) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 1053942375477051446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901350691461298487312) (lf 1103478676735262756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2089206)) (node (node (lf 1187857) (lf 864776895999770652) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 8265060184905422045248) (lf 3959873587) (lf 3959873587)) (node (lf 15034163414) (lf 134705744560232) (lf 15034163414) (lf 15034163414)) (lf 3309881)) (node (node (lf 14563942549) (lf 864785692092792876) (lf 14563942549) (lf 14563942549)) (node (lf 4362592305) (lf 1080981565829988436) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339044) (lf 8560262104693537964044) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391859)) (node (node (lf 10805813393) (lf 963869282075836468) (lf 10805813393) (lf 10805813393)) (node (lf 7047159889) (lf 1144046255204139120) (lf 7047159889) (lf 7047159889)) (node (lf 69826438324303) (lf 1044931877956026416) (lf 69826438324303) (lf 69826438324303)) (lf 98965375451188))) (node (node (node (lf 106507) (lf 126451891093515) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 1035927976699265078) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 1103496269055787046) (lf 14430134467) (lf 14430134467)) (lf 3178765)) (node (node (lf 14026940553) (lf 9371864809538799108124) (lf 14026940553) (lf 14026940553)) (node (lf 134152566751396) (lf 8486466149786613104704) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825364418639) (lf 7674593206973476683784) (lf 69825364418639) (lf 69825364418639)) (lf 3293511)) (node (node (lf 12550643867) (lf 94566053740588) (lf 12550643867) (lf 12550643867)) (node (lf 14161584323) (lf 126451891093588) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 8560226083593100328986) (lf 127008828350631) (lf 127008828350631)) (lf 3506559)) (node (node (lf 15235113123) (lf 8486511179185817124916) (lf 15235113123) (lf 15235113123)) (node (lf 15772262603) (lf 1103509461182251016) (lf 15772262603) (lf 15772262603)) (node (lf 132506789224625) (lf 127550731649086) (lf 132506789224625) (lf 132506789224625)) (lf 100064887242806)))) (node (node (node (node (lf 1597573) (lf 1080969472745799744) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 837769591886659638) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027697804) (lf 1103490770289606676) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2007221)) (node (node (lf 7526974222789667537028) (lf 8264952078723155656732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 8633941019886220738618) (lf 11879702695) (lf 11879702695)) (node (lf 103367511405016791359471638) (lf 134703462531134) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3277089)) (node (node (lf 46732801122309) (lf 8634112140179386712092) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120623157) (lf 1053947873974894656) (lf 8120623157) (lf 8120623157)) (node (lf 53332690018385) (lf 8560226073697495678984) (lf 53332690018385) (lf 53332690018385)) (lf 3514795)) (node (node (lf 1302559) (lf 8633895980591412068404) (lf 1302559) (lf 1302559)) (node (lf 6912860231) (lf 1144037459110953056) (lf 6912860231) (lf 6912860231)) (node (lf 16108036326) (lf 882796790993633318) (lf 16108036326) (lf 16108036326)) (lf 85770967646236))) (node (node (node (lf 1409392645) (lf 128652189450324) (lf 1409392645) (lf 1409392645)) (node (lf 127555161325704) (lf 864791192066850870) (lf 127555161325704) (lf 127555161325704)) (node (lf 14966989007) (lf 1103472079396962336) (lf 14966989007) (lf 14966989007)) (lf 16577650871)) (node (node (lf 1433745) (lf 819740902141902876) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 1008908579166224442) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 134703462858822) (lf 1777753) (lf 1777753)) (lf 3522861)) (node (node (lf 14429642899) (lf 810742498980167724) (lf 14429642899) (lf 14429642899)) (node (lf 102816283967642) (lf 9371954907919625748556) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181475939) (lf 8559955859918876213260) (lf 7181475939) (lf 7181475939)) (lf 3162479)) (node (node (lf 14966579351) (lf 864790091213045812) (lf 14966579351) (lf 14966579351)) (node (lf 5973352519) (lf 128650914381924) (lf 5973352519) (lf 5973352519)) (node (lf 15906726061) (lf 7674728333653995716650) (lf 15906726061) (lf 15906726061)) (lf 819754097288069172))) (node (node (node (lf 188423) (lf 1053965467167572064) (lf 188423) (lf 188423)) (node (lf 8633913991695749628042) (lf 963870382527004726) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353741) (lf 1103492970386636836) (lf 132506252353741) (lf 132506252353741)) (lf 3252619)) (node (node (lf 2214731785) (lf 8486367050803601473564) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 918839885153534016) (lf 12148170899) (lf 12148170899)) (node (lf 14899888282) (lf 7231799291609604079624) (lf 14899888282) (lf 14899888282)) (lf 3473723)) (node (node (lf 972865490509791368) (lf 8486367059599694495788) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1441187619047604256) (lf 1035951066443415636) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 882787994900611094) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 123708011454621) (lf 1053941275965423668) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101532535098593296452) (lf 1103469878763061256) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 110621361578709332299202606) (lf 1044942872669356094) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 98965107179572))) (node (node (node (lf 1155211) (lf 131950724448368) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 1144014369366769718) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972369477) (lf 134701583417386) (lf 48933972369477) (lf 48933972369477)) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 1053928081825890332) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 9371909865326282195008) (lf 1499191) (lf 1499191)) (node (lf 12913288357382309134366) (lf 792708305369038856) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3490121)) (node (node (lf 6862900449933387776138) (lf 1008900882584829996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 1144042956669141076) (lf 15235342531) (lf 15235342531)) (node (lf 1044962122311188646) (lf 891800691847708704) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 819740903416971292)) (node (node (lf 11611185315) (lf 9371954894725486215220) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 1103469879031496716) (lf 1679437) (lf 1679437)) (node (lf 1085497268139327664) (lf 8560199085085080240196) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1035930175722176523))))))
set_option maxRecDepth 524288 in
private def p28949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f2380c7670e7d1bb63b387008dd71bb437546e18dda1b8235fc6ed0d7d1c3e38f870e8dff1c7c37f47358ea21cea399c7510e651bf63a886fc8e4f1d4439346078ede181a396c76f0e691c763b7872c8dd31ba43a3471b8e3a1d1236bc71d0dad1a9638e86a48dab1d0c38d46a38e861b5234fc7430d3d198e3b486a28c0f1d5430340158cc60052330c66100293bae06f805d1dd53a260308e889d47041402f8ea29d8f10f47634e5f8106397a71cc06b1c7138ee07b8e3a9c8f03ec72340a180fe028217dc61f05f50ff604283fc844301a4110425f8106097a12bc08304ad0966041825884b7020c12d4e35810638d212ec08304b90ebe03583ae828f019c0a3409f80fe027a04ec07f0139028e03f80a285f3187c17c42fd8c3e0bf20bfc08102fd0ec603583b0876701ac1d943ad80d60eb2726c61f1c9939261bd8e489c3f01a470f46b38d66091a775ceeb00dd3cae2a680329e5316f432446bd8ea21af2750c0e11d41105e20b86489d670a34072835b05551ad675986b49dcb3b940e241338356018418581329e4f008c01783ae9e4b14bc23643b580d60ed2791c51b1e4311d427146e78e3a1b9a357c3090d5d1c2637487089e3f01dc06e82690082022a78ec02f00360e5a753c1031d4d3c6e0db80d49e0b11142c2468380c23c1205bc683016d3c6607e8f17887a035278ac0fd1e2710fc06a4ec19d82023a456c8ad068a230a788c15309653c3e02e8e829e1b01ec7694f0b81aa03bc07c819c9d8f01a47634f099dca07221f6c37107d93aa675480b69d130a4474446f18de21c0e3b487029e0f020c14e80d49e0b0c1410a44ff8c9a13fa755c0b71d5604d2781c4d50a713c06034829f01a93bf60d580791df93bfe18586ae9dfb04141858ed29df700dc0474ef98a3a13f2343c687016d3bde326835287db168c1f64ef584c60aaa33ec67d016d3a2e74582108eaf1dac3ab86069de703843574ef180ba00ec0374eef8ce21b12776c35b05613a66094819c8d5f017475c871d0d5e083c00780051d313ae602e86750d223ae2754cea904251b963a186e48d6f1c7435b46f98dd21be2760cec1016d19fe33f80b69dd73b540e24ee98ce219ea099c1050265091603d82449dcf1dc436dc76b0db53b96756869c9d8f15d41d9470b80fe03bc13c8ec68ccf199c3854777897a054425947618ec61d82342c685016d1c5e38b871f0eed1c363b5870c9cab0b5419746b38d6639541554ee384320c4a770c21d062529be52b84e714dd3b7e22f85fc9dbb18b427a86529db718b43294ed985ae0d241974e8181da3a023b6c76f0eda39d2451c0eb11453b5e0f6856704291aae3ad86aa9dab1a74338c75b0ce13a860308ea09da7017c05b8eab02753b4636082b08db31dbc36c4ecf8d6a3acc15746798ed219e2766ce85055d19ae390866b0eda194a765ce270e413b262ab8e938c0e3a4c3904ec780a20272762c7690d693aa675486aa9d87077c1b44ebb80c23aea760c67d0ece19da75fc0dd04d20aba451c07f008e0272446c88d114607ec48b4667816e199c34346818d0202da379c75b0de53af6357871d0ded3aee0f68210958f090c56346c986e212641d1468d806e0364741465f80be1b2232ec05f01c202dc33e86810cba197c336868d1d7301bc00181329d6f022c1558eb58cf23ace3b486c29d63021421d80d49d5f3aac05b46c98d9202da756c75b0d193aae3468ea98eb61a02364c6831c9e04ca332c6650d913a0603f81931d013a9e02f82f1064a04cc36886898ece1a22752c05f0076037c741c06f016e3a0c33646978e861a5a74ac1d906d11a9e74a86a69d4706a40994ea1807201ba74fc7670d4d1a563b486948ddf1d9c3774e9d80f60a241ae80e51d37071405b8e830d311a3e34787430d593a66099806f1d2f1a2474ac7670cd93a4e3b787549d23017c0994e8f8cca1aba746c7710e6f1dac39b4e8b8d5e02dc33286849d1307b41074e8785563a1605b86c11d071d9c33e4e81809e027272cce590ca11d3e3ba85ed0cd319a43a74e7f8c461944714ce290c8939f60f283689cd339a436c4e659cca25f273dc07302c939e60a283169cef18942c986449ceb188c32946cd8ed61b32739c1291cdf187c7374e718c620e8424d4e6f85b20be2736c323127139ae31786529cd31dbc3654e67863e24e2732c4e712e51d663ac86069cc7118c2fe47118ede1c42730c33906760b9c12c42bb859a0aec06a4e5f8542096272ec5bd07ee106a72dc64f1cb317ac237c76d0ede1d22233c467018211ba254c4af0952045a17bc61f05ed395e72b8d1d0782346272bce531a3e0f1468b4e558ece1b02371c7670dc5394e1eb83bf1a35394637a8e4f8e861a3a2b8c3af0ae215cc30e4e4d85b60bda725c083067a1fea25ac63b096a01ac22083ae9c9301ac22083ac8e331d9c38c40c9817603240f34e478a5a391621f846c9c87033c0f34e4181f20b3a101c123040600ca25dc4bb0c2612d271fc43d1c7b01ac1b983ae9c7710f42364e39887a0eb271bc60d0c9138d60f982569c671d7c391c76b0e4538c63068e2f8b8a1922716c61b0c26087418b4e2b821604540cb4e298eba389e3b7876c9c4b185c309857a9c470a942f84e2185ae0d041964e1f83e60a841104e1d8996134c5794e1b854a09aa70cc45108a62cf270bc3a107bd) (ReplayFast.packedGroup 6 0x20bc0448871105e01fc01580192036211c1cc8881071e0d246a7502183f609aa79bc77b10d321a42738846909718d432b48418fc604743d1483f810a020427047ed83423cda3d9c2a304dd1b5e36b80148eff1fdc3bdc7a90ef61dfc27787ec8f370b2473e477b8ef61ecc3d4879b107e13bc419901b10960d2442084f1203e20aa420c84b01063f0c420483f8ef61ecc3d4879b204220fc3ce84f1105540863bd87b30f5213bc3cd47a59c4e19423cec08500fe00ac00c87a48f37021403f802b00321e443c484ed0f0a1e743cd87a58b7a40823cec4ed0f0a407c3ce808320361e94805c3491f851ece27587a909ce1e223d4c07f0102402a3bdc7a90f66408c277877aa04701fc040831f0f4e07640948194a03f170480f5021872e1082367c7270d9d405e03f80830586405a0efc07f0102077a6c9c71b0d09352e13382631a95350e6a182651b25407e042807f08be107a80ec53f0aad406e04280810a0a13820efc1df0331406601b806ea02f170c14050158e6a1b7a809c085010211d428a84e4a023030c0138f21028d403e1178368a01b142c2994f21810a0204790500b83b20662804c1d906c9401e03f8081200b076c0cc41f783ea07dc30e500380f60a2434250018a56146a7ffc43306e2159c1d14ffd820a3aaa7fdc07d086219f27fcc29703661a027fbc12b05f93fd628f84fc9fe718ac3284ff1837203527f7c5bb0b613fb62fb8feb887a11aa7f4c29d04e23f9e0f882568edb1db43ae4fe588ea3e827f1c53f0ab53f862f68fdf8cd21d927eec0fb01da34e27edc5a307d5022e774808a9fb3038c7784fd78b7a16ca7eac103020a3492755c05f1d553f4e02c80328d6b152431e861c848b0a2415586b504893f4614481eb04c6091a7e7c5e705613f362538fcb837604340a34fc989423f1e22283b290eb110443a4eaf83463abc09c4fc581de02827e1c2430b9636f27e0c2e1066d3efe04d819c9f6714f42ab4fb18ad63e5e38e87209d9314f47644f9382520be27bfc47509bd3dde084817e90ef172c32847978f2e21da43dc5bb0c9121d61bd83ae90db155442dc71f0e710e6e0fc82f687230e4400f839a907303c4050441180a610441ba8392905b0e342aa47979072134443687970ebe3e5c43d86231f651ffe1fb8f548f2f21b439b8fb110ea3dfc42d87371eee21b43ff8f930f2d1ffe324860d0ffe20b27c1c2db067921d64168875107221b439b8f8307ee0e3443685950e46155429d85b086630d0c1984fbd85b60bea7ddc2db05f13ee60bb819a9f030b647d748738c7e0c5240dc2c90bf51ffe36d873710363e043ff88731f6f05dc7dac3f709c53ece2cc86449f633e044394faf8c7e051418a4fad8c3e19227d5c4f309bd3ea6307864890373e5c43d807900f60cc41a1881b1f4f077c1b24fa587ee13727d1c3f309b93e860bb84de9ee7187c7b94f9f85920da27cec2051e953e6e79586549f33184c32a4f979efe216c7cac5050cb53e4e2778838905b20b427688389f1f0fdc7c784dc9f23166c3224f8f8c1a3ca27c6c251066d3e2e16d83369f130b0c2fe4f8785aa0cca7c2c1f104b13e0e2de887310da3e0603e807b1ee93dfe27388389efb1d8439c4f7b857a0d8a7bcc43f08ca03527bbc07d00f616ec43688731eeb14fc2d54f738b7e19227b8c0610dee1bcc74786811edf002c1084f6d80fa10cc33e4f6b80a6027a1a9c32b06a53d0607d8f409e2706e407d8f129ca3017c24c86c91ca204ea7b4c28d06b60d327b3c5470b613d96023809e9ec7144c7b0c47509b93d7e0dd810d02fd3d762e284209eb718dc32b4f59860e3a427abc35b034a3baa7aac4750a0213727a9c147094a059a0c6c109036a06340bf4ea984c607ac7544f2b8c1219222a7c54f1e553d461bf837d0c393d3e18581330d1e083a7a6c43d075d3d2e16c82f69e9311141da4f478b7a16da7a2c3091d213d0e2dd85b49e37019c78d45f58bea19227a0c52d03cd3cfe2e086489e7b041c0a34f3b807201ba34dc55f075d071e0e3808d0cf21a6a79cc419072d3cde01b81831dd53cd61b983ac9e5f11147974f338d1e084a798c5bb0b6d3cbe25783b29e5b3b540e34f19888a0eb275bceb71d113bf616a832c9df712bc1d64eed826a198672786609daf10f423445f38be61922767c37309420eb2760c49902753ade35686a306493aa61448ecf048d3a96078841501413a2e1b983968d6701ec13181eb0d6510661bc83770c3909ee028827b0832028272bc27b0c91394e31b850b0ca91dae06e804104d21daa725ce8f0cea01ba18cc0fb08d10c46188861506311dbe32183268d670a24359476b80ee3ada3b4c0771d811d9e0308e8a8ec70184754457180d615c23adc1a31d4912d625a84b6840704ac1014759851a3bb21f6c07d07d913fe21c84fe8eab0a5c77e475180c63b5a364c4310d911d1e2c38e568e8b0204725474380d63c6239fc0771df51cee1ec8e5280df0174037420f80c2083a047c077011d091e03d824682d701e40b5416d80f205b2045c07701150fae03e83ea8747018c1d1421580c20852108c0610421084e03082128277017c09d413580be04d209bc05f026d04e602f813887d301f41f4408d80ee0232124c07b04911cc63b187588e4b1d8c39847158ec61c5238fc7630e491ae63b586b88da71d6c369467d8ece)) (q (ReplayFast.packedGroup 6 0x451e4dc832113291f663ec89bea28b44b44de5143839a03528a0c4d10c8944fe31e8312a27b1354259513b8b1e40c289cc587204944de2e6858f1cfd44d61a2899ea2670c8c5745131863a2a32897c0fb08d944b61908998a25716542f6512986462c42893c737224b1d2c2f551238c561734327512196f617345b9511f8b96174c5d1485b8b96174c5ba47478a7e216c817473b8e8e1cea88ec059072d446688c8648a2370e3465651198c1e0ce288bc3430ca142e685c8164a22b0c8c18e87f2a2270e346ef485b90b616aa888c177221f38c426f510d8b922de2885c3a10ad144261a18ac293e74094322862713e5441e1d68584a20b38dc26f51038b9639fa880c323100d43fe589831d14f9436619190d8a1f72c7c18e8a888fcb0c8c57a47cb8f962c523efc7350eea19423ecc32113351f4e1918bc28f970c8c5e347bf925a04745c04303849e05f418142c58176025416280328e63117c19ac1e50a690c6e2e68ff28603136c1f783f3048202141f3817d066a093c32486090cb20c04181d0db0066118404a8535084603e487d43018c12019c034806b0fa61f643ef87c70fca0c6c25e853f0c461efc3e585ab08e61ce43988303060230ba87ecb6506462b92162c463058a108c87dc059050943e65d58323160943de1918b009d5f017c75750f586462df27becf7d206143ce2cb902ea1e30c7c51b50ef85860d8a876c1f30542097a875c109025d43a6190899ea1cf27144d08321143143960da81e6a1c7240c18f88b2a1c310e43b450df98a2334c2918cc8a1bb210c18f87eaa1b709340bd80d4a1130c8c46b4c4f9dce194228fd0890a3e149c62750d9863e28ea86bc7c30fbe0c843df508d86422692844cc4d0a463332333c0df0ccd3ec602c83949ea706fc7a940db8b123ec201fc0db007d415e315908c9a970a3482b4d439a96350a7e7c0e91f9d3fe60308ff89feb10ac7fa4e51836239421a9c29306a53d3e14b8f4e9de70a2c7795075888e41d2047c041011d41ce1e49072a10f421c8444fed81fa3fb2800c1b920013d660d78f588eb303943ac43ed885e0fb227fc1b309fd1d4614a87508d93018c36450d58b123eca7a0c1b91e811cfe06c873e9c6b0a8471a50c9a192433c05050d380a2082a868c59d075d0e061fe803107023e8412e50cf803a007c12c80d307f943360bb84df0c360cf2865c07900f63e1a864c0bf0182096401883fc9d9f111476750c783f609b2862c6150671430e1708312a183189c32250bf861242da725c6190b0133f600b802519f936fe1848103007236fc74880b1014e370e72582129b7f00e43488e4f1d1e19cc10980a900dd33f60358dc300ca33f41de83971b7d42f630d8316a1770b6c19c50b99e7a059a85bc1e9041d410e0f69042a16b14547bf50b38c62189c3168bcea107165c2c8859b177141d61e190928e8f41d43a3473ba0ea347c39d8d20a0eb420c83a4d519aa23454045c037011542c62ae87fb0bd942be34781389dcb04140c180db1dc942b60f48297041d3d960758f649eef06f47bb50ab8c3a1064854c54b006538a63118e290c9d429e1b98e389cbf07cc72f50a5852e0c143b1408b81b2022c03750a381be01ba772c1a306b23b947ac50a18b7a15341fa85b0a13f00e4070806e8983130457284c51611130626084c915dd42760f782209f6314f47d985cd1f61426e029809ca09f159c82741c78c1a182425e403f807e071a84cc1e920a9425e0d180e51d5542560d884990269424e84983cf07aa382a849cdf907b637f2848c3d5194d071e0c481c6a11f01ac034863b0b01338e1db8ce2a0e70f048394f2d9fbe17aa333cf2d00dd023e134808e88af199c22b4e2184863882846c5cd0ad1422e1e283d11a1d42268448dfb07ba37f2844c3d307aa3832843c3bd07920f1c7025085996e0f3c6535083878e0f0c1e48e129d7707b43b3429185223aea840c2691d9941fe68d83b91a2941f62e18648a0f7068c0e4507982ee414a83bcf2d1de141d683a83d907b6383283ace0907ba382a839c3bb1a2141c630b8611097141be38186a8a0db14f42aa4583852e3bfa2bfc5830c2215fa835c00d074541a6311864ea0cf0fdc2d850658b8a026c21146f186e23ffc37883e89ceb0d0c73a505f819a009482f506386e20fa27fec1a91ff941860fd855ca0bf17042dd83fc8e2714f473885550e461c4a82ec2150d1e04ea82dc177032d4166034806706213da60d28f68a0af0d5c158505585161d9a829c2e1067141460f4904f85320842826c5470b713a6e0d283591d35412e31c86569def06cc14d8ef6a09306a4082813aa08f03b40c7809ca08b06bc0818f58870711dc1c1861ca0870a4410a5041853e09cc0f98258a07f06bc09d503d87de3d8a6c9cd930bb540ee30f8e2ea073188481bc5050ca913860b483e709c140d619189eea06718d432a50318c4a1912817c38d205b14fc2aa502b828a18fc814c47509ba21d425e5027871616642aa50258c461912811c199032e013c0504f3787ee1082436c5cb0a7e21b42d24d4f8a7e1c8439685a48ffb171404d82808ff71c7c3a6478180fe020c15e820504f90e661cc8d4f0ffa077c3c084ef0ff5353e27387fa905f0bf43bfc15506d11dee0f2836487333cdc0ef877f0ef6020c3dc87a30732407c43f901b0f3a2204805887c8733) (ReplayFast.packedGroup 6 0xf441e28df89efb186419b4e8d863a2522476ce8d09d213ac47648d591aa2b5c27888da91ab13a427588d49d1b2cdc278890a907b174c39e8e8d1fe51ec639e858b1ef91ce61ba911c89b7174c315864e86070874181438181da02720bec6090c1615ea04fc83d013e17042e1838123163e6c04f85c30b820e0441e817d120642241aa87b082fb05f404f883d09e21704598417d9f3620f404f85c120be170c323902709e205f488881fb21920f9c7e084db04822cac7ba858b0e721c7c7d950278b86170427889649f37027c2e185c1070220f44e584f1113923c627788a4907b196c41e488789da23d241ec09f0b82170c1c0883d09de212627688f0907b13b4424883d013e170c2e0838109de17040be88f507ce191c2e1905f0b82221c2e088ed03f614fc47790270e721c7c2ab858b11e9221e26d91769093027c2e185c1070213b42e085c309de221a41ec09f0b8617041c084ed0b8213bc44d44db8c7a02148298fc109b6433c0fb916f00650e061c090cc906b139c45b4793864622fa180c7650e6615a204fcf9b0f26027c18091050f6346a446b43018f26027c1808323063a240c83c8a5a860322740bb916a84db15142e9910a813f1e4c13683ef013e469c22f8531097e14d404283e721ea21248d187b1106a07ec180883d232e2baa180c45f010a0c0439387650bf217f42c3902510864694577483588be14d441a919715cd1ec622f85350f62465c4ab51a388be14d43e391971371212622f80851092465c57850f5a35646b487a91a306462dbc0fd83010e421cb439e8b770b3a17e28d6d1ab13be278c2fc8587204a1d7c39b873d0b3a27728d5c9e506462e128d3c09f0f26469c2758b650c9218248ce831f14a146a61648362a34f1e4c8cf51a3864625da8cfc4eb13b145962758b66a27318f418b479389de09b404f8793227244141f3891b1252117c4548891125e07ec18087210bf21cb439e859d124544e63c984ef220a38c627389128f33139c5d5479389de09b41f7808522721e4c718845f0a6a44143cc8323232e2382718d10509ce243a3c9d13909de09b41f7809f010a467c8d1845f0a62441425f879308be459471881fb06021c9c3b285f90b0e409418f88c08f27117c29a88dd0f26465a8d1d13909de027c882916509ce0c7c45b519f864644e62779139220a229289cc4ef04da468c22f8531097e467c1f39138a34b075415d51a3a20a4686273889ea27344e48bd519fa20a22828ced17d1f810c0629f83010aad44e639087270e5a1d947ba8241219a17e489c88aaa33711d48ccc63f028a12da8cbc1d5057617f28cac45f0a69464e1918942a323117c298518988be17e28c0c2cb057203528bece5f218545ee2cc902ea2cb3f043248e5f0c12430a888c4f11651440627889caa1fb13b447650e389da235286dc321137d09b613690cd21fa436c44e8fc121c543f613690db09e2272c5988fc12191436e86684ed09de226c86684ef09da23d427784ed1f8245da864c31f1485409e47b873d11dd408619188dc91d305a426f473d8a8a174c2d243018b0e17e2136c09f07ce09041809021204e0e0413688fe870302141c0426d911223a447d81fb1eea1ce439e871f0d7e3f8c204826ca0430604278918b12ca272c5948b310a7e3dd40fd87390e3e16642ab430189da13bc8108301220a23c2810d10511e90c061f38241013e432427684e709de0c047ba873d0d7e436c87e910506c6221c1519020a1fb432427684e709de436c04290fd07030e040bb80d31cc143f627784ed22f50c064768301166d436e44d83011399409e12083e71396277c4ed853f1eea1ce44f1871f204d38c618f8882860718f4861430182ee401204fc09f22c90b1687e89d8813f027c1f783f302fa02141279111058a0c0c18084eb0f0e45f2180c303013e02140be83f3049e0b141f78e3123021cc41804e319086436c88c43018606027c042817d07e6093c16283ef230238c426f90db22020c028c0c3ef010a20c48bed0db22d50c0e04f808502fa0fcc12782c507de444427384ef060645f4324860d09be436c398878c86074444489879f060644628bec4ef09ce027c042817d07e6093c16283ef2222460471884df21b60c041918782964f3e2459388e909d223e2593c4eb09e22c9a7c4c4ed09ce13bc475409fa20a3e2404f917c9f134414042917d058619248bc860d07fa137c01290db06ce03ec7c4517da2fa46348c4918f920613c4598518d95aa13c446b518b965a13c447f5189a3120c8c44e518989e2461e19189caa2fb13b4277917d113546168aa89e322ce2bba8aad155228d460e29f9026a0630c7453942818b1640c204fc2c304fe0a04028809f01e23e228c0c8db0646227a8bfc62715fd292e18e8a4aa2fb235419188f4a2f70c8c46a4adb86462b6a8bcc43b0bf905f623e817d09bd45de18f88b0a2eb10ec1fe517386462b628b8c63b0af545be17086b4a26b44d450b516d86f611041fe516b89be45a630d8338a20b05dc8825167863a296a8b2c6490c1e0cda8b1c63b0b09458616085fca2bf43c487f515d863e29ea8adc7390e3e40b288ad0e91385435e86b911522b3208c18f87e6a2af050c25d515586460c7c51850f1864643c28a9cb11064229ea8a8c2bd0509453e23b8032a29b0c8c58a514b82323efa8a4c3211381))) (q (q (ReplayFast.packedGroup 6 0x1ad2198c24306613646121826a9ad713446b54d8f8a023dfa6a6c1770331351e71a926880b7049c02d4d439a8636bc6a382691b1d2cfe91a8b3e9a93021492f4d459a8a36c46a682671b2935166a2826304d235226a2cd4504ca36424a0c345068625024adc95709ce256a936c43f0a3549ae309857ca4d315fc6b48e48a42f05d490b5267853a096a8dbcd69236d499614e85b2a4c70a7412b526183e2097292fc375006549760698256826b040c09a525ba48624fa123c5a3048d46ee26991baa41342cc904525988be20e292bc445075d495624c8ffca4a72b4c1a08a90a4a30fcc20d524f81de17f291cc3bb1a3105c60b884de945728ac91c524d853e15f2924d24915dd492e1b99240a493139c58452479ea60572922caef06862ad2921c9b504862852092c1250065490616e82df00653a960298ea4a47f25fc2668976a47b06fc0b2523b887e11a291ccaa1069228fa91bc4690bf948d627384e9166548968de8323244d470e91284d1238548ce0a29199097611dc1d752318136107a917c145062148b609482fca457186c1894a2186860d145105229a37a489c191831d2383470452d5227a37e2bbc2668b08a37f13448df5225970a13345d9522383b614da910cb2509a22bc26bec35706b235f290fc3430659487654a8349146128ae1a28343145547ee0b884e2a287188c8fd41d783ae450a90dc343063548562279214a43302440cc521788fa137a5c7c625171d269e4c88349134d48561c484cd1c01292e5258af0a19b433457652139c6e482a908c7710e4640b25aac4d109962d526b5c4cb15c5103620686489ad318ec2be4cdf9ad6337c1e18d68a41f4094322832322fd2a3e3118629151d48367e58196941b162c2ca8a0ca40f0904903520b82ee138a904c62b1719481e1f385aaa40b0dcc1d852038a7e16928f1c58d1799436686c83210646267a86cd0d91385433619189e0a047290417b4fe18b963f848124e6195da0c8452c42e7a3c60b9c3078f3f20450b9e8f1860f219a186c0bb84e3010a398406582e6a047186c076817709c6021473080bf03b6408a900c4ed13bd47fe4c581fb143144963919124a3d70e348f551fd8c5a127432751fb8c5a18bc53351f99d2643528fbc46108b203528fac31f13e947ce72f8f8aa1e3139c57347d9a1e21f628f8c4e713bd468e33491a281db03b48f151af8b2e2eba8b6c63b0c3a42a62a490a8a2173b2c83447178a9600ca24ec71709393e8609883109483080410480329393272418f83231481292e19189e487fb2874592831d15210b165258ade81db05dc162861b0c2a442c7d084e31e42144c73080cb017e0b9c1fe916d003e03b4050819902ae46ba8b3c63f1cf142262e08422858b0b148b391f123b227d418f908914d543de87b89f4a3e340248b382c509ce2b9c8ec91e78646276a8b3c2c51fcb2e742738b6e858b3f94162515b9d263eca8a3d1e71c3540c681889fc9d1b2584746893ea26344c450c4a4b94962752896c6ed0ced447e1908aea8983456c8f442d38b821082162d00923b2447c16284c105a60c8c84491d9223e0b14260912d05a72eac4bf8b8713fa07ec169908914e50b4e16986330d951306584895b160a2bcc4de81fb0982189c7ba858b10962c0a88fc4e723b2447c8b390890646451a8b3c9e302ee414c8b3511f95de2b8c4dc895715d6130431381fb1eea162c4258ae89eeb1914719901c97630f9c7ba47a58f4a1d22365c53f08e6181c39086cb1fc61234179409981320672173c17707e60b9a5d3d11f174e2ec28f7c4e716fd47b627389e4a3d7165c85847df8fbe47a629f85a6a3cf47a480e51af829212e2173d1e705cd442e0bb8fa109c6442c8d751e98d7e1caa8f3c1270132066a8f2c7fb0be1478e0bb8338a3c307ec8efc58d1f65477640783210fdd29c61908a70a3b709047c551d985b63e4a8ebc79916f947561f3838708352d9e15285ec967f2d9c2768b3e967713b459d4ba78b922e9a8e9c29d066d47464ea84ed13c5473627384e9139527364ec84ed13992cf68e68b3ca39f172c317864ea39b139c2748b30967b2d942768b3ca397110c1fe4fdfa2ee3f7c89d51c9863a2bf28e3c1d91f3d03b60cb819b01da02827f2c5151fc94716314862514a9470e2698b66a383133453951bf89a62b928ded1bd13fa13344f151bd89a613444ec51bb89a22942885c0c3221546be221851a96a32d4426684d3235d46ce173833696a32d4426891b2a37307640cb8fcb02c12d465a884cb16c946de1d6857ea36b019c0328162a367130c5c351b1863e1fba8d7c4c716b146b62a285c90b4d46ae2cd8a129c53172c71451a786720cec04182e685d30204041833a85cf0b9c1748032a34b020403f819aa18b431432c51a388a6388a8cbc29d04b1462e1ba83fca0d3172c8344f2d9e5a40928bec6230b9a163c72d4ee18c7a3b828bbc5cd0b1e17aa8b5d031063e0c8c51a510b819e3982882d10516c143d687a84e7220b13ac47f508985c218e484450f596c213bc48750cfa0c21fec71150cd8b8e1922864c3a120ad1c7629e90d50e421c9c713871d0eca448c82b8495227542362cd85991779181630282f2a11345f419b454b8c7a152c30e5031a0622c2282fc04f01de027210fc6170c26087a4e4d08d1391409e7198644843f087c2c24f9b87ae) (ReplayFast.packedGroup 6 0x34009876691d710e42f048b7916e28bc1918992916f0c8418f89b6913f0a8c2f8488b828a05923c7c78f12dd213610d80d4905f4904019812305f11fee2a483a90b011e3e2cc896a8f1707e47a547618c36185425b44858c3e365223fc5eb0ff615520c6c38b0aa9036e46d91a911b6036c0c6847f0b7a23ac4898911121616543118451090a4a6c2f844858b2a1d343b0848488ff244c488890b0b2a243c2e5847f0b8a222c3c5874b253644aa3c5c7230e6e40748f481fb0486227c72688c688ff3dec2e3418d9226242c2cc92970c46242c0fc90251eea1d7c48787230b7a15741c588ea81b7236c0c680db113e187c23f878b122217ec2f985fc8f17242c0fc89130c4623e43a4c595071a13442ae8e331f2111fe48581f90f2218dc15182310592088c4888913081224342bf847f0b96243c2a38f670b660dec7f48a4102463eea23fc409121a16543118dad22561d2c3a487231c4e155c328853b060a15f431e88b68813173486a87fb2255036e0c688db0812231c06d8911122607e423f456d8eca0a0223fc6231216206c2c3859d121a14f423f875f090b4a5c322447f85aa1c8c36687570ab20bcc24288f881b7244c18f88b7121607e406d847f0f161654311856d0f1e193a06dc20d043a036c486478f89e60c449178f5f120e09ac486863d109a0c4a3c5c5cd0b9624344878753843a18f438ec5470af915b63b887730eea1c8c3b086690aba19141e585ea88ff08c41b144099226236c0fc831f116e0b848d48911060624347d78907121609ae2c7871c831b236c4898623121615b48d489110b2a063415182bd058e0adc445847f116e3d2c44f81fb08123f04120826b0d761afc3b0871f0ea6191483083cb0be11026445891108121d2c2f685cd0b962434487821d0c7a16cc7b3927d04ae07d48b38e48881307ec39186b920c240741378387121e021c20488eb084611b41f8842088ff244c31187910c6e0c7c44f82f705fa393416e82df0c3604ac4638257006623e41a4847f0db63b647c4816907e6138a23fc77110ee16cc487418d91b6242c48991a9122211fc0c68237254620bc45b418d9226165431188db0f1e1e2c106818d043a243429e85cd01b615ac39987250eea1d34891831b22ee17b40d9828d224e07ec7a5889e831b244c3c787910c6e22dc18f889f05ee0bf472682dd0c361854463822106920d840aa81d103c206340a48157047e03542ba842509722d446ba8d091cfe1db46e48d631bc603842e8925488ff244c8d489110b2a188c94e820d0432086c45b890d063e14f42e6889f0ad60bdc397873305a21c8c3ab876511f2155423f913aa53b08dc952929d116d4a96489882f863e20bc44f52a3846e4a76188814f06c145e68bc85b08adb244c30c861105ee227c18f88b70626244c30c82f7113e0c7c45b890b043a24342c5820d0c3214ec3119297204a1d94399856d07423ebc483529980ae3ce294bc4d111f147761fd84dca3630c6c76590d4a2d3387c11c512781d210ac74345a5a24e1692847c5151ec141c603391a7021a00ca760c31d23792a0e5418b19063a283a6d0cf131acf10f42594d5b84a60934076486b8aea38f2432c08305420352430c1b11d81217e07b852924752166160820a90ab139c31b484d8c36137a418c17722d11e1e27384eb0f0d203e239849a8fdf0c1c6d047cf877a380a3c6c06b00d2019c6b38d5b0ace358231bc8650f1a213440787cf0c6e18fc8d8463790ca18dc40787cf0c3601a40338317236118de43287ef10c220c442c878d109a01ac03384b9097a12fc27986372275203e3f7886110ca20c442c86250f1a21340358067101e4a6430d84b9097a12fc279929d0c6f1d7471391230c6e21aa407c615253118de31b806b00ce11d442a47ef901e41643f748558a2a12f2407c8650642203c7cf81d9252d20c63c6884d10ca01a4032883110c21674847823d25460b248ee483190be41c442a85870f1a2134432806b00d220c41c691630a764a8c2aa87ef0e4e18a43b28644a0e32194268883090bf21943c6884d00d601a40338065211e08ec2a39071254621540fc885f097e1fbc2ca86291ee94a8e0348067254318643088316a53f0b54303478d8f1a124426b529d90ca19142ca88548f1b019c032816502c620c494e81290f194a764328023002e1f3c097832303b2203a161c5c3058617ea94dc2a306c54a667c9929790621e36277878c81b718ac06d4fcf851e3f3a1a9c1ab06a53bce1848ef2a52b16ec2d94f5d81363d72047c0dd011d3cde2de8f36a0ef037c83b5293860a42b275ec5671ffe3af41095291834604d2947c6ad0ce601bc00282109ffb01e47fe528d89da295a945c20505ed0e4e02b8392a513051c16f82f8917722ec2778a56a50f081472652858a0a14d2941c2b706c14a065aa850124ff13442698b608edb1db4812419580a6015c0ca527d8b6638d42c2527b80fe0214210523981020214271483fa10e344c91c8d208187020404280c31e4620fa93cc13d062d49de1128316a2e30eac8b85275857217ea939c6130c2a045a938c0eb014136be0ad819c9b0336bc5774d7d9afa37241ae8d80a4df45ac8a2525f86420c8c4d252098c464822929c159047948d631e8580a383050c0b251bba37647026d8d25316492e3e8598b8e9b5f130c57e4d9585b2)) (q (ReplayFast.packedGroup 6 0x183c30483151856299c635c22b25a130ae18f8323149e28cc08e81d9116902c61158231046a057c0588cc718f22fcc63180e31de219b474f9293194102c61158231046a05449688c6b06aa0b242cf855f25b202c47858c551d4e30aa785c2971fb102c605881af1fb230aa635c22b02a2183c8b384d501f2046430f860d21ae4b4c25092d718d6439426f4c6b84564b44118823501f204648d281cd1e163c1c14382b90b3e157c96c8fd917c631dc63e8c2b18d6038c2168103035e3c327ecc2130d5a3a7c727866d208a2f7461a8fd918514b666378c2f1b7e2fa2968d2d118de0c2461752d78c120eac81452d580a6107a969c4d50c1208ac307916702a2187c86b80f90c16183425e85850372167c0f382b9234a144c78552d1860e0c1461552cf81c6038464952cd9dde0ac2965cf010af949d60818136a45731842fb8c56a1ff187c4eb814513293a4e20780f1087611aa321ce930aa9122618f89da82bf1224321815f0c1e187c87f922b0ef646f45a892750b3e15d4119823522ce0da48dd814f05e231541848c28a4eb48ac3bd80711d1632c471d83cb199148ae25f81190c3e058c0b381b703ca07848de8b512456404493a8bf705e2319c1e992c999624b1602c8e8aa4eb2d44035859f0756035415b8362a2c708d41b450ff8912458c87f8364a2c7122432184bf0232182c304861f0c1a059c0f291bd16a20bc42598e470e76167c8b1822717c244c662e83c318c143fe25f86090c1a0794245c14f09722d42244d27500e2122c7459131091212fc304860d21fe12e45ac5131897e182430692c509a243fc25c448ba4ea01cc032864302be12fc08c86090c1e191c30f91311962122c1dc83cb21fe461465e8cc902c20c5c71d843d08d6074c10c927b23ed44c693a861f046608b411a92c922620bc44dc84d1138d4b26304860f0c3e316c24590ff062e4612898d2c905e244c2964c60f0c3e459c964848b23094b2630f8c71191a0bc48c2835d09a2311c4d1814f061230c2961c3d307b232aa95bc2990516326a93ac4bf0232058c24490fea44319b403751318c3e4b144f850ff8c3e46140a292c516b13de620a83909ed710547b54ee3823a275276bc61f140e047448d4d67835e04d2427c61f2261210630f90ff140d1d1630f8ed68c87359c3cd8d6702be190c25f861f10824adc7298745187a3b0406a82b91dc6213c8c88391230a122c6578cb3191a3274326835724413b060e9850d0a6530f6284845d0a611d1625f860f0102020c00c802b24ea0e5c6588c3d1912328c245832b0e89213e6b385011083359c25f81190c3e4b0c962884113e2213c76081db032e14cc29c81bd1ef14b166b5861f064613444eb52c38c3e3b8c8aa848916b13b8e304860f1dc51f3619187cca2ab13448aa4ed793e23b065ac811d1211359e32184bf023218243068b51256e359c2ce92751d8212dc25c925710ea11141b981612576035432b84bf16a24aec2228f2323520ae425f8b512576191c0f3818f08423b5c2fe4ec19d8246a49134ec196a205148dd861f1d814ac6489811d16c949d6304860d0056031c86884b9028a40426b3cb510c8612fc08c860d247249d496192b72566359c06a4da1a5764adc304860d1b42035293ac64724e9190e25f864308ca4ac2321c64300e612fc08c861f16a248ac914523f8c3e46f491f81fb257f2dbc2668b9c90a3134495f464383c23e7a0afc8510c86057a6b3c6090c1a4b046b352c382864aec0b052bf89a62d720afd2bf0b0e0f141eb83dd07a24b2425f92c3258a057a964ccab17e232dc963c04d1d15057e42084bf0232057c964843d258e3e7c9658160a58f12fc95b864725764b1a965c61f028a48a2964c4bf0c12187c30684b9028a053c7cf922882bf4adc323815f17da10f4963d27501a94b160398beb17e2118c1c852c38c8e17e4304860d08be0e445f592c3029e14b425b52c38a0214ca960c647087e17e295fd2bf09124af295fc4890b32166c5b652bd96de165c5c052bb8c1218340dc81b7096d4ae60ec816682bf18243068143096e06e40af48418232187c8d28841108d4ade304860d00ce01ac25c48518232187c32189f116b204744288908a56b0ae410c823c90a3213c5c488510b0e12fc305860916a2076c2c685970a6614e40cb8b8d172606f47bc821b0af94ace32385f8a563078c29c52af8c1a48e2956c61f15c626ec08e88d89ac703a46b1433385aa090c19950c5837206d486251478486451a955c4a11c914aa616882f6a54f138c7bb84dca3cb47942ae52a588863d9a951c1bd06714a7631a857c8ed70d6c146876a9d0b3a1477852978c7e051425c449d8c5a12743295271808e49c294ac05110714a0e8bd84d1204d49561a482d7065948ae0a28162a317151c94a4e5b8b1217343158e5aa257117c20d5127860a3fa614b82129f83184c9154a9d96362a741a48a389f1310f41d94f098a6203ec2994ed581ee38e4015928301a93a1e43887b903f61f8a742ceef055538ce76a806e8beb192420985f51bc703f42354dc9817a03442354dad8876462a6cac3e709b935d616b832e82ff06f40bf4d63851e3a147e7424583d6098c12246b39a5e34a43598d2c9a13068c7848e90945f01ec14482631d0d264e2af81e904211fbe18487ee921f11041bd83b4920f0b6402a82f891f3) (ReplayFast.packedGroup 6 0x6741c680511cfe15641e18e9706ba311c7458c489d2f32347458c8e9cff1824307815324ed31ae304860f1cf20514112815c938b315c1ae8c3e937b010c18e83550162187c53391851e06213e2738a728087187c02189f10162187c781884e934318243078e79028a08a40ae484f93fa187c3dec4e713c515b664a835d1899010e05880430ada187c1b489bb109e1ef41ae8c448f7b187c1b489bb109e322a2b6c0b100860da408c86470c3e15b44df83210cc2266c0a2899102c217fc26a8a0508a627d22b6c0b10086057c2cc811906d2191c30f856d0bfe32646288cc9199e0d744e2456d86d2187c4c89185136e15b43de8660932318243078e79028a08b40ae47bd8642187c3de89a10642187c9738e7e8f7b182430792da8cc3312c1ae8c92808702c408c861f13220d54190804302ce057487f866109aa051427391448cc32644190861f132e27a405881190086059c304860f09ae166429a8313043a08ac7e489ee8087057c304860f0c3e01c4114822f046a010c73c831718d627a2021c32106aa057c30f918513361f043de8599071a333c63d8c5118ce32c40a981e900860e5c61c836b0206198494849918162264474b83650a6a187c4de89bf046a166486f4ee9913613b444e4e978162264429a811902ce057426b84a7028a497c74b861f0b32166c7cf8a049d2f27bc7cf8dbf8c1618242cf822b0b0927be5fb927519912646058815f023227bc4c88167094a05724c8c60f0c3e0d947d789bf132208a411a92d118d716640a98cce93df02c430f83651375213e1ac8357188515665ef835d17cd02c69718c6b13de1564058815f1fb236fc5c0811d125a07645918e97109d36fe0af80b10ab227bc63592e31fb20bc4774815b02a2135474b859f0abe36fc88d81d908a645aa88dc453256136fe5f88c61186a089c6df8c769dd3057c058911a8e7f3ba439f4fd98c3e28647ec911b998e32542f38cd09fb3187c7ec50e589d62d92635c55918d527be2ac8c6b0162191c2ff855902be27bc17890e5199e056c96b50e58c8e17fc4f782f10c12183495e90e502b6053c6638c950972318c2f4804b17863a2c88d50e585e2191c2ff90e507b63184969c3d507b60f2465592c5196d439695e8bf117ce2f842f48bc3071a0f045f592c517d927be30f90e4938b271426a8453137915662ac861f25ba27bc4dd860f1f5e497e30f89bf0b3226e42b6c9910c5215b2615c9b909ce26f24f7c55925ba02c40af861f064227bc2f18c2b0b0e3a5c8c289971cfe135427389989cff187c6638c950bce114c1ab8e7f228a394c92f4e978b3e4b7c0a88cc7192a03a474b4c2b93de178c19085590162057c304860f0c3e4b944cb8c2b199e05449698316a5cb057c30f92e50b36333c66492e789aa114c4cc52e58c12183c73c92d382be087496992e493df1564058815f0c8e187c4f785ff140a1664972cccf02b64b5c0fc823e93df156405886470c3e4b942fe89eea5cb0c842ac86090c1e187c97189a125b74b6c73c52e3816226de32385fc8ab326dc19192dd0162191c2ac85870bfe4b862cc8b108ab30c8c18f92dd0c1e4b8497189b706460bc496e80b102be191c2ac92e50bfa2bea2acc323063e191c51e838d0bfe16742ac8a38a5cb183c7d752e386460c7c96e860f25c526de191831f25ba183c4db92e395ea3ebc51b49b786460c7c96e860f136e4b865718faf146126de0af82f10b2a178c273848d25c2331c6678c63195a01647458233136d4b86191831f05e24b7430f815102b64b5c96f8a3309aa49ba96fc6090c1e4b6c18b49b799720f0c5f9456da506270c27389bd09da3d541fb89b68ab314f42ac87270ad94b76058836287570eac2bd52db843a167a3bbc6090c1a1dda96cc5850b3d405e80b8398a08b114c4f74e978abe182430782ff043a31e418b828b0426053c74f8bf30cda3cea6b3c1e509ad30ae30f89e90b2a27ba058c15f0162359c82282f118560544968822318520c1c62c4c2b9856057c0588d67208a0bc4304860f02a2056c96b8e9704460c5c96c4e9797c2318461480e31e76040c74b8136a5b329f42cb92b315194b5e6648c6717ee4b261e183cf259232f293ac3c3197930ae0af80b11ace41140ad8d67063e057c0589045185633245fb80e31e7619b4344927502a230e2615cd6706460c7c0af80b11856411417892d704462f8463080e31e7619b4344927502a230a296bc6090c1e16642cd8e7914f60b2451b504585e2333c6638c63045e0f6c5f94d678162057c8228d6725ad28365068a010b1e281296bcccf0c3e1664959859b1409359e82280b10c8e187c6b385990b3617e450252d38c3e16642c98a009acf02c4664815102b6359a822c15f016230ac30f904521cb286487292d31992114c26a89fca5a7187c2cb8a06a1cb187c5038597199d411605892b29fb3278c26a84e713f930ae61580b11fb205440ad90451992359e61c8bf70072038c037866d0d12359c65150458c3e27c42cc89e89fb3187c4f889e902be16646674c2b985631ae5ac874503b6139c5c34c2b85e2057c6358c2a9e17139c5794c6b8c12183c18a831302a2088c63140b18162057c63581511e160bc41188c629e173284304860f0c3e3c2c4cb822b06253c361de8cac9e170c141158c7898d71824307861f062a3c2c63589969e17)))) (q (q (q (ReplayFast.packedGroup 6 0x7227c1c499092a348c798c1531a753bfe24a8d2302a234ea77cc28f1a813b9621b8d409daf08b475dc3c51a7d3a5e007820e953b08b469546f7953a159c37b8e8f20a139fe1e183bf19b239e60ad8d3a9c97054c66c4e339d463492718c07b1d7538960d28d309b6b084c3b18e9f000248826d8c2990ace10dc106839d046634fc2bf8797078a34ec0ad81531a4e348c07281a306121d8a6d6c40b1b59361e2058d329aef136469b4cff836606ac67f8d3c9adf12bc7244d559de6348a6a1ceff1a45341e0d08cff89b2349267dcbfb0c912b2e325851a958b0a6c21683ad075e124425784a70abe34f469d864d0366177c7fa86d50e812a762b3836d086e0e8a542c491095e434469e846d087219340d98ef8944f289c68983c31c01289e1db83bd1a391f2e3e58a088163170c16080b0944b44245894963953a2b2c1a08a8492a729fc58a8341158925364a68a3706922a6a4a6c345068628924a1ca9d068a0d0c51349419282250c4a6834912c525064a0894b0682254a515ca2b1b6133e61908a7e99d3427411f4ce795de239408e89c699cb040c32f450f8a1e195266dc323167931ae21c867c95ff335c65e856718f52bd677886a720a12aee02b812e9447124428e84d6937b11745a849598c1e0c5a440c8810ac6159465f488198fa1584639487d825e2f6a43cc0531d1521be4f783c107b62fb242ec1d30a6d21660e9853290770d0c1a28a229067030c06a482b94ba2adc1a08af0904f2aec534834115fd20261e183b71a291fde6bb8def1ade361c7728d548fbb0f34704401d803a1f2601883968f5f13bc2788b2a8f131e243e44015802a1fdc3d3c7850f2304a48d247818f4e0c8c3d740158102005403f8019004e209c0cc812e802b209c0138019025e1e040ed81d90fba005440984e70f111e0641581db03b21e443c08809002920ae4138027003204ba413c7f7234a1e12404c80910270c8c409480989d2139c4154803810a020c79847f7802a16642cd886e8f23020404284e308ea005403f802b0b0e407c2e0841f1c7238942c9883b09ce21723c4c32310111e163c284ef09e213ac415901f10651e163c484ed09ce1e1480f87908fbb00542cd87dc8f7300640148858802b005443440c3818e030a3c0c7d109ce1f2200ac015018e00ac1d680811b1d09964d08781073100564ac887904ca268400a8587100626f43fb887f25160e643dc882706822aac43e824311012aae04280832099220604183c91b6921fe30a86190af50996555801500da161c43f8881058221c41328991843a08f2440caab002a01b400c80290b0e264410e820b047521fe440887e95572aac3f141eb83d61e8a440c59710e107ae27788468043161c1e49092802b00540f588710b0e163443c859710fe020c3fb807f0042212c4138881068a15fc114822504fa350c3dc46a58c2a392a132c58d10f107ae2c38959137a21e200ac015132101d604280830b7100861749016802b212c440802100c6021403f8075010602042c38af50fc642ec4018c6b0fee40441a48cdd19b6341c6728cf9020a0c241b88cf104ca33a402081eb04ce005435281fc84cb020c67c807f19b6088c1028cff04ca1ee2635c58713792bd64de8aab8fee0c7441389c585d23dec1cc49bd843a15fa4d0c08301023e0a010c08119ce020c67d80210056006468291a70656200a4c8c87912b3163443848c7840a48b2462c959118e139c462495989d613bc5554913805e11ec0bfc4e302fe1372481c8e311ce0c6c46f48d795ca13ac46b484fa04e40b2420c59925051d1671889028cc313ac27388fa8b2b108c20f838707ce21b22b6c3ef0a061372058c20504fd010e08c861f0162010c178856d063e0c8c4208661109e26842ca8a591f3e46122cac9a114a6165478189a10e8a2942427c36515c51aee2c28e490b61198642082a3008615b4191831f05e202c40af81190cc2213c57a92ad033a021c4898afb0582256413786bb0e3e2bd432385f90b0e0e3483049138b2a139c2468af30aba4a143938765241d213e05883648cc30d94781811913421982420c0b102320da4021856d0646057c178831f10824ab40ce8ae3023a046c08f8af50b320e3442789131962311c64680e5195a08cc26b8beb0a3a072e71981ca92270674028861f07220e5c7df803121a5213e62b8c3f18c6318462d80e909ae014c745851d18ba34241e18c2902a62f82420c3690c8e3c0c420899118d617fc6338c5718c217a497048418c3e4614330c4e7146915b6058856d0cc20da457e8f03249119862b6804305e202c43308b5915de3c0c5b28f9f17024af43a2c453199208c463046618ada010c058811d0cc21d141b28afc8e8b0464117815d02ce08c4111860b0c12183c30f8f031cf2129c25285810e8a067413c805121a600c41cb89ef109e21047cf90831785213e1c692d320e6343a3a2ced71226248c2c690de8cc3010c178815f18c6047408f856d016204644de81970e8a198442749bd98c230fc07389bd05fe0c9c369869d09ce072a4dec84f14ce3f2c4de484f987e3c0c42789bd02a612945f08c65034e3baa4dec15d185208a41848c548adb02c4021856d05e230fc1ac8c588adb15b44de86090c1e088c1894661823226843a2456d937a010c17880b10cc227140af856d023231ac5ac8b890e8a) (ReplayFast.packedGroup 6 0x14741168d3f25be1c048e18ef50abe4a046a080a51a4606fc6988d3d0c9a10e414785de9deb0344067822100620eba144c2a323864b8c9728d3525c234a411f85751c3e34b41448ef4a5c3089c97052e5a5c63364698828d05564b94973c22725614b96130828d19b24b7c38086e32386067c0678d29069a098c1838d2d1a4607cc70f8259037e157c2d08d3d1a82193447552e3845a4b8696b8d3ea5bf19b4360922119b208b469f82291a5e03cc693835d01ca4b5e7e78d40a503034405e85e30bd24b5a7e7c28f1f9d48869108d3f0456089c6978d2924ef0384778522181a20f5469983dd079234ec69a8f351a82129c0528d22a39701bc07183d5079234e48dbcd331c7e34d2719c1b7036a38cc691434d81c20d5c1468e85069a098413191b6a387050469180a51a8146de69683291c69417621c8d409def06fc0dc8d231d473da469346f58daa1bd2082c437087210cc69a8d3d255634da052c19f1a620a6c05280f3045a08a46938d3f1a5e0d6c2f280e5060e0ac436286c11d5a1b8c75183511a4a193482e40a59a62336408280010012029403786e78cda1a247ac410599b234c414d8f691a4e06d40dc8d251a7a10e4373803b1a52088c08280e11a5d1b9e0dc8d3d0c9a10e40da8fd51a4a0a6c02f819f01a202f474180e101c634bc69c822b1a7e0c1c7ac86910dce0d4c77b8d2d06520f740f992631a760b0479250ab80f2197a82ec1bd1a793f3e2f282b09ed30704799c13102b904160828079033e0c1c32f4eb3853634c251bcf351a651d9e02e82990ac61d9c517c67d000a4882292c22d078234fa1cfc2991a8104e609c8d3901e6349c0d1842901ce0c1c1ac8525145e3ab434e839e945f03cc69381a300c63a44004925f016d14960798d2701ce068c34f839f8a4a0722107c30703d20a5c10786ad0d56393c34081c580123a4209cc30701e6349c1ac81a3038a34ac0f48297041e3d3c3568d251c9e1b9409c8351092212643258d3d037a14a493641c581e6349c114822d1a5e0d841cf80e506b2068c1308eb30d8e1a7c0e484eb03890e7e69f830706b20e7c51b85970b321d6419386a30d8d0e7e072830706b2068c10e839f1a5a38d41948f690dca1b1c8418758873f018c1318a2f073e257a2e7c3071a4503ce82e8d3f1e66053c73c8d3120ba34fc00a80f31a46173c69e81b902b6111469d8f011a5e3f3c18391c29f9f39e403280f30372417469f801501aa35047808d2f050e34c436986c50da21a2437181b9035e0c1c1ab83511f9e04e43258d39092214b428d45cf9cf234c469181af1a820a6c32682290b9e34bc368830706ae1b8c1a845cf9cf234c482e8d3f045234bc18383570b9e1dbc69d4e799a56417469f801500ca2fec6a085631cf2056c0268d3b029e348c184927707ae0f143568d391a6a393c71f90a7087a0dcc31d91b70922185c30c8137020242aa73ccd3320ba34fc1e88e78a3870d5c3b7505d953a08cc6948d3125261ab43518e4f046a34bc1ab8305029e348c2e78d3b1a6206bc19384cb0271412685b8d289e6734d40ad83c51a753ae679981389b2721d469b465d87aa0ebc1b98d328b9f06bc146835702b6336407086af1a563ae4373866506a20d3415582b10652098471a8d2d00f619742e78d40855b09841564ac5846a34ba2edc5631a8108566a085e7085a03a42af828701a612445628d2300be06bc0078d2b054234b4801871b0bb6177c2d1864d1a6e364c69e400f835e017c185800b0d023b4c355800f0429002e004800b20b92b161d48ac49b270ea412084cd1a8212442af807b050e02fc257850109b2348c692805f0352412469791c32476472c69c85a10bce03a46c951c38abe136469290491a5e0a1c5fd91c3081a34e2824c287053e34ac69881ed061641228e1c0e91ff9412610a868f209113366a080d3017e10b421b84391a7234d469e84a11a7613348c5850108d9133628085152386175c9408bab099a2df296ec3d919b14b6e2f185e725af11b469c52d381ea336407e92bd878634e2958c3c91a7d4ab61e58d3aa523124414c929124ee158c69f8233217e34a2948c6ad1c9e0c2409c527785320c24109527580ca03d406a46b587860f1c69c85291a7511861de83c30d6a34cc69c84610721497e14d8d408d6b34f492f84951a76054469390df00ba035c1de83c307920e846998d391a7e03f469786b51a6e102c6988467223616743cb525f9a7a1c646a084ff1a6145ae07e8d39228b0f3c69946b5838201b40b380d7018202f45fd8d2f01fe451469a84a71f120eb4017837d028e1ad46e1830d051634aa8a2cd2f00ba01f406b842f079234fc82a866d1a62446e0d2828d0cf9415669780d721463bc40028d291c4a41541138d2aa1ff01ec1498680a1bf437c87f8d38a1bf437c66c80ab016a10940a28ee51b870bfc5fd8f351f120eb4699855f0c7a3d4401e830d1b8634aa86fc153029e446c69c90df1a61446e0a28429084e34d47248d36a2133f7487fc42d1a81437e0b38d27028a050403384251a760d6476a8ee59dca34d276aced51b0335ac6c04fd388323f4a869c06917f63bc40378d29006a07bc01e8033083234ca85dc063084e01f407383bf1a7608d46978ef9212619f434c86c11fb2114c1ae82b0a127068c826c1531a453e0e7c18d3ca02f159c6a04fd986ba)) (q (ReplayFast.packedGroup 6 0x149407b8d388853009c011800501aa035c6a0843700c604346928079052e10a42a5ce83079200ec69f8449844e34a2214c0270046001406a81a11a4e0f0c7ee42d387b634e214bd25f1a610a26011802701ee3c5a10fc2e3043e152a138c3db048f08ac69f41f19a4e348c0a881c587b234ea008cd2b03d234d482786ad0d621aac7478e4f0df200447c18d2b1a6a07a482786ad1c9e1aac21b829900c203cc69380b51a72039c0dc8d3b02a6424c6918681061207120dcc3bf1a69004621b82990ace01840798d270746003400881b91a7a02d469c80e7077e1a148498d3a837303cc69381a7212a1a0469180e502a634bc69d82351d7504ce11a82290afd034614a8246816b029469a80f31a4e10fc07b80d11a76424c294846d026603cc69385f71a5e03946a0828f086e08cc69485e301ee018c0328005016a34ac4328d2d00f6098c76640b58bee34bc6a0828f046634a407b80b4826710fc07b80d11a7614a42368065000a34fc00a80d502660ae46974133887e03dc0688d3b0a5211b442f85c1054617ea068c0a51a6a3aec56282331a5203dc21f80a51a6a3be41168d2b1a8202d60798d2706ba07a4072904f0d5a1aac34f86c505624b6c28e8d31034a0722052c0f31a4e01940028445014a0dcc1bd80b51a7e08d4697813301a2058469d835d095e3b52099c2351a5e0dec69b807d06e634cc69c8427255a3be40798d2701ca3f2484985751a8234ac2f380610cfa0d7476840b5814a0dcc69980b5079a34e205ac0a506f60dcc22280f31a4e019400280d11a7602d469184af1daa0d6469840b5814a0dcc1bd80b501a314a442f82d31c7502962228065000a495c1d684a11a76029469585751a7e00541eb8d3901ee2132057c30b215e3fa2052c445075a12bc6a080f31a4e348c0d19290800b067c0528d2b000a34e4073827119b203cc69380af1a7a06fc0de8d231a6234947ea8297061601e432f844903e102be0028d3904e233640798d270a4610ac07380a51a5601840cf80af1a4606ec6988d25052e01e405b869f037102be0028d39085609c466c80f31a4e039c0998d35014a34ac0688d31052e0c2c057855f076621d42488d3700fa3aba138c0051a72039c0998d35014a34ac06883d9079e34ec6998e3d1e6a3b3c2af8491094e34f46a08d2320ba0a640078d3083e30d6468441b986b20722057c0a51a56001469c80e7015e067c14b830b0ec502be0028d3901ce04cc69a80a51a56034403e8079015e34dc692837b0376348c698800f09220eb2073c0e301ce0a220dac1f104e20962099c0051a7204cc09cc3c319b104ce0998d2302a6001469c83bf1a7504ce0028d3908520294695819f036a349c0738133093234f40de8d311a4a3f5414b830b215504ce69880051a7206d4693842901ce0f0c66c81331a7602946958297001e159469f8233027234a20dac0051a7210a40528d2b1cf206d40dc8cd91a4a34f469880e309321d52099c005077e34e205ac0f302620582002c0b50d1234bc0028cd9014a34ac1178d29252634c205ac00519b203cc69380a51a56067c3568e4f0dca02d46918133061234f4698829706b20d443268d40816b34c434880b51a751a460028e4a816b1ab435180b51a7e001466c80f31a4e0294695830506b21dba344c00519b203cc69380e5016a34fc0528d2b033e034405e869108da147434486af1a620d6c0e4869d0da60c14893858f064d1abe0798d2701ca067c356869f1fb11a462f18689800a33640798d2701ca0294695828b033e0d7415886c50d8e3ab4355869f039204cc69e85211a76054c69183091d2e3a42099cf591a6102d60028cd901e6349c0528d2b046a34bc14580e5014a34ac0998d3d20ba1a2403c80091a4a06ec6918d31016a0c2c3484133826606fc6914133837a349469880a51a560c2c09986918d1e0294695800519b208cc8244689800a33641198d29014a34ac030819f0d0a3a3c0528d2b1a620c1485b420f841e34c205ac0a51a56067c7a240059a62001469f80a51a56067c06880bd052e02d469181bb037e06dc6928d3d1a4e01e406f86891a5e17dc1ac86910d32072428e846c8d2302946958061033e417433e4689816a348c0db8d2701be06ec6928079037e34f40cf80d1017a0d6c34481c90a3a11b40528d2b052e01840cf85e30eb2350463586c08d1302d469181b71a4e037c0dd8d2500f206fc69e80a51a560a5c030819f0d321a7c33e928f086a157c3448d34816b0294695830b052e067c05a8e331a4e037c35740b58d223a3c0528d2b0616001469f819f0b0642b40708d29046234ba002c0a51a5602d406f8d27036e06d46918d251a620c2c7198f4f0d22393c0028e8f0ce6472c2af8fe88ecf0f2469a40b59dee34dc03e80a51a5602d40cf87671a813bde6c98eb387aa34ca6c9c40b072102d66a080ab016a0294695819f087234f40df8d431a611a262188d92814b067c96f8689014a34bc1148cd91dee01749108d311a7a19c48268d2701be3da469181bb1a4a01e46a08eb308721a02826c1b70b9e38ca052c0a51deb039407082899a4e03cc66c40a5814a0d5c69840a5a5be1a240cf82890d8a1b1c338869f2442336407982251a4e34a40e48ef5014a34d277acd311eb23bd469e4f59837e06f46918fd51eb13bd60798d270a4234ec09c904c814b) (ReplayFast.packedGroup 6 0x34a41ff8fb0816f01f46bb400d8046009c00280d701ce035421f8d388017002c69581111a6a34c4087800d1dea34bc14f8d41016e1584123400d9a62044469a81010026348c08788610d261be4756800b1a5606c424c80791a4a044c02f8297005a3b4c87f800d1a5a0e8c150855f0442350418a88730c72193442941158abe41aa005c13f026634bc0888d351a82159c08a80131a4606c424c8297020202dc0058ed2822b044469a80131a46040414e8d2d1a620c2c08a88608267350477a80131a4606c40888d3509320a5c086c5671ee223e41d140799a8201e469580131a4604346978ef50265043614481111a6a01e469580131a4606a4080829d1a5a34c4195830b021a1d42144c1111a6a01e469585670026348c1448309016d0a260098d2300f234ac099c30906a502de0888d350026348c0808023004e001406b80e701aa34e421f843b1a7a394469b4079822234d40098d230202008c013802d000a01e405b80d701ce3bd469c8d2f053e3c0478a82210876350469e82ff045634dc69f85611ca102de09980131a4602dc698413382223b9203cc1690852004c69181a900f2044469a805f052e35041448133086e089c66c867d1a5219b477844298222004c77a8d2f04560a221a9c1111a6a10dc0098d2300f206a419fc101052e197a05bc1a900f2017c14b8101016e393c0878e90851349cc43f857b0c2e045a088c111021e34c20e1c43d1a7104fe00983091a4504ee0098d23004e001407e8d311e020c2c6954137861234aa088c111088a34f40098d23084a06c421e8d3901ce040414b84411a6e01f432f41118026348c14b802f000a0eb41d784910abe04fc69c811119b203cc1448d270346086c75c8d2a82230444697802f075a11e424883af0026348c0808137094234f40d8813b1c9e3bd42af80131a460a5c5fd928f1a5606b40898d411a4a10e47fe4137822234bc77a802f075e157c1d682971a7604dc727928f1a5615d40d0c3dd1a7d044609f8d39005e0ebc1d68023004e001408880fd0e863c1c266413f805e0eb409f8d3d094234ec05292dc82db34f425081c4827f039c01783af0abe0eb423c84910026348c14b810117f606c42158ed300f2002c6928d2b022606b209bc0131a46040424881368223004c6918101005e044414f829d1a5634c469683ad075e12442af903f022b1a3c82141118026348c14b8101005e008c013800517f603543a1927501ae03e469c8cd91a4e068c32f80791a4a044c08a83db0ae234fa087c5cf0027004c6a0410d827e1aa2009c013021e34bc14e829f1a6234b4695810d0d5204442af83052085044608686a90026043c697829f1a5634c414e8d2d022234d418287508223004c0698f26821b04346928013021e34bc698829d1a5a0cac0888101027f1a540b6410f827e34d40878d2b0026034c017821b075d04fe080810d1a4a004c0878d2b1a620a84696832b02223bd403c8297027e336402e8437085104fe0868d250026043c6958d31054234b41958d3101e6349c1ad8ef5048a0894694410f9dea044400980d3021a349403c802f021e34f421c813f19b2068469a869b03573bd48528d3083433bd42b390991b6234a209fc11100c204346928079052e1a14747813f1a6a28bc827413f8026034c09f416b87ba34ea09fc02f027e0eb2087c02f02d610b421b8d39021e34d20b5cef51a6204440868d2500f2004c069802f1df6152a088c10d1a4a06ac698410f895e38e2055ce7f1fb9004e698810d1a4a06ac0d08d2b021e0a5c0808023004e00b40028d410026035c07380d51a7210f421f843b1a6a34f469b85670c9a044424a8d3b01561d0438388eb07da16841a98d2c8157039c69c843f1a7a02ac34b86d502d613ec0e181511a4d04467ff86f509fd004e6a0810d1a4a06ac0d08d2b00c201e414b811109521a1405b86811d1e1b54379833f092215dc69a85670746004c34145778922043469281ab005e12bc2538d3d1a7619347fa8f4d1a710cfe0868d2500f20a5c0d581a11a56018425486850e363a3c01785771a7a0cfc2b383b11a690cfe32681a11a56043c0868297005a23ac2d083531a5a410c17f833e8aef0684695810d1a4a01e40d584a9005e3d242a5cd350ace4292254c10f021a10e421b84331a7a34d469b84a9121d04466a081a11a560184086802f0abe0444308863b0c6a18f419f854b085a10dc69c8e391a69152e2d0855f1a8234940d58079052e00bc00d8023005a1a1405b871b0d2e1a7c2f0864d1a7a152c22192a50b7216fc8d382568a9706ac0808023004e001406a851b0a3a078c0b68d270686072219fc10d1a4a0684695810f052e00b41a98d2d060a0cfa088cd41021a34940d581a11a56018403c8111021e0a5c080802d17f618742a383531a5a0cac2a58429885202da2a5c10f021a00bc21c842d086e34f469c8d35095238e2214c69702d90d4e19c825e867f06ac030807904820cac821833f14521ab435586e50d02175c1a941a1827a0444087802d17f608840d08d35035b15dc2bc861c834300b4110810d1a4a0a5c214813319b2152c0d081ad1a7a10fc95e454b81c234bc11592b0834304cc66c8d41086e018c03c854a8267350421b8063073a01e40798133045a349c6978d3f03420d7407286850cca3f3a214c023004e001406a842919b2))) (q (q (ReplayFast.packedGroup 6 0x34dc6d68eb2816b029c69f81ef0022336403c80c500d2002c1ea8d3300b200cc1b98766814f01e41508d2d1a62350400680a71a6a15d443a80b51a6d029e03c82a11a5a01ec6988d41050e003477a801119b2017421b80a701ce34dc6d68375081616841ca8cff00b21a1469486b71fa1039e03c8d31054234b46a0800d016b3bd415185a3044e0d5c35940a78022044466c407980d2001403c8d391d6234dc05a80a71a6902d603c8d3900d2001421e80d50056005469f85751e99029e03c8d3900d2003400280a71a7a10fc43280d51a5a35042d180b5087e004466c86b508d902d600a8d3f1a5a3bd42f18ea90891029e006801119b20f241e38d3f1a76350405381a70362349c0a88d22814f0a3c77a801119b201747b6866d044e3bc4694407980f20296008811319b101e6052800d1dea004466c805d0aea089c0998d291a7a00ec2158d41051e04ec43a8d3700fa3a0a006c0791a7234bc053800d1a7e08c41158d291a5602d43368e9f20a2350205ac01119b2039c77840799a5e02d403580a7001a34fc0088cd9000a2fec2fb843d1a823c1c2368d2d052a08ac69581ed046208446948e9f007619b48518d270a5e34ec1e98078816b003469f8d35016a03cc2fb846b0022336467d841302230ef46994105881611aa079c0a51a7102d669a800d014e034c06680c71a7e004466c8005046208ac6948d2b0076350482886b11d3e1be433690a31a4e0f0c69c8f15087634f469b86c91dfe3ffa053c0a71a5602d480b8d34816b003469f855f016a34e42fb859e816b004466c855f016a11041e78d3306e63d8c1d840b5802233642af8e3d228902a603580d500560eba053c00d048d029669a8023802204e2006c01119b2005400680231a56044405281c91a6902960088cd904e2070a011c5db001b00340088cd900d61d9a006cd41002a161c0088005014e0034695857f014a3c1c06a8d2d004601ec1488d310d56004466c83d507ba34cc69d8ecf020a3fe469e400d802233643b3801119b20a7c00a80050019029e0088cd9014a1d9c008865d19b1029600a801119b2001406983c9001a34d2008c0111a7e03cc69380a51a5e08bc1148d291a5602d405480a701ce34e46a0856320a21ab43728d31060a0d641a8864d035102d60528d2f045234ac1cf8d41002234fc00a8005014a34bc05a9275084a08a46958061045e34a40798d270ac64144355816b0d02069c69e843f2126111469c81b91a7505ae69f8d2b0ac601f43cb8d37088215fa05ac0a51a5e08a469580111a7e03cc6938287053a35046988d2d0ac60694718842d087206a469c40a5802234fc00a80f31a4e01940028ef5016a34e407b816b087a03541438d41041e089469580610ac60d7414480a51f9e34f4362866508721aac7b78684841f004469f8d410bca005403280b51a7203dc002816b087a03541438ef5054603cc6938d29041e34ac432821b06c234b413e835d051201ec1318ea90f563b342ea895e841f004469f85e5050e03cc693856303d2084435586c50eb234c20b5cd3502d6004469f81c98ac235020b5cd35016a34e407b801100ca00140e4816b00f601f43cb8d2d1a6e10ec432857e839310d40d4416b81e6349c698835b00c63bd40088d3f22361b0496b40b5802234fc0798d2706ba02d469181a3041e004469f8ef501e6349c0b581c90d42199496b416b81e6349c291816a816b004469f81530169083e1e08d3482d7029469e40b587ae34ea008c0f31a4e0044691805f034602d469c80e7046a08b41198d2f1a5634a477c835d061242dc35686ab1d1e393c34f86c51d220a4c1588009089a1a1205acac51a82004469180f31a4e02d469e8439046634a40d1805f1dea08b41078d2a80233cc40b58d391a82004405a8d3d08720a2424880f31a4e148411a8d2f05261a6438c84fd0c9a34c2149cef51fb10a260798d27034e06a605a8d3c82d700440798d2702d6069c69e84af1a6a42ec6838d36802306a469a81531a7608cc6948d411dae00420d4c00502a634ec0798d2700ca029469e81a702d634e421e8ed506ba2b120b5cac502d603cc0738447035234d40a980a51a7a14dc21580f31a4e0d740e486991df20a8c144867d00c22a72144c361102106a61df8f3082d703cc69385271e6104fe0d38d26827706cc69841339f920712088c00502223c02089c3db1a7d044612380fd05a5043e69181af1a8502de1e383d3236d02be6aa8cd880f317d4699402399b21d9c66c80df1a4e008c6918ef51a5e0a7c6958d410ac634c40738d39014e02bc24883d5214e34ca011c15102d5004e02e8e1f213a34b4694807b052600ec741400d8e860b4a005c1111a6a01e4692800b086a10bc6bb8d3c8017008c695800b1a7a044469a801301ce3bd40068d391a5e034c09d829d1a8234b42b3904320de043a009c0131a4602dc0d78d30816f004c69180231a560c240058d3d00f2349405b8013067e348a011c00b1a7a008c1508d2d1a8201ec14b829f1a5e3bd40098d2300be34c40d786870e12043e03c8d25022234d426c83ed1a6d008e011810f19b204442928d34821f008c0888101878634d2011c00b1a7a003403c8d25022234d40098d2300be0a5c0178023004e001469c8f13087e349c06a81a301ee336426c8d3700fa0dc433f8f0f0e0600f401d83e91a66) (ReplayFast.packedGroup 6 0x17343a79122872b01643e4820a86df0e4496a839686a7155c36782f286a3439c1a88a3d06462a321a8c31d063e2c8a1a7c34f179a174c5e8434f8b9617345e5434d93920ff219fcbcf17ae17245ea432d80ee0174346432b9ece16e42df8e34861f172c892902c861b1734057430b8a5e0c62180c057072d0bce16a82f285af14548cd42d385ae1d5a150c4f322450a5e28a902a852707e4916428983f61c8c36686050aad09f67eb86171f6909c62648f7484c70d0c76e4249871a0e2c5974247956a139c55f4215970208462738bae841f183c8b341f380d6492a003c433000d07c67a883ac83df068c33341c98b9647a20e2c0e121460d7496641c380ba0a2c74141b9848646b20d5c3cf1a41042e085914e8353078473d41a1843248ba0c2c5090a6e10f425d417189960e841808e7682db169c80a832c82d70b642428716827f2884519413ba4de40c209cd04513cd045684181150b32164c5db4115a10604545e141378a0e05c2099c5bd20cd045684191e2822701e42cc9026822300c4850825c821f0fdc7a1410d895e3d82080c14105c20c52079c9071e95039e2a483a90af502de2e28284816b02142218ff08167289c1e78d18815f162429e847e815b282c2c78a12801b01a400640ab85aa07ec1998243218e061417940a784864952052d20d02b901ee30a8f9280f316642ae40238b7e09442db40138e8a13bc872401181e20272007c5c52461002e0c4876a8013103c41c801f22e9001e1b78fda800b16f47b34001800a348c0088f330002001c07c80228003001c0009109000a348c0088ea28003001c06b801119b200146918d31035e00042c18d2a800300146918d31035e004466c805d000e035c000867d0cda0024699800f006a00ec69481ef000e02ec05c801119b2002c0198373044e4ac469a400f800a348c69881af0022336402e800701ae000474140098022336401e800e800334c40028d2300020024373800f800e035c008806f19b100360f78fd2800b001c00680fd1a7200140088cd907b234ec2538100801b00140078d35094e34ec697800d1a560a2c0088cd9000e035c1ec8d39002602dc34f855f251d004e002800f1a6a12bc69e84a71a7634bc00380fb1a4e069c2908292801f004466c8d2f001a34ac0028491001e34f425283c71a75003e1458007086a003c0d380ab1a4d003e00380d7015d00360028007002233640068d35094e34ec1ec800e801b001c06b801119b200343368ef125ce34a2006c005028a34bc248800d1a7a3be469884350dde001c06b80bf0022336402e81b30cfa0454009400d800e004400580ab1ea5001600380d7017602e40088cd9001600145fd8147001a34d403c8d2f00f634ac187830d1a620a341ab90d30cda19d437184610cca0aac0528d2903de3f4c08840a584c20d5c14682ff000e030405f801119b20014131834d1a5a38940f982571a4e0ca40f18acb069d01ee0068d35202e01e4697828b002233640068d35001600140a390df05fe001c06b82131b6a0f241e18e9f015a34fc7ee866d20aa349a03cc00d1a6a4b4c003400d800e03040088cd9001a054479a807922d603fa03cc00b000a051c00380d70182004466c80fd1b86008e77c8d2e801b001c008800d001f3f740b3400d9a76004496e4007802233640038d35001e34e40068023088a34f40d381b103e1008e011800f1a72001c69a801119b20f3c51b4023801a003c69c80071a6a004466c80231a4606c40b64023801e34e40038d350022336425381c4801b003c69c801119b245140038d3506e6008c6968083001e34e40038d3500d600340028079075e03541d682151a6101e6698800d00f234ac1458ef50022336402e80071a6a110469b84451a7a3fec360800f1a7235042f38d4a8047003c69c8023000e34d400680791a560a2c0088cd91dea017403d81ed1c62400c2af86b70e3621d469b8d410b46179c6b182490bba0d0c698400f800e34d4052800f1a6e01f4053800d00f234ac1458ef5001e34dc03e801119b2017401180071a6a157c71f8d33007a3a0a053c023001a01e40d58d2a814b34c421e8005035e06cc0d28d231a7a349c79784af0a5a212c28d400f800e34d443a855f00f2001c69a800d1a8234c40118d2b0516004466c8ef51c9212440078d23094e34ec0d08d31000e34d47248023001a3bd403c8d2b051612440078d2306f610f40088cd9251e1b545424023801a01e4695828b1dea004466c8023021e34c2011c0071a6a002c00290df028e12bc82e8d3c800f002c002800701660294053849121be051a003c01119b2002c00283c71a7602d400382ff0046348c0a384a502a204fc69e4023800e01e409b400780f234ac0118d39202e004466c800d0516084c74f866d0d621ba437c80b51dea35041e38d3b00de001c71283a31a4e12440a88d23036234f421f8e472002178c32585de816b01e46959017001a0a2c0088cd91dea002c00280a5014e12440a382ff1b69029e05a842f086a34dc0538d3c816b003403c8d2b05163bd4057c10d1a81029e0118d39087e004466c83bd0d6a361c23440a5801a01e46958011015d01e60088cd9014e34e408080a71a7201e4069801119b202944359144814b029c0528d38814f01e41508d2d1a82003477a801119b2029c69f85e5016a34a475485a10b46)) (q (ReplayFast.packedGroup 6 0x5c78942bb802e0aea101c0170405035600b80d48067005c019474f846217f23a2c5051f491d0609986110cad1cc672485848e37187c43d471983f2407238bc53d0c6247e2383c48d05111be629d81328deb04a47df46f38a0a1cc2377c54724f90946128901c8dd31e2c7ba46998b8a026c14142518d321caa011c2511efa008a373c83124151b961b78e5c8dc7005c23e91dd00651b5619180ac8a9f005c2a746d382461b2600b90228d8f005c1008a410a9a1a3a31bc5bb0bf504962de841e819b141429940cb802e04b409240c9877a3692012c635206d005e012801703ca0d9400b402590aa00943e3905921b9009631b80250f0d02ee3bd84d680cf16f47d640658b823eb2012c01700ce01940ec802480d7174c3ef4069813602da012c12902b9005e05d9059002e0c8406587eb004a13bc3be402580ce0194094815d03b6215200bc0bb20b2032c01280170fe61b1c400834100d603241de839700d2019c0668d5e8d8f0b6c7c9879f09de210a065c06700d20c4486b406b80d601a403380ca819b0c246cf40cb8fde3582064c06900ce0194678830919b902ee05d87c300d2019c188915881771b2440f86d3102a08143d681f90196019c03286c71f7605748da87f91fce02ec06686370192114c2748f9319fa201430c82431fae2072066c6c9103e13544058823100e189c3a440bb819a02ec79246c782521b1a369d22d0d8d1b3e2e18fac8d931b4c40c90590fce45643e186c90ff21b3c41483490f1a41648ac87c30fce1b243fc86cf10520d24035806900ca009400b87ef061233c41de83971b3d1b3e36786568d930b6c36446d380d601a42ce857e8d9f01a403383110c2a45643e186c99f261b1e3c184ef100d1ade29e85890aa907760ee92188d6b186c23e8255067913de27b8d1f0f9e382a359c33f1bed1ac611392d889ef41d427b8d1a8d5f37dc6f585a31b751ab626a885c8d43056c29a469f8b2e2b4234ed08d177e165c5e8469b96a2333a34cc6bf1b211a5e1dd87dc8d2b381470683b71c251a4e040868e800f1c0c003469181ca0d7483d869d0da60c9227ec62709f909c631382708d1f187423ec47d08f600ca07fc07303c603fa346cba717511a26070805d051e10dc74145d796560e345a045a18bae168446946859c0e37042d18dfe8d07017c0308d5c8d0311d425b467f83f646c232fc65f231d199e2618b948cbf13bc44345ad8c2e16b4271465d840a0bf21a7c0fd08d90cfe1a7833e8c9b185430c857c8c67107c84d841a831b163429e818c8c0b18e481b45ff87ee00122fac1f10b0917be25f81608bbf16742fd45dd811e3ad475f412f805e007c09745db8f2622522ebc5a1115917560ff8207006516862d088e7069222ba2e8c0d92031173e1a08d748b4f459448245a186860d04460458391ae13bc27388da8af345cc4e74577974a2eac26d8bb28ae3117c2ff44b59eaa140425a45638a0246422a5c475096a1372162c8b7058912d623a8f7f1ebe12d229bcb110fa62812293c94d12a51496502915d1785148e0b48faa8a170d0c72a44ff8c321854876857c89fb18a43118a6889f7450c3198a908657151c19544f787822022266c3f3122512ee2dd91788953185c935449d885e418a073c63b01cd12162e0912a88ff135476044798c761fea237c06910c911a6325920888c316ec7b3444d81e23daa14cc2991d7911263118b8e88833924853841e820b10ec082443581ba42021fec613217902ce0598a27078e0efc1dc8d10816702cc1fe83d30796345a1fecdf907b2343a059c0b31bf50fb615184470be102b605691f113f102b650a83fd142e188c05684f307da284c4ef8435097e14ac22684d50eba27b48d583651c4e11cc3b689c30882448c89a813108c110d605684350a0227b221ac43506ca10d44ef84c508e60ff450b80ad09e60fb44e18441064204c44cf91ab089111064e18321133e0ff450b83ed142602b427991fd093a173422044618622087450544498eda0d646be8311045636221fec50501590aa6328846f0bdd02b61fe83ed142602b450b920113a6112415489ed09aa14c4299845903ca270c2308a0b246618ac2e691351cb111864e18a150642267c8cc81451c590aa61548a1488930fb48d58a1485530aa488a80ad142e18b41fe83ed1426079429984bf142a166c7c887650cd20fb42248a1285530aa44e189df1f4e23c2224c89f06d10aa60568a1707da0ff43168a1508c21d74713844909f213dc3b286692402274c50991ab055219342f542a987da284c1fe8e231276171417f80ad142e1f6c328831b0ba2282c2f882a9043a1d8c63786488893285c224865288c302b450b862d07da284c2658f90889b0fb450984bf1f21112650b8a13068626c4181917d141511061a184408853076c29a40ad942a02b41fec447086a14d2056c3ed14260ff425f8e53206627b450580ad22761d9437e89df1c2e0e3450143fd8a660ff40f289c287fb2854214865487db0ff41f69195086b076c21a444193620c0c5054435914a13bc4ef43ed87da117c1fe44298c7243a21f6c3ed142a13444ef43ed885217e42c38a1507da1d7c391859d1406282c29e8555071a277a215c53d105910a62e083fda402274a1f6d025142e142c86089ec816702cc70443af9e1211ac29843a39c3e0cda1cfc2a50b1e) (ReplayFast.packedGroup 6 0x4694548876a95270ea431d83f30af63d84119924695230ea431d86b10af52a3e5088b2704ca2a1647f8a71899a00b22adc4cb09a2156c5274a6995b213a45804a6594a6139c53547f993421fe2528c2db0c3e3ce494c82091f7929366e28eb71b51291619088fc94830d0c8814a3d96fe13bc4954a338b961d2c94d85ec91b3236457148e385b6268430f88e293ef249c42e902d109e1c8436c88fd13bf131446cc4ef11b1233646684ef1561249e47084ef15d524464a284ef1105202e293880a805b1df401644898912139c8fa48e38c6a1a3a467c9f709ce27723c3cb7f156e2bc471089788d93274427689dc805b1e1c01686c884f309e47e2488f917a249c44788e31c42233a369c6d31f752436532832115f523fe1048ff691fb272c57848b59166131445a4807900e139c277890c900f2d7c27588fc8f5f28cc3d7880690933ba4277910089e313c442488fe89e313bc2788b2c91e723cc4ef44cf899e13144f34901922224042758b629223139c27789109473294c2628a5e92c7189c3148a648f17172c5dd41bb837613960c8815c82f705ec272476782f6138a0bcc02f00361e2c3b3824d02f20352101c2db04063eea4a1c94312c5282e674823c93f30c848788b0091f7282c47d48738c4a27e240ec81d10e62cda51bca130642201247dd11111f528ce3d788fc924b24942778b78933b267418f9148933b28e4191899c939b47344e64a2f905613b45268ae106822a9a513c4ed15b128565138a4509da2942096c12d0412080450a4a2789d2139c5214a1b9616139c5784a1792164612096c2f705fa04b43be4a158efa032c17c4905864628ca47bca15120a13b447b4a1589de13c45994a13a31a13bc87148af915e13bc5184a118b060c8441ac83514a213ac4594a0b89de43f20eac1d5113d272e4ab8a95014e2baa498ca93014e2b72458c2db1c9a3e1419b489da32624c244dc805113622c418f889c916313c418f89ca913713bc276831f113520164028a4309e222ca402c4ef09da22c2330c661100a2d72501c0b1040a0b048b449f98c4e18a453045d78712175a4f6ca77063e28024d9d039151d24f6056893d1366029c50d4021804241cc68783cd1a2d27a619188ae93bf2cbc278890093a713cc2239222939329c458348f389de13b4479493b863e0c8444c491589de139c48a490b89ce04ea2edc5db115d241e5198323132d20d6277883490bb07c442e85990b3629ec483893a91df132c2688b5291db33e458a485d8b3223b48d488ef03e221744e487db1215272642e89c3864226c627788dc91df07c452984e714d623bc3edc61f1f2604a43ed922c91db16640f887d90b32161c8e382c90f3617ec2e088ec933f104c1c8495f89a22b9a4a9c4d114a5253618f90da92770c84588485d86422172489c321161d242e19084e71601241e2cd859923521dec47ccb6d09ce2e6a478ca5311df13bc45c48eb86c60d940e882ba857f0afc039823e9087014402a819c8b53075c0ce44e19086467c44e433384860ccc27085a891b70af476148d791ae2d8c2748b2e91af139c59d48ad89e63652452c53502ae14c244fc5070a69221e231845b01a91c5e31c8716900f13b447747fb864627720f8c593110e07c440385990ff5221e2c981f10b32245c2778b688dab1b5458b44e588fa1392435c32313d5206e1918a10900f201c3cd881a903f207c5cb481b900e161c164881b06d207642e0886a90e713b45ae414182820c42127c24f04fd21ae2cc88ec90cb187c83e91f2837b146c0de84e28127024c06a483383ae049c0ae41f1906607c2430c5c1231121762cc8ae683e308742c384a90afe07c4724844509b907c610e863d0c9a15f42bf860b03e121562be857f0a923c62429c071109b1e5c2be484389de4682419c21d0b0e20c63269166900f1664403482fa06a2bea404c63f09aa05143f74807822a20243bd8806905b1e5c91a48098b36087458880150b0e12a4404863d043a0b9430f80f302d520a6098849e85cb0b9493c47fb961a39cc3fd4823a2522812403c8070b36139c5b6481f89ce2da240ec4e909ce2ca23f2c7e513d11f0e31c87c290334084450481588f63e8a408d14d1411202e5878877162920261918a04900f166c5cd48058cc213bc485420384060bda400cb0d0ff70c8c500473988be01a4007873920c91fe67dd82db05ee0804104861f0f27042c091879283931d7c39b91db03911fce1fb84848fb70b7c3ed45718b8215c23f7c5010d011fae22f85388fcf0f9c7aa47dd87f616c23edc1db033a41f479f929524e2491c29a47d3813606623e7c5cb0f93090c3ef46bd8db63b622d5c2bd1cf9156e1908d6a83ef07dc12e42cd859a398a202c53f0dba1b7c38f86bd0e6a156c86384050b551f1e1208fd68f871b1c8ce47ad85660afc06a47ab817e390a288c5110cb51c5e288865887db0fb483241cd82ce058c0e68146814b08cc0524617847249d411d45f58c2e186c2fa46b588e61c5a051c0ef0145005e00b86b48d27005c349468f802e1a3a23ec01708f9175600b85d48f3f005c8c040b5802e02d2085c01702151e5e00b90a88f27005c8b6416b802e05aa3c6c01710651e2e00b91b28f0f005c41741d7802e075a3c1c0171a911df600b92408edf005c8fb476b802e29023b3c017234d1d5600b8f068ea3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c36d82d31db214f45908025162d249e0758746921b0c840758927118e23f686c80eb864203aa141c08300fe0a0a149c5f324a103ae4b180eb0526257c31489691386272c4a688fd108226c247ece53012623f480a890c93970a4c4e180eb12be26847aa89c987e61b4a4e1c58312d3258c4af80eb0252270c0ed89689387257c91681f910ba18a49138f7513f1258e4af903b052525561c3895492bf257c18f889909de26e24afc96301d618a442e8a1709aa076c8068351230a0d344af914092c703ac1498a17129b13542b1429381d60a4c4a68963146e26ae0ed812912d30674004c4d51eaa1404004922292c70c844a688c71425257e3ae8e270eca19a42e591cf13a617aa4a6c2c50c5221744a691550716213a149c321237e0c8414948d591aa2b542748ae491ab139c2768ad68527257c53488d50c5221741498f7492bf04ec27488b681d70c8407546f583b61bd249bc4d10996275a476c4cb155123762658b56908713b44b444cf9266139c49b44c9899e275c26489d88eaf26a427389aa84f702e406282ce81d703ac13d86cf91ba13bc573427b938603ac314885d04f61d5c29f86290d9d1d5e3ab875f13be19123abc39b08e62362367cae315da024c57485c902e109ee4e180eb0c52217413d87570a7e1c8c46c895f203909ee314885d0eae217413d89c30d9e210a3abc75f1ad619121cdc53f0e461d5c80e82d10735210e29f87230e6e155480e838703f2393442188ed176212124afc1f90c5211cc954875690871c8c4b1895e8a8b14fc321427b81d6160a127c031058217542e1824e81d715140ed89c302520be49169007033a065c421861b0c321df47e5815d01d61974050809307e615b41d9838504f63eb24e1c629133a25324d9c50523292676420918492c740bc4b1495f92be2b9a4aac1f907d91c661a491028a8b18a442e8e1d0a8a19143af872312aa1c622a2c85d15ca2bcc09d847302520be417e809305a207e45818b010a8a456a38cc4e7230a2b9c38c82fc92c7289c573495fa3062b524aac129063e139c4dc4953a0ca1e0c00743ed87da01a24a5d03b100924c651a84e71461246659684e916c124364ab8aed15d206e454a48ed952a090c4ab469983f20e1c34c48e3853e0882369c2db0da505e601381788fb739cc3ed42cd8b820b3227dc62709f5235e30a90368d5b117c84441cb8a1a1ab20e1c0e1038505c62c9817082d7187c0b540df81be072a466c0e52235223e1ed92c88fd70384742478781f636823b5c99d15051d2617490708d331a649038f5c8e8f2c142d4c4e715d5024e049903b0b511af610d82b3046d16a604988c70b5216ac59345a981263e744638a3689fb13442658a4e8757379468583bd1bbd072614281c905050a9e34c806903930acc12f41bb856608e2049c245039246a40e4859d0126268416d87f90da63eec7c98031003e15240dd88b1019e034c15c821b24d208f423e84dd24a6055428d87eb146d06ee2a4801f0062238a049c1c90b3a024c3ed8861146d024e0e4859d1096217404984fd142204a491681f916a2135c3228d591be61d7c29387230aba3dd4246911f14dd024e0e4884b0b3a18ec1538a111f2604a491687a70c320b7c3b583ab08f2086c11281d70b52065c0dd8092854f0e4450a8321244e0a9a21ac38d14850a9e42e86290c8a1d7c36d84350642272c27682a68b9f0e341c58aa2886b21744768a2f22261e1a153c93112a901de03b8434839309142e7877b0b9e072446682a70b9e0724480922d03b204a446b826511fe00b42a4802f1525173e0e4885d0d7a258c3a4890d0c8a1d7c39186db0b9e0b6c7268f9303f21d1c40545cf90ba454c73084ef111e04a491681db03f2065c80e8169150e2b342e78b1c921b243473046bd839221743fc87491366394c73084d122a619146c792830ebe05a45438bd30d7a2b32486c4c512191d1e42e8746919b03b4480480b96da13bc48c47499392139c7304747822640741c68b7a83930724122c2d91dc10726425885d0e8e13f446682451016476472681f9122619143bd866103921d2488249138ef62d42405c2450ef60a9e26b8a8f025246e2122c8cd09fa217412289a105b61b4c7268f9303f211ec2ad86450eba28dc71383f309ba13cc83488bb223e1d244894245919a13f442e855b048a0a9c27e880b223e0e343a481f9245a0c844fb48cd89fa21744a588cd0fce19143af87230ef621743e48a8f0f9e1c64916494b90ba0b6c7268f9303f21f9c322875f0e4628f480e8b7109de2472466c4fd0fce23b44e18a5d10822a2a3f3c4cb09a22d6a3e7d1ef17591f265b884e7173d1d1e425885d15221fe43bd87c90e8e188c3e78245054f22ec52b8a79245a07e43a44245a04a1d7c39b86232206172c7f08527128247a41538f75054a090c12247cf90ba40943af86231016291488f874903f248b46c7816911991d1e3bd87f910ba23b43f389c30e8e2a2a3e4c77b0ff213443f386230f92254c50f894514ae28c41a187ce8f93447c31185cb12960c8454a8957243a1f224a5c32112bd1f9e52e83210ef62bc23a3ca2d1296090c3f3874690172174812875d1c4e188c190880a9387217431486450ebe29141908b20919b1b6c76c89c3119a291636d872322f629124e1c9c315592a463fc8a8f1f2604a4916861905be) (ReplayFast.packedGroup 6 0xda416f81431c9a0bdc02a82fd00921df416e86190c2a186c0aa88a301760d5417580f50452498c23c8159029604543b084b9115e3ddc72281f310ea10742dc87f711820f2c342927e8287015417e815522c501560a18e7300a9050e0a188c700a90e0e23b83830c3a10742a685c68287050c74a8054828701547c988b505be050a17aca6b157a2e644be900b173d050e17a805501760adc163820903b205740a1819d01aa40f413c48b5a45a0152456cb6b07122d0a41fc9830b2e262a3c9c69f158501563bd80551f0202ea39ec23f0aea08da02ac05500ca2c9a02ac2650e7a2c9c3c982f905ee01542cf802d107e08f41d184cc907f1e4c17b82f900aa00b494582b7099a1fe685088b08f270b6c542473d81762c9c39e820104121e4c17c877d01761fe426647938c3e0bd43c9473d81761fe417e812b14e112f625e814d09651c2e1de8d9a8deb18ec1ccc7970b0907ce37a81f283570e640d583dd07a20f5c68844f7907e421c84585ee873306ac1cc83d30796347a1cccd1507b2380a010c41b10ea0082195cd011ba20f0c6e741ab916a0cac1e681aa865734741ea8e128177402405d41d18612337c39e81d085bf26841cc41d199c6338205dc0bb03a20bf40aa836483a322ac05d41b5810a0fd401640bba35223fc27b8f4b04ca0bdc3be8e4d036a02ec11f823706c207840e8859f043603541fc832a817706d447f84f705ee186416f82dd1c9a0af4931870b1e9609943be80bb0ef62384059873b9c9216e2385c3910f063d1a27bc1b50c3e21ec1b188dd11fe06d411180bb06ca07940e88b510e160bd427b8265005a2384163873b115a481408a887289ef44fc08a84f691c3428423348dd91fe06d411382311cfa167c26b836903a21c2c17a81492272099401690a1164d230670c8b4d170248545d74435886a291a45ec5b30b6a02142a748b59c0a38041ed8d12915708bc1b141b5a35206d2385ce6f11691a8e07082b11dde01ba339cb551722130c5be44f7840a0d5417582ff1cde0c94351867311563a0438583608193032427b48b5a512058a439ce051a4220fc1e78f891c2506d643981b5116a22f417e815506c222f417e8e4d02b2052c42e835505d608a415e9267122622ba45ec85d06aa0bac11782251cfa2d4426b8da9040a0d846f98155060a3eec9308a4c91730c246b841b590e606d417b8f4b05ba22d4049823f04760adc11048b5916a21ca347c61f13420b6c34741b590e621741aa82eb116a06d40e881e103ca2d4426b8209040a027445586730d460c9417f8265005a00bc0a38d71060e37ca0dac873116a217417580bb02ca0d8448981b48fdb134446e41b59a4236241aa870b04460adc6ab81b50fda29346bc82ff1f9522d6049859e915f35c46d48309149922b615b822301aa0e9c2bf48ab9a4217446ab4883887a0d3a439c36503ca004a436cced19de0edc67544f789ee33da40fc41d164d20166a7901c89ef33cc1db8cf4819303241e783c31b4503260648da68043008427b473d879e0ef46b646f580ae016417e46138b8e3eb22c8c5910b2e207a000c5d11e7600022f7d08720fd17b62e58e588bb72b1c4c245a5848625da2b1c4ef1235156e89783688a973d2c117888a89b705548074493925213bc5be4487915613bc4f2441791ce13bc578440d8e461cdc81691d524050fa637683e8880318943138af6873f1cf445684da82eb423c85a83f302ea00ca17dc639043a40cc2ce885480d710042038d528013002403588bb04071034035800904063e545458a3b073e1bd452b82fb05ce298c0328a29098a2a1c1a1913701262a02206c06b00124a34524439f80d64362101c00900d629ba066c3570bd901ae47080090b4a033426a806b14a613b427785011eaa291c45c922303b604a4207819c80d723842d280cd09aa394c004885d05f6201445785631eaa0f9c1cd820300d613bc45e8883054a21b42438fe080d7002447085a5019a0bec4578e5304060e6c31188051eaa0fcc79086d300d5080e4028f5507e63c8428084d50406152a1cdca5d09de230217dc8c7135503360048417019a23c2035c0090b4a251452e8a1f0126090c1a1806b14a9033617d885d001223842d2841710e6033445788050c3e3cfc1cd84ef116a220c45e88c1054a3f821cdc00911c2169420b861f100a3cfc17d885d10e603344578a4f14b2251452e85cb054a024c5b38fe114aa1d2c1cf849307350bee00485a5082e252a066c8af100a235c4a580cd081a0bec0fc855b1ee91036282861f02ae40dc2988613081a1372066c505019a4a148ca84bf088e1914420876514b225143348e22882f002447085a50c3e21740ed8129033a176c52f8a531472189c276905b0c8a291c79f875d082e29ec7138a7f0a4e21da20bc4172509176e2d288e110ba21cc2f745a58fb22384004885d0a7e23f426a918509da13bc45b85db0a023d542b1922307ce0d447298447069a172c2d248fd8012241c313899c8bdf076c094922d032e07e47e585ef1ee9238600491bb142e002442e883514ca48b40fc8f750c4a2384273809314d91a6634c902c91c3024c8e24873812621ca004c321001103ae48c84ed09ce2ce2004c0eb161e249c575800909de2382004c0eb0c52243447e8aeb10ba0b9c0ed8129153e06740cb816900122be423984c50c8a)) (q (ReplayFast.packedGroup 6 0xc4024810b00aa4284035810d0222074411e838706ee03ac0f98df71b7a0a9c10240eb9286149c2c680ea847b0154085806b047a094a153c58d0b2e176c5e442538092428410186b2847b015485081d100d6012411e42498a7a15a47cb8556847b149c1a2838d08ee381c0f9c18d09ce1a345d381f30f9d08e65be85a51569081647c82f509ce2ab45b88b6b1f8625ca0e8c06b0b3d06361c1885b2241043610282a681d70d14293894320da1c84713872d09ce074441d839f160901ae03580e700aa042c02490a1040628ac5a884d7042a3f942cb8df280f721fc7c9406b80aa042c02490a1040628ac035834106e60ea47ae8b5109ae04447f284791bba0e345be406b8092042c02a90a1040628ac30f806b06ea3eb471784130222085403d8b5109ae11e46f68453175501ee00f802f00561bd4113922c80d7152400f802b00620fcc23e838480ab08e403d8373031a042c1a0837d0062015403588c704ba03ac086859111f1043623385970b1a2d1c1248ba3089e376a075cddf1bee1abc456838d22420e0a035c04908ee03aa02ac467047201ec1bf8373031a042c1a0801f006201242d880550b7e095c9318e1f05ee02fc11e80a102520674086811502b601ac8dd922704a6197419085631bbd08e603d837f06e6042c1a08238874f2da45b885cd16d90636085807b06820e9c2cf40eb8a4e250c0c687211c4e1cb40758b3e874f0dfc1b9823980920ea41d3846716a2135c11c8203145623046f64239803e00bc01580310b6201542df8257019e146c37140eb873e03aa09fc0bf141501ee08588c70c26007c2a683fb0b6216fc02a8e350062095c08580bf0142498c03d859f047208f409f815b1d3101ee03d8584886b08cc91644198f2204b21a0c08506f604b2195c12d0177153408880ba83a32b04585834114e904fe2338391027d06b69388dae82f715347f74125824a209a09fc0b304660742092c13f0692288454b410b8092187c17588ff0d0a268416d92870da639340fc8617097a042c1b9837d1ea218840bd851d00ca3ca40048339116202fc0678287013a10747aa84dd088e3d047e584f30a523e242b990b90abe06b4117832b0ce604943a786670b96130c5c94125824a1dd433484191b020f446c2835d1b99106634a85eb16450cae19584190d3a1d3c25185cb0b2e2f1a20cce111ae236a46ab8d891ba601f421981a3061203743b1432b9b5635cc6ea84351b1505ee34282db0c3e2684369810b1ea20df425e8617250e428445880cf02f612b426e425390a24afa085c4bd0c2e1a144d086d3005e23fc08580651eaa094c0a3847b09ba15b425881e301aa42841954383970644345bf432b809200244d086d305b6187c19586410b3e045419f84191c1e38541dc8e068657012427989a10da611ec72681f900624a1c2a4821b0d1e0e142bf8621070e161c1198231070605943b88f41024a0cac339874f0946172c333432b89261d3c25185cb164a2634152832a83c701cc0f181648963185c08584bd0d0a2684369804908f6137427980651c9a07e494388ff0c3e14a47948009116202fc04e841d070e294424986210d22086c2bf858707061dc4092874f0946172c26d44a389de24b2092c64f02490e0e391855d05bd094e3428617250e187c06784b8824b2f5c5928bc7131a2e1415291ea821712f430b868513421b4c018928705b623fc085812502f711ec26e851b01a61fe2092d2a302f5042e34289a111fe3eec36982db0c2e4a1c02483830c22042c0ac80730c3a40f43c681250012004a092c2530175042e02488ff0d0a4a1c4d086d30c2e0e0c7dd8031021612f425184dd096205943d583811e820494458461da546455a251c4bd0d0a268436988ff250e185c1c18fbb0062042c25184dc897b185c34289a113910e0e4d08fbb0062042c16d861f083212f430e854d116202fc324809d0b8239141c146978b2616645b445738d0a0b6c30f89a10da63d441bd85731eaa1902348c4d50c8110d6184869083a310d47cd81d11c060efc6fe46959b1a0d746eb44358d2a1a5c70083c11bf507461e583b91c1503260e880c880d704541c886951c2638146d4887500d622e421a474f9702172c5c246b38b3e045435945b98ac616e45b746858c2e019c47f86848b43168427783448d0b012400481eb899a07ac01641b591fe06d40024143805a11f40a1465d945613441a2c82b243a0d0c1a28a1e8c2f012451b865e8b9f08fc471823a8b8f3ca459345b987120e345a2456387160e34598454b8e9e17e2197c4f311d20cba26dc4ef125d12e679488b088f337a46dc85a31be9063629e8555031a0e342e78a4306822b5223bc9430b1a149a1fac59d2316151c6a38460828700bc0a140bd819e02f416742f78766497439d42df8ac62dba132d1971cbe08f20f9c5cd1741050e1fd817e81eb23ec47987af236223da05dc3f51e8d01562a685b8809717243c540498092015405d8e7d09aa07941178229046a0adc2a582fd05ee052c1328761030a143430b404980aa01247a584db1cdd0126025804900aa0764807922c80973e7c02a815511560bf2024c04900aa0af43bf865c809301540248225045e012c16f88a3017608cc07a82f90c3618543be8479028638ec0f98875103d050e1b4814f02b612e207ac05509b6012602a82fd02aa) (ReplayFast.packedGroup 6 0x29400b80f3019e18fc8ce40cf801a187c79f80a51ce6029400680f3002e0b647268201019e3eec19c810913420824019861f08fa0e4459380f50be6119422e80d510ca0c440a592b481eb0ce44528fc709b20e14308919c804f006401340f3801a01940528f81014a39cc02480a503e2005c0ba81f901ea112407988ef1ad61f9c5aa901d0e421ebc2688e270ba6445c47640f3814a005c0ba80f5001a082410080f307ce39bc95387a708f903d60528e73014a181459340f389e223ec3d787b111ed009e015839724f5005e38d800d814a091400b84bf014a0b6430f80f3004e268472686d3040211f4006863f1ea24a5a006c00d014a009c726820101e639cc4d0847d03f21b4c0a1801703e2012407a83f309ba23bc5aa87e70fda13cc885901c804f02940798e73002e12fc7c081750246009c0158085018e0ed40bf8fc1044a089c1cb84f6824700340ba820103f2050c0528f811ce603cc00b847d024605fc1f38b550fce23bc0f8880509a2216a091c4bf024604f40b182250621050e0528017097e181416b8b50801b050c4d086d32142012400b80a51ce60b640a189a10c3e3934104820103e23eec00681f901eb23dc47d87af142623cc07a83570811003631c905321860c54084800d0e923d4412b4143814a03cc0ba82011cde048c0a18081010601d42d688bc828703cc739814284af12fc11282270bdd05d67a580a4802f0294739801682e3404c0ba402d841a14f42b54017814a0b6430f80f3005a26847268fbb0da6080409181710c7a45bc04987970d26005a0b8c0a501e600b44d08e4d040211f40248fbb024605c40fc86d303e20b6430f82570c7e202436388070cc243d43128f7484af187c22486450ebe1c8c140880b04ae3ecc5ba4281889219143ae8e270eca19a415388fb0d9e0fcc26e84f3050224748918916854f19143ae87110ebe1c8c2ab90d51eea157429d87af070e0fcc26e83851e5213cc1ce8b73101e2e2a0b8ce4d13420b6430f87c2805b029416c8ee1009200b405281f105fe0bac7c084490c8a1d7c3ae87231c4e05c4479880b04ae2e0c5ba8aed15660d0c73a8ff309e63e3c0c6425789de10ac4904171889219143ae8e270eca19a40b886cf04ae0a0627783a716ce25ca12bc91d068223220b8c4490c8a1d7471387650cd21d7c17b84ef04ae0a0415388d915d214f42e68170854f486c73a82a7047a1eba140c723124a105c47b897920da0a9c7118387088e397212bc25705ea2adc1408aae85ef1124322875d1c4e1d9433487330ebe0bdc1958341064a236446f89030da209ac29e85cd06963a7c85b856a8683290490d8e750f5e08f448f432b8e6e1c8c492841711ee224c8368e2303720e1c2238e5d12550bde12b82f511a6232c140c5cd16cd02c648a85a6805b029407982d90c3e18e4058821d0126151c55585851ea200b2058c0a50c0a02940f880b10cc2201c87a86250dd102c605280f303e22c9c330880705021d7c39180b120d90a9e0c68b67054e253a17aca9509de230a153c975243625e212bc88509de253a075c447081902c61c380b0814b015412b804900120a9c282901b242e04b4018801f0dc501ee7c9807b025248b40ed80a511fe03aa153c25700920154004827d146d095e024800904ae0a9c17a8a150642235217ac79106550a9e0248a10852729ec2c78a76800b16f431a80051c921bba13ec5051f321d1213cca9909ce2a5212bc9a104ae01ac09642578c3e171a129c24102d209f2067c0cf04b20cda11ec4f31f1d044607e811084072cd42768b5883e710f46f141d181fa474c1674161945605820dacf890bf105ee01b81c482c30eac0b08d03079237620b0c3d50776341209fc5b90d2e164c2eb4111a4ca0b3a086d23d2171042e6bf835d1b8d039e5618243130502c679b80111cb9015608580550fb602c203dc61b0c2a01ea058c0b105b63e4c08540b18162039c0858049040628ac35940e782163e4c05880550216186403a812d003e039c4638129245a076c052806701d7067413c80a124e204fa073c10b0c2a186c03d80548163042c8ec810b1f26012402a80b10216060430d80e7118e04a4916900703b604b40ce81971f9605740b08225045e49c435281b502220d041b982031456137429480eb0d3a1e4c41f82431b660f346db40eb8d0637ac6c18def1b7635946e581a3084e3a72073c0b102160154052c129245a076c05240b182163e4c31d80550216186c03dd2391eaa1404096837b227901ae0bb847b07f6138a02ac10b23b2042c20c806b00aa03ac03d928b016213fc501407b8092042c02a806b01d6080c515803104ba039c1ba837300f63f940868205047a16343578798821b37dc6de858d047a08e2073c03104ba01241018a2b1fca07cc08680e7040a0e3411e858d1bbd04365a884d71bba07446dc40eb8b76153407585b12516280c1bd887e80d70154024810b0c3e161c2ce806b118e03ac101810d070e0dd41b983771fca17cc21a817b040a08f483687211c4e139c26e84f30aed08f62738ba4821b015408685c10c3e0a4a102cb7d16ee174c5c241f39bc236f40e8c38d047104360858055118e0124075810c82f7379c6f883c31a1904361018b3c81d7007c0178031214216ec0bd88bd07f2095c93180bf246d01ae0248a2b001216ec2a687dc80ab))) (q (q (ReplayFast.packedGroup 6 0x9540c5800d03e20244094821701fe1d7c0f8821d0c7a1c34391800d025209fc169825f0aaa40b430180ad06460bc42478aea84ff157412fc38d0716461c080421785ae024431e903682030e341c58ad4812309542cf85c305820b5c79582d9044e086410b827f050a024416e825f020211bc22e85fc85bb170c324860b0c1a12ec09b846e85b3170c7d48f2b06250b5e006813c85a716fc04542559ef60b6410e82d7018305ac2e280270182095418184cc84ab0acc10e863d05ca175411b80710f2e0b4a060c1410b8a009c04a80c11f82095216dc5c5011503fe90789f2812b1dbc06a87ad012a03fa16cc59f0b8605ac15d82d7801a05ca169c0d3220d0b460c881ad0c8a1d7c3b287230cd20b4446782d31f6641b427381f9070e0fb44fd42d18ebe1c8c3ae832305a2139c5818af30a7a3ecc23982ed0c0d0b463b286690ebe1c8c57482d115d90b4e4f089dd05a33ecc4aa906c84d72ba41358ae284ab48e42b680d482e7160c19184e082d700340b541278a8e462c23082551ab60fc40eb40c583b6407c2de864902e60294305812681330e5c1808098812f020401580c5018e025c93d42cd87ee16f437242c780d602ea04bc097072d09f60ac815b1f7d09962de8e371f6d09560528173024d03ae2e588770bda03ac3b84209a012008a100d0250eca19a4399875f0e46188c29e906d22ee17341db856882e705cc090819683ab153c09341b98e461f3c273901d12f207ec4f2418b857a3a52093d0a11fae095401940a5824e0262032cf0d1971008e42e8065001a008c09d80a5063e0c842758264814b019400680230276075427589e8804702940328009004609f407cc00d0699019602480f900ca0c7c011818b237a394c49b418b89a2279207cc18b04120d8c32b836501f21854862833704021d520c5c065063e13842d5820900ca0c7c16380ad059a14fc3148645109e1d7c0c582d10e6e14141699033090224cc0dc89dc859b019418f80a504121bcc27042c780ca0c7c270820904fa0292104c065063e008c24342018a32196a0eac89509d62662032c835004602940f28065250a1164288820906c1019610089a480470b1c006918512160b1c00691850012019405287ff04b6008c26290250ebe13bc49d81d511390b1e3bd8835063e0b1a0c5c8a709de2782032c00d00ca002432580a5230a139c09d87ff04b613142d0823c80cb01940c5831f0b560b1e00684e0831701942d5883480cb003403282c7106901960068065014a062c18f82d705b212fc166893685b302b432590250ebe0b4436d871912790b5e006818b063e02943ff82d1069224dc11e42d1912e13bc4d4418b801a02940c582d1204a1d7c31188bb12223dd40ea81fb13290b4625f84fd059b133425a418b814a1ffc27e8911001a40943af86b903aa265445981fb0512062c3d98e7c83ab1c8c27788950e0e4182032c06500120adc05240659ef6029403281d5058e20d40eac1d501490b1e18f84e0847b08f43b642bb88be4582153c5c5054e192215bcf29054f182c09941d588be075480f85c1059a17f431983ef05750a4e1c689d880470fdc0114281842e459a127c281049e05aa140cf4b01490996006889884bb090490f425b84b60c7c482425b93760c844cb4257a2ee0edc82b4251941a0c7c0f88292849f1dec59342458a7a432210fc39d0b0908461518e7c84130b1c15b89c501a90296052889a84030c7c1cd41f78052093a0fac49109f507ae00c8832839b07ec20241b793a20e3c4ee4195a266277209ec8d50646273204bc01903ae065202dc09700b5045e1708173024204f47158116835b387419184c88323189c312886b0801063640d8b1a82eb13440c6416b94260c8c42441678c7a397c12e825b03ee07d4069821f227212ac2fa416382b206b20a1c99909ce2652096c4f31ce104ae39f85d0825335ac19189368247059c0b181b7028d04262dd86ee820f2cc40448976814b012451b40938a521962045c5470d75019e27484e712c90156690808b1aad0036033800d13420b6c02a821d227239bc7a5810704123f040b5405580aa019c31a800d13421b4c47f80310a921a3a006c09300aa029428a8e53202611d4006868509ba04b41f98b3c814b019c052824500a90296052809385b23e4c04940a5812602943c8812d00ce48b4094802f0a92135c0e6822504664a72049c093014b019c1228067004a015203dc76f083d019e0a180a500f639bc7ce8f4b00ce08044588f8b04320c440a5859f04c901ee05282db1f2600340098055014a268403d86d30a0a2052052c123021201ec09180a51f2623fc16e8170814b048c0528108819f11f41f984e309ba47ec0c8926d083d029609188c7024639cc0918129001a01ec032806700920be417e82d103f2235c09580a50422139c5d286b5170d029658980a5202a033a095cab516ee04ac577406780ce01ea091c00d00f6048c10481ea8287019403d412b92ee2dbc5c08b7d054a1624128412385fa04ac03d800d03d5024e006801280f7024c463807b001a2cf203dc0931ce601ec04941099ce6015207ac4430f3d03ce1d0824881cf28945e340cf977e2f0c5dc91ad01ce2efa052ca7d177e2b0c71089828127003432f40178b1a2e92006c049001a3e747b98008801b003400b859d0126212c3a98054802f) (ReplayFast.packedGroup 6 0x189c1c681268157001400680ab09ce1e22055c8130fa1024610e9138800b001402480910ef60012048c005012212fc5a8863f028a068434081a90a26145c06a40918122001405881f106aa008405583032352201c1008900815740943af86db0d9a1ae439184e1164e231408980db09de25c40fd82890156155c0c390f50a761f1c7c34113964e40943af87230c46139c275888903f63dd42ab86f921e902c6048904b016102562e984c08123402400240258c7a08742ce884c800b0034002880902e60014012814509aa09540f181db030a48cc28681a101a900960028095244a00940a28113012204a450d4091804207c4812875f0e461c3412a8090822700940a2802103e2044c094c1a1207a05c403881ea82270c8c05490250eba389c3af86db0c4604e43ab83431cea08f427980ad1efe21040b48331126502a68f689fe812b0014404813c804b0b8c1404005801a009401081f10252001408981910c8a1d7c391870d0122181404a4091812205044e0409181520e34048409582520c8c0c886450eca19a4399875f0e4602541c6902f09de157483680ad111a06341fb823d06861b9c4d74095832206544eb8a4b20da477c1368387012a1fcc0564113800a0094425821d02ce044c0db89b9108205ac05641b7804207c409480ff0ebe1c343918091071a044c0f881290c7a00844ab81fb1eea033c5754091812215720b3c21d02de059a0d6c2c70599059e0f880210c7a04a407f87650cd2059c191875f0e4640bc084416f8b3a21820b5c63d019d059e19190cd149624cc5b385cb0213033c0564005804a00140844141885626e2084c1f10042412c09481910c8a1d7c0848c2b0e4602a41c6906112b5042609481910c8a1d74713875f02e604e41918723119e41b41c689d70212276209cc26505cd042619184e70eae098c52540a9832a47844ab400589ae04a40f8863d043a00142ce82fb1b521c740f8812901fe1d7c39184d70d36008417f817305ce059c6e281ed1d121aa433180a90646044c4ad8279024e0a24121848d15d502a6056875704864074816804503f9001610e800502e607c4010863d01510016010812903e20c0c002810902723c2c57141398c4e256c093838d13722b9457581fb04e1049e322875f0e46213c83080ac82130c8c056810913ae139c4f341098646189c32288410eca43344ec91a3126502a609480a9022604247ba80cf0e8d044e311917e821302a44ad81fb185502460488554815304a407f875d1c4e1d94334875f064602a431380cf05ce02b43ab81090526213a084c2630371033e2de808a818318f409384611c920422054c82f064604e47118934804b0034012407b8b3a1c72012c1f1004201ec094825f018202a40fc855d0e4e1d9401280fe8183097c09481910c8a1d7c391870d036e41b42aa86c90123180c04840a980f6009412f812903e2008407f875f0eca1c8c38686fd0aba40b42aa853b0c06024405680c1060602a2060c21d0c7a01b410f83e08153087431e82371dc20b8c931873b0b09024619181fb05e2123c4ab407b80f604f2010c00d004101ee7398b2680f308347d040219ef6008202dc14522ce0ff43b0929724ae0e940544021804208740488831004218f410e82e5012201e403d81db200e016c0528797246a39247458f5c80b701ec1c880c1040e01c402d40c1804201e403d90070c7a08741728091109901ee03c8021043a030203cc09103e20b6426b869b1c5d00860d688090042170c04882c10bf500860d68021200e076c0c0809104c207c409480cf0b8a026c7df80a50332048430280ff0ebe1d9439187330cd201e40fc806903760254089827d1aa200741cb878306f201ec2d8816f0391044e0ed80a5200e06047028055003a08a43c1814100f5033e0d6812903e2097c30280ff0ebe1c8c83680cf09da0652010c16b0b8a009c01040938f9a2032010c16b032207c4094802101fe1d7c3b287230e1a1ccc3348079012a024c41790cd08e613bc24782f1114d02562a8838d1496065412b90cc8127213c2aa86b70a7604cc36a407981260e3403c40939496433486a87fb04d500860d6816b012218e438b80210376143c04a4021835a05ac31c8129032202440fc82d7012600841c3811280431714010842302a608944ac8e56812718e404942d782d604a42e2809103e2333c32441ad835a0b5c16ecfaf05a3183c7174219871a32c20ddc219037506b60c8809103e206b40b982d105820b6403481f905ba3dd405683230b5243e216ec2c10c6d0b660d6809103e2135c1c8825f1c0906de2ae8fb3019e06dc276913285a305cc0f882d10279033e56d89d08123024406782d90b860bb416e82bb049d0bb626a81db1f52222c116916685bb170c1138fa922cd0b662cf809104ab087491740cf9ef6033c12a82d70582089c006806902e509569178090819f02440a282d70b8a167c10e8fa9227102467bd8090812f033c019409181220954006812904fe025c10bc2c10e71025e04882550b8a025c006812904fe076c16c8fbf024204640528217013607c42cf863d043a1e5c07f81410ebe0b6c39186cd05ba1af4398807a85bb00340fc81ff046240744a987fd015a1dbc19182f3049a2a7a16cc9b31096167a13fc21701360ffc13084d71c5e30440958bf2842f08d411980688123)) (q (ReplayFast.packedGroup 6 0xfe5ac862d0b2e0b4c5be921110ed0066825803f002e003400280850156278c49f8a0f071a163400c84ef09da22a405d89d48157001400b803f010a02ac4048109015d046e0ed9194821316345c68ac9130e42cc27684ef02362d244918bcb0177117c0d640af815e2ae45ca897b171a0b5423481fb0a7a3b242418352815f0e3423990b3098613b4057898712a202c629e82d50c8502be0fd90610e421ca436c870f091e0bbc2a286431d922f2c29d8b19179e2b245a4825d1fad02ae5778b8516ee25dc55a92450b1a18ac0fd82d523be3b2439084711c4e1b6432985230a1502160068255043a05bc8e8859d07ea0214055820309da2d3c3c78b4b01622a92055c3f50b3a02141c683f50b3a021427784ed01562a9446884a90ae215b409b879e815702140558861040502ae16a8473015626344c4862d0a8902ae16a81fb10c213b45a780af169502165778b8512ee2ad411c8b7d06863bf40e68861166100fe00b8605001a001401f89c71432278c49f8a1d136a0d0c2cb8085141e1734315807a810b00342cb89c70c7a095410e89f10c5a01ec27685cb0212275201fc005002e003417f8085022a02ac08f88090a3a02ec01f8ac91542025455c403f88d200fc57e897b171a0d0c2e6807a807f11cc16a838d0986190c27685410a8614f401f8986823f045409e8bd7179a47fc568853d0c560b541a984830c8502ae5778b8516ee2e044bb8ab5068619fa042c0050c7a095410e80ab010a2bf455c897b0b2e07ec8a38203019e2e42042c00504aa02ac31e821d010a02ec08f869f154225441c682a503f642c427685cb154a17fc567411f85aa001400b8473017618b428e82ff071a165c26185450c8613b42a08543007e26242ff896e823707ec16a86ca807f18b423981fb20c21c84394872b1c4e1b6438786eb0d7e432c247811f0236049c1a182a50ca60d7c13784f9007d049e19388210dad02ee592898d15a60e342cb84ed03f6451c8678b4f17aa111c05d82cc815718f410e8085001a2f5c5c991ff15a218b416a84ed0d962d342ff8bd0810b2bbc5c08977156a165c0fd82a5228e2df404585bd0b722cc422891e480f71e945b3403383b2029200bc017000a00968048012802f00cc012807b052e009400280ab0066009403d8085001a001459e801309ce40ac09c89fd1612005c5d2897f17662afc279838d0c5641841a1866a80f7051403d4085a09600140198025028a0214055c2dd167902165c2800d13c618fc4bb81fb00f62ddc2c6862b1f661c8459e80131c4e40a409c84f3248a194a03dc21d0b3a4a846b44025810a0e340198085000a16e4577807b16b2170409382c1004901ee0028b592096001400689e312ee07ec5b28b85002604e455a82d504c61dc439186db23be487c5bb807b047102160198005010a0b040a0802516a22cf400984e704fe005c055414196b20b042e18025024f2ddc2c683a116a2135c59e80130183026c13f80db1c19009631e821d0b3a2644172807100490216019800d000a021406082fb09ce27f400b8ba5170e25fc29e84730c6241843908013253e41e455f40c196a2003400280c100f6139c4fe8017174a2e1c093897e80f718f410e807a8183004c27380ed13fa2e1c4bf8bb317562afc058c1fb016102160198b5109ae00340028b5912ee2bbc4f181fb010a1704060863905f62ddc2c683a123be1ca437f865507be3f1c223854b1b390306002808516ca2d645c2801302722ad413187710e463f8c8ef8b7d01822dda04ac2450e661c943ba874d012900ce0a08167006505ae028801082cf001409e8167071a00145b28b7708a605ac14b8b8482d7396c279902a82cf04f408a859f070e0e345a884d716ca2d645bb83a108a621cc7068e3b1c25050610e922f00660e1c0428005027a0e345a8821d0c7a003457789e3028225dc009863d043a0b947ae827f07e602e62ea80b882832d9422985971c4607ec3a58723203a033c5be413d871a2e02096c09b061e111c2ca412988e604b2093c4730c6241b40fd8ec90e520bbc089c70f091d036e7248441084102e6429823a81630b54057c62d0d9502562e6809480ab3b2c35b4033810a003400280b100aa167c08a803309ce2e9435b87211c4e02ac5d2829720560a845d940ab974a135c5a880ab170d00ce0028aef13c62d945bb84530d6e02bc86787210e4617244bb86d90e962df42f8803306ae2ad472a82531df901560588085000a02e427391af04aa2d445c384d7161200344fe863d043a0b942af83ff09de004c06d897f0b8a026c13f8e0500aa1104038882c81b711cc431886703f60a9483090cf21621c84394872b08961154713870f0d7e123c1378e1b0232047c043808d052a3ee433b8abf0e0219f46c885e1068e13e476d40b9843a003457789e316ca114c2cb90cf12ee02e4168916681732d4426b85c5002609fc34d86488163001410a40ab9c0a0e849028e0c812b033418d406780ce210c4b840939b2e36641e1886c810b001459e403385c23e32014c1f70065008659a83a11691006650e80ad141e490c04a4005800a1dec0494005800a00840068093003200a410580c70172021403f802b0f52093c1cb841d0f0a11b2049c021000a00340f880ab0f1213443c48781003200a4105807f0106401c127901f0f3a09ec6a284d50126) (ReplayFast.packedGroup 6 0x4b609684e7026f00140069184825b04b42e280051f5a04ea099c321142904b64ad8055001a0c8c267412984ca03b2093c53f0fbe18040b640138cc2001401180128243130c079411f8f7e286208ec005142d045e08b8005001a1daa08bc117124613bc5bb41179f4e2e942738b76818318bc0604113800a4612084c8bf023a296a07fc0050fb103ce002825b13e2472453340eba25a0232067c0050a490336546820914f503060538349189d02ee002814681730014058c209001102be002800881573d342fc40a5800a1daa04bca7309ce296a042c6490c1e0cf2040c1fb001a268a03ccfc70ca900863a18584800b00340108079000a1f5c40b832310e101e6010808103be001403c40818042001442b84e7106d01e63ca84ef106d00860068020805b39a41794021805a20240558021000a02040c58078805b025c00280a501620214010802d012e00140528079817601e2052c08521de008204bc0ab010a00840028097168a13b45b74097800a085c16f4085804202942d58085000a025c06684ed0af1029604280051039025e0578b6e810b021430280b9004202140ed8fbf0242171404d80db014a16ac04b863d043a0e6205cc021010a16ac002811301e5025e00287cb0a6e033c2e681150b3e00842e28cd70c91021600280210102025c2e2809b01b601e404284c704fe135c060863d043a1604172854901710306002808500f2131c2e2811501820e84067c8011771025e04d85c52096076401991511f7e07fc0908096810b1f945c44079a1ee2e72010c0851012042401080050162021430280210212001403c808502de200422f87e5099607c407f875d0e22045c2148129015d01e60848021000a208c03c80b18af213b40574079810a00840848605000a1f94057847303e2204403c88010c7a087418187e5099603ac06780b1137e02b452089ac81630c8c54d80b1161d01e631384cb1f221d7438887650e6607c41d085cd093e01e42b74117800a00840848113903213bc05741098ef60212073cfc7121e0ec41be84dc80f7243c7c4920508350086042880902120214079800516de01ec01040cd89da2d1203dc1db16de13b45a2845f0b82465428385030f3e17f2010c0051712260c5e180e71096001458982a5098611cc5e3862d09da2d1408980cd055201ec328858707821dcc01087151051033600280cc8227172c2ff8bbe81cf00145e18bb9022a18c4302800516262f1c2e6807b20f2039a084c0851f4e03ce00282de81d739b44ae40cd8606039a05dc4e7015d02ae05580ba818b221c20f40b1a04a1d7c39b86db0199021600280b1018a021487b40cd9c52172c2798332818b02c405dc005173902c604280ab09ce0014057d1e715cd02ae273800516dd02562a384e90266273a042c00520121982040c0050cc101ae2e68bc080b71e0c20f405592fe139c4bb403f9766139c5c24021843a193489c40198b9619442cb9210802f1ef44fe40058032005c002807f0102211c27790050f45006600b800510d1005e00b877b002e181400280170032016c010802d20f2197a016c5c30575008600b8809002e008400c805b000a00b427784ed00aa00fc0ed809b1a99016e010801905c2005c006800500b63ebc04a84ef00d602ac45489230b1a0212055c0c505cd021604282e70926224449789091246174c0fd846901e501ae2768b490cbe080c1d0806b05cd02565c28b7713c625dc5ac84690b1a07ec1d08249040a01ac042c45f21420b32035c5bb072216e432f864900d60ec4653405b8042006400b8809000a00b427684ef007e01540ed82e7014a045c0ea4055822a248c496892f11ca0254484403f822a016a016c11515de2e145bb8b81012a2d62010c3030033412c00c802d002e00fc00280550582170c27688090c920e340428587036a15c41c88021194d02162e1800d057613b41018b4913aa2a9423990b3016101560068aef170a2ddc4f18ab506860b542c6853d0c5601541c385b9090a0f9c41e82b716f901562aa86430e4211c471386d9065e194a016c0170c0a006401f802d000a005c08a800d101213b41c68055010a016a02acb9315fa2ae45ca8b8d00aa486a042c38d08e642cc26180ab01760214057872f1592091456940bb938e287404a8a0e815f0b542a286430a7614f40998bca8157286456880b11799016e5a48203169a2d3c04a8ade805b005c08a859f000a2bbc5c28b7717022ad41a1862b0b9a025490d91b11cb22d643b981f9088e135439281bb057e072c016805a807f006401f85c30582177a01fc0170c0a18f410e82e5002e095400c8005007e02ac2c3859709da13bc5a6892d0b8a076c04d80a501b620b2055c005003200fc10e82550c7a003405589c7143228744da89f1068618b427689d50b8a03ac16d80ac8157001400b8019007e0e3410e82550c7a02ac27780af17262e541018b911212171409640af89da13bc1c68473098602143a58771015e18b405d810915a22a8456785cb019a21da084c5c505aa151432184930a76026c06d858481772d2c55282d50a8902be2618473071a2f5c4978b4f17aa076c7df90f30232044c39440ab8032095431e85bf043a022a042c7230e1a1574178848e807f087412a863d170a2e04922803f0b7217145c2825516b218b42cb9245043a18f407582db16f9)))) (q (q (q (ReplayFast.packedGroup 6 0x5600a859f009501ae19f8cd680973d6c03a861f0096045c00a807f028201ac065407f8ef6003a03ac015022901ae2e68cd68097187c025800502d227b2025c0150c3e01ac128860b0096191c2d9807519ae065463d856710ea32f203ac60b0c8e16c4025406b8b16335c00a81910c3e001401f82090b9a0502025c01510ba335c30f806b009605a45da404b832201d40258bb680eb187c0b4406b8322187c03585d30b9200fc5e2406b832202e40358bbc802b182c30f82c1040e01d4041807f002a200c3dc8c67191230540c882670f6e1eec3da85d319ad01d6103820500ea0ae43cf92c10406071a03ac205040e01d4304860d05721e7c10192c11e21081e11a8074840b11fc00742038e864aca0b0d2650626002203ac2c900e902ae30588030012058203ac07501560b0430f81130276029411d80a9223a163410c4201879e32c20ffc3db19550586160861f002a1ee47438c6680eb0a8c05585f70462124403a811702c22f8462a922b18d2010c2b383cf1832317462d81f580ae3a2a0b0c16100ea0b04055861f1d0e01f40dc81f50f3e30f491f8ca1060a31e20fecc771996159c65b40f597c62fb42b38bf880eb05843058647001201d42d888750372182430681f501ea12ca0b0c20f015708a4164822b000a0a7c30586090c1e191c1108e1f0062007405586570b660e8c004816083ef191c141827a83eb4aec8e041f181ba09a4155413d89da04f20f6c2b7151102de88e80b682cf399c0b3410b82160d5c1ac8d7a839706c40e541eb83d600344f541eb822e001418f8a60831f063c7a041e78c164b620c6c18d1dd9078e0c68ce483bf063434441dd831a23320ecc18d1e1d07560c69096839f063422b41cd831a3a6a0e5c18d1d5507260c68686838706343ad41bb96462c945158aa112c23f0c58f41b989aa003a0dbc4a71c9106b609d838d022506a6006859d03430b24052418d800a06a40d0818d064600343e041a9831a0c840d0c1a1000a063410487f1031a003418f87d48343068400687c483430634002831f0fd106467ca800e831b06340c8800d0fc106460c8831d1049066e2078838832b001470f4191908a402427787a0831b00143fa41879842306c2f38c26830b170476f413b81fe04ec5034069a0ca3d74034843b0bee0d3a049c09310da0f3c3854173a28607d45ca40b787220e5c02980b682e31dbc298416f881616c20b6c0b911dd05ae15e898082d3045c00282090149059e4a382091291051601890a1232d050e3138840828300141a6413d800a22da09dc00522bd015607d805481f3001407c4127824e286209cc005245104b608789fd000a08244fa410f800a04ea084cbf7020f32f41de8cb080fb01f44a4409f87fe093a044c10701123b8a042c1091345019e00282c4806b170401281772231009601285c11f5a04e403383f70069019e2e08067010a136488c4085827200942e08fad006b02a42e08035223a106a033c5c11f5a027c03340358b8244740b58420804b0094087803502721704096841f249e484c319407d810229f2033ce3709b900d601285c11f5a027c26c8084804b00941fb85c122321364324861f013d00962e08649010617041ff860d0c121d9c26e8025083e108422f845b08c6221c2378755050e195c2fd926d0922178c2ce8e3f006a315c64d8c9118da323c0f48067209d00d601a8c75180631cc62a849d225a023a01ac03500fa1774605407d83d201f435486c3209e3afc60b407d8e0619e424e808f181900d66348c5f18ba10dc37840258c1a137490587670c12020c09c88a3027a117c22d8463002211342378755003e00d432b926d004a23ac0f34025892217042fd90d1004a314c6238c3f18921bdc62040258bc643440128c8d17ce0ef46474025804a327c5f68cbf196a31cc0d2807d0866070a012c141004a0ef45f0414197d632cc6548c9d18e210dc03e81a50385009601283bd17f1009603186f7086e31d4637807d004904f6306920b02721704927863282730b04099c5c10bfa04b622f800e82530d0c11e4127940a00fe01f80cb800a0d4205fc5cb1e5902d61218126815300c400f820a812f02fc96540558a5a48ea012c759119a1b0200bc2690255004e6128648801f025c007831d0025003e007809705fe009400492488027025c17f8025001e00240068016801f01543a08055001e09840098129012e015401280b50186286c18e800d0151030e1fb85bd06923e3c2da84f3048239ac7739254816b025c0128279001a0c743ab4097812e00140128930812f001400681430646025a033d06f0939015600689cd004a336c46a4025804a0014104813314c900fe0028208801f00140338055054e019c02a800f1c5e00b63048656801f04b400787c9041200fa007c055025a04e410480970c5e475c05a8247069200b42c3800f02d23b64370877910ee0b0c10a40b5802605dc007402d8026019c02a802d025a082404b8ed902d2003a016c53f0dba1b7c38f87350d324072007c0970186004c0338055013604b43e981dd0336073c08c813d001e034c15a8f230ffa092c03483f3048209340fc80cb048e005c0169254801f02d43a8800e827304e4532413d80ce443c02a41399fca04ce006848880ab04b402a800504123992033c12d00ce062c009412d800a04b446a81331679) (ReplayFast.packedGroup 6 0x41445f280070d51027600a860d17ee0f445f984d70a521372025c01500fe38e400f8f89214e03f4040804b0126022426b85290a5e028c1ea8c1519a6027462840a3802a024c04484d70a5e14a407e8c09188e32bc04ec09d24b2069c0c080b906aa3baa049c3dd07a632c2044ccad07aa333a025c0151c72007c01780fd0c8e08ac2fb8fed1106036c04e81810a3a02247d380fd0c12183c16781d100960c4c32b8a2b03b63112044c0fd002a182430780df03de0d5416781d1017a012c18986571456051c6174081807a00ec62d407f8066026403ac0471d4a0186084805b809e42445f6404f87760f245f54047982a302c1e48bd88067182c30482350452013c2c08033008e305408a861f059222040524047808e066a019c6090c16160401980150c8e319c60a8c7b197a3314752806103d20dc465883b9008a0412027c229046a005430586090221006e0128261002a191c016805b003608d4114927100ea31dc664860b0c12187c65b85810aca068408a401b80b600940168261009e2fc465b83c9078e3324663822b0035016e012802d04c2016c027886f04c20094016805b009e161c115807f0037005426b84bf04c20094016804f01de187c002808920be027484d801b0126028419a85350276054401180c901010286295924681130984012802d009e005430586090c3e10a42799009022604ec079858508e60e34389816880ff03bc00a861f01663c7484d8005024640240c98539021a147c087404f81de00543238e4910f2106c05080a3003e013c1d88f19075a034c00a842909ae06ac95c859d059d016e00a8647114649c402d80759c9221e420d405b845208d430586090c3e160402d8cbd022a0b24052858d0275016e11a86470c3e0f041df8ccf02b2004c804804307420292016c0150c8e303c0168c090722036c20f8c0b06ea0f0c1cb804d17b100b61e683cf182a08d45ec4025804a021c13080150c8e01fc03a802d00b6036c1c88089018e07fc5f540c787aa0f345f84089802a191c0438261004a01fc03a802d00b6036c1c88e490b0e182c3048229011215f409f408984c2187c6558ca907ae100c656816302b2093c47a80891839016e3238cb7079a0f6c653805b17d900b62c380150c161824090802d194e0f541e88bed197208a426b8581022a1ab409f407580fe021c063812100ea32f2090c29d255e005432380db1c7239243a18f8900623724230825880eb0a7400a8647045617dc2cf80751b92036c6df41118afa3e22063c07f010e005432380c7199232f406d839119620f3c2dc83cb17ee093c0b18cce818f01fc04386470c3e08ac11a80c7084604445f88beb080e16e40339009049d044600a860b0c8e18348428e490b62465c0188f1909b9031e04380150c8e0e4406d8bed18ba31cc06c8ef1010719b474f9293193d01fe1ce807f00da03641e483bd0786020c4f78c6104563bc43368e9f018d020e04c802d196101fe031839d010e0054323807f01060654020809917ee00b41148cb118f60ee41b681e9020b333c26b81590a5214bc0a9801319a6314461c81a7020612640c640998bee36fa041c39d0c8e020c11a8bf1076e2fac1c8841f06ea0c045ed8043074206a46df40838c8e33245fb83b700b632c203fc0870c8e0eec1e0807f19562fc402dc3911e3a0074026805a80ff0f141dd8587073a021c00a860b0c12187c0168beb18b632b411484d702b214bc2c08c71183a0674623856503122232016c29d0c16191c1c8801d081616c412c4025810e005430586090c8e04441c880db02c200942c383c9005a08a42c0803390ba220408b402d97ca099c5f04025802a191c04381110722036c0b0861f004a2d443bd812102250096016807f02e20054323839101b609843078033004a0cdc78e83910c1a13340bf83971b5a01346df89ee804b001400a861f059200940414033800a005430f82e700660b24041ca2b01e6328c1d081a8806700141c88647020a107c1ba8397013200cc0ed8082820b183407e810509ba40247228529145632820b8c6470722182c0b8407f8c8e0e44305807f02e30fdc2db407f800a01fc0044111810e0054323811102e2036c0b083bb037505c600a860b0c8e16e40b8824f02c239242db81f7800a402400441bb82220ef40ca8267191208d45f2419598ce08d45f0417187720ef413085b9049e05c41338c6302c62f820b8cc8702c62f920b0cc5d04ce320a088cc5b04ce3202063cc7703fa414466540ab94563292010c61f0041025e1838a3e8043043c30f80f309ea050200ac07f002a182c00280210572167416591710156081406a407d8c3e3a32010c005002a182c30786470c3e008404b8231018e074408892670012212c51581bb18b231fc03e831d24b5031e04184d50a0214c204bc021002a09ec05e80971c8202e47818082812f182c30480d3012d02e6305860901fa493416740838c3e0472010c2b3002a187c0898083046208ac0fb80b909ce043c23f84d5004214c205cc61f0226005430586091e0a139c3d6847f021d020e30f8113019604ec159864701060e342cb84e71962043c1c8847f0a12009c3d640838c3e032c30f81130276191c1c6859709ce32c4087839108fe1354013817080eb191c07e8021018e009c23540218c161824010404b8c161824307864702c1)) (q (ReplayFast.packedGroup 6 0x47fa020c03b0016001c64c8c9317ce15d41e18c8e8077002c003803b17ce0f6c649403b801600ec2f285e9199500ee020800b018e0f241ed8cb719563a2c1c8887900b2332c1ff8c0f00763182020c00b17e217a406383c117d62fb41c888791d160ffc5ec805917f22f8401dc28f0bb9002e00585870075006e003823680170104005815100d5002e0058047000e006c11b800706ce2f7c09b8be917ce03941468bf70aea2fe45f6843700c613bc0e6403b808e001c11f400b80c2010400d8047001600ec0ae806b81f6391c297846d09ae10f40e3403b82ae001c39e800706ce187c0d6800700d6323c01d8ca680d7001c0358c8b1886326c61684370536070a035c05d24ee19b401d8c9d188e32cc21b81dc8077187c1c88f1d082a2aec0c092770cde19e401d8f1f180e3d5c5ff400b80c200ec020801b008e001c305860f0c8e3b840a8814d06c61cf4035800b1d2616c40048075077a32746468cb3188e06940ef4075800e0d8c30f810b183e0bc44e3400b800e01fc00086750cca002c1de8c8f193e042c605828d03e1002e0038c9d191a3074623800b181101ae30683911e3a102c7a984dc80c3010400d8047000e315c62c828d00c231741de8c5b0722102c20a8c5f180210bc0358c2902a20cb40d28c3e80d7001c62b828d035e0cb2030c0070e7901060308047000e01ac0208bf3192a32e41de8cad072210541ff801718210106003807517ce2fa45f6828d00c60ee45f58391081610541ff8bef17b210bc02080dd04d21da40d281b317be391c5fa4075800e0f4c1e38ca7191e0e4420a83ff002e302a035cbe118ba0f1c6314061800e006c023873c80af10f432380931e6a3a2c248805702be004a00dc06b00ea167c5fb8ca319a6018400d8ccf078e024c71f8cbc8037001c64c8bf7008e319c14686470a5e314400d807b10ea129c6628c390862070a00dcbf7008e006c6334061808e01d42cf8bf718ce328c0038c99010214bc1b38c5106b6020c00dccbd00c2006a041c1371c7e32c41c4810115b1020603580750b3e2fdc66783c7197a10f41d7407588ce011c003864700ea0a14078841508da167c21e810880eb0ffc03a806b008e001c236859f01ae03c45fb8c9918ce328c6698c1519ae017401d828d036609a4870407f800e038406c8c0480eb0ffc0358047000e109421e859f00ea2fdc64c8c671946334c01b80dd04d2017414681b30ed101ae2cf8bf700d632c400d83d31f92022203cc1fb138d01160408beb008a2f82035ce3f0b3e011c6338ca3197a391c030cbf70076001c64c828d0c8e31440d28061085e33142088375081630541c9800b002501865fb8007193203840ec405b91022bfa023c1f9088e187c025804717d6016c1ce843d003e032c09d85970c12187c09d81130aba1ca437f83df097e04e426180f302be30743f78501029214ca02dc60b0c121ac400d4047808e013e02780591d16182c30486b102f9013e2cf811517ed011e1c8861f223a02a413080591d16182c30483ff082a04ac35880468097187c019c025035900b630586090c8e387c32b85b3067d00960038362803f001c73e855a803b187c0d640158c3e04ec089838f00cd001e019801f000e08ac1118229004a2fdc02d8005003a173a003c033002a182c3048647005a08d40038e4900f206d42d88115009601aa003c033000e013c08a88810582045c2cc8980809f00b411a8033000e187c65e8cd718f6159c052816902d500b6019801f002a182c323802d009616c472480f5009e2fdc0d4859e809f007c00a8e4917da0f040278d9317e100b6019801f002a191c08b802d00f603d2019c01f000e005430486470abe00cc118822b046a16740f3808b17f22f845f18e4903d241445f786a91d8a03445f2804b005a036c43c82730836051471c404b800a001c30f800901620af40b340338c1618242be802502f900b600f802c804b191c30580151c9216c400f822904462fe45fb8be110ba009406d802d872216e45f5402590ba007c00a8e4917de21e48208beb17ca154c2d18bbe803f007c00a8647004a036c43c8e49005a3d7420d860f04e60cdc71c802f0c1a05fa016c01f002a191c724802501b621e420d8e39010e187c054804a804b005400f8391004a08c41158fed006600b42af80e68067007c01280151c92191c30585b1046216e40fb824e805b32ac62d8c711966038c57a40258722007c036802503e600b41ed80c71955009600a801f1c92001c32382c1059206d42308025015e13b44bb402d84023322012c007002a25944b7896b12da050c4b3401f803e026400f8231004a31741158c73007632dc071808300dd009600f822b0462001c00a86470c3e0f0c1e383bd004a31846558c77198e00ec1c88f1d000a135c1ff812b0a3a00b4208836f00c2051c61a83090066359c0ab81db027630840118084806730d4036861f1896057401981ee80c3147430f800500da067c0e98c4b0a6a41dc0508033830204ba012c099003f01b4003801b07220ffc00f89ef082a04ac60a401f87220ffc00383db079232dc20a812b1815006e036805b020d001e00a860b0c12187c1308007015208bc88e8231044615f41d88060800f098400a8025003600cc03f8e391c92429c7c4801f0abe012c5ec8be117d62fbc41c83ff013a08ac5f18bf9028a) (ReplayFast.packedGroup 6 0xbc64a84a10a52135a017c00300020104005802f08be00dc668828f007a178c01940378942135a017c191007a000c000800b0bc6015401b8c4d005e334201bc4450c1a4aac250852903790006001800b0bc6001c0008011079e00f41de8cb7191e01546248cbf005f0a3c0e24011872200bc001800b0bc6001c0238c8d00aa14a491d8c4701e232cc604828f02f500060008011000e0ef4647800b197e0a3c2f18007077a323c01e80338d460d5400e4011805e000c0038047191a329c29480e109ae32cc24884a5051e10dc6188ffd187630c40038c8d001632cc14783ff0006178c008804518b61a8c0e185dd06aa311c0c78c088023001c646800b19660a3c07080030bc6187c0198c0900a20044130809b055e43ac3628c1d0ce2427a008c0510022411c27240338c8e021c26c842080030ffc003861f0002323c0208415181604ac1308269072a3172000c00b000e06140208f1d078600cc0058035082a01fc205800309ae129478e8647004e0ffc005860d0a2e05fc0628181050e00046068037011a19ec33885d0800301fc02e842f093a1c143848671039217440008bfd02ae068c5ff403387fe002c003860d198e3254205841501c2330c6088037006a05fc24e818101d500be03283d3078e329a001c003005e010400585e3000e191c019804f06aa39f400d836902a217ec2ce8053007200b46688c95051e1a8a029cc1d184638fc3bb8b50809f187c089800b008200bc001803300a60e440278151029201866568c1d00b3130c0af404f800e3234657861f188e069c1ae804f183a053429981391959013e30f813b000a00e47758181009d014e020800b0c3e117c08e4033803a00f400290110bc6001c1aa836903c2054401986a3050e0a3c78d8787137a3342019c00707a63252001c007000600561b1801c8007002c020802f0c12183401984b7038e0054248800700a6000c646405380a60e42001c0e1186206c4659828f0872072c00181d880a70104306840b09b9005621e8007192e00541ff8053195e21e41b9911d1826005c63240538c3e001c64b80e10bc600f403786750cca335414782b106aa06b200ac00707220c2c00a8cae806700bc020800b0066014c66680591976135c1de845f072232ba02cc005000e10f485383b309ae3924657846108be39f400485b880a700cc0178041078e32ec85383d3195d00ce01780410066014c02c83c71865016685383d31861014e01980410016014c61b4033805e010400580070c8e06c401984970932014c64a8cb91de631e476385fa80a7135c003861f08be39f403384ed022500ce003861f06c603ca017c6090c3e18345fa802f17ba00cc5f984b7092e2d4429981e501e500ce02080330016001c26b845f0a5e0e445f5801586d20052019c02f17ea01040e384d5087a12445ee81b10c3e014c5ef815706322f6c1ff81350d1619e402c803317d501660038be710f20dcc88e8bd9011e2f82029c0070c3e07041b4815d026e04ec1c681f517d500be5fa861f00a62fcc017849102be2f6c00d814917be14cc290810e805f0104029800517ea18240178bdb1e7a006c42c8659004100be0298bf3000a04640af8123092a00bc71c8bec80a70014003861f029a05445ed83690ab204ec0dc8fcb032e013e0118ce6808f329c65583c317d501060058031800e26da016c15f09222d4200dc00702920da2005c02d000e08dc00d800b009e2faa005c00b00362fc402080070c3e2fe42f380050196033c74a838d00462e0200dc041005a002c0238c770516006c65592c3077a031c6638cb71992167c2af8cab007a001c967860d000a01bc3368e9f04260c2461a81b71f9a138a00dc00b005a011c63b8007259e191c30f83911e3a014c65b83c91992167c2af801b223a016401883750152107c4a982751576321461082910d4e3cea029c02d000e0dcc88e8236808f010401683cf0786011c6388c73072221e496283ff1806315463e828f0bce1772023c3c307b20f3c020800b000e187c00d888f0b3e157c0238cad000a32cc2f380cb019e3a541b4802302ae047c60e40478c8e187c1c88f1d223a0164962803106ea02a420f895304ea04bc6418c1f05221a9c750401b805a006a020c02d0016001c6498be718da4b3c020866d1d3e0f3c1e183db191a323c64c92c50b3e315c95b89928083001c1e78c8d0786323c1b988790602000201dc03b054a032a01fc00706d23a541c0403b8c3e01e4589402d800a00ec003860b0c12183c3238e1f0cae0e8c1b185b3001200b4055403b8016001c323861f0076010401f804717ee2fc42ba822717da2fe41428be1076e179c5f5812701963c7402982f11d2a21f2023c03f04c2010400580070c8e011c2ba8227050a44c40308ccb196e10dc1de8cab24ee0e4405b84110cda0ffc1b583e91981018630f83c3197e0a3c2f387eb06aa032a023c00b008200ec6648cd70c161824030857a807f010401d800b008e00fc2ba8cc919ae0186030888f18cd01862f3828f079e32c41c8887907fe177460a403f8016011c020803b13de089c898803f197e0f0c665403f8c16191c01f8cb7086e0ef46559277072219b433783ff0dda19e40478c0f082216c46608e5f06e20fac2d18c84807f187c01f4047808200ec005861f17ee2fc41138bf917c200fe2f380cf007e))) (q (q (ReplayFast.packedGroup 6 0x4c004813709a20e3407c81db09da40943af87230e1a005c132823d001a269c3ff812520c211cc4a0914b091d005e0068066802b004c00680fe8027004c18f8209201223c2009c2090092004c50280150b3606445048017025a114c05f8fdf015a025450040179f4e012410488a109de276a00ac4d113b5004e02482c9002a012410490ef13361e6c49c8191141204b4009885d015a40943af86db09d6029c45080ed135900562698e7d0259004e000887a8023172c056400b80023cfa003c0011c5d000e3918a328003004400080070c8e000c2fe804b00160134745801702fa045465e83bf1991002e0038647000617f430f8cab1966323400d85e71cfa032a001c0110002187c0098003004a007408984d100b2005460e814b0015004e00884bf0002001c304860d0026007c00e83691cfa122a009c0010022001c30586090c8e01341c883972142004c11282330afa17ec02d8115022e335c0c8817480270e4400880070042004c0078c8f030a0f1400b8c98804300440038c5d078a319c0998016803f004400080070c3e329c1e28cb1002e006c73e822d0b3a31c405285671965006e0088001000e187c01681390efe3072009c0050002001c323861f009a0e441cb8f7921420a140078e7d030a002401d807c802300040088153000e191c00985fb000217f4008814b0466182c30f8c9518c6308c00282f1029e31341b4835d003a04ec4e38cad016205bc1c84013802200040038013002e000c0a7815306d200746564013802200040a98001000e182c304861f19a2007c64a40118002001c30586090c3e00446688c950026006c00fcccf022a17942bd857d000608946568c630aa6033a00dc013002230dc0038c9519a2006c000860f002e167c11680910006111463c8cad0612007400f80cd0bce331a009c01119a2001c64a828f186e000432385e30bf617f41198c63045a31e485f80710d561b1475f8c111ef232b400e8355055a00fa008c01b0002001c3238021002217ec013817d000e191c2fd8001022a335c61c8c99199232f4147842d00be179c07483b719620e440ad83ff02b2314400981a30206073c51181d4804f03dc2948e448023008400d8001000e183c3238587002e178c2fe82330a52056442f84d702b608b40388f9f0b3a459c0158397004e103c0ce8011003a316a013c397002e000432380270466182c30485b1001200a403480ed0cae00ba014c6470c1616c40048421000e17f421f800101ee228c7ad802f02f200a2017ca2b003a3272015c001000e191c2fe844700da182c30f860d2142002408b83f3070a0e1c1f286fb0e4641b409d402180360004003860b0c12183c323861f006e3b3c7e492ab0942111429585290b62106c78c85fd005639f40198021045a0c5c00485b9195632cc2f380ca8043006c3048855000201cc10d889f01a9006e0038647004217ec00d86090caa0004305861f005e056c6688c95199e179408a80cb0af610f400f402f800e191c2fd84470002182c304861f06d2032c00e813b028201c42cb830d196205a4745857a80430004119822d000e00840178c5718d2318c6148c6518aa3064147815b061206c421c8039187d008630486550002001c306815502b20da425b8ccd0a660082017c001003601c411680311ef200bc0ad8c37199a32b46118c79061206c400e83551d4d00be00d800100e200c47bc802f045a182432a80070c3e0da401980a5003a05046598c71186232bc60e8c470bb20a3c18481b1007303940f14031800208cc017859f0bc608b4003803102b60da40ce801107223a2c0c281c709ad00460198011003a3022019c007003a3232008c00700220a3c95b8c7c802317741ff809f002100c6017859f0bc6001c6688c95186e3334608828f0872017c0d88076805f000400d80f70c161824307822d012216742c2839d087a000c7f5801f000201b42c3801b088e0f8c37e87650df61c8c30486550c3e032c00e813b022605048798c711862409418481ec8037000400386470c3e17f400d802f0922056c0ac83690086061c065401b8036182430684b71972392426e401b873a071c00d817d0062334461b8ccd199e12642b081ea80630e740e3802f80021a8426b401b873a001c32385fd002f0004304822d03cd005600a80008023000430f8113003a0e447b28c090022311c00ac15b02aa0182008c007191a000430f807106ba339c4728c1d030643ac61d400b800a001c6468c47186232741ae809680074b1c000c0030016000400a83dd002200c400b80570b3a3cba008c00f000200541e383d307b2002c008845f196d005e0078001097e000c00580310a5a059200ac0010016187c020801517ba005c22f802d17b6006c09c4017802a2f74000800300160e445f583b90b722fb47978d6f095e11840b64015808204c400084bf02ca000c003861f0a5a0d8c09c4001800e000400b801517d5005e0008bf300063c7400b8bdd037e129405d40178722001c0058647002e00bc000813107220ffc5f9803317da001c5f3800b0bc6191c5ec85fd17f20614205828f09ae2fbc2ee849117c2089c5f192d1053100be32380070bf6002a00bc4150bf900060038001005e00cc64a8cad072221e41b983ff1822447400b8c628067000c00580070c8e00dc29485fc805f000400180070082) (ReplayFast.packedGroup 4 0xadc0118049006a006c00a85cb0026007c007800309de007418e91eb0422009a001c0150046012401a801b002614fc09b85970006155a00fc00d005a007a017c04109de00ba016c4ef0071008e0078f95005a13bc011401b809a006a018c02d00620d2401540178b3a012a00ac0050066005401b831d001a02b2004c009002d004e0048012809b0024251404b8012045a024c0090cbd011e00487e2808b00244f8404380122752020c009112100fe00489c6807b00244da403b8012268a01cc00913c500de0048b1e8067002454440318012296a017c00912ed00b60048b848057002455a402980122872013c00911c9009600488d0804700244974021801224fa00fc0091151007600488be803700245c040158012124c0c580090926003c004800d002a02b2008c009143a00440934009800a002200bc01511b60bac08982eb002a001c00b401989da030c0334015802a0bac7d3811309da0b9c1328066802b0bac0028fa70226004c7ca8a2b002a13540b9838d002e0bac0a0800500160adc065801921f5005e2768066802b076c29c853300023e9c280811301e6130c1c6899f1bb9004e16f9009001a04ea000c0010c9100260068017002a004c0c885990046002409b80f906460c84268813d04ca04a44c74017802a003c7ca85990046)) (q (ReplayFast.packedGroup 3 0x2a008c00f001a044c00f800d032200440148047002a00f41a184ed0086000c08d84f30a02141c281804508e618b426186530ee61c5424d879f0742005c2b8401f801a00fc00ec011001d00560018013802605dc19c81770002186c27185af0675004e173817705d2000419d8339049a09dc30d819909c6137c22181d680230024001400b8022002a003c007008613b401c400b802a00f401480c1000a00ea001c049000e0124001800b0035000e0018015056e0122001c003005e004c0078f950046172c00e84ef005602d40028030803b004c001802f0046009405a8349000a0072001c0050092007c009802f03f6) (ReplayFast.packedGroup 2 0xd0006007400285e3004200e40c880150016000427685bd0085000e7bd8002800b00148d48002800b003c00681270012006a001c003000a001c004800e800f001c009800d0079001e0068329002200e401d800f1f2a001c01480210032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28949 : (runProg 6 (evenMask 217) (s28949,get4 s28949 0) p28949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h84 h94 h95 h100 h106 h109 h114 h119 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28949 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4414 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),(R Z5403 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z7808,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4732 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z5499,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u46 Z2141 46),Z6462,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3385⟩,⟨⟨Z387,(R Z5018 u106 106),Z387,Z387⟩,⟨(R u28 Z1342 28),(R Z5632 u114 114),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u109 Z2428 109),Z6835,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3661⟩,⟨⟨Z652,(R Z5298 u114 114),Z652,Z652⟩,⟨(R u65 Z1703 65),(R (R Z5786 u106 106) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,(R Z7457 u95 95),Z2663,Z2663⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4461 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z5422,Z969,Z969⟩,⟨(R Z1975 u110 110),Z6150,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3018⟩,⟨⟨Z296,(R Z4946 u114 114),Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5519 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2220,(R Z6586 u95 95),Z2220,Z2220⟩,Z3473⟩,⟨⟨(R u76 Z467 76),Z5048,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1401 28),Z5649,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2461,Z6879,Z2461,Z2461⟩,Z3775⟩,⟨⟨(R u7 Z707 7),Z5324,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1773 36),Z5843,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2719,(R Z7598 u95 95),Z2719,Z2719⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4580 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5442,Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6298,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3069 u124 124)⟩,⟨⟨(R u71 Z322 71),Z4965,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),Z5571,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2243,Z6654,Z2243,Z2243⟩,Z3545⟩,⟨⟨(R u76 Z525 76),Z5208,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1554,(R Z5738 u114 114),Z1554,Z1554⟩,⟨(R u57 Z2515 57),(R Z6900 u119 119),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3822⟩,⟨⟨Z758,Z5347,Z758,Z758⟩,⟨(R u36 Z1824 36),(R Z5859 u114 114),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u126 Z2812 126),Z7665,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4662,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z5476,Z1076,Z1076⟩,⟨Z2071,Z6382,Z2071,Z2071⟩,Z3323⟩,⟨⟨(R u7 Z340 7),Z4987,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z5607,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6757,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3596⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5245 u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5770 u106 106),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨Z2619,(R Z7258 u95 95),Z2619,Z2619⟩,Z3860⟩,⟨⟨(R u76 Z801 76),(R Z5379 u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z1842 36),Z5974,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2851,(R (R Z7775 u95 95) u119 119),Z2851,Z2851⟩,(R Z4307 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4432 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z904 84),(R Z5407 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u46 Z1942 46),Z6070,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2949 121),Z7823,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z267,(R Z4927 u106 106),Z267,Z267⟩,⟨(R u7 Z1132 7),(R Z5504 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2149 46),Z6486,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3422⟩,⟨⟨(R u65 Z418 65),(R Z5027 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),(R Z5636 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2432,(R Z6852 u95 95),Z2432,Z2432⟩,Z3670⟩,⟨⟨Z663,(R Z5308 u124 124),Z663,Z663⟩,⟨(R u36 Z1723 36),(R (R Z5805 u114 114) u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2667,Z7484,Z2667,Z2667⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4466,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),Z5427,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1984 7),Z6178,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z305 7),(R Z4950 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1202,(R Z5542 u106 106),Z1202,Z1202⟩,⟨Z2226,Z6606,Z2226,Z2226⟩,Z3500⟩,⟨⟨(R u76 Z478 76),(R Z5052 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1447,(R (R Z5711 u106 106) u114 114),Z1447,Z1447⟩,⟨Z2485,Z6887,Z2485,Z2485⟩,Z3782⟩,⟨⟨(R u7 Z716 7),(R Z5330 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1805,Z5847,Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),Z7628,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4586 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,Z5460,Z1049,Z1049⟩,⟨(R u36 Z2035 36),Z6322,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z327 71),(R Z4973 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1226 84),(R Z5579 u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2248,Z6682,Z2248,Z2248⟩,Z3550⟩,⟨⟨(R u76 Z573 76),(R Z5220 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1566,(R Z5745 u124 124),Z1566,Z1566⟩,⟨(R u121 Z2547 121),Z6978,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3826⟩,⟨⟨(R Z783 u12 12),Z5351,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1828 36),Z5863,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2826,(R Z7701 u95 95),Z2826,Z2826⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4668 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,Z5480,Z1088,Z1088⟩,⟨(R Z2078 u100 100),(R Z6398 u119 119),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3335⟩,⟨⟨(R u7 Z344 7),(R Z5002 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z5612 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6797 u95 95),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3613⟩,⟨⟨Z599,Z5261,Z599,Z599⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5774 u106 106) u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2634,Z7265,Z2634,Z2634⟩,Z3868⟩,⟨⟨(R u1 Z814 1),(R Z5384 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u45 45),(R Z5994 u95 95),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2897,(R Z7783 u95 95),Z2897,Z2897⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z5411,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z7838,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z287,(R Z4935 u124 124),Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z5508 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z6510,Z2189,Z2189⟩,Z3428⟩,⟨⟨(R u65 Z428 65),Z5039,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5640 u114 114),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2437,Z6858,Z2437,Z2437⟩,Z3716⟩,⟨⟨Z683,Z5314,Z683,Z683⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5812 u124 124),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R u36 Z2672 36),Z7508,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4562 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1009 84),(R Z5433 u106 106),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1992 7),Z6202,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z314 7),Z4955,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u20 20),(R Z5547 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2234,Z6622,Z2234,Z2234⟩,Z3506⟩,⟨⟨Z493,Z5193,Z493,Z493⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5715 u106 106) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6892 u95 95),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3787⟩,⟨⟨(R u7 Z723 7),Z5336,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u100 100),Z5851,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2766 u119 119) u125 125),Z7639,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4616 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,(R Z5466 u106 106),Z1058,Z1058⟩,⟨(R u36 Z2042 36),Z6342,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4977 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5584 u124 124),Z1235,Z1235⟩,⟨(R u36 Z2256 36),(R Z6698 u119 119),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3581⟩,⟨⟨(R u76 Z579 76),(R Z5233 u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1578,(R Z5754 u106 106),Z1578,Z1578⟩,⟨Z2570,Z7014,Z2570,Z2570⟩,Z3830⟩,⟨⟨(R u76 Z790 76),Z5368,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u36 Z1832 36),(R Z5869 u124 124),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2834,Z7723,Z2834,Z2834⟩,Z4288⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4688 u114 114) u124 124),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1103,Z5491,Z1103,Z1103⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,Z3353⟩,⟨⟨(R u71 Z364 71),Z5008,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1302 28),(R Z5616 u106 106),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6809 u95 95),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3644⟩,⟨⟨(R u109 Z629 109),(R Z5270 u106 106),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1672 1),(R (R Z5778 u106 106) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,Z7288,Z2642,Z2642⟩,Z3882⟩,⟨⟨(R u65 Z843 65),(R Z5388 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1900,Z6010,Z1900,Z1900⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7790 u95 95) u119 119),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4347 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4450,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z948 84),(R Z5415 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,(R u121 Z2962 121)⟩,⟨⟨Z291,Z4939,Z291,Z291⟩,⟨(R u7 Z1148 7),Z5514,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6526,Z2207,Z2207⟩,Z3469⟩,⟨⟨Z440,(R Z5044 u114 114),Z440,Z440⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5645 u124 124),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u109 Z2441 109),Z6865,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3750⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5320,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5839 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u36 Z2680 36),Z7541,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4571 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5438,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1997 7),Z6226,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z318 71),(R Z4960 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),(R Z5557 u124 124),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2239,Z6638,Z2239,Z2239⟩,Z3528⟩,⟨⟨(R Z518 u12 12),(R Z5202 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5734,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6896,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3805⟩,⟨⟨(R u71 Z740 71),(R Z5342 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1820 36),(R (R Z5855 u114 114) u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7656 u95 95),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,(R Z5470 u106 106),Z1072,Z1072⟩,⟨Z2058,(R Z6366 u95 95),Z2058,Z2058⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4982,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R Z5602 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u109 Z2336 109),Z6713,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3589⟩,⟨⟨(R u76 Z587 76),Z5238,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1612 28),(R (R Z5759 u106 106) u124 124),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2584 u58 58),Z7168,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3837⟩,⟨⟨(R u76 Z796 76),(R Z5375 u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u36 Z1836 36),Z5954,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2842,(R Z7769 u95 95),Z2842,Z2842⟩,Z4298⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4704 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z5495 u114 114),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6434,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3373⟩,⟨⟨(R u71 Z368 71),(R Z5014 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5621,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2420,(R Z6820 u95 95),Z2420,Z2420⟩,Z3651⟩,⟨⟨Z637,(R Z5276 u106 106),Z637,Z637⟩,⟨(R u65 Z1695 65),(R Z5782 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z7393,Z2659,Z2659⟩,Z3886⟩,⟨⟨Z864,Z5399,Z864,Z864⟩,⟨Z1909,(R Z6026 u119 119),Z1909,Z1909⟩,⟨(R (R Z2925 u119 119) u128 128),Z7798,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩,Z4370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4416 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z5404 u114 114),Z895,Z895⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,⟨(R u57 Z2945 57),Z7810,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4922,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5501 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u46 Z2143 46),Z6466,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R (R Z5019 u106 106) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1344 28),Z5633,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u109 Z2429 109),(R Z6848 u95 95),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3663⟩,⟨⟨Z654,(R (R Z5301 u114 114) u124 124),Z654,Z654⟩,⟨(R u65 Z1704 65),(R Z5787 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u119 119),(R Z7459 u95 95),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4462 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z997 84),Z5424,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1976 u110 110),Z6154,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3019 57)⟩,⟨⟨Z297,Z4947,Z297,Z297⟩,⟨Z1182,(R Z5532 u106 106),Z1182,Z1182⟩,⟨Z2221,(R Z6594 u95 95),Z2221,Z2221⟩,Z3489⟩,⟨⟨(R u76 Z469 76),(R Z5049 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1407 28),(R Z5650 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,Z3776⟩,⟨⟨(R u7 Z710 7),(R Z5325 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,Z5844,Z1791,Z1791⟩,⟨Z2735,Z7605,Z2735,Z2735⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4582 u106 106) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R Z5454 u106 106),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z6306,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z324 71),Z4966,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,(R (R Z5575 u114 114) u124 124),Z1223,Z1223⟩,⟨(R u36 Z2244 36),Z6658,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3546⟩,⟨⟨(R u76 Z526 76),Z5209,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1557,(R Z5739 u114 114),Z1557,Z1557⟩,⟨(R u57 Z2516 57),(R Z6950 u95 95),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3823⟩,⟨⟨Z773,Z5348,Z773,Z773⟩,⟨(R u36 Z1825 36),(R (R Z5860 u114 114) u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2813 126),Z7668,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4262⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4665 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z5477,Z1077,Z1077⟩,⟨Z2072,Z6386,Z2072,Z2072⟩,Z3325⟩,⟨⟨(R u7 Z341 7),Z4988,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5608 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6759,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3606⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5246,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5771 u106 106),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2620,(R Z7261 u95 95),Z2620,Z2620⟩,Z3861⟩,⟨⟨(R u76 Z802 76),(R (R Z5380 u106 106) u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1843 36),Z5978,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2878,(R Z7778 u95 95),Z2878,Z2878⟩,(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4434,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u114 114),Z5408,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1951,Z6074,Z1951,Z1951⟩,⟨(R u121 Z2951 121),Z7825,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z268,Z4930,Z268,Z268⟩,⟨(R u7 Z1135 7),Z5505,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z6498 u95 95),Z2151,Z2151⟩,Z3424⟩,⟨⟨(R u65 Z422 65),(R Z5036 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5637,Z1358,Z1358⟩,⟨Z2433,(R Z6854 u95 95),Z2433,Z2433⟩,Z3696⟩,⟨⟨(R u46 Z670 46),(R Z5310 u124 124),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u36 Z1724 36),Z5807,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2668,(R Z7485 u119 119),Z2668,Z2668⟩,Z4093⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4516 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1003 84),(R Z5429 u124 124),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1986 7),Z6182,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z306 7),Z4951,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),(R Z5544 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2230,Z6610,Z2230,Z2230⟩,Z3501⟩,⟨⟨(R u76 Z480 76),Z5053,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1461,(R Z5712 u106 106),Z1461,Z1461⟩,⟨Z2487,Z6888,Z2487,Z2487⟩,Z3783⟩,⟨⟨(R u7 Z719 7),Z5333,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1808,(R Z5848 u124 124),Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7629 u119 119),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4201⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4588 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1050,(R Z5462 u124 124),Z1050,Z1050⟩,⟨(R u36 Z2036 36),Z6330,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3211⟩,⟨⟨(R u71 Z328 71),Z4974,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),Z5580,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u36 Z2250 36),(R Z6686 u119 119),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3563⟩,⟨⟨(R u76 Z574 76),Z5221,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1568,(R Z5748 u124 124),Z1568,Z1568⟩,⟨(R u121 Z2548 121),(R Z6983 u95 95),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3827⟩,⟨⟨(R Z784 u12 12),(R Z5363 u106 106),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1829 36),(R Z5864 u124 124),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2827,(R Z7703 u95 95),Z2827,Z2827⟩,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5488 u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),Z6402,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3341⟩,⟨⟨(R u71 Z361 71),Z5005,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z5613 u106 106),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6798,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3619⟩,⟨⟨(R Z621 u45 45),(R Z5262 u114 114),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1659,(R (R Z5775 u106 106) u114 114),Z1659,Z1659⟩,⟨Z2635,Z7267,Z2635,Z2635⟩,Z3875⟩,⟨⟨(R u1 Z817 1),Z5385,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z5998,Z1894,Z1894⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7785 u95 95),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4444,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),Z5412,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1962,Z6090,Z1962,Z1962⟩,⟨(R u121 Z2956 121),Z7844,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z288,Z4936,Z288,Z288⟩,⟨(R u7 Z1143 7),Z5510,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2190,Z6514,Z2190,Z2190⟩,Z3430⟩,⟨⟨(R u65 Z430 65),(R Z5040 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5641 u114 114) u124 124),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u109 Z2438 109),Z6859,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3718⟩,⟨⟨Z689,Z5316,Z689,Z689⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5814 u124 124),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u36 Z2674 36),(R Z7513 u95 95),(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4564 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1012 84),Z5434,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1993 7),Z6206,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z315 7),(R Z4956 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1209 84),(R Z5548 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2236,(R Z6626 u119 119),Z2236,Z2236⟩,Z3517⟩,⟨⟨(R Z514 u12 12),(R Z5198 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5716 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6893,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3789⟩,⟨⟨(R u7 Z725 7),Z5337,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u100 100),(R Z5852 u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2767 u119 119) u125 125),(R Z7652 u95 95),(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1064,(R (R Z5467 u106 106) u114 114),Z1064,Z1064⟩,⟨(R u36 Z2047 36),(R Z6346 u119 119),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4978,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5586 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2259 36),Z6702,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3583⟩,⟨⟨(R u76 Z581 76),Z5234,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1579,(R (R Z5755 u106 106) u114 114),Z1579,Z1579⟩,⟨Z2576,Z7023,Z2576,Z2576⟩,Z3832⟩,⟨⟨(R u76 Z791 76),Z5369,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1833 36),Z5870,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2836,Z7728,Z2836,Z2836⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4695,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1105,(R Z5492 u124 124),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z6422,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355⟩,⟨⟨(R u71 Z365 71),Z5009,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5618,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2401,Z6810,Z2401,Z2401⟩,Z3645⟩,⟨⟨Z631,(R (R Z5271 u106 106) u114 114),Z631,Z631⟩,⟨(R u65 Z1689 65),(R Z5779 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,(R Z7289 u119 119),Z2647,Z2647⟩,Z3883⟩,⟨⟨(R u65 Z849 65),Z5389,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u109 Z1902 109),Z6014,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2916,(R Z7792 u95 95),Z2916,Z2916⟩,(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),Z5416,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1971 u110 110),Z6126,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2963 121)⟩,⟨⟨Z293,Z4941,Z293,Z293⟩,⟨(R u7 Z1149 7),(R Z5515 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2210,(R Z6530 u119 119),Z2210,Z2210⟩,Z3470⟩,⟨⟨Z450,(R (R Z5045 u114 114) u124 124),Z450,Z450⟩,⟨(R Z1393 u95 95),Z5646,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2452,Z6867,Z2452,Z2452⟩,Z3754⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5321 u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z5840 u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R u36 Z2683 36),Z7547,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4572 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5439,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2007 71),Z6262,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z319 71),Z4962,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,Z5558,Z1217,Z1217⟩,⟨Z2240,Z6642,Z2240,Z2240⟩,Z3530⟩,⟨⟨Z519,Z5204,Z519,Z519⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5735,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2507,Z6897,Z2507,Z2507⟩,Z3806⟩,⟨⟨(R u71 Z742 71),Z5343,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1821 36),(R Z5856 u114 114),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u126 Z2800 126),(R Z7658 u95 95),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4252⟩⟩,⟨⟨⟨Z87,Z4655,Z87,Z87⟩,⟨Z1073,(R (R Z5471 u106 106) u124 124),Z1073,Z1073⟩,⟨Z2059,Z6370,Z2059,Z2059⟩,(R (R (R (R Z3261 u95 95) u119 119) u125 125) u128 128)⟩,⟨⟨(R u7 Z336 7),Z4984,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),Z5603,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u109 Z2339 109),(R Z6722 u95 95),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3591⟩,⟨⟨(R u76 Z590 76),Z5240,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1614,(R Z5760 u106 106),Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7218 u95 95),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R u76 Z797 76),(R (R Z5376 u106 106) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u36 Z1837 36),Z5958,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2848,(R Z7771 u95 95),Z2848,Z2848⟩,Z4299⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4707,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5496 u114 114),Z1121,Z1121⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6442,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3375⟩,⟨⟨(R u71 Z369 71),(R (R Z5015 u106 106) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1339 u94 94),Z5622,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2425 u45 45),Z6822,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3653⟩,⟨⟨(R u109 Z641 109),(R Z5283 u124 124),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1698 65),(R Z5783 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u119 119),Z7437,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z4056⟩,⟨⟨Z882,Z5400,Z882,Z882⟩,⟨(R u109 Z1914 109),Z6030,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2926 u119 119) u128 128),Z7799,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩,(R Z4384 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4426,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z5405 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z7813,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4923,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),Z5502,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2145,Z6474,Z2145,Z2145⟩,Z3388⟩,⟨⟨(R u1 Z398 1),(R Z5020 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1346 28),Z5634,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u109 Z2430 109),(R Z6849 u95 95),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3665⟩,⟨⟨Z657,Z5304,Z657,Z657⟩,⟨Z1706,(R (R Z5788 u106 106) u124 124),Z1706,Z1706⟩,⟨(R Z2665 u119 119),(R Z7467 u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4463 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z999 84),(R Z5425 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z302 7),Z4948,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1197,(R Z5540 u124 124),Z1197,Z1197⟩,⟨Z2222,(R (R Z6598 u95 95) u119 119),Z2222,Z2222⟩,Z3495⟩,⟨⟨Z472,Z5050,Z472,Z472⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R Z5652 u124 124),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R u46 Z2469 46),Z6885,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3778⟩,⟨⟨(R u7 Z713 7),Z5326,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1802,(R Z5845 u124 124),Z1802,Z1802⟩,⟨(R (R Z2740 u54 54) u61 61),Z7607,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4583 u106 106) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,Z5457,Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z6314 u95 95),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z325 71),(R Z4969 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R Z5576 u114 114),Z1224,Z1224⟩,⟨Z2245,Z6666,Z2245,Z2245⟩,Z3547⟩,⟨⟨(R u76 Z529 76),(R Z5212 u106 106),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1560,(R (R Z5741 u114 114) u124 124),Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z6955,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩,⟨⟨(R Z779 u12 12),Z5349,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1826 36),(R Z5861 u114 114),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u126 Z2818 126),Z7683,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4666 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z5478,Z1079,Z1079⟩,⟨Z2076,Z6390,Z2076,Z2076⟩,Z3326⟩,⟨⟨(R u7 Z342 7),(R Z4989 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R Z5610 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6770 u95 95),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3610⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5258 u106 106),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z5772 u106 106) u124 124),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2623,(R Z7263 u95 95),Z2623,Z2623⟩,Z3862⟩,⟨⟨(R u76 Z803 76),(R Z5381 u106 106),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1844 36),Z5982,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2885,(R Z7780 u95 95),Z2885,Z2885⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4436,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5409,Z917,Z917⟩,⟨Z1953,Z6078,Z1953,Z1953⟩,⟨(R u121 Z2952 121),Z7828,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z269,Z4932,Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z5506 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2154 46),Z6502,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3425⟩,⟨⟨(R u65 Z424 65),Z5037,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5638 u114 114),Z1381,Z1381⟩,⟨Z2434,(R (R Z6855 u95 95) u119 119),Z2434,Z2434⟩,Z3708⟩,⟨⟨Z679,(R Z5312 u124 124),Z679,Z679⟩,⟨(R u36 Z1726 36),(R Z5809 u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2669 36),(R Z7488 u119 119),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4535,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1006 84),Z5430,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1987 7),Z6190,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z308 7),Z4952,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1204 u20 20),(R (R Z5545 u106 106) u114 114),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2232,Z6614,Z2232,Z2232⟩,Z3503⟩,⟨⟨Z483,(R Z5054 u124 124),Z483,Z483⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5713 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2489,Z6889,Z2489,Z2489⟩,Z3784⟩,⟨⟨(R u7 Z720 7),(R Z5334 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u100 100),Z5849,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2751,(R Z7632 u119 119),Z2751,Z2751⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4594,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,Z5463,Z1051,Z1051⟩,⟨Z2038,Z6334,Z2038,Z2038⟩,Z3231⟩,⟨⟨(R u71 Z329 71),Z4975,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,Z5581,Z1228,Z1228⟩,⟨(R u36 Z2253 36),Z6690,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3564⟩,⟨⟨(R u76 Z576 76),Z5222,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1574,(R Z5750 u124 124),Z1574,Z1574⟩,⟨(R u121 Z2550 121),Z6988,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3828⟩,⟨⟨(R u76 Z785 76),Z5366,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1830 36),(R Z5866 u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2830,(R Z7711 u119 119),Z2830,Z2830⟩,Z4280⟩⟩,⟨⟨⟨Z141,(R Z4675 u114 114),Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),Z5489,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2081 u100 100),Z6406,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3351⟩,⟨⟨(R u71 Z362 71),(R Z5006 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1290 28),(R Z5614 u106 106),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6799,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3620⟩,⟨⟨(R Z625 u45 45),Z5264,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1663 1),(R (R Z5776 u106 106) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,Z7273,Z2637,Z2637⟩,Z3880⟩,⟨⟨(R u1 Z823 1),Z5386,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u45 45),Z6002,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7787 u95 95),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4446 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5413 u124 124),Z943,Z943⟩,⟨Z1963,Z6094,Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z7851 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z289,Z4937,Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5511 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z6518,Z2194,Z2194⟩,Z3443⟩,⟨⟨(R u65 Z431 65),Z5041,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5642 u114 114),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u109 Z2439 109),Z6861,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3719⟩,⟨⟨(R Z699 u94 94),(R Z5317 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5816 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2677,Z7518,Z2677,Z2677⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨Z35,(R (R Z4566 u106 106) u114 114),Z35,Z35⟩,⟨(R u84 Z1015 84),Z5436,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1995 7),Z6214,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z316 7),Z4957,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R (R Z5549 u106 106) u124 124),Z1210,Z1210⟩,⟨Z2237,Z6630,Z2237,Z2237⟩,Z3519⟩,⟨⟨(R Z515 u12 12),Z5199,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1490,(R Z5723 u124 124),Z1490,Z1490⟩,⟨(R (R Z2504 u110 110) u128 128),Z6894,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3801⟩,⟨⟨(R u71 Z733 71),(R Z5338 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1817,(R Z5853 u114 114),Z1817,Z1817⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z7653 u95 95),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4650 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,(R Z5468 u106 106),Z1067,Z1067⟩,⟨(R u36 Z2049 36),Z6350,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 Z333 71),Z4980,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R Z5598 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2275 76),(R Z6706 u119 119),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3585⟩,⟨⟨(R u76 Z583 76),Z5236,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1606,(R Z5757 u106 106),Z1606,Z1606⟩,⟨(R (R Z2581 u54 54) u58 58),Z7029,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3833⟩,⟨⟨Z794,(R Z5371 u124 124),Z794,Z794⟩,⟨(R u36 Z1834 36),(R Z5871 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2837,(R Z7729 u119 119),Z2837,Z2837⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨Z194,Z4699,Z194,Z194⟩,⟨Z1108,Z5493,Z1108,Z1108⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6426,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3357⟩,⟨⟨(R u71 Z366 71),(R Z5010 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,(R Z5619 u114 114),Z1322,Z1322⟩,⟨Z2407,Z6811,Z2407,Z2407⟩,Z3647⟩,⟨⟨(R u109 Z632 109),(R Z5272 u106 106),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1692 65),(R Z5780 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R Z7366 u95 95),Z2649,Z2649⟩,Z3884⟩,⟨⟨(R u65 Z854 65),(R Z5397 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z6018,Z1903,Z1903⟩,⟨Z2920,(R (R Z7793 u95 95) u119 119),Z2920,Z2920⟩,(R Z4363 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4454,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),(R Z5417 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1972 u110 110),Z6138,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z294,(R Z4942 u106 106),Z294,Z294⟩,⟨(R u71 Z1158 71),Z5516,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2212,(R Z6570 u95 95),Z2212,Z2212⟩,Z3471⟩,⟨⟨Z459,(R Z5046 u114 114),Z459,Z459⟩,⟨(R u28 Z1395 28),Z5647,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2454,Z6874,Z2454,Z2454⟩,Z3756⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5322,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1765,(R (R Z5841 u114 114) u124 124),Z1765,Z1765⟩,⟨(R u84 Z2699 84),Z7548,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4574 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5440,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u71 Z2010 71),Z6286,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z320 71),Z4963,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),(R Z5566 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2241,Z6646,Z2241,Z2241⟩,Z3531⟩,⟨⟨(R u76 Z522 76),Z5205,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5736 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z6898,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3809⟩,⟨⟨(R u71 Z746 71),Z5345,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1822 36),(R Z5857 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2806 126),(R (R Z7659 u95 95) u119 119),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4253⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1074,(R Z5472 u106 106),Z1074,Z1074⟩,⟨Z2064,Z6374,Z2064,Z2064⟩,Z3318⟩,⟨⟨(R u7 Z337 7),(R Z4985 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),Z5604,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z6755 u95 95),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3593⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5241 u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1623 28),(R (R Z5768 u106 106) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7225,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z798,(R Z5377 u106 106),Z798,Z798⟩,⟨(R u36 Z1838 36),Z5962,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2849,(R Z7772 u95 95),Z2849,Z2849⟩,Z4304⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4716 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5497 u114 114) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6446 u119 119),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3382⟩,⟨⟨(R u71 Z370 71),(R Z5016 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5623 u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2426,Z6824,Z2426,Z2426⟩,Z3656⟩,⟨⟨(R u109 Z644 109),(R Z5292 u114 114),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1700 65),(R (R Z5784 u106 106) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u119 119),Z7440,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z4062⟩,⟨⟨(R Z885 u20 20),(R Z5401 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1920,Z6034,Z1920,Z1920⟩,⟨(R (R Z2928 u119 119) u128 128),Z7801,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4430 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R (R Z5406 u114 114) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1937,(R Z6066 u95 95),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7817 u119 119),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z247,Z4926,Z247,Z247⟩,⟨Z1129,Z5503,Z1129,Z1129⟩,⟨(R u46 Z2147 46),Z6478,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3390⟩,⟨⟨(R u65 Z415 65),Z5022,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1347 28),Z5635,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u109 Z2431 109),(R Z6850 u95 95),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3666⟩,⟨⟨(R u46 Z659 46),(R Z5305 u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1712,(R Z5800 u124 124),Z1712,Z1712⟩,⟨Z2666,Z7481,Z2666,Z2666⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4464 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1000 84),Z5426,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1981 7),(R Z6166 u119 119),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z304 7),Z4949,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1198,Z5541,Z1198,Z1198⟩,⟨Z2224,Z6602,Z2224,Z2224⟩,Z3498⟩,⟨⟨(R u76 Z477 76),Z5051,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R Z5710 u106 106),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨Z2472,Z6886,Z2472,Z2472⟩,Z3780⟩,⟨⟨(R u7 Z714 7),Z5327,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1803,Z5846,Z1803,Z1803⟩,⟨(R (R Z2741 u54 54) u61 61),Z7613,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4584 u106 106) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5458 u114 114),Z1046,Z1046⟩,⟨Z2030,Z6318,Z2030,Z2030⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z326 71),Z4972,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),Z5578,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2247 36),Z6674,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3548⟩,⟨⟨Z545,(R Z5216 u114 114),Z545,Z545⟩,⟨Z1563,Z5744,Z1563,Z1563⟩,⟨(R u121 Z2544 121),(R Z6973 u95 95),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3825⟩,⟨⟨(R Z780 u12 12),(R Z5350 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1827 36),(R (R Z5862 u114 114) u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2821 u114 114),(R Z7698 u95 95),(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4667 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5479 u124 124),Z1082,Z1082⟩,⟨(R Z2077 u100 100),Z6394,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3328⟩,⟨⟨(R u7 Z343 7),Z4990,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R (R Z5611 u106 106) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6772,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3611⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5259,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5773 u106 106),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2632,(R (R Z7264 u95 95) u119 119),Z2632,Z2632⟩,Z3866⟩,⟨⟨Z808,Z5383,Z808,Z808⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨Z2888,(R (R Z7781 u95 95) u119 119),Z2888,Z2888⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4442,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z5410 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1954,Z6082,Z1954,Z1954⟩,⟨(R u121 Z2953 121),(R Z7832 u119 119),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z270,Z4934,Z270,Z270⟩,⟨(R u7 Z1139 7),Z5507,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2160 u58 58),Z6506,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3427⟩,⟨⟨(R u65 Z427 65),Z5038,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,(R Z5639 u114 114),Z1387,Z1387⟩,⟨Z2435,Z6856,Z2435,Z2435⟩,Z3713⟩,⟨⟨Z680,Z5313,Z680,Z680⟩,⟨Z1729,Z5810,Z1729,Z1729⟩,⟨Z2671,(R Z7503 u95 95),Z2671,Z2671⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4548 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),Z5432,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),(R Z6198 u95 95),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z309 7),Z4953,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),(R Z5546 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2233,Z6618,Z2233,Z2233⟩,Z3505⟩,⟨⟨(R Z491 u106 106),(R Z5056 u124 124),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5714 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2498,Z6890,Z2498,Z2498⟩,Z3786⟩,⟨⟨(R u7 Z722 7),Z5335,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1814 u100 100),(R Z5850 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2755,(R Z7634 u95 95),Z2755,Z2755⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4614 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,(R Z5464 u106 106),Z1054,Z1054⟩,⟨(R u36 Z2041 36),Z6338,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4976,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,(R Z5582 u124 124),Z1232,Z1232⟩,⟨Z2254,Z6694,Z2254,Z2254⟩,Z3568⟩,⟨⟨(R u76 Z577 76),(R Z5225 u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1575,(R Z5752 u124 124),Z1575,Z1575⟩,⟨(R u121 Z2551 121),(R Z7001 u95 95),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3829⟩,⟨⟨Z787,(R Z5367 u114 114),Z787,Z787⟩,⟨(R u36 Z1831 36),(R Z5868 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2833,Z7714,Z2833,Z2833⟩,Z4286⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4684 u114 114),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5490,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2082 u100 100),(R Z6414 u95 95),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3352⟩,⟨⟨(R u71 Z363 71),Z5007,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1291 28),(R (R Z5615 u106 106) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6801,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3642⟩,⟨⟨Z628,(R Z5266 u124 124),Z628,Z628⟩,⟨(R u1 Z1666 1),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2638,Z7285,Z2638,Z2638⟩,Z3881⟩,⟨⟨(R u65 Z840 65),Z5387,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u109 Z1899 109),Z6006,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7789 u95 95),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4448 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z945 84),Z5414,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1966,(R Z6098 u119 119),Z1966,Z1966⟩,(R u121 Z2961 121)⟩,⟨⟨Z290,Z4938,Z290,Z290⟩,⟨(R u7 Z1146 7),Z5512,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z6522,Z2196,Z2196⟩,Z3446⟩,⟨⟨Z436,(R Z5042 u114 114),Z436,Z436⟩,⟨(R Z1391 u92 92),Z5643,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u109 Z2440 109),Z6864,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3722⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5318,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5838 u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u36 Z2678 36),Z7539,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4568 u106 106) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5437 u114 114),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1996 7),Z6218,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z317 7),Z4959,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R Z5550 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2238,Z6634,Z2238,Z2238⟩,Z3524⟩,⟨⟨(R Z517 u12 12),Z5201,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5732 u114 114),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R Z2505 u128 128),Z6895,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3803⟩,⟨⟨(R u71 Z736 71),Z5341,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1819 36),(R Z5854 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2770 u125 125),(R Z7655 u95 95),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4652 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R Z5469 u106 106),Z1070,Z1070⟩,⟨Z2054,Z6358,Z2054,Z2054⟩,(R (R (R (R Z3259 u95 95) u119 119) u125 125) u128 128)⟩,⟨⟨Z334,(R Z4981 u106 106),Z334,Z334⟩,⟨(R u57 Z1248 57),Z5601,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z6710 u119 119),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,Z3586⟩,⟨⟨(R u76 Z585 76),(R Z5237 u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1611 28),(R Z5758 u106 106),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7032,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3835⟩,⟨⟨(R u76 Z795 76),(R Z5373 u106 106),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1835 36),(R Z5872 u124 124),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2839,(R Z7732 u119 119),Z2839,Z2839⟩,(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4703 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R Z5494 u114 114),Z1112,Z1112⟩,⟨(R u121 Z2123 121),Z6430,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3372⟩,⟨⟨(R u71 Z367 71),Z5011,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5620,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2418,Z6813,Z2418,Z2418⟩,Z3649⟩,⟨⟨(R u109 Z635 109),(R (R Z5275 u106 106) u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1694 65),(R (R Z5781 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z7390,Z2655,Z2655⟩,Z3885⟩,⟨⟨(R u65 Z856 65),Z5398,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1905 109),Z6022,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2923,(R (R Z7796 u95 95) u119 119),Z2923,Z2923⟩,(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z5421 u106 106),Z958,Z958⟩,⟨(R Z1974 u110 110),Z6142,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z295,Z4945,Z295,Z295⟩,⟨(R u71 Z1161 71),Z5517,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2213,(R Z6574 u95 95),Z2213,Z2213⟩,Z3472⟩,⟨⟨Z460,Z5047,Z460,Z460⟩,⟨(R u28 Z1398 28),(R Z5648 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2459,Z6876,Z2459,Z2459⟩,Z3763⟩,⟨⟨Z705,Z5323,Z705,Z705⟩,⟨(R u36 Z1771 36),(R Z5842 u114 114),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z7597 u95 95),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4576 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5441 u124 124),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u71 Z2012 71),Z6294,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z321 71),(R Z4964 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),(R Z5570 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2242,(R Z6650 u119 119),Z2242,Z2242⟩,Z3534⟩,⟨⟨(R u76 Z523 76),(R Z5206 u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5737,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u57 Z2512 57),Z6899,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3818⟩,⟨⟨(R u71 Z749 71),(R Z5346 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1823 36),(R (R Z5858 u114 114) u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2807 126),Z7662,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1075,(R Z5475 u114 114),Z1075,Z1075⟩,⟨Z2070,Z6378,Z2070,Z2070⟩,Z3322⟩,⟨⟨(R u7 Z339 7),Z4986,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),(R Z5606 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6756,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3594⟩,⟨⟨(R u76 Z594 76),Z5242,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5769 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2613,(R Z7257 u95 95),Z2613,Z2613⟩,Z3859⟩,⟨⟨Z800,(R Z5378 u106 106),Z800,Z800⟩,⟨(R u36 Z1839 36),Z5970,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2850,(R Z7774 u95 95),Z2850,Z2850⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4724 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5498 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2138,(R Z6458 u95 95),Z2138,Z2138⟩,Z3384⟩,⟨⟨Z386,(R Z5017 u106 106),Z386,Z386⟩,⟨Z1341,Z5624,Z1341,Z1341⟩,⟨(R Z2427 u45 45),(R Z6830 u95 95),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3658⟩,⟨⟨Z646,(R Z5296 u124 124),Z646,Z646⟩,⟨(R u65 Z1701 65),(R Z5785 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u119 119),(R Z7454 u95 95),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z4064⟩,⟨⟨(R u84 Z891 84),Z5402,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1924,Z6042,Z1924,Z1924⟩,⟨(R Z2930 u128 128),Z7806,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4403⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28949 ok28949)
