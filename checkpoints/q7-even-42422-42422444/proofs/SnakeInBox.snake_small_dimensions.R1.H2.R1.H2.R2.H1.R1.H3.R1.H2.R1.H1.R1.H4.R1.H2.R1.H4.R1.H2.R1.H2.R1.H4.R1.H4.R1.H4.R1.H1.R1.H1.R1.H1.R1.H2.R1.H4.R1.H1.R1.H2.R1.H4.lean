import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s42971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 1071938082557460500) (lf 57349)) (node (lf 53330676293657) (lf 83566373699608) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570601027) (lf 8412616117599299239990) (lf 5570601027) (lf 5570601027)) (node (lf 15101321377) (lf 1103489671851704356) (lf 15101321377) (lf 15101321377))) (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 747685506053357600) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 105557411659816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 9150611986836148224064) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757367775272) (lf 6493884492663606050824) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5435957257) (lf 1035922481624170540) (lf 7305766430581369323562) (lf 5435957257)) (node (lf 12819243183) (lf 1144037459110920232) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 981901274113589332) (lf 14966972619) (lf 14966972619)) (node (lf 2089207) (lf 747672311913824264) (lf 2089207) (lf 2089207))) (node (node (lf 10268893333) (lf 1144024265575612488) (lf 10268893333) (lf 10268893333)) (node (lf 136902151184567) (lf 954863182198259764) (lf 136902151184567) (lf 136902151184567)) (node (lf 1745049) (lf 1103512759717183496) (lf 1745049) (lf 1745049)) (node (lf 3211535) (lf 7674521151578461880332) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335429) (lf 3260747) (lf 7305676347593705472022) (lf 1335429)) (node (lf 15100813457) (lf 819738698689445912) (lf 15100813457) (lf 15100813457)) (node (lf 55531042054213) (lf 8265123229802647207990) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 134702523826218) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 116557292929035) (lf 909815092638990368) (lf 1269899)) (node (lf 57727649128487) (lf 1008906378532012072) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 8486457146985404858440) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 666607518621007880) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 9060565044) (lf 936845486496284720) (lf 1543675923)) (node (lf 11215908654132681310224) (lf 1116987273641361452) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101206735) (lf 9372062998708729348180) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884563640414) (lf 882806691161735176) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12416393353) (lf 1035944471588290644) (lf 12416393353) (lf 12416393353)) (node (lf 104465551409306) (lf 1144019866924613684) (lf 104465551409306) (lf 104465551409306)) (node (lf 6376087627) (lf 134699570495500) (lf 6376087627) (lf 6376087627)) (node (lf 3490073) (lf 891813890684928012) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3277151) (lf 855766399552307222) (lf 2483101701)) (node (lf 11476983971) (lf 8043681219631762702360) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1144014369366818870) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 134703731900490) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046280383705464964) (lf 1035911486239457304) (lf 891802893152731172) (lf 7527046280383705464964)) (node (lf 783720904639398026) (lf 918844280247222312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 9371972920119112007752) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 7453178234893030866952) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 900825487650652224) (lf 111063023288394) (lf 46732801155093)) (node (lf 1466515) (lf 8412616112101741101100) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (node (lf 2105593) (lf 8781532959386884407304) (lf 2105593) (lf 2105593))) (node (node (lf 10403094669) (lf 1117012563684425818) (lf 10403094669) (lf 10403094669)) (node (lf 140200686117039) (lf 1008922871206674484) (lf 140200686117039) (lf 140200686117039)) (node (lf 745549) (lf 1103475377260806166) (lf 745549) (lf 745549)) (node (lf 3227943) (lf 7674521155976508391444) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 8781587010278994346006) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 8486529178191163850776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106338197510) (lf 954868681233039424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071983720075411622) (lf 1103492972668338246) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433739) (lf 125351036780555) (lf 999900283486847014) (lf 1433739)) (node (lf 96768634470540) (lf 981901273039798312) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 9150566957436944203852) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 6272631650169745866760) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10268893331) (lf 918844284206678088) (lf 936856481612562500) (lf 10268893331)) (node (lf 101717107859607) (lf 981879283881033772) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 1103463281693196296) (lf 1728711) (lf 1728711)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 125351439925259) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 1144037459110920244) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 1103473178908606496) (lf 15101321423) (lf 15101321423)) (node (lf 3244337) (lf 792714905257377812) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 7674566193072293806102) (lf 548869)) (node (lf 10625756967207516225552) (lf 954846689523728408) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 8043699250522946633782) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 1103503965503078436) (lf 15101206689) (lf 15101206689))) (node (node (lf 110510650499205) (lf 3539321) (lf 882806692772347936) (lf 110510650499205)) (node (lf 88859811120685952352403462) (lf 119852807651368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530700077006856) (lf 9372062987713613070400) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 58830516477995) (lf 7453115184498247565320) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 8781541985277836836906) (lf 9731940489)) (node (lf 16040452267) (lf 1144039658134208552) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 8486511196778003169364) (lf 16040845519) (lf 16040845519)) (node (lf 2023607) (lf 7231889363602151653384) (lf 2023607) (lf 2023607))) (node (node (lf 101715094462601) (lf 1008918473160097803) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116998273120780440) (lf 1035927976698888244) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2040009) (lf 1103469879031496716) (lf 2040009) (lf 2040009)) (node (lf 3326223) (lf 720652913172807692) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3211601) (lf 7231916392896497319958) (lf 1335431)) (node (lf 8265006124671624741008) (lf 954846689523826712) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 97926681115943860034904068) (lf 9371927874227233570870) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 134701583761450) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887652990688889487364) (lf 83565568262155) (lf 828753601907441700) (lf 9887652990688889487364)) (node (lf 57727112224777) (lf 1116992771199516712) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 8265123239698251857992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718383) (lf 6272568599774962565128) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422773267) (lf 864791193073483830) (lf 104465953521726) (lf 3422773267)) (node (lf 12953460911) (lf 8264961094718503436332) (lf 12953460911) (lf 12953460911)) (node (lf 14027432081) (lf 9150593986731289870426) (lf 14027432081) (lf 14027432081)) (node (lf 141304358887615) (lf 999900281473581064) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10404368998033136959498) (lf 1117009263874179083) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216672815) (lf 1008916274136809524) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7305766414088694906892) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 882787997316579350) (lf 4630618117)) (node (lf 15235113123) (lf 9371846792941266337816) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 8412616123096857378880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 134706147819630) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385035) (lf 1143997877296545816) (lf 8781587017975575740452) (lf 385035)) (node (lf 24741897609229) (lf 1026930672914726952) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448837) (lf 9372062992111659581512) (lf 5436448837) (lf 5436448837)) (node (lf 679987) (lf 6125039683181291503624) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 1008911878707740736) (lf 130854232637544) (lf 14295408787)) (node (lf 169328347742228) (lf 8486421102795223040044) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569923) (lf 9150621011627589025888) (lf 14698569923) (lf 14698569923)) (node (lf 2105537) (lf 891787499989942280) (lf 2105537) (lf 2105537))) (node (node (lf 10738679948) (lf 1035951068658057312) (lf 10738679948) (lf 10738679948)) (node (lf 17114325175) (lf 1117009263874179124) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1103490770423824406) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 7231844334202947633172) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3244399) (lf 7305703371390492999706) (lf 188423)) (node (lf 125355869642914) (lf 9150620972045170425880) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503794375) (lf 8412697187890150195264) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755045) (lf 1103512763877933126) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 136348502523944) (lf 882796793409601574) (lf 1695879)) (node (lf 3288719403) (lf 116555346772008) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1008918473831350348) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 7674584199774221926408) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 981894679258415176) (lf 8191264204709729747014) (lf 100615985488019)) (node (lf 105015642841239) (lf 8486511174787770613804) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826967) (lf 1103472077786349576) (lf 1826967) (lf 1826967)) (node (lf 3178761) (lf 828743704692031500) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 126450951569419) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 126450951569460) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967070927) (lf 1103486373048336416) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 7305793440084505690132) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 7674584207470803320854) (lf 548875)) (node (lf 15100813471) (lf 83569997578264) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 9371864823832450269238) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1103478676869480486) (lf 6913040483) (lf 6913040483))) (node (node (lf 900803497552822404) (lf 3359103) (lf 101165808025632) (lf 900803497552822404)) (node (lf 1035923583015338118) (lf 7113965608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 8412634141893413404744) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 6124985639985762959368) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 116557292929076) (lf 999900284157935664) (lf 10805715081)) (node (lf 1450033) (lf 819749693805723692) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 8486529211176512684116) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924214) (lf 8191120055436793167880) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715631349909) (lf 112157300195339) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819259563) (lf 918839882200645684) (lf 12819259563) (lf 12819259563)) (node (lf 15101239449) (lf 1103478675124649996) (lf 15101239449) (lf 15101239449)) (node (lf 3277077) (lf 7305658327697637818380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3277139) (lf 792716004769005590) (lf 1597579)) (node (lf 2886000675) (lf 1035911484024455192) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 9371954895824997842998) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 1103489672657010736) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887797121270128132100) (lf 83572212269080) (lf 828759099465662500) (lf 9887797121270128132100)) (node (lf 1400875) (lf 954868679756480552) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 9371927884122838220872) (lf 120410416439491) (lf 120410416439491)) (node (lf 17248936113) (lf 7453160220494521352200) (lf 17248936113) (lf 17248936113))) (node (node (lf 14161191059) (lf 981884783385329718) (lf 107764488405060) (lf 14161191059)) (node (lf 12953460881) (lf 7822284272944942678060) (lf 12953460881) (lf 12953460881)) (node (lf 8265082710607389065360) (lf 9150612001129799385178) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153061708850118846) (lf 7305766411889671651336) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14698143899) (lf 1008926172627337306) (lf 14698143899) (lf 14698143899)) (node (lf 11732696719070564040734) (lf 1144024264971190324) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610245001371) (lf 134702523645972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 891789699013197836) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3424613) (lf 8191246163922941165590) (lf 9463472261)) (node (lf 55528088969251) (lf 954846691000483864) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172896167501956) (lf 8043699256020504772672) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526567) (lf 1103503967247908926) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 105562176487464) (lf 828759099599880230) (lf 647215)) (node (lf 1351106279510458380) (lf 1144024264971190312) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082829) (lf 8486457149184428113996) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 7010483398720960593928) (lf 2007251) (lf 2007251))) (node (node (lf 954846693886673028) (lf 1035933476740448320) (lf 7674737351848366751806) (lf 954846693886673028)) (node (lf 11437512784544503578646) (lf 8265096202707324796972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 46734814781461) (lf 9372063005305799114848) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 909801898499457032) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 123154631311456) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833759) (lf 1035947767908483124) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451359) (lf 1103472078994309146) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309867) (lf 720657311219318804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3482023) (lf 7674737332057157451802) (lf 1237127)) (node (lf 125355869642884) (lf 900814488306286632) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646665) (lf 9371927879724791709760) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 134705073422430) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574581133446) (lf 94567060111404) (lf 909818391173873702) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1026940568519524392) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 9150611993433217990732) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 6494001586253917896712) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 1026930672914726923) (lf 936857581124190278) (lf 1253401)) (node (lf 135801968320663) (lf 1026915280154820652) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967005383) (lf 134702523547656) (lf 14967005383) (lf 14967005383)) (node (lf 3293449) (lf 7453151215494289850380) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 1117019160754192486) (lf 14966579355) (lf 14966579355)) (node (lf 141300197630113) (lf 139646433312820) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114587295) (lf 1103496268653133856) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 7674737328758622568468) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 7305658333195195957270) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 6715389545532692463640) (lf 10805780625) (lf 10805780625)) (node (lf 42336097181763) (lf 8486457137089800208438) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504023779) (lf 1103492970520854566) (lf 15504023779) (lf 15504023779))) (node (node (lf 221195) (lf 3473791) (lf 7453376406470775062560) (lf 221195)) (node (lf 26940786663461) (lf 900819985864507432) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 9371864833728054919240) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438291503) (lf 7305577260705321746440) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14027071633) (lf 125353386082356) (lf 7453376415266868084784) (lf 14027071633)) (node (lf 35737416605737) (lf 954857684640104492) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502292496) (lf 9150621005030519259220) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105589) (lf 7305703361494888349704) (lf 2105589) (lf 2105589))) (node (node (lf 12416393365) (lf 981901276328181844) (lf 12416393365) (lf 12416393365)) (node (lf 12752142506) (lf 1026926274868150324) (lf 12752142506) (lf 12752142506)) (node (lf 16711753881) (lf 1103490769752735756) (lf 16711753881) (lf 16711753881)) (node (lf 3277079) (lf 7231916387398939181068) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 936849887629803542) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 8412535036313332006936) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 1035927976967716918) (lf 112713432342661) (lf 112713432342661)) (node (lf 134155788370084) (lf 134701986414640) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 11610988677) (lf 954846692946640920) (lf 101166076461092) (lf 11610988677)) (node (lf 10994736874783047434250) (lf 1035933474257109032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981896882577490058) (lf 9371954905720602493000) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17181819056) (lf 6125012661583527231496) (lf 17181819056) (lf 17181819056))) (node (node (lf 12013756563) (lf 100064618692662) (lf 999907981276201030) (lf 12013756563)) (node (lf 1499315) (lf 864785693569187884) (lf 1499315) (lf 1499315)) (node (lf 12470404363979179180050) (lf 9371981937213971415130) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17249067257) (lf 7453367386077380771848) (lf 17249067257) (lf 17249067257))) (node (node (lf 10671579283) (lf 1035947767908483083) (lf 10671579283) (lf 10671579283)) (node (lf 17114341567) (lf 1026932871938015284) (lf 17114341567) (lf 17114341567)) (node (lf 120410617757850) (lf 134700107366420) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195173) (lf 6124994653782087483412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 8191264178321450680342) (lf 10000375941)) (node (lf 55528357437477) (lf 9150566928849641881624) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027628456416746422278) (lf 8043735284817523802176) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 1103496271069052996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 116557292929064) (lf 882806693175001126) (lf 1302673)) (node (lf 97318390292621) (lf 1026932871938015272) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 8265123241897275113548) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 7674566185375712411656) (lf 2023603) (lf 2023603))) (node (node (lf 10256524826167014998022) (lf 1116998268757737483) (lf 7674737355146901635140) (lf 10256524826167014998022)) (node (lf 101717107957911) (lf 9150539918246993887276) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916693) (lf 1144039658134257764) (lf 14295916693) (lf 14295916693)) (node (lf 3260675) (lf 1071931485487693832) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 1144037459715145824) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 1026943867054456884) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 134702523695130) (lf 15101321435) (lf 15101321435)) (node (lf 3457325) (lf 8191102047635353419796) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3539315) (lf 738678306798600224) (lf 22541666230281)) (node (lf 56628003282983) (lf 1008900880973791272) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874311) (lf 9150593972437638709312) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731139051561) (lf 5903588682303826657288) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3288473613) (lf 1008900883591462956) (lf 7305703380186586021930) (lf 3288473613)) (node (lf 7449468967) (lf 1026943867054456872) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1144026463994724428) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 7305658325498614562824) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 109960223342664) (lf 1071965570348154950) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 1116987273641803820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568218308758) (lf 1103492968507588616) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244301) (lf 8781316788803793485836) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104918) (lf 136348770959466) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027619828400288) (lf 864791191127326774) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332689952801) (lf 1103473179177041956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277119) (lf 7674755343157132083220) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 828750302432985110) (lf 90117)) (node (lf 53330676293649) (lf 819738698689347608) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 9150485880549023481910) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 1103490771363348516) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 7305676353091263610912) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 109955995041832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 1035933474525855808) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757233557544) (lf 828739306377019400) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3288604689) (lf 94565113888779) (lf 7305793452179133595690) (lf 3288604689)) (node (lf 16040468655) (lf 1035953265466703912) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 9150566961834990714964) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 8781397851398063046664) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954929289) (lf 954875280517398604) (lf 88520954929289) (lf 88520954929289)) (node (lf 136901614297241) (lf 981884780365135924) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843401) (lf 1103463281961631756) (lf 1843401) (lf 1843401)) (node (lf 3244303) (lf 6493974566855176880140) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597573) (lf 3293515) (lf 7453250300183650320406) (lf 1597573)) (node (lf 15101075617) (lf 864774695634239512) (lf 15101075617) (lf 15101075617)) (node (lf 55531042086981) (lf 8412697182392592056374) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 1103489672254357546) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1400971) (lf 123154362793995) (lf 936836690403262496) (lf 1400971)) (node (lf 57727112241161) (lf 1026920777309929512) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 954873079279550536) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 5682272789415183171592) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 9329000500) (lf 1071953475720249392) (lf 1812111379)) (node (lf 11215908654132547092496) (lf 1144008871808237612) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027432137) (lf 8412724223781565628506) (lf 14027432137) (lf 14027432137)) (node (lf 1720444884563640382) (lf 891813890416492552) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6789122479188201341064) (lf 1035944469373550603) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564735) (lf 918844280247222324) (lf 1564735) (lf 1564735)) (node (lf 6107586635) (lf 1103512759985618956) (lf 6107586635) (lf 6107586635)) (node (lf 3162395) (lf 936849886958714892) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 7305793441184017317910) (lf 4630585349)) (node (lf 12013854883) (lf 8265042148516679974936) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 9372062982216054931510) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 134704134553680) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253969) (lf 83571944275992) (lf 8781541981979301953572) (lf 253969)) (node (lf 1417261) (lf 954873077803057192) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 9150620998433449492552) (lf 5167996997) (lf 5167996997)) (node (lf 974899) (lf 7674539163777948139528) (lf 974899) (lf 974899))) (node (node (lf 10182836929063844724740) (lf 954868683179196480) (lf 114361558171728) (lf 10182836929063844724740)) (node (lf 169328347856932) (lf 8043699245025388494892) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794259) (lf 1026943867457142880) (lf 1794259) (lf 1794259)) (node (lf 17249018081) (lf 7453376393276635529224) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805747853) (lf 1026943869403299936) (lf 10805747853) (lf 10805747853)) (node (lf 140200686117023) (lf 1026937269984591924) (lf 140200686117023) (lf 140200686117023)) (node (lf 794709) (lf 134702523662358) (lf 794709) (lf 794709)) (node (lf 3260711) (lf 8191029990041315360788) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 999881587628425238) (lf 13221798021)) (node (lf 125905692565667) (lf 1026904285038542872) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 9150539929242110165056) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108012517094375590) (lf 1103496271203270726) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 125353654517800) (lf 101166210678822) (lf 1695883)) (node (lf 95119165653132) (lf 1008922871206674472) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436465227) (lf 9371927886321861476428) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 6493992579054663139336) (lf 2040053) (lf 2040053))) (node (node (lf 100615985504407) (lf 918844284475113544) (lf 999906876395864132) (lf 100615985504407)) (node (lf 135802102669479) (lf 9150566939844758159404) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728663) (lf 1103464381204840456) (lf 1728663) (lf 1728663)) (node (lf 3449251) (lf 6124985642184786214924) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 1117018059967332363) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 125351439925300) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114603743) (lf 1103475377931894816) (lf 17114603743) (lf 17114603743)) (node (lf 3309873) (lf 891813891221798932) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 720658410730946582) (lf 548871)) (node (lf 87046201075363972919787536) (lf 981868287690604568) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 8265060179407863906358) (lf 15235326147) (lf 15235326147)) (node (lf 17248821409) (lf 134701181108260) (lf 17248821409) (lf 17248821409))) (node (node (lf 684626317392527492) (lf 3187075) (lf 909828290536620064) (lf 684626317392527492)) (node (lf 127005875298467) (lf 123151745187880) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614661) (lf 7822338331533634011208) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098570) (lf 7674476113383164837896) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715085) (lf 1144008872681259052) (lf 909820590197129258) (lf 10805715085)) (node (lf 12819226791) (lf 1117019159478976552) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 1008922871877861460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 7305676339897124077576) (lf 2039929) (lf 2039929))) (node (node (lf 10268893321) (lf 1008918476045942860) (lf 10268893321) (lf 10268893321)) (node (lf 136351858475160) (lf 100062672109620) (lf 136351858475160) (lf 136351858475160)) (node (lf 1646745) (lf 1103472078054785036) (lf 1646745) (lf 1646745)) (node (lf 3178773) (lf 7674584201973245181964) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3244369) (lf 7305703369191469744150) (lf 1597575)) (node (lf 1335331) (lf 981868287690702872) (lf 1335331) (lf 1335331)) (node (lf 112713432342723) (lf 8412724203990356328502) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603338648727339076) (lf 1103512761998884906) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 9887797105876965343236) (lf 83572212170776) (lf 7674593222366639472676) (lf 9887797105876965343236)) (node (lf 57727649128457) (lf 1144014369366392872) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813212455107) (lf 8412697192288196706376) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203773452495) (lf 828744803935240200) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 864791193341919286) (lf 891820490707484740) (lf 10134659219)) (node (lf 106114751766673) (lf 8412535047308448284716) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 9371954915616207143002) (lf 15101206729) (lf 15101206729)) (node (lf 140204310388927) (lf 101164197412872) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404368998033136959498) (lf 1117009265149542484) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216672799) (lf 1026930672914726964) (lf 69823216672799) (lf 69823216672799)) (node (lf 50033349713947) (lf 1103473178103300116) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 7305793435686459179020) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 8781532967083465801750) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 8412634115505134338072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 8486403099391829803072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 1103489673596534846) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385031) (lf 94567328481320) (lf 1071946878650482724) (lf 385031)) (node (lf 26941055082509) (lf 1035937872303685672) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 8043735291414593568844) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 6272613635771236352008) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10268876933) (lf 1008911876090232843) (lf 7305793463174249873470) (lf 10268876933)) (node (lf 1499191) (lf 9150503889449974857772) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 9371981940512506298464) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 8781541966586139164680) (lf 17248821441) (lf 17248821441))) (node (node (lf 10335977612) (lf 1035951066443415563) (lf 10335977612) (lf 10335977612)) (node (lf 17114325167) (lf 1144030862041055284) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701915) (lf 1103496267982045206) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 7305631310497920057364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3285391) (lf 999900282681540634) (lf 319495)) (node (lf 1026915284114751620) (lf 1116976278525526040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 8486484164185122619456) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498697) (lf 1103496271471706186) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433759) (lf 136347495235595) (lf 7674737338654227218470) (lf 1433759)) (node (lf 3288719399) (lf 1117009263874179112) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 738665112659066888) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282159251) (lf 1008916276754251848) (lf 909835983359918150) (lf 12282159251)) (node (lf 100617327796375) (lf 1008900881645305900) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023623) (lf 1103473177297993736) (lf 2023623) (lf 2023623)) (node (lf 3211529) (lf 7010429357724455305228) (lf 3211529) (lf 3211529))) (node (node (lf 14966595743) (lf 126453166194790) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 1117019159478976564) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114587355) (lf 1103489671583268896) (lf 17114587355) (lf 17114587355)) (node (lf 3473717) (lf 7674728321559367811092) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 738672809240461334) (lf 286739)) (node (lf 106113677910169) (lf 1116976278524985368) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235375299) (lf 8043735279319965663286) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 134702523793446) (lf 7181475939) (lf 7181475939))) (node (node (lf 900803498022609030) (lf 3383707) (lf 7305793446681575456800) (lf 900803498022609030)) (node (lf 1035927981061849222) (lf 136347495333928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 8486421118188385828936) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 6493920521460625080328) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456905) (lf 119856096297012) (lf 101166881767472) (lf 11879456905)) (node (lf 26941189365801) (lf 864785690750517292) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750363153) (lf 1026937270387376212) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924200) (lf 828759097586614280) (lf 25233924200) (lf 25233924200))) (node (node (lf 10805780629) (lf 1117004865827602443) (lf 10805780629) (lf 10805780629)) (node (lf 12819259547) (lf 954868679756480564) (lf 12819259547) (lf 12819259547)) (node (lf 16711852233) (lf 134702523580428) (lf 16711852233) (lf 16711852233)) (node (lf 3162391) (lf 7674593209172499939340) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3391829) (lf 8781442895090918227990) (lf 1335443)) (node (lf 3422871587) (lf 83569997676568) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182403) (lf 1026920777712959542) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727093284) (lf 1103490772168654896) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 11611021453) (lf 819738704393715736) (lf 7231916400593078714404) (lf 11611021453)) (node (lf 10994466657705893576714) (lf 981890277923356712) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 8412724213885960978504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040730801) (lf 7674521149379438624776) (lf 16040730801) (lf 16040730801))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 1071964475802632260) (lf 10403111059)) (node (lf 864788446912544912) (lf 8043645201829859950636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 9371972930014716657754) (lf 1728595) (lf 1728595)) (node (lf 1153061708849987774) (lf 7674701293364533772296) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1269907) (lf 1026940570868416602) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 954875276826345524) (lf 12953575607) (lf 12953575607)) (node (lf 122060489244874) (lf 1103489670777962516) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244321) (lf 8781541968785162420236) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3457381) (lf 891795196571336726) (lf 10000343173)) (node (lf 29140078338083) (lf 9150539907251877609496) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 8265060184905422045248) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 134702925938750) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 105557411561483) (lf 7305703377987562766374) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 954875276826345512) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 954875278302806092) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 7231844327605877866504) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 105560230330379) (lf 891817186803892286) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8412670155297269645356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5704818709) (lf 9150621013826612281444) (lf 5704818709) (lf 5704818709)) (node (lf 3219847) (lf 8191291192222633558024) (lf 3219847) (lf 3219847))) (node (node (lf 2214846487) (lf 1117015861950873696) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 119853881704500) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12913153249393756454942) (lf 1103473178505953306) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375405) (lf 6494001592850987663380) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3359091) (lf 6125057710773940551712) (lf 1368199)) (node (lf 1368103) (lf 918828887084204072) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 8412724209487914467392) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 134706147213416) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1187857) (lf 900814492802809900) (lf 936839988938145830) (lf 1187857)) (node (lf 4228243499) (lf 1035947767908483112) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 9371972922318135263308) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 828753600028393480) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768341) (lf 1026930675532202056) (lf 8781587036667273412678) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 9150611975841031946284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161600663) (lf 1103486371437723656) (lf 14161600663) (lf 14161600663)) (node (lf 3326217) (lf 7674512144379207122956) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 1144040757645852683) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119024) (lf 1144050653250650164) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9371954918371161129118) (lf 1103503965234642976) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424567) (lf 8191246162823429537812) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 7674593214670058078230) (lf 1106053)) (node (lf 12953329817) (lf 8043555118842196099096) (lf 12953329817) (lf 12953329817)) (node (lf 46734412128323) (lf 954863183674900534) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 134701315325990) (lf 15369789635) (lf 15369789635))) (node (node (lf 352267) (lf 3539327) (lf 7674737335355692335136) (lf 352267)) (node (lf 22542605918217) (lf 918834384642424872) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 8043735289215570313288) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 7453151213295266594824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14027202705) (lf 126452897726516) (lf 7674737344151785357360) (lf 14027202705)) (node (lf 35737416605713) (lf 981879282806980652) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632502259728) (lf 9371981933915436531796) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2097396) (lf 7674638242969750470664) (lf 2097396) (lf 2097396))) (node (node (lf 101715631349897) (lf 1008922873824018516) (lf 101715631349897) (lf 101715631349897)) (node (lf 12752142490) (lf 1035933474257109044) (lf 12752142490) (lf 12752142490)) (node (lf 1117015867118911640) (lf 1103492968776024076) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3293463) (lf 7305703363693911605260) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3359067) (lf 999900282413105174) (lf 1089541)) (node (lf 11476967587) (lf 819738702179123224) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 9150620988537844842550) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099004218327990436) (lf 134702926594110) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 13758472325) (lf 981868290710913048) (lf 7305766427282834440228) (lf 13758472325)) (node (lf 11745468587) (lf 105560230330408) (lf 11745468587) (lf 11745468587)) (node (lf 981897982089117834) (lf 8486529204579442917448) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15973613744) (lf 6272586614173472079880) (lf 15973613744) (lf 15973613744))) (node (node (lf 14161240211) (lf 100064887128118) (lf 108864000032838) (lf 14161240211)) (node (lf 12282388643) (lf 7527172396562072010796) (lf 12282388643) (lf 12282388643)) (node (lf 1745107) (lf 1117012562409242714) (lf 1745107) (lf 1745107)) (node (lf 2105599) (lf 7674728314962298044424) (lf 2105599) (lf 2105599))) (node (node (lf 14698143899) (lf 119853881704459) (lf 14698143899) (lf 14698143899)) (node (lf 106115691372719) (lf 112157300195380) (lf 106115691372719) (lf 106115691372719)) (node (lf 999919527894007962) (lf 1103469879702585366) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309861) (lf 828744804740546580) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 909809595080851478) (lf 11074117765)) (node (lf 55528894308389) (lf 9371927857734559154200) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 8265096213702441074752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1103503967650562116) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 119856096297000) (lf 891813892429758502) (lf 1433745)) (node (lf 95119232770189) (lf 1035940071326973992) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362968260748) (lf 8412697194487219961932) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859795) (lf 8191075019440519381000) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856673923078) (lf 1116998270033264704) (lf 8191246189211708604484) (lf 10256632915856673923078)) (node (lf 105015777091751) (lf 9371900847131911159852) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295802005) (lf 9372063007504822370404) (lf 14295802005) (lf 14295802005)) (node (lf 3285391) (lf 5534689831825006821388) (lf 3285391) (lf 3285391))) (node (node (lf 4228112411) (lf 1035953267681312868) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 1035951066443415604) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195727) (lf 1103489671180615706) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522861) (lf 747678908983590932) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 6494001599448057430048) (lf 40133852274697)) (node (lf 56628540153895) (lf 1116987273641295912) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 9371954901322555981888) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 6051162634893771505672) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957261) (lf 1008900880973791243) (lf 891813892698193962) (lf 5435957261)) (node (lf 7449600047) (lf 1035951066443415592) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 8265123246295321624660) (lf 14966989007) (lf 14966989007)) (node (lf 2040055) (lf 7453232278088559411208) (lf 2040055) (lf 2040055))) (node (node (lf 1261025489527668744) (lf 109958276907019) (lf 8191291228506517274698) (lf 1261025489527668744)) (node (lf 9076653869361651826838) (lf 9372062976718496792620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843413) (lf 1103496267042521096) (lf 1843413) (lf 1843413)) (node (lf 3260685) (lf 828744804203675660) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 1144050653250650123) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 9371810780636921724982) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 1103475378200330276) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309887) (lf 909808495569223700) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7231844335302459260950) (lf 155653)) (node (lf 10625612834976808763408) (lf 900803493189976088) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13356277955) (lf 9371846809433940754486) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1103492970386636836) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 79791760605869319544422404) (lf 3473785) (lf 7305703374689027883040) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 112155286732840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 9150620994035402981440) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076801099) (lf 7231754255613330292744) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5436088337) (lf 94567328989228) (lf 7674737340853250474026) (lf 5436088337)) (node (lf 11745452199) (lf 125351439925288) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 9371927890719907987540) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 6494019600652427411464) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349911) (lf 981896878281670732) (lf 101715631349911) (lf 101715631349911)) (node (lf 105565532897432) (lf 1008906378532012084) (lf 105565532897432) (lf 105565532897432)) (node (lf 2040033) (lf 1103464381473275916) (lf 2040033) (lf 2040033)) (node (lf 3260687) (lf 828750301761896460) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138823) (lf 3342667) (lf 7674611229068567592982) (lf 1138823)) (node (lf 106113677861009) (lf 900803493190074392) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926090784102505085681668) (lf 981884781439172662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1103490771766001706) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 126452897726475) (lf 999887085186564128) (lf 1663115)) (node (lf 26940786647049) (lf 1035927976698888232) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 9150539933640156676168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 5903633718300100444168) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 136347495333899) (lf 882809992917844030) (lf 5570207763)) (node (lf 106114751783085) (lf 7822239236948668891180) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206733) (lf 8486511200076538052698) (lf 15101206733) (lf 15101206733)) (node (lf 1720444884563509310) (lf 909828288926007304) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269787) (lf 116555346771979) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 954873077803057204) (lf 69823350956087) (lf 69823350956087)) (node (lf 6107521051) (lf 1103464382010146836) (lf 6107521051) (lf 6107521051)) (node (lf 3195163) (lf 999900281742016524) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3342687) (lf 7453367393773962166294) (lf 1409392645)) (node (lf 15235080355) (lf 8412616101106624823320) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 7822320312737077985344) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 134705074077790) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385041) (lf 83572212711448) (lf 8191291207615796346916) (lf 385041)) (node (lf 26941055131685) (lf 981894675969933352) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 9371981927318366765128) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 693629116385280008) (lf 811091) (lf 811091))) (node (node (lf 10182981044251920580612) (lf 954868679756480523) (lf 1071971072872398928) (lf 10182981044251920580612)) (node (lf 169328347856916) (lf 8265060173910305767468) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728707) (lf 9150612004428334268512) (lf 1728707) (lf 1728707)) (node (lf 17249018049) (lf 7674737322161552801800) (lf 17249018049) (lf 17249018049))) (node (node (lf 87971266199692) (lf 1026943867054456843) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819292335) (lf 1035944469373550644) (lf 12819292335) (lf 12819292335)) (node (lf 794701) (lf 1103486372377247766) (lf 794701) (lf 794701)) (node (lf 3309863) (lf 675621314945531924) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3539307) (lf 1071939182069088278) (lf 1105927)) (node (lf 125905692565637) (lf 9150611964845915668504) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893181639) (lf 9371900858127027437632) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365720617126) (lf 1103503967784779846) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302663) (lf 126452897726504) (lf 1071957877524906022) (lf 1302663)) (node (lf 96768634421388) (lf 1026937269984591912) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465223) (lf 8412724216084984234060) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 828752500516749320) (lf 2007269) (lf 2007269))) (node (node (lf 10671562903) (lf 954873081225707592) (lf 1071964470836527172) (lf 10671562903)) (node (lf 135802102669463) (lf 9371927868729675431980) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827015) (lf 1103466580228128776) (lf 1827015) (lf 1827015)) (node (lf 3514795) (lf 6272559594774731063308) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 1117018061242564708) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744825) (lf 1117018059967332404) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321375) (lf 1103478676466827296) (lf 15101321375) (lf 15101321375)) (node (lf 3375413) (lf 101165002719252) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 7305649325995941199894) (lf 155659)) (node (lf 10805829785) (lf 1008889885857480728) (lf 10805829785) (lf 10805829785)) (node (lf 13624729795) (lf 8412634131997808754742) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564843680) (lf 1103512761596231716) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 936849888300892192) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 125351036878888) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 8043699260418551283784) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545429098538) (lf 8190984947447971807240) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456909) (lf 105557411659787) (lf 855785096081817648) (lf 11879456909)) (node (lf 16040452263) (lf 1144040757645852712) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 9150593983432754987092) (lf 1712209) (lf 1712209)) (node (lf 206716307161192) (lf 7453250292487068925960) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12416393367) (lf 1026932871938015243) (lf 12416393367) (lf 12416393367)) (node (lf 1116998273120780440) (lf 1144014369366392884) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2039961) (lf 1103473177566429196) (lf 2039961) (lf 2039961)) (node (lf 3195157) (lf 8191093036038052151308) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3260753) (lf 7453277321781414592534) (lf 1204363)) (node (lf 2617548835) (lf 1008889885857579032) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 1008906379203444790) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727339044) (lf 134702523875376) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81000834017446539126980612) (lf 83566373568519) (lf 747687705076613156) (lf 81000834017446539126980612)) (node (lf 10920940892388331929608) (lf 900825483422728232) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 120410416455883) (lf 8486484168583169130568) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144045712428351662) (lf 7231799291609604079624) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10403094675) (lf 900819990092513334) (lf 936856486981271620) (lf 10403094675)) (node (lf 12953460909) (lf 819749697295401004) (lf 12953460909) (lf 12953460909)) (node (lf 14027399313) (lf 8486529214475047567450) (lf 14027399313) (lf 14027399313)) (node (lf 140203773386943) (lf 1071957875511640072) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671579283) (lf 1144030862645379156) (lf 10671579283) (lf 10671579283)) (node (lf 11732417495893667069982) (lf 1035937872303685684) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12765570287405265141786) (lf 1103475377126588436) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326235) (lf 882782499758440460) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 7453376400973216923670) (lf 4630683653)) (node (lf 1351717) (lf 918817893981454360) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 9150485886046581620800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214755541699262988326) (lf 1103490773108179006) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385055) (lf 9060122664) (lf 828755801064947750) (lf 385055)) (node (lf 11068262641749675245580) (lf 109958276907048) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5167947789) (lf 8265096220299510841420) (lf 5167947789) (lf 5167947789)) (node (lf 2023669) (lf 6493974564656153624584) (lf 2023669) (lf 2023669))) (node (node (lf 14295441557) (lf 1026926274868150283) (lf 882809987549134910) (lf 14295441557)) (node (lf 34638307581975) (lf 9371864818334892130348) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1117015860944126048) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7674755336560062316552) (lf 3162371) (lf 3162371))) (node (node (lf 10738630796) (lf 123154362876000) (lf 10738630796) (lf 10738630796)) (node (lf 17114325151) (lf 1008926169741606964) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701855) (lf 1103503964563554326) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 7674566191972782178324) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3309935) (lf 101165405372442) (lf 581639)) (node (lf 125355399856260) (lf 819749693805658152) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503843527) (lf 981890278997311552) (lf 15503843527) (lf 15503843527)) (node (lf 57731273498665) (lf 134703731245130) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695903) (lf 136348770959400) (lf 891803992664358950) (lf 1695903)) (node (lf 4228259887) (lf 1144030862041055272) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 9371954907919625748556) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 8781388844198808289288) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282224791) (lf 1008916277022687304) (lf 8781560015069509140550) (lf 12282224791)) (node (lf 105015642742935) (lf 9150593961442522431532) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 1103475376321282056) (lf 1630359) (lf 1630359)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 1117019160485757030) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695665) (lf 1144040757645852724) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070879) (lf 1103490771094913056) (lf 14967070879) (lf 14967070879)) (node (lf 3506485) (lf 882786897804951572) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 6494001593950499291158) (lf 548883)) (node (lf 123705863954585) (lf 1143997876691861528) (lf 123705863954585) (lf 123705863954585)) (node (lf 8338874188302428700867) (lf 8265096208204882935862) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 1103489671985922086) (lf 6778806339) (lf 6778806339))) (node (node (lf 1138699) (lf 3408255) (lf 7674728328156437577760) (lf 1138699)) (node (lf 1035927981531652230) (lf 139646432870440) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 918844282260521032) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324303) (lf 828743704423596040) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026940553) (lf 123154362794036) (lf 7305793455477668479024) (lf 14026940553)) (node (lf 35737416622125) (lf 900814488306352172) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553310987325458780586000) (lf 9150611997831264501844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018041) (lf 7010555456314998652936) (lf 17249018041) (lf 17249018041))) (node (node (lf 101715094446217) (lf 1117004867103031372) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819194011) (lf 981890277923356724) (lf 12819194011) (lf 12819194011)) (node (lf 14295834777) (lf 1103486371706159116) (lf 14295834777) (lf 14295834777)) (node (lf 3211543) (lf 747674510937079820) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3473749) (lf 882806692101259286) (lf 1597587)) (node (lf 6644097059) (lf 1116976278525083672) (lf 6644097059) (lf 6644097059)) (node (lf 117111747322053) (lf 9150611981338590085174) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 1103496269726875696) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13758505101) (lf 900803497418096664) (lf 792723701350400036) (lf 13758505101)) (node (lf 90068884478223274941366282) (lf 1008911876090232872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 8486511190180933402696) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17248690353) (lf 8191029983444245594120) (lf 17248690353) (lf 17248690353))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 909835988728627270) (lf 12013723795)) (node (lf 1466419) (lf 8265006130714777223212) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1035947768177016922) (lf 6107603027) (lf 6107603027)) (node (lf 1153061708313116862) (lf 8191210127429340741640) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14698111123) (lf 1026940568519524363) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 981896874993221684) (lf 12953575599) (lf 12953575599)) (node (lf 122060489244826) (lf 1103490770289606676) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277089) (lf 909804097522712588) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3539301) (lf 8781541974282720559126) (lf 11074084997)) (node (lf 55528894275619) (lf 8412697165899917639704) (lf 55528894275619) (lf 55528894275619)) (node (lf 56629748359235) (lf 8412634137495366893632) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726941383) (lf 1103490773510832196) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 109960223064104) (lf 792724800862027814) (lf 1187979)) (node (lf 1351106279510409228) (lf 981896874993221672) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 7305631303900850290696) (lf 2023651) (lf 2023651))) (node (node (lf 30238650343447) (lf 105562445267008) (lf 8781541996272953114686) (lf 30238650343447)) (node (lf 105015777091763) (lf 8486457131592242069548) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531270608053633044) (lf 9371981942711529554020) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 936823496263729160) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 1117015860944044043) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1117012562409111604) (lf 1581121) (lf 1581121)) (node (lf 12913288357932668928030) (lf 1103475377529241626) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391789) (lf 828753600833699860) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3391859) (lf 828752502127362080) (lf 1630343)) (node (lf 30239321546787) (lf 954857684640038952) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729259987013) (lf 8486511185782886891584) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 5460866824533992112136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957193) (lf 954857688062918700) (lf 8781587019075087368230) (lf 1140957193)) (node (lf 7449468971) (lf 119853881704488) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 9150621000632472748108) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7010510420318724866056) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 1035937874518523976) (lf 999907975907491910) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 9371972904725949218860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716423) (lf 1103489669972656136) (lf 16577716423) (lf 16577716423)) (node (lf 3178765) (lf 8191020978444014092300) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 136348502524010) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119008) (lf 7822284278442500816950) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 134700912672800) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 891794097059708948) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 8191102048734865047574) (lf 1138821)) (node (lf 15100813465) (lf 8412490000317058220056) (lf 15100813465) (lf 15100813465)) (node (lf 46734412161093) (lf 9150539923744552026166) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 1103512761730449446) (lf 15369789603) (lf 15369789603))) (node (node (lf 614411) (lf 83571943604235) (lf 891800694129475616) (lf 614411)) (node (lf 57727112241189) (lf 954863182198259752) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399305) (lf 8265096218100487585864) (lf 14027399305) (lf 14027399305)) (node (lf 13503584176538449985582) (lf 7674512142180183867400) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7674638256168252833928) (lf 126450682724363) (lf 891809490222497840) (lf 7674638256168252833928)) (node (lf 91880723694654925561987088) (lf 1008900880973856812) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027448525) (lf 1117009263874359380) (lf 14027448525) (lf 14027448525)) (node (lf 2089087) (lf 792708308187611144) (lf 2089087) (lf 2089087))) (node (node (lf 10805780617) (lf 1008922874092453972) (lf 10805780617) (lf 10805780617)) (node (lf 12752076954) (lf 105560230330420) (lf 12752076954) (lf 12752076954)) (node (lf 1794139) (lf 1103496267310956556) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 792710507210866700) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3162463) (lf 101165136936982) (lf 872488965)) (node (lf 12013838499) (lf 8412580072309605793816) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 9371981917422762115126) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788124324) (lf 134703329247300) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 112711552835717) (lf 1008889888475185176) (lf 8191237164420267802660) (lf 112711552835717)) (node (lf 11611234467) (lf 1116998268757737512) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1026930673317609544) (lf 1679437) (lf 1679437)) (node (lf 140753461969072) (lf 828747002958528520) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 7748434236364146507923) (lf 1116992771199516683) (lf 1071965575314260038) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8043681230626878980140) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 1144034160576118874) (lf 14698586323) (lf 14698586323)) (node (lf 17249067233) (lf 8191237149027105013768) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805797013) (lf 1117012563415990362) (lf 10805797013) (lf 10805797013)) (node (lf 106115691372703) (lf 1144026463994478644) (lf 106115691372703) (lf 106115691372703)) (node (lf 794715) (lf 1103472078725873686) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 7231799298206673846292) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 8781559988681230073878) (lf 13221601413)) (node (lf 55528894341157) (lf 8412724187497681911832) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 8412670166292385923136) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365720846534) (lf 134703328591940) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695889) (lf 123154362794024) (lf 909828290939273254) (lf 1695889)) (node (lf 97318390243469) (lf 112157300195368) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 8486484170782192386124) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859763) (lf 720650714149552136) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 1144019867529101376) (lf 891820485338775620) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 8265123224305089069100) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098995421161226388) (lf 9372063008604333998182) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293443) (lf 5682263784414951669772) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 1035953265466703883) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 123152416636980) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862875) (lf 1103492969715548186) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 765693307493105684) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 828753601639006240) (lf 40134926082057)) (node (lf 30239724199971) (lf 1144008871808172072) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259986953) (lf 8486529200181396406336) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 6124949611188743929864) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2214731785) (lf 1026915282100977708) (lf 999900283755282474) (lf 2214731785)) (node (lf 11879702699) (lf 123152416636968) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 8412697198885266473044) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 7674593206973476683784) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 1117002667811340360) (lf 999913473465630800) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 864791188308672564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745097) (lf 1103503963624030216) (lf 1745097) (lf 1745097)) (node (lf 3326221) (lf 7305586270103599759372) (lf 3326221) (lf 3326221))) (node (node (lf 35736342700049) (lf 1144050654123114616) (lf 35736342700049) (lf 35736342700049)) (node (lf 4765294659) (lf 8043681236124437119030) (lf 4765294659) (lf 4765294659)) (node (lf 15101321425) (lf 134702523777060) (lf 15101321425) (lf 15101321425)) (node (lf 3350935) (lf 936830093333495828) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 7305631311597431685142) (lf 286725)) (node (lf 10625756950164884619280) (lf 918817891967893528) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 7822338321638029361206) (lf 13624713411) (lf 13624713411)) (node (lf 17248821457) (lf 1103496268921569316) (lf 17248821457) (lf 17248821457))) (node (node (lf 79791760605869320014209030) (lf 3506553) (lf 792721502327144480) (lf 79791760605869320014209030)) (node (lf 88859811120685952419553286) (lf 116553870114856) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101532530700077023240) (lf 1116998268758081600) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 61030076604459) (lf 7305541231908302716936) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 891806191687614506) (lf 5436219409)) (node (lf 12819226795) (lf 1117018059967332392) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 8412724220483030745172) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 828755799051681800) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780631) (lf 1008918475777507404) (lf 10805780631) (lf 10805780631)) (node (lf 136352328261814) (lf 1026920777309929524) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843353) (lf 1103466580496564236) (lf 1843353) (lf 1843353)) (node (lf 3293455) (lf 7305631306099873546252) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3178833) (lf 828759098526138390) (lf 1204359)) (node (lf 123708011454609) (lf 918817891967991832) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681079912863791333380) (lf 9150566945342316298294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 55531981545509) (lf 1103496269324222506) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155085) (lf 83571943735320) (lf 6494001601647080685604) (lf 1155085)) (node (lf 57727649128485) (lf 100062672109608) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 9371900862525073948744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718415) (lf 6124994647185017716744) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 136348770959412) (lf 891817192172601406) (lf 1812127763)) (node (lf 11879702701) (lf 8043600165833586163756) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 1008926170412744794) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884026638398) (lf 936849886690279432) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1270031589404983306) (lf 1117009264881107028) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 69823350956063) (lf 981894675969933364) (lf 69823350956063) (lf 69823350956063)) (node (lf 52232909905995) (lf 1103469879568367636) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244315) (lf 101164465848332) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 7674728322658879438870) (lf 2483134469)) (node (lf 12013887651) (lf 9150485864056349065240) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 8043681241621995257920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 16443179112) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 1116976279532273688) (lf 936838889426518052) (lf 647185)) (node (lf 26941055131661) (lf 1008916274136809512) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996941) (lf 1117002666804592712) (lf 5167996941) (lf 5167996941)) (node (lf 811059) (lf 6051252706886319079432) (lf 811059) (lf 811059))) (node (node (lf 10268876947) (lf 981890277923356683) (lf 122058139566174) (lf 10268876947)) (node (lf 1387137825643986964) (lf 8412634126500250615852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728659) (lf 9371972933313251541088) (lf 1728659) (lf 1728659)) (node (lf 2105569) (lf 8191246156226359771144) (lf 2105569) (lf 2105569))) (node (node (lf 10738679956) (lf 1026943869671735392) (lf 10738679956) (lf 10738679956)) (node (lf 12819292319) (lf 116555346772020) (lf 12819292319) (lf 12819292319)) (node (lf 696397) (lf 1103489670912180246) (lf 696397) (lf 696397)) (node (lf 3326247) (lf 828750302298767380) (lf 3326247) (lf 3326247)))) (node (node (node (lf 73735) (lf 3162479) (lf 828753601236353050) (lf 73735)) (node (lf 94569074278532) (lf 9371972893730832941080) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007486189767) (lf 8265123235300205346880) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 134703462809670) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 126453166161960) (lf 7305793449980110340134) (lf 1433735)) (node (lf 1433647) (lf 1035944469373550632) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 8486511192379956658252) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 7305649318299359805448) (lf 2007253) (lf 2007253))) (node (node (lf 12282175639) (lf 954873081494143048) (lf 7674755370644922777670) (lf 12282175639)) (node (lf 105015642841255) (lf 8412724198492798189612) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 1103469878763061256) (lf 2023647) (lf 2023647)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 126452897759334) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 1144039658134208564) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862863) (lf 134702523744288) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391797) (lf 8191210134026410508308) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 7453223278585886048278) (lf 286731)) (node (lf 12953329823) (lf 1026904284635398168) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 918834386655871030) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 1103475378334548006) (lf 1859683) (lf 1859683))) (node (node (lf 900799099506311300) (lf 3416479) (lf 999900283084193824) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 126450682724392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 8265060189303468556360) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630361895557480490) (lf 630578721601978376) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940557) (lf 109960223064116) (lf 891813893100847152) (lf 14026940557)) (node (lf 16040583343) (lf 1144050653250650152) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 9371954912317672259668) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716307161192) (lf 7674611221371986198536) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88520954912905) (lf 1035940071326973963) (lf 88520954912905) (lf 88520954912905)) (node (lf 136352328261784) (lf 900825483422728244) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101239497) (lf 1103475376589717516) (lf 15101239497) (lf 15101239497)) (node (lf 3227925) (lf 828753600296828940) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3342673) (lf 7674638250666331865110) (lf 1335435)) (node (lf 2885984291) (lf 1026904284635496472) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 9150593966940080570422) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134550210374361710628) (lf 1103486374122078256) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 9887797121270329483274) (lf 83571943833624) (lf 8781397866791225835556) (lf 9887797121270329483274)) (node (lf 10920940892388331913224) (lf 918839882200645672) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 120410282221763) (lf 9150566955237920948296) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248936145) (lf 7305586267904576503816) (lf 17248936145) (lf 17248936145))) (node (node (lf 12013707411) (lf 954863185621057590) (lf 999906881764573252) (lf 12013707411)) (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 1026940568922259546) (lf 15101206673) (lf 15101206673)) (node (lf 1153061708850118878) (lf 7231979435594699227144) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1302683) (lf 1008926172358901850) (lf 1302683) (lf 1302683)) (node (lf 96114251527134608588390430) (lf 1117002666804314164) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245066955) (lf 1103478675661520916) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 7674737324360576057356) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3391845) (lf 7674737329858134196246) (lf 4630814725)) (node (lf 29139809902627) (lf 9150503878454858579992) (lf 29139809902627) (lf 29139809902627)) (node (lf 8412670172895966150788) (lf 7822338327135587500096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 1103496270666399806) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 100059182333963) (lf 7305676356389798494246) (lf 647199)) (node (lf 1351106279510458404) (lf 1117002666804314152) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082885) (lf 8412670172889455689804) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 828750301493461000) (lf 2007267) (lf 2007267))) (node (node (lf 14295408773) (lf 1035933476472012864) (lf 7453376422963449479230) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 8043735273822407524396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933445) (lf 1144037459111002208) (lf 5704933445) (lf 5704933445)) (node (lf 3187075) (lf 8191264170624869285896) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 123152416636939) (lf 1302559) (lf 1302559)) (node (lf 140200551833775) (lf 1026940568519524404) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451407) (lf 134700241584150) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 8191075026037589147668) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122439) (lf 3342703) (lf 7305793443383040573466) (lf 1122439)) (node (lf 1026915284114751620) (lf 864785690750451752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 9150566950839874437184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 134704133898320) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695919) (lf 139646432772107) (lf 8781541983078813581350) (lf 1695919)) (node (lf 7449485359) (lf 1008926169741606952) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 8486529206778466173004) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 6272640657369000624136) (lf 8121147447) (lf 8121147447))) (node (node (lf 6715326495144419672198) (lf 1026930675263766600) (lf 8191291226307494019142) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 9371954890327439704108) (lf 135802505322647) (lf 135802505322647)) (node (lf 2023575) (lf 1103478674856214536) (lf 2023575) (lf 2023575)) (node (lf 3260681) (lf 7305577262904345001996) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 1117019159478976523) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695649) (lf 136347495776308) (lf 141300197695649) (lf 141300197695649)) (node (lf 17114587343) (lf 1103492970118201376) (lf 17114587343) (lf 17114587343)) (node (lf 3522869) (lf 7453376399873705295892) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 828753600967917590) (lf 548899)) (node (lf 123708011454623) (lf 774702702281457688) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 8412670160794827784246) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1103490771497566246) (lf 7181492323) (lf 7181492323))) (node (node (lf 106507) (lf 3441023) (lf 882793494874718240) (lf 106507)) (node (lf 8486322024707295297670) (lf 864791188308672552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 9150503904843137646664) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291535) (lf 7231790284410349322248) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879587985) (lf 123154631229492) (lf 882802290967740464) (lf 11879587985)) (node (lf 35737416622121) (lf 918828887084269612) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396576851988690042896) (lf 9371972926716181774420) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153058410315284664) (lf 7231916385199915925512) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268876937) (lf 981901276059746388) (lf 10268876937) (lf 10268876937)) (node (lf 12013887643) (lf 1008911876090232884) (lf 12013887643) (lf 12013887643)) (node (lf 15101141145) (lf 1103489670241091596) (lf 15101141145) (lf 15101141145)) (node (lf 3227927) (lf 7305676342096147333132) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3490133) (lf 891813891356016662) (lf 1597603)) (node (lf 6644129827) (lf 1143997876691959832) (lf 6644129827) (lf 6644129827)) (node (lf 125907840344261) (lf 9371972910223507357750) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155788370116) (lf 1103503966308384816) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112711552868493) (lf 918817895927611416) (lf 891813892295540772) (lf 112711552868493)) (node (lf 10994736873683535806474) (lf 1026926274868150312) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 981897982156300426) (lf 9150593976835685220424) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17181819088) (lf 675614717875765256) (lf 17181819088) (lf 17181819088))) (node (node (lf 14161207443) (lf 1035927979182309430) (lf 936857586492899398) (lf 14161207443)) (node (lf 3691421747) (lf 8412580083304722071596) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 9150621008329054142554) (lf 5704933395) (lf 5704933395)) (node (lf 1148553160883421374) (lf 7305793433487435923464) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1794203) (lf 1026940571136852058) (lf 1794203) (lf 1794203)) (node (lf 12953575583) (lf 1008918473160097844) (lf 12953575583) (lf 12953575583)) (node (lf 122060489179290) (lf 1103496267847827476) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326241) (lf 936825695286984716) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 7674755344256643710998) (lf 13221568645)) (node (lf 29140078370853) (lf 981868288764755992) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630151028807) (lf 8486421113790339317824) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941351) (lf 1103492972534120516) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 109960491499560) (lf 855785095410728998) (lf 1187975)) (node (lf 97318390292645) (lf 1008918473160097832) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362968260804) (lf 9371900864724097204300) (lf 114362968260804) (lf 114362968260804)) (node (lf 2023635) (lf 7453205256490795139080) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 1116998269764829248) (lf 7453376426261984362564) (lf 84022336846697872777953286)) (node (lf 101717107957927) (lf 954857686116761644) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 1117018059967381604) (lf 14295916741) (lf 14295916741)) (node (lf 3252619) (lf 999873891047030792) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 1117015862219309152) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 1144034160575987764) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913288357382577569822) (lf 1103478676064174106) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440941) (lf 7305658332095684329492) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3424627) (lf 7305649331493499338784) (lf 1122313)) (node (lf 30239724216359) (lf 981879282806915112) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 1008911876761583680) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738601) (lf 5534653800828964536328) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 981879285827190828) (lf 1071947978162110502) (lf 2214731789)) (node (lf 4228243495) (lf 1117012562409111592) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1117004865827848268) (lf 14027448523) (lf 14027448523)) (node (lf 17114800375) (lf 7231871349203642138632) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768329) (lf 1035937874786959432) (lf 8781650087062056714310) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 9150620983040286703660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966907031) (lf 1103490769484300296) (lf 14966907031) (lf 14966907031)) (node (lf 3195149) (lf 666609717644263436) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 136347495776267) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231053472) (lf 8412580088802280210486) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6510338081) (lf 1103512761327796256) (lf 6510338081) (lf 6510338081)) (node (lf 3162431) (lf 8781541973183208931348) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 8781397859094644441110) (lf 1204357)) (node (lf 12953329809) (lf 774702705905336344) (lf 12953329809) (lf 12953329809)) (node (lf 55530505183301) (lf 9371900852629469298742) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 1103478677137915946) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 112159246352395) (lf 8781541979780278698016) (lf 1155211)) (node (lf 26940786663433) (lf 981884780365135912) (lf 26940786663433) (lf 26940786663433)) (node (lf 936859236700815496) (lf 8412670170690432434248) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503584176538181550126) (lf 8191020976244990836744) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1204243) (lf 126453166161972) (lf 8781541988576371720240) (lf 1204243)) (node (lf 11215841098488869093392) (lf 1026915279751774252) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448521) (lf 1144030862041235540) (lf 14027448521) (lf 14027448521)) (node (lf 69826438225983) (lf 855785093397463048) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416458905) (lf 1026937269984591883) (lf 12416458905) (lf 12416458905)) (node (lf 11946770586) (lf 1116998268757737524) (lf 11946770586) (lf 11946770586)) (node (lf 6376087635) (lf 1103503963892465676) (lf 6376087635) (lf 6376087635)) (node (lf 3424537) (lf 855785093665898508) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3244383) (lf 7231979443291280621590) (lf 1409359877)) (node (lf 15235063971) (lf 864774698452910104) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1116992771199942710) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 134703463465030) (lf 1892455) (lf 1892455))) (node (node (lf 13758734477) (lf 1026904286984699928) (lf 7674737337554715590692) (lf 13758734477)) (node (lf 11745452195) (lf 1144019866924613672) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 9150611991234194735176) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181573296) (lf 7305604282303086018568) (lf 17181573296) (lf 17181573296))) (node (node (lf 1220629) (lf 1116992772475125814) (lf 999910180299456586) (lf 1220629)) (node (lf 1466531) (lf 8265042159511796252716) (lf 1466531) (lf 1466531)) (node (lf 14295916739) (lf 9372063002007264231514) (lf 14295916739) (lf 14295916739)) (node (lf 17249067201) (lf 882780300735184904) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805797005) (lf 1117012562409111563) (lf 10805797005) (lf 10805797005)) (node (lf 140200686117047) (lf 981901273039798324) (lf 140200686117047) (lf 140200686117047)) (node (lf 745557) (lf 1103473178237517846) (lf 745557) (lf 745557)) (node (lf 3211559) (lf 7305586274501646270484) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 936831192845123606) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 9150593950447406153752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736546106405347334) (lf 8486457142587358347328) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108016365720846502) (lf 1103512763743715396) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302667) (lf 125353386082344) (lf 936849888703545382) (lf 1302667)) (node (lf 96768634470564) (lf 1144026463994478632) (lf 96768634470564) (lf 96768634470564)) (node (lf 114362968211596) (lf 981896876067078220) (lf 114362968211596) (lf 114362968211596)) (node (lf 1728691) (lf 6125057697579801018376) (lf 1728691) (lf 1728691))) (node (node (lf 100615582834835) (lf 1144019866924613643) (lf 8781541999571487998020) (lf 100615582834835)) (node (lf 135802505339063) (lf 8486484153190006341676) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827027) (lf 1103458883646619656) (lf 1827027) (lf 1827027)) (node (lf 3318163) (lf 5903624713299868942348) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 1035953267949748324) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 1117015860944044084) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195679) (lf 1103472079396962336) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 7305703368091958116372) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 7305658338692754096160) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 100059182432296) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874309) (lf 1026926275271098432) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 6272523563778688778248) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288473609) (lf 1026915282369413164) (lf 101166479114282) (lf 3288473609)) (node (lf 11879702695) (lf 1117015860944044072) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 8486484175180238897236) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 8191102041038283653128) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094462613) (lf 1117002668079775816) (lf 1071971067906293840) (lf 101715094462613)) (node (lf 106115288719513) (lf 918834384642424884) (lf 106115288719513) (lf 106115288719513)) (node (lf 2040021) (lf 134699302060040) (lf 2040021) (lf 2040021)) (node (lf 3162383) (lf 7453160222693544607756) (lf 3162383) (lf 3162383))) (node (node (lf 53328528744465) (lf 774702701744554008) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033730115) (lf 8265042165009354391606) (lf 5033730115) (lf 5033730115)) (node (lf 17248821471) (lf 1103486373316771876) (lf 17248821471) (lf 17248821471)) (node (lf 3408193) (lf 999880488116797460) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p42971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c17e80f0896f029425b52ef80ce034c3bf888b0ed2020c0038270a4530cbc0784793a4521e4a407c0d30efe1e0c445887b0ed2203c040800908b112ee05284ba9017202c44588270a354bb603982ff01e14bae2408514a5d3149435f52e783b6026497347c5869a1f12973c127069a48fa972c4bd0a2d4b8e01e80ac8f0f034c3c3884310da1a7a965c0ff09d64b2a8e3c29f238d4b7e271806708064b7a970c06725bf11ec22d52dd81660b928e3d1c724294b6e07f84f10c8a4b2a96ad2d501a54b6644588270a2d4b5e033847b08bd4b563c1926b01051e263c480d2a5a71c7c1d8415980ce05dc0ac52d18d0e12a2967c34b051d469e2fc91a6a59b49ac41552cb855611f43abc0670ead4b263bf80d284e309c414151c7a38e0c8243ac88f10ea1b2a963c0670536010403f52c5a4d61f82961c17701fa0a7c17587c4a583019c021848301014afe1eb8320a57b17e428d52bb8e3e1a7a90fc0bf05c51f16033924f10861f141408013000e487a927c0670ee21e6c9275243a4860a1a95cc06702ee056a95bc71f075d1fe643587f8a56b491c3d347d190861f42959c3030d594ac6134826d255f08ec17048158ffa205291ed23d01a54ab602d82db255708ec13347818f02034a3a9c0d30ea6069a954c3eb071d469e069851b234e1dfa953c3030d6d4a9694583dea547043419952a1a4da081294fc32d05c148d611c9234a52705dc949419183220e3a94ec06701ea02a4040929ba4d61de294cc12702ad4836039920c8567026c159529786320f7a94ac7b104094a4e03380fd03a608140ab9291a48e1eca947c82f0ffa1df2946c10d05ba0cca945c88110014a2602d81caa50f0bfc1475221840a48843d947c990e21f22942c1870af14a0e02881cca41b0bfc906470f8dd61c3a940c6910d7122064418880a4ff1e1c069527d8afe0e3a419c88f106549ee29286bca4f319a48cc4891912622448fd52778222060c045527589fa03c2939c5090be549c611c82668f9b01c40f9835d02dd06a615a80d303521f323e5c88b0f9549be118864705111f0643d87c0a4db1ecc935c87b0ed94986035829f24c149a60348158a4cf05dc102523f80d248fa932c1e924c704643048228a3f347e438747df8f9a1f7c18f51c380a6470a930c03f00fd1dde4468776a427484c18f525f8f7e497644687cca487490c3e0525380d6494a92dc1d101a602ac91ec77f11161dd23dec0f905960c7a3b0c05100a6072a3afc81501a61d843c4474f8f7a1f143a7875f0ed2204c91e52598f06034a3abc0d30efe1e0c3a787570ed2203c91ed23d0105495e43d880ea4ab1f144218812a4a708c4141525188061182927c07f000a055a926c7770fbf22343ef524b814a492627b80f0a48b49140695241a482034a923c87b0f2d49163cb924390f61e0a920c785237e055a91fc0d30f061d5c3cb815c8fc71d7c3f1523d8012116a91dc88b0f2548960349224a47305c4045523780d2010407e8177242301fc06992110ed148d6185923380e60d6c14747a990d61ea290dd21b0f7948c60ec8156a45f222c3de522d80de022a3d2c88d0f4948ae445880a9043034c3c18757101e11623adc0d30ea71e940d4c88d0f01002e0d487a50f521d4c3ad87811042034c00584a4a4531d3c3d78206a44f03641995225824e488e069878324431d5c3cb81588f331e6443587c2a43f055c03f921d8f26486e4458768a4331ec43c6c88d0f1946e605291b8a42f1d7c3e24895912a217e447885e84e31f14069875f0f0d09a6134802104e148561188280a427034c3ee921191161dfa907c0730616483611c828e812301bc048520b8ab60542904d18f0e19481e011803704cd468602b91a0a3271bac8c947f58e761a8439847678ece1fd2902c243048a1b82901c6e70e3548060b38378a3ff02d426f51fd8dda19bc38651fb8dd61c928fcc87f0fcf223c3f3476391021d8c40083d8a3ef46ec01c51f58de61c928f9c20107b51fc644987f0a3e3224444987e4a3df11ac20a487790ee1b2a3d0c5e723d11d963b287a09077224c41d51ed822e0cca3f9c7630fe60d428f5c39b073a0cfc16047e991061fa28f4c331065203c28f3c0b5044207228f2c24906120b028f1c21f016a07228f0c6cf0e35477e18282c0a3bb10fc26b46378dca18da8edc7390e2d476637983a5069d475e00f8035089147561cd839f23a7028c11d8307058147462bb85710279473e03781130115469620691a4a39b029427f840d0975472e5698cd50cee333a8e4c31f238f1ef444587dc8fef222c3fb51c580ea1c1423751c380de04440c7808ca38320448dfc86b0f3146f607180e9007146ee11e823f0dc146e628084baa36f067c2cd51b580de04640ce849d011946ce35b86bf060646c628480f0a35f0444037819b011546b6088806f033a126c04651ab8326166a41ec88b107946a60378113011d469e4458826a34b029427f84b28c07180c38d519b814a101c8cd51a389f201d4245840508dd468603781150932023a8cfc06f09f2124c237519d80de045424c808ca337133c27b84b2a3331c3c316919790fe213e447884ea32b19648c051938e1e4646391918f90fa46364498890a3171b6c36b86630cba0c3414751898cf61c4a8c3c6ef0e21461629f85410071460e38886c3068546061208305052d) (q (ReplayFast.packedGroup 6 0x1b823a1c7430e354f7640a84588ea7026c1798752a7b7486c1415299869a4a643cc8280a7b3102c22453d787e21c6a9eac4f908dd4f4e353872ea7a308b496393cfa4360a029e6c49501194f2e3a483f4a7931da49e3c4e710954f1603881f301e14f0e3028228a7831c0439e85e30e654efe01e8481099602049ded29b01554eee0fa816ea7731ac438d53b782264de29dac1890f9a007c916537980a64de29d9d3ab07a54ec61818332a62301c498853af8b3a06aa9d6c2f30f461f2c9d6801305714eb60ed81a6a7570ce41cf52958f4a4a529d4c3b701e14e9e35a871aa74b0c040fb92cea74707dc8d853a187fa116299ac1f300e24cd23d8c20701561ddc3d8539f881611329cec36f06d21b829cdc2eb0c861a6a8d8c30f23614e663c68144a26b15b489a5397a68601fa9cac4cb01554e4e24d8090a72300dc136538f86861f9c3ff83d8a71b13e4298538b8ed249829c4c3e5071d4d0e9a18768a70f10142245385806e112a9bfc84b0f121da440a937ea7070c6410253818ede1ed4103537f81064df60048458a5234a4493451c985d6190c8e48282a6f71f1c40a845ca6f306549165377a4d24ad695a81aaa6eb00a413353738fc60c829b8d1bb04dd4dbe041936da43648529b5d26b01054da6305871aa6cf1b8c1c4536580aa48b29b1c3fd08b54d861f18384a6bf1c04397535d825605ba9adc1d9024e49a29acc30f26af141c0785355808a02a29a9c4370c6d4d4629186bea69f124c984534d8f8220aa9a5c72d061e0f4a9a4d2150f3248c29a3d24702b14d1691d9230a68748ec0ac5341821e1354060533f880a113299ec7792633491c93447df85d208bc3ef82b48817102c20486e0a6270774425530380fe48749184729861e1ca41e952eb8e7a1c042f1872ea5cf01fc971c769247649a2970c7f10fc94b6e088818f25a3014c91652cb823214c2964c77701514b0e3e191bf02b94afe0bb9230a57b1c241be437b8e120dd21b9c3730db20dea92ad25508b54aee01e80a88f0701cc3c1529d89ea4aea005c09d001505f604b817c84e301ac138524380d6490a92dc0f724b549be04e92caa4a30bac96d51c785d6471a3a7c06d0e9d48de0e9923691270404975488f89ce4af2446c2ed257d222e04e92d091070bdc973487b80da49ba43cc4ed24a121de04b929c90e7074c98c487180ea4c0a0acc1d302b121be0e992c290db1394970486b812e4b8a041c067010501fe033807e810b019c042408180ce0202043c067010d069e04c81a6850301ac14040ad812e02b2058c09701610ade04d82b6856b026c15a41ab813206aa22ec06d08b9116e036845a8153025c05444a7813a129a22cc06d08b11186036846088bf01b422f428580d60a12144c06b05110a0e0358282850f01ac143415d80d205720adc06902b5055e0348156894b027425240ab812e02aa057c097015d0ae604d82b889530274254408b80e2022a433c1852625218e44188768f3f220c3cf4851910621423eac88f0fa91d5643d87548f1f21ec3c7484b91164b223a6c88b0e99206e4458866900b222c40d4803900a200a3f7c8050fdd1f6e40287da9093212c4244837909620da40cc84b10312176438886290af21c442b481790e2205a429c87110a51d76449875c90b7224c42e47fd8ffa21ba42cc7fd10b521163fe8844905f1ff44174843908621b2420c84310b11eee42187ba8a7321ac29c483190d621023dac86b0f691d4644687509013223440447b9911a1ee2365c8790d951d7643986ca8a7320c429c40198eba00623acc75900311d563aa80188ea31d4400c474d8e9a0062950c0fd00ce4a8290ac06b242948c6093806924614cee0e89304a6730424028922ca50f01cc94351e5814647928efc0a323bd476e37191da8967029425940c1813e030231cc6e50c7146560399194851f01cc14744b5814a12d225cc0a509710a5e0398296852701cc149429180e60a4214ac07305290b0605182c088df01d4237416f80e205ba046c06f0119024e03780928c7b1b9431e463b8dca18ea2aec6e70ab9023e037808e8e2f1b8c38b51a980aa46a28d6c057235946060399180a66f1cf438d5335861e49d293bc07100a249da999c07103ce06140b752a1a54201fa998c2c304cd4c1604c93048edb1db443d87e106414cbe3f587d990e21f62930c0ff24c14cb61f7871aa65701c40f3818302dd4ca6176810307ae0c72980c103260148e6028810900de48e294cc1db00d60d3494c5327904e1462992c5f32647150c2dc5321a49e1fee42187fa904b1ff4412531f80aa473a045c05301154c7629184d68f47222c3d1531b812e03e41658047015148860349220a63304840b98156a62f00d4227531584b64662989c07303ce0d840b7531183ce03c2987c037089d4c3611c826c8f0b057c09e40d381a61e1443588410ba5467602b919ca6170c24356530980de015404753078f0a034a8d7c055235d4c1609181a6a607046c27c80f0a59f046c91ec4fb01e105f691e80ac811705f404547978bf2174a3c8c86b0f211e0e03380d300ce1e0c43d8797259e055a980c3d704094bfe38f8b0ca5fb14ac35f52fb821e073297cc5070af14b6691587688eff034c96c877ea5ef1e9440651c780ce471a921d24301a548561789214a5eb046c97852f3901a2076446881ca5e3) (ReplayFast.packedGroup 6 0x4f4e39d93d2ab0303b406e8187045155fe269957d880e12caabdc123035555e63818730aaef0bbc07c9258aaeb48141474823894e1a6c4218822aae716a40d54ec38136026478783951d854b4e0f182fb25a555c603481e124fd55be2a284130dc155b62d891a4aad70bc4144556983be0572ab3c4ad27e14dde0ec812702e64ddaab2c109011d558ea1787129233140c20984b48a4f149ca1d48dfa81a136a466c8cd11be095c48c48cd84ba0964466556190fe213c315555f8d421bfc397555d8dda1c32a2fc53b10731c24370483580a60242362c421106a155436286c90c62547c1a24835906a20e442987ef28bd556e3638346aab31084aabc6130c55540638183bf2a0155562a185b328ce15e2aa9c41f0cea18aaaa8c1e92929553e30c8636939718e431b80631395553605f82e0aa9710b421e8038a62f007c98b554984b20c6416a5547874a0f6aaa2cef321b211dc86d5543a19a437434390e4aa8309ec871553f8c3211a433153db8df21d163a28716a21b4f6c0415027a04e43441a6910c8feb1bfc3fa553d84b218caa9dc6fb0e2d54e605280a10b6d54de017828eaa6b027c016801d014205440e5506b8b9641aaa99c6910e4554c60a0952aaa5f0e8c9e0552d8dce5112a95c3450fde54a64448710aa4f027c00e80a3005e09b417155258cee4662a91c09f01460b82a90c6ef2331547e42987eaaa3b0cdc1a25513813e0284a89551b89de1e1aa8cd51911c619a447355198ce219dc4ef5517814a027c29284daaa2b184c316551384460722a88c6e30e35543e05280a12a11543604f950b81420722a84c53d0b71541e10d838aaa0b027c05182e2aa0700f403f55018e7e1ccaa7fd3fb05c5501e2759406a9fb186437054fb85c653e600e802f04d94a7e04f80a3253d1d9e37787668fe71fcc44b476786a21c443b38888a9ef02940509322a9eb00f4040929b10d553ce04f80a1043a0722a78c32d07f153be1828241052153b624182a90c522b22a75d2c129d348740ab54e785fe5362a72c05d0181538e5728ad3083e2b0aa70c24704921b82a6fc719067e53763708249073d536e04d82e924fd536611c8290a9af01ac116874ca9ab045c1f58332a9a713bc201864708c15346323845ea99f50f425d54cd813a13b442554cb8556438aa64c2f703c64962a63c0f9020639e2a62c6f10e45530e08b94c183d203c2a5fc117297b07ac078536582224d92a5dc3db0ffe20043f394b99102460aa5bc05501192246448887ca96b465c38654b38c2618c2a58d49501e202841cf54af898212fc7b653f3a7e61162a56c5070e5d52ae08c810b1ee552a6272847b2807500c22f54a78d0e1f7aa52c03d098202aaa51c5a90949528602f8150a93f076409381a6a93b0c04199549ba59a145aa4cc7770155525e343869ca92b028c18380f0a927466c7b854918242049c7ae548f8ea21daa964d2c90ed5488e0349222a91b1e940d3548b80c600e2a44c22f05920acaa43c61f0e0e1b82a42c0b705c1520e279864108b5519e27f94669f873f0c2b28fbea48b074c922815aa9031a341d1947f85620e62a3ec57b0b061122a3dc10d018151e63f48800a8ef0ecca3ac3390731173e2e786950e4151ce05f81cca8e31844316546f8e8a1c6aa36c7410e2d51ae36d8636a8d30c1c1e949ef8bb612d248ec91d13de27ce37189f2a8cf103423754658c56518e4288860a8c302fc172545f868e11463638630888f111c011845093e71d0438d49e9821e03024eec05d09a6272e2038448934721fca24491d93e624744ee885f284227a248ec91d1396263e3a39428923b24744c785c3134526e605f81b70395263e2de85c51372263c29e945d887e1572a2dc16728b31c242bc54578e120ddaa2ac337074a0d42a29c6db0c7218dc0318409089150ae42d87d293e721fc4f9491d827e027404d891d13e621fc3f3885f068a1b1ca1554518e12059c1bb544f8e8e1c6aa26c3a30735512e30e8038a8571a3c4f449f3a85627cca24c6eb0e21511e43f8710a88b1d2438d542b8e7650aaa21c14f0ab9510630e861b007150fe0db943d8a8616d2914c327245150e6366871aa85b1b4438d542ba856272c45280950bc650b436b872f0d521a9ca1c89b90b82263c292943b84421832a1cc543285b50b44d185bf137250ac4e585e3286f06dc2da54358d521a9c07882210a5e1832a19c6a901e150c6388942fa5160f6aa16d42b0af6272a110c221042203c2a15c5c32406268aa14c6e50e35509e0cc81c6a84b0c24a11c23b0581508604e809b2835507e4408860a83b13ec29780f0a837184c34754198e961c6aa0bc7010e6d5056035881324ae485c92c800f0505504e04e84ef1095504604f810b01e1503e00f8266a81b12dc25d840709bd502e3bb880ca8130aaca03c40308fa501622d9403a5b2020a91ec1eb023248f2a00c06910f247040ae53ff808a01a407b80a910e64ff691d8774a7f71b9413653f9808603fc155848301054fde07c84c5009205f29fac04308ee116c9f9d2d901014cae099932aa7e317a49f7c5430b654fb637091bb0072186c13753eb87ae075495053e983be0d340ab53e78a8617642d953e581f6012426580ac8fbf0b143ef53e383ce0f9c11453e1893a024a8bdc03d0155459e8bd84e709e2459a8bdd17b09ca45a29efc64f0caa))) (q (ReplayFast.packedGroup 6 0x12f47fd84eb080636d4aff900105f2191c41189ed0d0a170c38989a110fe10fc427862b13b53ee60328fb903a64842af5c7e7069136d620184eb01d2039431f86ff0be61674af584608ccb143c03a80731fe23f5c6da8ff5054619947fb95ff8d5e1c6aafec8c70cea22fa332c0751fea01cc7eb86910c862394330c6650daa1982af6c0e501ae57b2afdc02b00361b9c372844d1b6556be03a95af1fc73f8c7f2c47d1fc957e6238893500ea57e2ad7c471126a01d4ad795f98b36156cafbd5f7090611dc89d55f7a25611f489855f5a26e57ce23b912cab5f143c2c08ec508fa450c23e95af00e6438c723829f2b374e9c8894ec580ea44dc89c85671d894cb603a807321b60a8c89d4ec580ea01cc86d8e3f0e364e9c357913b0cca566c89e864311c9143e03a806f1d8a143c8a5cf232183121489d4fc3a1f60b1c88748af812e00f405587790eea49ac923884b00fe09dc0ab4513a476055a287c50f09023b14238893500ea01c428981711f8622bcad9904302ee424a837d14b110641ba7e1cec50a1e144c0388fc3116e05c423888af926a22bc2cd4fc382f205dc7e148b780ea01c480381751f9522be37380e501ae4cb2317d5610e25144e2878ec50a22144c457862f090a01d40398071003600a487690531fea067c090909d02b21e548df87770ede4b1c93090c1223a099c16182dd10d63ec2317c481090a3b142888471126a01d446388b70e2621fc442887d109e215c8c6862f2be622faa2ec53b28b957ce8ae843f0b354dde382959e8c5f18bc46093770d221a84464864d8dd61c82317c6ed0c221934317829b114d4dde03a80730e0a199c307862a9187170c45c853b0aba10fc45f862b0c26230a457c50f090a24d409f8199118e1c4c43f887d0fce46342de88bb115e0d1419a943f036e0e6c2f583a323f62322798c34d05ee4912287cec500de01d47a395f30a1e144cafa81710332067c74c8ed500de01d40388eaf03a604840398ef901d2039491182f905e20bdc7a58f0b1e621cb42f9859d072a4ddc75f55f380de01d46bb80e901ca027404c8f431d7e16c4af955f580ea3b1403780731df201c4757850f0a26039406b95f51daa08a41f18f3103be0d3417b88831d7e06fc0de8e871d32025c090923eabeb11c449a80751d8a01bc2cd80711d5e14447a4847f1e6e56cc74c8173118e22dc33a843f117d57be05f84deab8f1d7c2304ec588f611e4287851108e224d407480e500de571c7958d7f2bde166c0b88ec52be717ccaf8c73b0e3557be23c847b00de24d423884731e7e56cc75095c72bae03a407280d70b0257bc3a4873b045217ccaea81731d8957be037847908f635fc38d4ec588f211ec037893508e211cc79f95b31d42575c6bf95c701ca035c76295d5033e4cb69968228ab6706642ad859a9d8b074c2ce812126ee49a476287950b622074af48f508dff1bfcad955ed833e08a2af5d2f3094957a620184a4a44b076491255e790fe57963f38342abc70d3492055e184ba18caaefc0e501ae05c41148fc6abbb573479155db80ea01bc79184791e55576603a806f1d4211e474c5405802e001ca0255d780ea01c40378eb708f23abaaeac07500de3b7423c8ed4aba71d04a9d55d1897a113aae7c0752b9e11ec2408fe8ab9f01d40378e9908e63a5a7e3c07100de3f1aae6c47b090244aaae5c76924561162ae4d40b01550e0637e83810e89571e03a806f2b8e45d42428f46ab8f11ec23c8f56ab8b4b1c3b4827f10954e3e19b938ea7eb0ff49fa55c3aa3e0d0a961d2c5063d418e49989c904f623727e3cfbb1f8e3a54038806f1f9f05cc7554fc780e23eec0378ece9f773f1c0bb81791f753f1e7e38175200524d67e78934a03b4b0c1444fe79d6605cc74e4fd9804e006c0a84fcf8ace1b8ca368f358e2a1c6a76dc175207124d62bf86fb28da1624ae186fb00ea01c42bc86db00e6198c49a8fd902e2009c00d81511db6418c0ba81771f9d3b6e038806f1d6a407476d49359fb205c407280d700ea01bc013801b04520f8c1c081511fce3d1c7ab8f3512693f9e03a906302ea3f9c7ff8ff3069a24d63228934a0c701d4038906320a211f415188d4a03b05cc74f4f3580e201bc75a834d1e693f660b8807300e201bc013801b1dfe40740ba81511fb1570e2c688bd0afe170c45c55c180e601c437e833906f1226e401889aab7f0a6478e55bd836e071aaddc7e706893ee603a807300e205dc0bc8fb91f7e19147e255b992d622d41008940ab6f048491155b582ee05e47e055b380ea01cc3508664ab6311f482f55af8b862362a88c7392a2156b603a807308fa0a8c87555ab85423b8a83dc47d214523f676482a11d9923c615182ab20f5233646688f104ae096c47e4e939fc23a4c1518fd2ab5301cc03883c92b4f0ce41be50ab80e601bcad395a921560a8c77455a980e601bc14e82a91df9569e039806f1eaa43cc14d90c6a3b71bdc8ed55a5853e0a6c85855a384e2568600b8460ab3f01d403986190cc5567603a806f1e460a6c85b559b80ea01bc791829f221d56669168021051d565e3b7881108f611640048080ab2b48740ad559385d65052ac8c2eb04e11d3e3a78282ab1f0ce41cd558d845a562e17c8282a6d714549b5882aab130144084808ca727015c9c95587a37a11baac2c50708dd560e843829f2101) (q (ReplayFast.packedGroup 6 0x5dc38088bb117a172c4644ebd80ea03a406b85311d8a13547b780970bfe1c6c03a80711f7e01cc7eb806f1d32019438a86b50b363f7c0b8961890f311c42ff807500e601bc86088791e464cb438d87410d5e44ec47486611ea521e686084711fc601bc11a8fe51d2a01bc015801b0892133c79284d5097a17fc795840300de01c475581e100e63bcc27880650c8a21e4406881d094a16a475e93a7037a3c4ca6382a12b253f9611a84f1218211c4015801b1fc6112426a84cf00e601c4032847d1fca450481e90e31f4e02740f080f52c02444cb0c81712295580603990e300e240f4015801b0892133c8a080650d6645247ec82f929a605c4ae34fe380de01d42ad8fe31d29430603790c12c365804793561ba18211ecaed50c180ea44dc037807521823c8ab0cc0ff053e0bacb0bc84b24461da4002807eac1708c4138548985e25222afcd38100fd494e1789252abeb01d4733871aa7a30a6c9e847c583be1f12905c34b07a544e6448870e9eaf191c4604f538cde2392342c5ff0e35199614c95908bff00ac00d86e70dca113211ac665046a01d403786850bfe17f47948f4703323d5c23a920a8bff1a1411a806f227217fc7a98f2908e60664905d14b1e7917fe11a86650d0a44e4afa806f0bfe57e4239920b033235c438d520b804e006c905806f1e7d580e013801b0dce0542afcc68500de08d433288471e4d563e0db958eabeb01bc23c84751e763b1479355a98e0656a289cc6850cca08d403780751e46211e0cc917c8d0b199411a86850af611dc240841700ea57d42fe8847227157d603a802700362454afa46858cca08d403a86850bfa57e40cc90c1226e580623e9142a18301d423d90c0abf308d4332917d8af63f628add09308f642528a5c55b1fb13b162ad88468d0b01d4013801b0d0a456c89c8e9f8ab624560cc81508d0b11c423d847d22fa181c2bd8685225e211e0cc8fd88d0b00ac00d94290899199611a8665126a274c7628685139219bc376870d10fe1f9c419884708ee3a7cafc85811336155436483451229211e3328ec50d0a272449a89d30cde08d4238807300de452c7958f011e7e066432384730b3658047ac46859d8a199411a8685126a274c238807500e601bc330914b2b5e06642cd88471e7e11ccb00d6011ea956be79584751e41452e4e9847100de56cc4238f2a8d0b11c403a802b003611ec34295f70ab64ddc2264e9f83323a7a762c235229656bc49a847100ea01bc2cd81991e46573476255afab5e19942c08e9eabf724ccad3c7092b4d56be11a86e7126a01d403795aea29708d4afd893508e201d403795b3229557ee49a823508e256cc7624fff869a45427f9cfff1d3108d611a807500de3a647f98ff11fff12147fa4ff3846a199403a8ff31fea17f449a89d3108f19bc42342358cca11c407480d700e608d423d847708fa57ec7fe8fed1fb63ffc2fe8531097a133c7fd8db51392191caff90009d3f22f403e88dc9d374d0c9634235846a161449a423580de01cc7488e9f0cca08d42c389d31d421914423c67513921e7e9bb89c2846b01bc3cf85fd04691e7e0378e9b046b576474e4233846a08cc3ae466580de17d42878665126a1e7c74e8e9f1d3601bc0398e911d3e01d474c84710056006c2c085671d4211d43228e97089a567c42355c79022495c8df9259001a49a274dc47101d2035c29884bd00de166ca2e853b0aba133c74d806f00e63a4403a8e991d4236d432289db13d91e7e2fa89350cca01d4037879f1aee56be7918199288a0e3a3cfc6650a1e24d4b0596032b5e5854ae386470f3d5856348807500e6190433089ed0cf62392ad7c471126a01bcad9859b2c225804ad7561388ea3ceab08cf5908ea3d02b00c6e72bfd571e039806f1e011e7e17c84f30d22580c49a850f0cca1e7c238807500e601c403780651d6e19840e995b32c02229479f81ff07fa571ab07d25708c1580e332806f2c05582e332806f0332580e795847100de19940398ef30056006c23a86451e42156c2269377108f170c4d0479f80de17ec42388810f3e05ec8c4819903263b3a8c4c8a72312231aafec6190c71276e337867513b556feadf8f009033206444355af9e7611d47aa525b8132496a8a6d4130ed11a5e17b87c48ccb1994ad7850f0d2e1a168a6807300ea19843488471126a01c4ad981990b361b9cb0184770d0a43a48b086b30dfe581488b95fd212d580e49a859b0dce01cc03a86610d2201c48b890ed20a61acc37f9605223a4274afec0ff053e0bac0bb81d30f8a231c8c988c8a29b01d4238893500e2120c23e960b2b6606648ad90430ace05dcacf95fc8d2f1994ad78471229a1a5c24196032c155836a228228ac1724d403a95b31caa5826b029092ac07120c238893500ea01c4ad98199208605dcb015607a77a01fab01c8c70cde230234bc0751cce01c4829807321da45d449a80650332581484e80fd02ee2304463889d2aba1bb443e918d0b7a22ec2f588c923f61c8434b8f30a29b1994ad78471126a01cc038806508ee11f434296031cba43a48b181992c0a425c07e81772c02231c44e864708ae3cc48b2914d23261cb44645605a88a57b2b01c6652b5e11c449a95b2ac0323042e1814d13411a16ad990488ccb143c238893501d2035c039866508ee11f4afd8ffd1fb63ffc7f68531099e) (ReplayFast.packedGroup 6 0x1e3c71f90db206e24540e98fe1039a5674a0c928c8f1f3f7c2878537090a12040ff817901fa00fc09f847101ce035c03a802b0036400409081d30f220f8410387b306661e3ca3981450a9a11248ae450f8bea143a3c8c5371fbe121480c81ff200204840bc80fd007e04fc07380751ffe0f54821854d028a07343c58791251a48ec3b793e9258e42ea821c47103fe14dc7ef8481090a406480081211ffe0f5409f80e701ae01d4015801b22ba1124a398332a03301d403990eca00301d403890529fff01d4949834d22a53f7e301853703fe01d40398071226e43ac82781211fbe0f541f08fff25253f7e09f807100ea413c090817901fa00fc23880e701ae00ac00d833328e645c424195ad22b201fc224876b0a9a4e627a2c121268537269a19260922b180c29b81ff02f204fc03a807100de44dc0d1850f1179180e48a81d300e201d40eb90511b9214dc0ff860300e201d4039901902f203f401f847101d2035c29884bd20a6120c151904300fe13543b58f7d0eee211a48ac53703fe24547ef8f451ff704fc0e64f4581d2035c238853100ea13542688f451fcb39542418e669e8b05e407e803f00ea019438d93a70d5e3d1417c8fe509060a8c8ab914d00fd3f9617c817901fa01d4032916b223a504c9c54fdf81d2035c23885310a6e01d40ff80731fbe3e4426a90e7090643b27efc07100ea01cc80c812101d2035c29884bd007e211c9a387789fb304840ac4f45a2be120c8bc49158a6e07fc48a87b324d605e403a807300e23d1480c812126313d160bc80fd258e513c76ac075003600a49fd8e029d33006c9ba4e9781ce035c1f68332922b17d429b81ff02f203f4103453780ea01bc0ff8d771e4614dc76a89151d2e3d4c7a24e978bea01bc03a80711d5e074c090817324d2491c3d98105040d2456037807500e23abc0ff8f230a6e3b540e9812102e649a492387b30f2a11c448a8f45020a081c287c5f90a1d245607480d70a6212f43bb806f00ea01c47578ed5024201cc77c813f01ce0194014947310f23a1c26a84d11e6e3d0c02683ff114a0b0478548a5813608c43a84879808a211e07b80aa8a6f01bc03a8d771fbd08d636d855c83ff01d4037823510f214dc4238ffb1fca24540ff8e9903323f64a22927c83ff2454039807100de13c40ff8e971dee3ab479f81992c0a078476988a51e2e1acc7ec96110afe5852452c64505420bac081941508c2004400b959083ff13c448a807300e201bc1fe84751d423adc0cc960503c23b7478095ff00ea01cc03786612c22019417c864713922304452846124ae07fc92c4ffd8a7615727f2c53710f201d40378fe49ff721e429b8ff29feb01d40378ed31db211cc76a4ff380ea01bc7f78f371e8a11fc7a44fef9d3a3cfc2398f549fdb11cc77e4feb9d1611cc7424f1b9e2e11cc78d4fe988ea3b72423c53710f201d403788471fcb56bc7914fdd80ea01cc75ec7050cc53a7623c9612908f21e429b89150e36181c423806f2b9e3a7248ac06f004e006c37389151ac114de29b84831d7a3f947ee86072be93f76238853709063af443c823500ea57dc03a8ff50b9206647ee857f1fb13f760cc960300ea01c47ee4fe58a6e120c2408ebd00ea45c27f1c34d10dd3f860bb95f89fbf513cb024fbd859602b229bcebd10f208d403a912b1fd239547de9159090a3f7c29b9369212514de03a912b22b2139c7f4819900e2410c0bb85369fbf01d48ac84e70202066403890431fbe456c2fc817711793f7e03a807321ce01c482180e501ae08a41f181bd20dd3ef603a88791d7a44ac7f4807321ce01c48218e551f7a45741518fdf02ee58227efc199114d3ef603a88791d7a44ac7f4819900e6439c03890430c12424c0bb8fbd0546229a7e4c66f0cea2304aa788be9f7b21e475e807522b93d5e44287129d7b3d5c75e817108f611dc43c8fdf1eae3af423b887900e218247f08fbd02ee3f227f0cf571d7a05c48be4f579d7a05c423e847710f201c47ab8fed1fc205dc8244fe1ac06581484b4f5780ea57da75ec87900ea57dc43c847708fa3af40cc8fec9d7b08d443c847708f611f475e81e109e23d5a7efd17d1fd53d5e8b0889d00ea01cc03290e92c32445c35986611eae45927eec59b0ab215e4a228709071114de0f085f50b0a15ec46388b90e2621fc41985550a6e14d47ebd2691d8b174c422879c9d7b01c4824487988e203a406b802b00363af443c84490ab63b1423d847d1d3e3ff2762c06f08e200ac00d84490ab603a406b95d91d3a3a7ea3e853090f321e4013801b1d3e3b127dcc07300de3bf40828ec89d8b3af47628fb91fae11f42928ffc9faf01bc2928e9c9f733b1411a8ebd10f211c47eb847d1f710fb61f6871a9f733f5c25e84f10bfe01cc0388ffd1fb63f1426784d503c23fec7bb809d080600f407a8fdd08c2534c80086b31fc20a7c1758fb92c0a3f427eec0f5013a01cc7ed80e700ca00a440692570eee496443582f105860b047ee4fd780de17fc74e84d52c0a0732762cebd00de11ec23c8ea09d7b01d40378ebd1d8a3fcc7f84fcb8f1220bc28c4ec59d8a21e27dfc07500e21b6c36a85789d7b11c475e85ff1ea7181c38d4ebd88e201d443c85ff046a172407480d700e214c42678ec51f7e3fbc0f084ed1d7a155c2d9858100ea01c47df806f1d321724b028fcb0af2)))) (q (q (ReplayFast.packedGroup 6 0x78476d4e9789d601bc74b8f1b03a63ccc77481031e393cce039806f1e3a0bac7804f1b80de3b72774c4eb24453a5e07380e500e601bc23a8e971dee3b4c78b871b0c8a074c08182a105d60f9439d920b2485227e774809d00de227c2688f0f9e7211d47a8489f88e203a406b806f0a62227c2c88f53114210746ba4ee9812e01bc74284751d1d3b0e20c87c500de3d1478d8537033e3fd408181d302e207fc0908f95244201bc1eb8f331d8601bc79d804d07fa074c7c1812100ca3e643bb878d114a1d44787822d1dd2051420e8847255a3faa7ccc79524d13e5620c87c500de3d1478d8537033e3fd408181d302e207fc2878f8b840e074c09092909e8b1f1420c8f451fe53e0e039806f1fda3bda7a2c06f274e3a5e6bf84751ae922be0378fe91da51f1629b819f083211c423b847d1d2e22bc3e28f29212d1f16457841908fa14dc0cf8073210222bc74b841908fa11dc29b819f0f8a425c74dc4710bfe4e9a3e2c8af1d2e14dc0cf841903fe3a6c3e280f501fe3e0a3e2c4711f1212f40cf81710f8a3d127c4c0e901ae00ac00d85310b2211227a2c47d210d1f1623e8f8924c21f143b54e9b915e106423e84770a6e067c84b48af9d2e106423e847703fe05c42388e9b122a3d144578f291f161ad472e871a9f1711c47949116915f11c407480d70a6212f4032891508fa11dc01f81211f2a22bc7cc8f8b1fca42ca457c1d301fa04843598fad22ca13cc4574f9588e203a406b8531097a245423e803f0bfe3f643ca8777108e4e9c7ce4f4581fa05c4015801b0bea17f42c887930a4a11223c9c1d302421e4c3c791629e5317fc7a24e9b9d2e106423e847703fe05c4238858703a603f401f80e901ae01cc29884bd1d363ca42678f9521e23e4e42384eb08061dd43bd88050f6a12942de82069e5301cc8744e9b81d2035c298807309aa43a274bc41908fa11ec0ff8537033e05c403990011d3643cc74b80fd08f600fc09090ab272d3a5e48a847108ee11ec794847d22420b7474b4e9b88f611f474d8fb71f1703f401f801b00523f643ca8777266202a274dc47d08f600fc09080731d3643cc7f290c69d3703f423d80731f263a6c7c5500188f641ea7f2c22d0536025c07a92c70ed248ec91794d724d2115406682829e5317fc72c4edb85d63aae08192229b6b1b7c1be453783fe04fc29b8fc702e201bc20c80711e523aac6e1847b1b6a3b6a794c06f0a6e07fc0ba8d71027e3f1c79493692bbd3ca629b81ff00de05d46b894449b6b039406b86092c1914de03785371b6a576c7934e9f897a1122741c7b3040d36d620c806f1b6a14dcad74db583fe01bc03885371d5604840398ef31ae210642388f451d06011474f84bd099e3c942018fe520061e5480081e11e524e9c7958db51e26191415088e4a007025c039806f1de6039c03280290eee1d44452822d1e0e3b9416082c305ae02b407c8f12a00314dc03781ff00e2230c7554fff808a025c09081d3108e03dc3bc8775248e1d54425827d02ad3f9674f84bd03fe01bc29b84711ae23d14741804500e23aac09086091d9e3dee0e9933d108d3a7e23880e901ae00ac00d8e9e9e8b03a406b84d50f2114de20c847101d2035c03a847b08fa14dc07a80fd2bee450c7d3909109aa18242984537883211f423d914300ea57dc23885ff083211f429b81ff00e6438c930959a8a6f106423e847b03fe00fc23880e901ce035c03a807300e20194014876b0eee57dc871903d228614dc30481210a6212f426784d522823e9c20180ad114a0b0c16090fe8a6f14dc0ff80710ed248ec20c847b211a40e474cc1d311870484934453780de07fc09f8071034611c43b58777083211f423b803f01d2035c74c8531117a12f426a8f450a6e172449a918910fe213c4614f45a006211c7bd4e998ede1ed403885f50bfa14dc801903b1b93075c103453783fe1da491d81210a6e423c3c7c1e124d114de7a281fe883301d429b878f2bee14dc0ff807100ea1e3c81b817500e6436c20c803f08e203a406b913b090a0a8c89b86090a6212f426a8fa101ea581a3e2c03f29311e3e238878f0bfe07fc29b84191fc2067c74c807500e637240ba8121113a1f141f195ed0c023f9424290eb223645bc93081e125c53f960ba807500e601948769171223a45d4175810124c207849e447c59b9201d40398fe521da45c488e915305d6040414f87c49fcb01d403984852b5a43ac88d915105d603fc3e24dc980ea01c46e4478f883214dc03a878f1fbe3f8630496049d331e3c74c4fdf9fbe120424191709fbf4564242915c9d330fac45bd3692bd91e3e23880750bfe3f92301c4831ca9106629b81ff00ea180c20c878f213a01d46f6847101d2035c242909b0f233d4c298478f80ea1e3c84e441980ea01c4803812100e641fc09f88b7007e11c4032802b00363e1c04b80f50f221de405480ab058612f474c9077258e08b43b587510f1a10640a290930a9a11223c8c0751f0e03d4039907f027e22dc01f926b00fe0a8c84e478f890a120c84d84d52125180e29b807500e2180c3c7879103a63726827848520a51e4629b81ff02f201d403980710f2243ac827911b122b04846e447918a6e07fc0bc80fd00ea01cc242850f040e1ecc935879124c243b23c8c07522391e3e29b80fd03fe00fc03a813f01ce01cc0388fdf0a1e) (q (ReplayFast.packedGroup 6 0x11f403883ef1e524122244c1ff091207ec7fd448980de09f4038841908ae01bc03884711e523ab423a8eb688ab09f420c847108aa122423b8f530a1f01c42ff8dc689131154038806f04fa358c7a9445584fa1154038806f08af575c7594455883209f41f7c07108f656c213ec41908aa11dc23d847d07de458413e853708e2115c7f086090dce1b8c2cd445784fa07fc22a8175113a106423e847707de048409f847100e6115c7fe859b126a425c87481e109e203f448a9223222e0be4359916488af07fc22a8175083211f423b83ef0bea17f484b80fd0f2511561f7827d03fe14dc20c845502e6115c2448609115d12260ff84190a6e09f41f7845502e6115c03a80711fea1804746841907de07fc29b827d08aa05cc22b93691fe9115e09f847108ae3ff42cd445780de1b8c2bf89351fde17242868fbf1fba169a22ac3ef04fa07fc23884550912166c49a84570b923efa244c13f1ff9115e037857f1fba22e44608637117e10843358f3e88ab09f422a8585118d115613e83ef03fe048420c857b1172115423984e50b7e17d403788bb0bb23cf40f08fd688ab09f41f78fc90e26221440b887d03fe15ec45c889d02421064039806f00ca12241fe804d0aa2108445f86e508aa232437584571ea63bf222bd18d04661d648df878f27d21c9222ac27d0af622e421088bf0dca4cda1f7c50f08e217fc29b841903fe03a406b807300de211c22a817508ae1f142bf83ef0c0e3b2476c864513da276c21f857b0a61181e23885ff0af658121f7c17500ea01cc330868500de181c1f786af1db11a1623886848f8b17fc015801b089a4ddc2d346078c0e182c76c45a780e601bc22b85a70c8a3bf47f08ec88b4f26840a0891a88af01bc7aa8fe11db9115622a857f08aa09f445c85850b8622f222ac27d113a211c2878471082e07fc0908537083200ac00d88c711461134224859b1172227c388888510fa205c3e288c9114a567c460845508ae19bc244803f0b4e07840ef91388b4f17d42ff807300ca49a43ca879d108a1d4445b8fe1099e17f484090a5214208cc2d385d2916f01d4039807121e6428c11986010a6615e2452c27d118e11c445185ff0b36211c2878705118219bc7a9871b0c16428a451c27d108e143c2bd88bd2312221c42485fb0b9216f4a1f88ba908f09f429b8471108e17d4451859b2a5a0e3a451c4710bfe3cd429b484783fe05cc13e88bd0b0a07fc0b9827d117a11c40e98121083200ac00d88c70af6113445c92690f3a211444f884709e216fc2e9489f8dd21bb4acf88c0908f11c413e81ff02e6231c2bd88b90056006c226889d03a6143c20b8121083201d40398711110a21f440b918d0f8a232439287210d2213cc17d86612446230407e864109111f1603887010bc6567caaa85bf11751ec6390918f0e21143e0ff87b102e6143c08281d31f15199611686648f63106423d84710a6e1ec4aea85ff2c091ec620c84710bfe14dc3d88223116d1ec623d95d48f171d241c743ef87de57b23a6c3ed071d09f620c81ff0a6e1f1442387b104fa14340cf807300de1d347dc8ec90a1e01bc039819f1d92074c0b88f8a8e9b161c20c81ff0a6e1f1442387b104fa11e4272819f02e20484032858d2baa074c082850f24d2228c4e992471e62488c3d982eb04161d8c389427d833e05c4090847100e601bc032802b0036227c04b80451cf23d3477e8ed909d6100c0e980f7114a12f4224854d028a56dc3c5923b0e9a09f44394e79913e11c42ff819f02e23e2425e93a7008a01cc0378e791d923bec0e980f71f2539e602280a700de22947668ed7298e13ac2019499101a11843228edc914b01140908f7a913f067c0b8812108e201cc037889f1e523a2473c8e7d013a13ac74d8edb1d01227e0cf8171024201cc0378f4d1dfa3b64275840303a649a43ce881508c219147aa47b1908e11c4015801b0f62160422447b188e2211c44f87c50a6e067c0b881ff024201bc25e84d3114a1ec476c81d31d2d1ec60ff80450f8a14dc0cf817101f657540e9850f0f6122963e2841900de3a2c23c8e8e913f133c7c448478f8a14dc0cf817103fe048420c847101d2035c0378f451d86229445781d3113e14c425e84d1108e3a1474bd33d10f1211e23880e901ae14c426884bd03a60484037804d08ea3e643bb88471d1d3a3636886cd0af1227e0b8819f113e22bc09085f50bfa3b041fe804d1d2e074c03784bd09a23b2c06384f10f623a32765c07300de01947658ef11ffe3a02765c1d3024201cc03781030f6239f47748e8c9d83074c039806f1dee3c5c79e82eb020613c49114e9781d200ac25a48a588321f14761889f1e8a14dc0cf817103fe0484039806f00ca3a5c76084eb0806229477b8ed31e2e3cbc17581d30206578a452c12100e601bc032804d1dea3b247668ed105d6077c9f4834d24821e54a638751114a08b476592ad1d8d3bd6026812100e601bc03281d31dea3c5477893e9069a0bdc3ca92410ea2229407b822d1e0a3a049568ee29deb0484039806f1e1e3bd41768eaa9e1f048476d4ec180de3c3a74bc4190f8a14dc0cf817103fe0484039806f00ca3a5c76b8efb1e72074c1fe804d1f321e944528f0d072a527c7604edb83a63b6a755c1d31d553c6e133863a9d2f106429b87c51d86227c7a2819f02e207fc0908e969dd3) (ReplayFast.packedGroup 6 0x974a04d409230d56c612e83372b5f579c38845538e2221fc42787e72966154c1a455ad85623a2ca0d542d836e50b2acec6132966105c26f86b70d7e029c34883110d1650ac16a520b816a072490581caab371494306559983f60f7aacbc3a30731556633a9558ab27148c35b558b8dee1cbaac1cccf2ae6301aabbc3110d7555ce12e956b866e0d0aab2d5fd0cc21aec460920ca9af00dc01194d6a9e303bc06e94f0aac3185c349868aaabf046c1995533aa661adaaaec6910cb9555629586b6a85b50b42da554186720ecc1cd54f186665212a6bc413080e3c6aa69c0710af15346334955ca9931a4c6a454c7849a0b8aa61c4130c4552a68fc951ca9330e8c1ec548589ee140c35e547189ee12d2a37c3c90e061ccaa2fc339290d2e2e5c58bf0a887103427f84b4951f2a3c54a8a910d26531277acef50e6550e619c83c7073150be0ff896aa83f13449d382e0a8130cdcaf35401a452521407853e3857a46c29e4c7050dc14efe33d866f16054e668ab8710a72f1b1c3475395829200e27fdc0bf057a482405e86e7271657bc9d38ffaa7170294203855b007206cc0e540bd8046110405e93758976147426f536b81da0f4a9a5c7010dc14d1e22094429fdf1ce47f7534383fe260299ec1ff12f925060ff8940a66f0e94837533183fe25e2996c0ed02dd4ca615d920927a61ccc25d8391079a101ca5880b70a52137a98cc0ef09754c5609f8344a5fb0cdc1a352e3886e57ba952c1410689482601592088e871b8c3a1529986220f7a84bd2a50e21423e910832d212e423c01584baa5230e3c6fe4af584b62bd2922c6f3074a1c8a106c20d01e1488605f80a50a0612ec01584072bde14a435780f10e3606bc36981c903d20e6a905c21902a146c6372871b017e51143a391df086246c4904c0e90975477eaf784f7239318dc8e3c413097545d61e49174a36302942188443097600e406e80ed0366072c0e481470451462629287470d6d425e05f80a5065a410c84784cf0a52425c8bec1af01e145d63818736a2df104c2038636a2d7092411d8638a0ef21741d19076a2cb10dcaa74b8b874a2e2a8b1d5e70e253b6e3758edb10c145864408712a2bb21fc389515b8a0655bc25d5159878e0dda8abd5eb10fd454e2a386e0a22f15e40b0859a973f2e7c5408b8f0cf6445a8a6c6db0af1452e1e9836d28b144869e9873b2871445e5ca8b97173e2e845cd85cb0d261f1287fc54702d65162879c16b21e3151c09e50e980c609b2873c3cd2141431e083877ea18319dc98a4c8785f605f2641cc8719062fe47e48abaa1672a445f48b8b1f922fba855c02304d94296292940ca1471d1c30650a18e7650e43995097a88a137c369852927520e6a847c51d0a061e4a293c3070a4e5252195c32b05c9421e371946e91232244388507f847618ea83dc06309bd41de44c8722a0df50bc8c350538a4610dc24f504983ca03c2821c32d0f2540ee22184dea06f01a4922490f83fe243a80cd41f2ab9401e3759198a00721fc386500186121aea7ffc49b03453fee13682e492cb07fc4b24ff586121ae27f9c4910cc13fbe37b87329fdb1bac3778b8c9fd7461c5c64fe982024daa411c4ef10453f9627594088ea7076c3a94fe18a06533a1f7c66907dd3f66080959691e323c4ac14fd7812e55da7e4c6712a813ef603594c89f730404a544fb783c250027d6c2f307613e7617b92989f330a848e44f9581fe471a45bc09f116d3e4e08b93e29f13011c7de4f8385fe566274ec47d1d393dee0ee95729eab1b9ca2f4f5389e653427a8c0fb27293d3618094c29e8b1d1c97e4f3f81f64efa79ec2f30565223e082888e911b040c446488b89de222a43dc2f510f521de01e88769d37090c74d455183e2154279dc74929e13cd61d291f49e6707dc9a5487380d221ca435c0f510d53b0e39f8ec29e3b1cecaaf4ecd80a2559247dcf1d012e026c47d89c51d9a273a78bcefd1e2e0302797c4b7096a14f4203855c9e3b23ec12e89c49e2f008401182c101de12d278ac6470e9d3c3e0db85b50dbe0e7a77ec0db01ba0b0401b84b49deb1b641cc4ee984ba0b4a76dc8810e193b5e111860c9da706dc44e4ed184720a3a766c2d328565082765c33906e93b0e1df95789d8319b412c94709d670bfc14a4ea58066007c136480f901e000c00893f29d370d5c1494e9790963a3e00884589d17507c3884285a80a0a12744c6dd0cc53a160bb86969cfb03fc3a74e798dbe0de24f6d21d0101276e1f5850e93430b14994474fa80a1d3a48dc50903ee1cb42f94915846255aa464c73d0e65231e8a091490d0e43fa460c7070c32197245fc39f05ae475245ec42308422b02303c03d0c0d22de0378109236122be3cc815a914b062c451c49d2b11227e11682f70501227629e85b4908f1b8420588178c4200e23e2c6eb24121c823c9c7490d791a1612091de8c0f03d4964807e8b4f013c23f8629084d154628085b10be514de09987cc8a1f045ca27822886e30294038837106d64814370841300711226382865c88af07cc1e9445585fe0a4220cd25708b10fbe37686112ac21c3213ec6472b1507fe038806f04fa14dc20c845503fe0fbc6b18ea51fc2115a1f7c47108ee143c23e807107de11c423b847b0a1e01c4b02900887df3f8480541ff84fa10640ff813f03f612240e6847108ee))) (q (ReplayFast.packedGroup 6 0x34042e08cd2844327cc11050a18d26558444a94c496ab34142e08cd6844308843a4942916a941fe83f82c09f1b12dc25c84f70a06410ca6b4b5584421d2452b943f16aa58dca78943f0e923e348509209239a02948e48503097600dc20995db239614a4ac195f58da65112aedc3b5061256761cc95938da61c6a8e5c6ad058251dc3a486bf06624a1cac186d90cc54726a1f87491f1a58dc8508a572412473405284a1239613dc29484bb288a00dc20986d30d9a560c1da83990d0a199c8e485bd1a1e341c80c8d08ab0703c416083b70731472e3a486b6a18b304c2de8c14a11f2d3c2de8b509f1b0cb48474b558442428452b943f239a12dc25c80ef09ee140c01b80230826101c82182c116aa340c77ac5c119a92d5627b87491dae128407784f70a0651dc77a80dd208603041378f8d0dde13dc281947701de1284b0d904316aa472485ec5c123953e3660b8c1f180e304c60a8b2504ba172c86290bd09963e325aac70d10fe1f9c8e48b550b82560a5aacb5316b640645aa51c9ac8e33f28cdc5cb23fd3bd63a48bbf17963b5c5e085cb23fe586c5e24221844250fc77a96428a4f1d8c3864221a87e08844c78527229713dc8cd91c88a4f50fc52b82212c7a429429394f0a14b473430c95650c6e140c21884ba8a4f149c3758a57287e128485285bd1d163422852c6eb19fe3a2e74595608a4f295ca1f96111a09088652b943f239a1284aed87472c2a57d4309822118ca318c37590a32032317c38d82110da21b4c36686cf0e2221fc42f941b0d160ac434883990d7a199c180914a844357d4a1f95db2c2a1d1c52b85272412029425090a51a4258c485195931a321adc28186a50441564e3a386932ac256744308b5910a2160caf78ca5082e19acaab552587a60e62852d5f50c2650fcaed96150e8e128485181fb214a1bac388887f1112217cafb51838d220c4435e50a5abb61d1ca1f961514ae149cafa9525214612848c1871b2bde087405f8407214a140cac9844d15da0e3c031825b1bf957d6a1f95db2c2a1d1c52b8d171a2a317485181fb2be9591667e85c1199d576e52b8527287e591466695db29e1578e19c83a0abb7184cb2495db0a4616f468795e30dd6466412d8ae2abb716f468786eb0c26592c20b95db2c99593e05280ef01da12ac01c83d306820e62b25d5ef16a20974aed9198ac93184c68286eb2c92148c64d86752332096c57056499a0a1bac309964b082e5924b26d4b52aad592eaf78b4f04ba4664b24c67715c1591e682901919fd5916a1f8a5726bd56661889598ac371c1457a54f19a0616f46864ccda9e217042de8cccac2316f468754f19996171467d535f99fa16f46834527a87e4d7cb0a874729e2428cb088526a03355843349018a9e3295ca1f8bbf280317045d9535fa87e295c994cbbf0b7a2f028ffd561112a1bc2873c319271d428639d943f0772586c39a90a10a0612da537c25d04b629ba52bd43f14ae591477ad0a12c3653c490484bb006e101c9af86a905821cec38d8ef50da6439ca58852923fd428639d943f2412029438d91212142439c36683cb26525002b0dc73b07721cd477a85030d52586c25d535f8e764d7aa78c73b29e1591652b943f2c87448425b56418b7e171c66d53e3a7c63022b1fc843102546c6a2f83d307321b6457ac28f0ccd295e4f9963f131e50fc8d8963f2c2a16fc3a3964117a634bc69d86eb0c1a087452b81410e2221fc3f38af5069159062df8d3ca0ff187483f4be997d219c4548445188a20d0ab1fd43f236258eab1ed16f097158ee2df85c31a4d46c64f991b0ac730a3c33156379dae585627b9614ac63584425b56218b7e171c67151b1ac6246c43a3943f2c4258d629290a30a4e03bc06e948504460cca293d209014a503438d81bf0da60e7c1cd82110a4d58868d88747287e5882b18d1b10e8e50fcb189524ac67018c2265631817e1494b0890a4a443488435b55258e8e58828d8d43f2a4a46c48e694d70976140c25c851d2aca1284b0f85bf0b863494694956110c22204387867115dd4f8e1d19474a36346c4a9246f18d261bc439051b1a87e58949f180bf2362098c1714875866e21d4a23562b874658ac431562d84b24662b10c4b709ee5842a92d621287e587cb1485bf0b8634a45ae8d230dd609743099524a11f553415d908eac4350fcb1096252c5a58be2e185bf1a5158b6a1f84a10dd6170c2df8d230c2658b4158941b10c22204386867715dd58b605f82e3049a5496a928aeeac570cd41cc56298b7e170c5e656278c265492b12c5bf0b8e170c66c56238cee2a22b10d43f2c3f16fc2e18d2aa9731fa4a5c561d8b8e33b2b0dc0370581585629284b6ac2709ec85756118a061adab06c6d90dba19727c1c1131f0558264208812ac0f096c53e560580424a1ab00c6610c424a1aacec61304ba1a2ca31959c983330745928c17183219a4309825d0dda4662afcc61124f31bb493c53978fce217c9cb8344a89718f431c8443289557de401868b0d224a6435e55f58dd61c44444880307be0c4435f51839796347c5ad8d171a420974ace885510a61fbc4429182abcf547c1a455e39a0e19d464e55db8cee2b8aaecc87f10be5582953d2a70d7d4ace95986beabaf1b748ea55d58dba18daa7ec70929f9573e30983370de655ac3f587e510a61d742a794b2ab6f) (q (ReplayFast.packedGroup 6 0x54b4373871b19da2e6c3758613241212849a3901917122bd4269938a95eb4d1c90491cd014a128426f855d0292070401c841315ea1a44352868b20ee47aa57accad0db2199c57a868506160e725cdd1cd094213dc35784bb082640642448b8997362f6c9108b889a732f5c2de8be099db4824052833918ae32b40d98ced1a57461405d844109bd33b605293470072101c26f8ce383821572656c39f073631ee18382c098af13dc25d84131ea9312ea969209087e452ca6b93191896137c25d83390176593a629cbcf0b7a2f62625c43f2296535c98c84df09760e7c05d81b3237930462be8bb086e30884a96837097f71d2476b4abf98a616f42e28ce28fab0cdca954763985616f46114371acaa0dc425b912104421b9ca27965506e212e42038413082212dc28180ed01de473411086e709421d8c30987d5157e1bac80c94470c2600dc373885f28360ac48d8884f18ae554c2be8c4a957f2afc37486ef0dc20ce45fd4abfa1822afa3eac55d027e1b9c63d87d50dd21bac37786e118a60ce42e28c1098f731ec2de85c519c62d0c375825d273131ee309862511f6314c37590192732576c12e8b2928be2da2629cced0b8234aa3b1d65506e21d8c1104c5194b6314c2e08c6694b716f42e28c508ec712e425b850309ee473420384110aba04fc20986e709421d8c3ea86e90dd61bb437786e119e60ce4ab28c3c8fab157409f939727320ac4126966105c51d8e20384a10ec616f42e294d719b51d8eb258ce50b82348a1b8c2210dce57c43b182212caa0dc22cac67515590dc64d183710c2616542de87d5218232b485247d58dd61f522cac6130b2a430469c90a48b2b1bac6a543719346184c1b885950b7a31c437590c1156516563098c7b0dd658c21b8c6131346165437590c114b616f41b88cad882e10d4b26867515890dc62de91cd094232b41b886d70db614fc25d85030cb929de12e8a7686e312842de8cad0dd61b9c38d9347272e1574158813f02925984910939909be09743578661164e1c141b88578995b4064375861316be09748cc86750afa32b252dc6131346165437590c114b634e620b84352c9a19d45634a5b934612842ca90190c2648248e680a514b61b5c36d86df0a7e12ec07780ed0a3a140c26f80bb230a34e433386850516549269cc6eb21822bea52dc62511f6128480c86eb0c261b9c9cb855d056204fcb3095db2732137c12e84f716d22ca4a2f84ba8b2b184c8ef85bd16ca09743ea91990b2a19d421a8cb08fab473437386ed0dde34e48fe8c288b2b09748cc86751962148c2ca84df14b6029c3889399040221fc09f94bb0faa15741d182d30dbe51fa8efc613239a12845b7825d1a9646648ef8675086a32e26a5d1cd0dce1bb43778d4b186247f629d833928be43fc7aa9347097618848de51df8c2646643348d4b0e224e6443f813f10be157434586d70db655723b1c22113461b9caf8876293471b9ca274763acaa08844d1876318ea31a42de8c728ec708844d180bd241202fc63a91df0b7a34cc37590a527160af419f954d07321c4418883a30ec5477e63a80bf017a48248e680a51a8e1bac8528407086a4e2c25d82bd01de03b428191fca14b1b9c25095ef09ee507c25d82b108224e5a63ac43f23bd268e25089a318ea16f46348c71229642943758e8b18d531d62508c7318f6319c21f914b214a4c643758c750c2e55848ff90a110c2167cb1549a3a412473425089a30b7a51ac21f8441080e134c69984bb27161bac2818711244221fc611885f2ac234b431087072c8d51ae2de84a128d60ac498c8d330dd614ec9cbc55d027e1c449cb887ea633535c98c907ea8d716f4a3586eb2cb21b7c1cc83a30e2221f4444918d10061c942fb83daacb31bac2de966109be488427b914b0976308c2099656a8d734cc8a590a509be34e4376946b2cc1268e90491cd014a268c21f8441080e134c21a8d47097603bc0768503271647f434280ed01ba1bac2ad8711039a072c44481fb2b0208a41ca88032a8e067c1b98c2aa3fb0cfc6a386e723fa211e310884707321b5c1e996478516199a423c033067e211c1cc870707a5268e2509647056214ec2ae9659027e351c9cb89a2ac8f597c27b964709761b0436384110e22157443f813f2b75597e26f965f0dd614ecb30c55d027e0704388839f10fe0cd4add565f8942351cb2ed46b2cb3157409f964aac8f1b9c25084f70a46452c25d88fb1a8e10448fe863f28be591a8fecd410d2647f4659887d0cde46348c992450746596436e8398acb71bac9cc51fd9a8247f465956599856595e19c8f54acab3b4c11056538fd221441a396350c613b6e3378edb2ac1594633a9198ac97553cb25887f0e2259263759648ac97553c3f3885f0692592cab08b6904ae2beab25cb6f04ae2c02b24c6ed1a95591eaed8c2aac87095c57c55e7abce52cab1ec6c322c558de12c8a8aac6b105c09f855cac63430455a561186720f141cc55f78a061aeaaedc3a5066e461c99b876710fe21f444481d30fce217c3f888032ad61a2c8ec83d90d2a560e0818664a4430e948c3933710fa17dc8c691f4a3971c1c4234cf39a8e17146794a5780c6017c2ae422194ae088491091cb287e34042de8d0b0e8e58d2910ca570442472ca1f8d010b7a342c05f87472c2a50340779220a39750fc52b82212393) (ReplayFast.packedGroup 6 0x8cc3ec912113a22afa119c989087e08cc4f98c1094b7160452c4233931210fc11985bd18ea1b94a2286eb0b8a296c9108711181221fc43e83392362217c8c68cdd19b3185c3499481298926264c4912113e627446084989846644844c44ca9843e0fda628c7091d952e2629986c9212926264e886e5288a553c4c485bd0dd6171452d8cdd0c2e1a4c388887f10fa217c8c6868d0e46491415893e293a3137431b863d0db61b7467191d4931331d48ee84dd0a46027c998914a8fb310fc55f4233846644845c48abe8b9f1b6c30e861b272a157218dc6372bae18f2119d1210dca51144f98b890466349c5ae8c671a52336418d85cf087632a44c48d252bfa46c41268c212ad6131c3f587e50fb2463416986872489262630b86930cde1c3c8c9887f07460e9442f8c210d1a174619c947e8b9f27cc69486eb0dca5114633954f0e22349443f887d0c2e1a4c42f918d0d1a531492282b1074651d4610431b93e634a4693831b087632a476d8d252bfa46c4126940918410c6e375954f0e2257646924233a2422e244e882330b822d12119c9f30dca511418d84a319d61bac2e7843b191e168467395fd236208ca2d0c66f0b421c3a2e7c6eb0946553c67387110b4321f48c685a10de10c6e4f986e5288a477c60886eb2cba10ec8cd91572bfa08ce12685c120ee31444c48337074a55ac9c787e506320c6c8c687f10b9e3cd48ec85d10b3e08ccac851df93e63044b2e843b2362455e8cd9156a3631864b2b519b8dd6558443088810e1a17043378c8ea2af17046734b89887e477426e8523013e50bc8a549d1939a27445c4914b887e5754372843f09ba02ec31b863d0db61b548ea81b327d9448605280bd0a0215442f990a581d607dc8f55095a62a157283bcc210b82302a168c7d710020f641ef83a303f60e640e682b1014e0b4280cc33907920e6a7fdc33907920e627f5c2572ad530e637686ef18713e3630c863a9a03170c2de8d009d17101c25c4d398e72562a620c6eb0dde310269ac70f1a63466443f86c72bc933b636195c2817b0884373944f0179336e2de8bd298a7455c38940bd817a08fcb2a8c5318eb17142de8cde98a7349c5c4c5c119d102f6b2a823f017a2f4c2de8bdc817b088437395f101792bd61d18526817b2bd405f82212caa02f4a9692090dce14ec5c495ef080e4e2c25d833f057a03bc07682e3073246ec38483d295eb2bd411f82212caa314c69e85bd1a9d314e6298c751a7616f46a64c758dd614ec62984510b7a34bc2de8b6104ba54b463686eb0dce4e64910813f184a157419c8ced1742105c1f78d3488a32dac6a1825d18ea1c4409f887f0aba213c3f3841708a12bd611086e70e361cecb2a914b044210fcaf7853b15e931d66a6939917b908fe4f9823e98af17142de8cda98a71d049014c4b84ba096c53c455785fe1ae211fc2210dce513cb2a823f0aae304660885c10b7a33aa608cd290b8a33822abc23f0aae2f7cb2a8bcd8b7a2f522abc2210aae219637395f08aaf0884b2a8865179a14fc25d851d0aae57ba5e6c865017e0884b2a80bd2a5a08fc9048b892bde101c9c584bb067e0af407780ed07322f341e94b89844231d43738b88979b02fc05e92090dce128419c8c572bde4e2c15e8ba117992196110823f2caa14ec4324bdb984e31bc1d28d3e979b565c5ed4865aa5a219457a88470c262f342de8c7916da354461783a504ba0cdc37996532ad6225c3f287250b3e1d725e6cc2716c634a46378d3f066e1bcc12e83a52ca6200444b95470bee1c9257ad14b18960cfc57a48658dce128419c8ced18ae00dc25d80ef15ea2e845e684a110ca105c5ed83a307320ac4a0d886110a252cc12e8b630b7a2db25edcbdb0b7a35448508d4890cb0294250855d09be029c0e0839f23d60ac41d1941b10ca1f6c5ed85bd1dd22db25edcd37214234fa5e6cd311ab635148cd8d5297431c1c31086e095eb10fc98c855d09be07041cf48479a6216f46a2437184ba096c53d423facaa08fc25b912106e114465db85c117990dc6b2a823f0972104c01b84b70a0613dc0778371239a088425085111f1a410c5fd82c128ee314c30988472032586c5ed4847977a3fac43f884f2aa63042288c2210dce513c1b89655047e12e42038413082212dc28184f701da037407791cd0442128457a855d029a08a428886eb2b5a211a288cba1177a2f8451b82010afa2ec420f851121292bd61b89655047e12dc28184f7239a2bd2695c07d02f52bd62508abf18a61bacab28e8b17b5211e01b86e7157e40648d88bda847f088437395f1044254b4b2a8af5006e0cfc25d80ef01da211c15e839907a602fc171823f1ea9211eb2a8af504420dc44d1884697371a141cc4847806e12ec281851d01da03bc19f80212a5a48248e686e7014a128469c8b9b18a634ac20b8ffb17b6211c34286609ff7184cab0866928c934ae69c86e70e3600dc25d850301da03bc19f91cd09be34ac36b86db1ff62f6c3338d4b0d0a54927fdc4a12031352e36d86d72c8d34ae69c8037097603b407780a5094215740e0901923d6537c1e9870717b72f6c2de8bd0973700dc25d851d067e10fc98c84df073e0704a2e4af58442595490486e715ea02f405f8c752716137c5c4cffb283d2bd611083712caa268c6768c4b0dce1c6ca969209014a314c69c8b9b1a56))))) (q (q (q (ReplayFast.packedGroup 6 0x55e2b2ac3a30792340484786130b7a316c66690c518b209749c786ef2ca20c44aae873b26a1593e12c9197a32e1c4ab25cc6713e64e2ab15ccdd035e1cc42f7963695f719a433b8afaac4f2a2cb15962690eb1bbc43a56498b7a19a43fa8cfeac8f1c348cbd1972a2958de35491e9195203c2b18c5bf1a4558ae12e963697370ce45cd8ecaac3f587c68751d980664762b12cad70b822bbab0dc0bb0399581e0db84af2b2e46c2af2c229290157661c291daa54b0cdc952489584ba225253bc25b14ed575e2e185bd1a092256b038b228e4f570c44a8726abab213c318c4170c6143162e190c4a3e33cd48f8956aa297071c8a580eb03d247aa5d6cbad2b87184c3464bad90c221743f48899175a0d12ad7c25d05a656bca8a54dda9ba32b2ad7c7db10a956b625791b0ab2f052c05d81ca99fb170c2de8cfcab17213c12e95151a0155762e185bd1935316e2e18c5aaa4b09645005509a68e10bc8d854fdaad6547ca8a54f182220732a3cd1f328f20d12374c6e919594d5e03a9356a9bf160451954d7836e5422a69c14104ba1b12a62c421174552ee0db9218a8a300840199450a903071c0e4947f80b20542a3ac30d2ae951ae0318266a3234644388546981da14c2a32c501096d3b6e2a286e08b43168476d545d8942105c26b545182a242caa13c5990709507e02e81caa72f552c31b423393e608ca83fc39f28d20e6a374c02100661ba2216c19f284d0c6e2e285c3176508ce18d8233085a4e5a83bc3b920ed2e7e1e991ea885b06dc216943f173e1b7c2dc94d7198b140425a4b9fa0fe0e7a216cb9f0c6e331421e842d0dbe0cfc1a091bd096a16e29f6c5c9287d4e5e18d823319994cb6353851f0d6d4af611d9094a2d70dfca284ccdac4a33328b1c70119b941fe6568021006e0afc224907ea167071c0e5810b018140ee0b392bc98a30ecc6284fbf804200dc2244cc5973e475431c4ca18dca53f264ecc8b0b8a32725f6cbed0cde19c45614c678bd650fa18dcc7506352fb6650867b15cd20de05d903a90670cfc1cc47d9866e1bbc1a7431b863615563729444863708cc18d8431086e110c2aa8833173e18e48ea86df0db22a3c221843708621f6426a8836973f1b7430e8cac951f150c2dc89dd106f072c8d581c890670e6c1ce93e3067e4c523ecc6e50dc21f641a08391237a12ec26d809f2362039407393b28dd3054490c4555863610c405081b3088606dc0d786e9106e1554119916b086e1b941c3838f06721c249cb839907460f1413391bb00522a3c3488832951f067cad98561283e073241bd44b1f7e18e2419c6e5049a18d413391bb0ac2198c5cf8833106e316c54786eb0dda2fb262dc5bd177d2e7e5cf8c27ac5e53c25d6c6c30e452e7e5cf8a8f0d861bac3768cc5161a19ec8b14b9f973e1bac3768d1a973f1c4443e8889231a200c3918c6515da2d6c18c83d8906f20dcb248a8f8e2221f48c687232c3d20de6878d09193a19bc8c946e9814215442f980e901de13ec284944b09b64a3435d4555a8520c6c2188443014245ac0d781b7086e105c1198221106e4cb49f686d90daa1ba438483990c720f4c39483a3049a0c2c18086bb09aa15545cf90b3118e2a3c5d78beb0ce62a4a547c71110fa4634547867b0ce22eb25cfc6c9173e04fc0e681fb2b5e309c5e2853518dd2e7e36483470fde22243888b9f0b86309e60e8c6315d6439c5ac4b9f9a5214d4686483784660884a14831b0862110c050916b0dbe0e641d186db0c721b5c29981b7086e105c119859b0ac2158ca2e84db0d5e1224126826704720de42aac555027e07340fd883721662e7c41985cf286120de41b8bc518de16f463c4bc587b61ffc3f3956b184e16f46174837a97620dc2e185bf18cd20de62c85bd18b5155641b8555106758a45e445558b9e1c4443f887d106646342aa8a8f178a3f245c04837a8ca0d243f688370aaa53c2a32c5cf273151760e081bf1d9a068a9cbc35b272d4fb60d980a10fb2561ca6991dc86370c6c11981b7035e4fb42f9855109f6135a9f6c1b301421b9411084dd017618dc31e86db0dba1b547df93eca88f037c85248b583fe22d2a0fc0b513ba135428580f0a7c702840129208a2d745ac98a539780e61a149cad1b10731092e014824b057e03c29c5c5bd1a054c5698a91dca6eb028406f80e107a6482261ec0a1005e32b22e7c6eb0dde1bb461e42338b9e08cc29e8ed3036e16e42808abe846708cc2e7843f0a232ed4288532d8dca57f49bb870523764772604c201266d173e63a85cf0a7a3b4c0db8c088b9f1604372944523fa18dc29d855d029e052430e861b0b9e46f498cc0e50be63efa98ac0e7058148668a5839b03d2071a5dac5c50b7a2ed2904c39b073a028c8d851ff8142028c1ce51fd81aa037c8efc2292a1947768d8803923b306cc65651b1867e0d0401c519b8142027c0e551758c3a092a119cc75046541de1ce839b01461b6483b5157a39a12dc9968578a297071c0e5810b045144869ba84dca12b0bf416050778e7e0ee48f5839d06121cc278dc33907921c0c5cd837c9a4f0ce48ba83c90e060e648f286e099c7051490c820699bb1cfc1dc873298eb1b94af84233846614f476981b70b72140455f8c098aba159c0a787d9195a1b7478d4abf887e274620384b493131baca9547d98dca0cfc30e86e08467) (q (ReplayFast.packedGroup 6 0x14ec3188c1110c2225c9a38c5b1aa233646a48cfb8e0a1b8440bc61f102d316e4328c42886b10d498e4bb59da617ac5da4c4396be092c6218b6b04ba1ba46928d4f0dd634d433b8afc9887310c30986e916be092c62d86eb21822b8c2df8cfa98b7310c692824b2c3d310e333824b16be1ba46928c4318b6587a67dccfb16ba322612e855298b7184c37590c11896154c5714c439a4a2fca5dac6e70a7a06dca6e870917592d7e1258bdd04962c745af8bb517fb1bacb134bf397e62eb25dacbb50dce092caf88be0976b092c6928be096bf092c4f98bde968720bc3db4a5b8b022f1a125c5bd04950fbe30983ee91231bac44849bd9eae18b2125c24b0dce511452d424b94b6199c68089bd14b6092c5a186eb0cce2ff25a1c66717a6184c58d86eb2c4658b45444ae18b862b8252dc9bd187a296c3848c430dce160429d94dd036e2ed464486eb1a362d845998a1b0e22171443f887d11122d0c42f918d10064d1c66c91f318b62d7a68dc6eb1eaa183c12e853b27321c4409f887f2baa1572644cc430a76296c38486e729ba06dc59789bd176a3d543078b6504ba15f46588bd1aca219d4b1e4bb58a761c2437394dd036e160461e8b9517a628ac1008b2f17ae1bac5da8711268e21fc43e888910be46344018cd907b62f4462dc3a3290e2e8498a8398965f1b9c5974c4394b626f41258bf318b61bac6808bfd8b86184c8608ae097e747640db8543287e0e6c65685b90bda17a41e28021005200dc25a920b29612f6ea438ba123b9296e4de8a5b0e3a2f6c5d687270b022fcc5998b271812286a5f9c6eb04ba34d433a95b70afa2ff2393c5c30e4d2f6e52d871d137a2eb45ca8bc5a4422e0a5d6c1b7188650fa52dc9bd187a092c3738a5b0b0214ec6448bad16662c9c5b288f714361bbc19b934b040254ac83785c5027e0e8c5a1855d07324d1c217824923b92eb6644886516f756dc6144a5b84961b9c64495f117ad26f62de89bc8c6321443f48349068604fc36386310ab926f6374952d0dd21b9c4f991d9187a2dec5d6853b0e1253740db8bd516c634ec4de8c6f14b6097410087ed027e157420b94b3109a463442d8cd9182234dc9a391ca8fdb579c1a487eb0fda214c3b2857d2a2a05ec2418cae975b2dec38e86e913e62eb40db8bd516c631bc52d8bdb04ba08045e24bad8dd214ec2c0871d0dce27cc1cd839f20fe4864a6e83a30562511c09f87051da634dc5ea8d3b0d262eb25bdcb7b0dd227cc5f98581071e346a5f9c23304d21ba44f983870b0214ec90c855d0afa06dc9c98caf15ee29645f9807d1dc92dee37489f3029a0e3c5bd8d1b8dd21b9c4f9853b0e1253745cd81b7079234fa5bdc6e913e62dec5f98c899da606dc2f58c438bda41fa5f9ca7717a92dee4f986e9029a0e3c11982690dce346c1cd8cad073e0e8c124853b26962dec6448c4317e6439c5874d1b837a06dc83a8c6f04022962597cf1b0a7615a469347278b7a43149108c588497170c12544d796ca14d426b4667987a478a26bcb2310ea2cba125cd252bae349468f861316b6092c37481b72a82307c3778aed07df19dcb16424b9a4a575c3748d250b8606dc1cf8cad049200a40108685073647548ec8c3d0e4e307c1e385c519ae482c12584ad0a3a16e49f784d70dae14149d184170cce0fbc68d4727836e30f41a5907f214a50fa374c9f30466423c4f98d250dd2559c6a88d4d16da2f7c393825d0672573c61747278e4e27ccab386e92c5e27cc4eb91e28e4f27cc374962f2ace27cc63c8d2523b235343098bdf16da275c6a886e9036e49e41cd839f23aa32b461783a3078e0ac434280210492171c675920b049612b42dc93ef0b92141428487271a965322ab3c5c30dd1218e19b86f310c5478e0db839f23aa32b434281b7073e092401b839b076e50fc2a185e90b72092c8f184b4a8a306dc1cf8685195a475461e956728a2086c0e48f172645559e0db839f04920e6c1db91e3049612b42dc86d1288942ce0db8d250dbe0ce41a094370b7253dc2f485ed173e039c06d95e52c0e12d401190b30182064c0e4538b8e12197a374c9f31a1a1ba49c581b72ace57d41cd5567836e269c4d583b7076a171466a91e32ace03c2374c9f31a1a4e2c4f98d251a4234345e48c631a3a184c4d38b59135606dc2e28cd524f2307419c91d90dd20e6c1cf8cad2b2e0e8c1e382b10d0a09249059495095a16e49f786d70b924e8c28287270cce1a4c68c527984ba55cc19b86f323e21f943ae85c90a6650da692cd25046649e46838c672c6149e6692823318ce33f2847cd450b863452692d27918ce423c69285bf16b9349684792792cba319cb30963b0b7e58a412e85530dda1fd46925661a4f2319cb1d83c918ce423cb2e92790b7e58a4610825d0dde154ab2fd28f0a2949e68478d0b0c262d44b2e8bc104ba597c3fa92791a11597e5a88bc104ba26744cd83c9182a53f4334958b1a115976633908f13e658bc68656558a6a21d2b25c1070a2d592639d8732a11f170c847558b8e761a8478e86b9274a1adaa90c8050ee9457639d87309eaf214c7ab508f98ce1c04b25908f20ee1cfc1dc8cdd014206bc39885ef22ba548447a9636aa43316c6809649218a09743099520a2bb1c0466e85ef07721cfc3989077035e0284ad49636a11f59548478c5b2c92562c8ae56598e76) (ReplayFast.packedGroup 6 0x23dc498c5bf13ea2f4a47bcb2f0dd20cfc61e85bf046624c447b8a6a92632cfc4988a6a967f1bbc59ad18707de21fc3f3957315111686597859f0b4223d65e38b572b6e306a2d0cb2f0dd230f411985a111ea29aa597c9c7046516862cf8c3d067e1ba43098b2f0e1608cc2e085a104ba50244978c191223562c3fa45a18e8e24445d9871b0d9a0f2c2d04b2f977e2d3c12e89bd281219a46098cff15ef0f243fa4a6b8bc61c041a349c787924f0242ac667046521461d283d88b3f08cc2cf884d8da6513a318c4230c611f6e2f18f1c8e4f00740a8919a8b3f08cc2cf8b2f0cce1c9a362c3b92781199e2ec943e8b3f2cbc2cf8d1d17de2de412e82330b0e160c5358cc702821b122cfc59f0fb608cc33385870b0616fc5b18bd514b2534c65747db846614944d382330e96199c1118c3d1dae178447d91e911be1af41fb80b52745167e4e38bf30b3e1f6c2df8d3a8fb7271c2cf8bf30466237c2df80a718de2d8c5ea825d0d9632bc21094b310aa1f6caa48af68d97160c119459f97e608cc6908c630a4a34743098d0316b2476411985870b0632943a38bc911be029c05d80b502a2167c60e86cb0cf22baa3f7c3c701e11b2e12e89a72a2a56bc42688510562463442d82d1073250e466c8311078a52c468c86a30d79167e12e86f32ae647c419b87ef0b3e1b2a597c5850465271e1198c3d0bc61ba438085830b0a4cf41a349b3846614943a58223214623ec05a91b291f706bca2342d384ba0e6c1cf83a305620b4c3e9918d2a65237e29284db047e1404a0648479a7a16fc68f47e5987a08cc0db8cad23ce00a407884ad0bb64fba393c7270b7e3bd2393cd030b8e3382374c3cd035e0e6a318c421192d179e20f86792a79168629283470bce03c4228c0b511bd0f2e1e586a90e610d1e39e94350e5d0cfe119824b8e7a1774a164233849608cc19f89c3138e27cc6a28631068e1b7c19a833917b230ac377952b027e15742288ce50b82348c0db8b3f038e072c10f94e488a31b7ca8443478c621b9c1258233067e350c4f98d451386271c8ec84511a46170467283471a8e14ec2be93471966168467d8d408c63092c119833f1386271c4f98d451a4a341c6a385c70b7e1bac6728d23036e18c436f83350b722f64b03953114b918c6125833f0466341c2df8d231a4a199c5f9433f849608cc19f85bd0b8634bc689823313e6092c19f8d5717c618c4228c66717690cfe22886d3288a0cfa2f4c74907ed114619f952d067e092c119866719f90cfe19f824b04660d1c2288339167e16f43b18c69244234ca228c347067e092c1198c3d0b7a11443738bb50a76315c6348d3313664d1c37592210e22308c43f887d10be463466c8bdb1a591146125823317e633f21a3c8651a490cfe19f952d0dd10cfe12589f304660cfc59f8846867f092c4f982330dd22ed4423424b93e6092c19c85e9067e2f746a68b6b2b6e30b219fc347168a0cfc39385e904960ce41198b2f2bea184c47d845116522d745b78b3510ea0e942d190a12bb511463098450868f2d1419f85e9163a2ff45f0433f93e617a41258bdf0dbe1c9c5b683350c260974b298897067230bc4e989d706820cfc5a28d510de62cbc6948c11268e00e4217855d027e0d1c3f2952d0eba31e42cf8f34965f092c39395f5165d2d165a2824a8e4f1ba42f4824b06722e54393861316a20974a048c150b7e30825a8cb51165259545ae4b958bd22f04b14872784961b4ca2290b28bd32e54393824b06722e7c2f486310b7a27d661295b716c118c619c83350dbe06dca1b85b90a0218c409f952b18ce31022f4c72713e62eec39389f313ea27e45ca824b06820cfc36f81b7286e16e42f48631029e00e42e284af19ed2eee2de8d3a973f1c9c66d824b0e4e24844918b9506820cfc36f81b7286e16e42f48631029e00e425785c517752e5612583390dd21c9c6928c41172a170c60d95b116ad2e563938b698b862f1a5afc6eb1667430453a4b27885e47ba50dd46522ad1fae3a491e907f11c9e12586d3288a1fac1258339066a2cfc393858116be2d142de8b6914362d945998c09164d2da612e95b7068630a43f786eb2a512d7e19c8b450b7a2e545e28bd6968b1b4caf847279a4a092c59f87eb06721c9caeb4b3f965e42ca26bc4d716b51fae12595f50fd51fb61dc962b20ed1fae374824b066a1b7c4f98b2f167e1fac12e85bd16c51fae2c083430fd6214ca5984170aba04fc2de8c6f14b208043f64b3f84961ba459789f317992cbe2c091fd06720d0419f86df1da606dc2dc8c670bda452c5cf814f01ce036c01c8229095e03040e446318aba072c2698f2e88a30974adb8c3117fe1bacb28424b988654b46218b5f049627cc11986311a9a14ec22886eb0dde353c5978c2c8c6318c46218bb516be092c3738c3d0a762f443758cb516ba23e462d8337165217045a2857d268e2cfc2d08bdb16d1316e29d8c5a996b18c43098b5f17a21bac8608c43176a092c12e95b7233219a433a8bff15de170456b853b0dce30f42be9347285e2f6c65a4bd1988614ec3188b5f04962f445b78b2f16521bbc19b8c5b98b615f459f4c5b8cea5934b1a952a97a3310c318861316be092c12e95b717a2316a676cced0c59316e5ff8b2f0afa32e25ffc57d17fd18c65af824b13e62db412e89d318862ed437391d9187a))) (q (ReplayFast.packedGroup 6 0x354629284de9a9f10cc29f855c9a871c148a94d0d8142028c1cf4ceb99d634342e28cd499d7170c2e38cea9a1f4494897871f22652e0e5c1961d1a1d33660528cd89a7f07dc1cd4d3b8a3a57da0c8c1c90322072a69ac0d501c20cca699c4030d0e191c4114d2f86ea40ec1c74d2997a220e24f7c1b513dd20e62a188389a4f4c942db4d0581de3412692c0d928d1348e9a18941267a07fc8c98d21874a24b268dc0eb244d311e5bd93b09567311c33d8ab29a0b03741994d0380923d42680d541071533fe0f6813302dd33de019940e99c31baca24887d231a4a043914cdf80c618da66cc4070071335e006884a99970cb417244098aaa102262bc4ed22cd1ca620884b28813263c204863d18ae0b7413180b3017e016c39484092a9e027c31b86db0c3615740a48bc498af016c62b4cb58d2625d2658c6e505a131c61ba818d06f931be0b38b6328ae31b6185829098d30c3c3564c598a0a11ba0d6c1ad038e079c09e472998b2016c3948c578812099c30e8636973f1bcca2a47298dca513c62b861d0e5202e405f809f173e2f5c01c8c6592ca170ca174bc5a37a00e429880e717892e7e05f8c570e52187405c80b30812553c04f8c5905ba316c25c86d50db6317c88b8bcd173e1aea62fd1bd263200e262dd3d52b0a1aea62cc4090c79315e204863697af152c0da8bd7186333142dc4bd78b6616d425a81b523791ca6204861b0c6d06c60d885b48813027c372805d289e102421f84330e362f5c61482332bfa1b94a2780b304c60b6c16e8c310d4a1a8c1cf83990e5206bca5887072b3d30a636c959f23612f5e372944f046602cc37284090e3610cc21f944f00ba027c5eb826305b60b7461486bb1e5214c48d89185189d30a6614839f07321ca40d983c5237a1ab2614c341185246c25ebc0b30dca1024219843f289e017404f86390db61b7436a861d189e14c462b82df073e0e6419381af278a0f4c1488bd706f1315e16c82bb1789313e8de8c45829206cc09e81c7030e4862621c1ff16aa2352204c6e5289e08cc05f86e5289e0174224840913ba2ad63d08ccc95672ad42e58ab298831c1c61ecbd10dc130c635d853101de13e433088c1051d30a68de80e70d59308601f808096ab2d5477295a52151307e29e85b2983311e42428f229827157c2b391ba98131c248a94b9f973e14240f88bff836a17ca5e8c33b17a12ff602e934097e70d643704bdb8ade158c3704bd78b020e3a5eac12125252dee06d80dd0d592d565bd8b5497a30cf401c4bcd89f614c25e2c6ad0d752efe0ff88d497770c341484bb58dd646425cfc509264a03ac35647b18dd61ec25cac06b2c312e4e30e8638971f19c44ba4b838b86171466b4b7b854a0a647794b798b0227725b7cf2b16d7444c14f90e296cb1c242a3833d0dc12a7e54f85cb15412d8e384920096c302fc26d4b5fa8b6166a5aecc650b7e31c25aad0d12b4a3c4a407c06d101d2d460308150969f05b4a2c4b45825e04c43704b3fa84e1c5a59ec0dd01da08a210cc19f0399083610c820c936726cc86882a31e252cd60e4819303952cce46e867113912cc64ab8b2f91a219c44a7493393a623744998fc9139129ae05981c893df152c2da49b385420aac7794729873e0e640d7872892870ed49d44931ac422d52255c4db281a12ac8dc48f58e0a197a261c6df268e06dc26148df971e211e30995528fdb097469a45538562154a3d0c1b70b7102d605a86cb8dce0b422cfc2330a7a06dc65680371da627bc2dc455389421a3a26bc0db01b20f4a261c6df2a1e56b42dc433f871e0de216ac5210a5e52c2169c6130d1502d605a82d306720cfa169c0b505aa0b4c2cf893111e90b56119874b2b265142169c233016a1d2cac98613046602d42cf945105a60cfc16a84d70dd6130c2df85830e222cf443f884f2ab1130e375861316662c6216ac2d328a20b542df84c30dd6154c6448b828aa71bac59a44c396f62f5a19fd1d90466544c3a5822328ee0ecc1fb83f506520cc41bf82c1004200a40a881cd1366030216ac2d50dd60fbc54e95b7150d0b565e595b7183d0b4e11995130e96088c1dc82d307320fdc36683290fda00a416042d38466544c3a582230dd20ee41cc83f706524e9c1608ed700521e8205ac0b50da60b46a278232816b167c19f80b505a62fcc16885bf0b8e337a168c33f0b3e02d41698bf30466149416a884705a216fc5b042d18dd608cc3a385bf17a609743889399110204fc16842d58b7e31b2169c2330e8e347c6308b570dd62fcc5e3825d0e224e648e48881027e1494168c6bf06220b4205ac33f0b3e02d45f982d30b7e2d9458d86eb14ee154a169c0b50b7e167c19f80b517e60b4c37583ef19122a22169c61317ae09744de86750d9632c205ac613067e167c5f980b505a62d6c5af8b1885a7184c2cf870b04660b4c16a940104ba42f44de42d58466167c3a3852511be029c261825d0d7e0c4416a94b90fad130e2cf8bcb0dd60fbc54342d38c261d1c5df8d0504ba1bac3889399137a21fc440813f0cea213c42f82d1193652cc188852b26a21aec665869109861a2a05acbf3187a08cc6328b931662250c62c86eb04ba591c334867518be311429580b50b82313a05ac74711be1adc95380a7016a1a8c8be82d293eb07ec47bc5c90c19168618083d2867f167c19f8b2f0b42) (q (ReplayFast.packedGroup 6 0x49b4040499b8e920cb435f492f8b8624ba4b5c5c3132d2526380807500e2150c2f58578926705d40b98edc91f301cc03888dd8dba1b541bc479fa91e020a345c8dd0d16274c0ff858912d51bc6ae1824d05620b7a345c79f13921bb459990030f3e272400d802910be1a2c39d86f111f20cb44c38691139a185c34682b105be4fec38d48f98d161cec427879f139223e4760942913851bc63cf8b3313921bb4386888510ae1a2c3788691139a185c32595a920c51bc63cf8b3313921bb4385870d1112200c4a4873b00e61ae418886f1070e24ca378d4992af11a2e427879f13921bb4599807300e22764386887d231a1a2c4e18ec111f21bc42e487c522721a441d1898712923cd4afd49878e920cb435c46f18f3e27243088b330dda1c34442885703fe25ac38580730b161bc48318933071a192c3a4832d25011bc60ff896b0afa266c038807528b2150c2df89ae8d171e7c59989c90dda1c3443e918d10be07fc4b5807500de414c4c389d9139203a4073807500e601c44e686ad0c2e1a4c378868b21ee1724251906328b2150c4d7479fa14a19dc3cf50a580ea01cc33086ff0d2227644e6870f232621fc1d1885f0e0a01cc03a86610d22198cacf86dd13860e6415895c2a14301d403980710e0e102436e837c846b08d431d508da4d60202845d615281941de35882e4a0eb5114799506f8cb22eea7ecc4e51fb13eb60ed8fac9d3305cc74c4c578b92315a1e5c73b07953f3e05f84dc916f07dc45b4f8981f23e227ddc0f726a93e9e03595c49f3f1ceca1a4f8585f64a72798c06b1e613d5e04e951a9ea301a49204f2f80d2571a794c4810086020278dc7c30ede01fc00382829e2705dc7ec847b237e056400a800527e53af604c92249a77149425a493980aa47da113c22712721cf42f1860c9a431cf4690493992764bac9e089390a5e0f343534c3f80a6023261cc0610891232608c9274844f178c38081fb127624e446493d31e3a0e8c1138bf91872161461f4c39987250c2113c22707811a9e35394329a470c0ca5f43c187860f040784d218bba183265ad2b30d6d0cae059832a993b015c0484c8f813e029426e4c8382d60de2635cbd11811317e36f9456989f1a8c2444c458d4a1aea61ec0a10146037c07093b327c530a630d84330c6d2fb62df85c713092f1636e86d506ed2e3e3d2876a96bb195c3704b358446073255fc5b30b724fc40f880f092c332742e185c7191d10263838662844346c44b041918aaa10240c88221087e137c29284dd017a18dc2a886dd03922cd4932839a956b1c1c8c28c3c844332c411095fd04c60644aa78445086618642aa86e5289e1fbc6148fdd12c11fbe8cd814d23f908862aa86e5289e064465882210672343454787ef0c7a18dc12682650db6186c4b0855d2686243c99e813f2cb51fbe6588a8f04420ce468686e5289e06442aa8433088a1fbc4b0802701ae2f124b0d185188a00e23f7c191088a10cc6588a8f04421b94a27855508120cbc19393a70fde160407280e903fe56e41c78229157e25848458f8509824232547c61d04c618e23f7c3391a1a3c7c8c283c7189e52c2110ccb10aaa102411087ef0c7a2ad431b826504c60b8430d93751e3e0aec5ae47ef8aaa32c411086e5289e06442048433088a16048fe8a8f05c20aec3f74a8f864e1fbc17182631e511fbe15e8b5d1e3d08869a1933d03fe2efc5c78cb483230644aa78bed086232c4afe826304ca18642aa84090dca1c6ca278a8f05c2028c15d8c290442136c28e85290d5e23d4039828f0fde3c7a110d54f0862088469d84cf097615442d786bb073632847994a8f99622fb437281912a9e10c45474bed832232c4204954f2bfa099422484050c32514c13186e50e36517c5f686e5274e1ac4ab24bed85c20aec1478ebc83230644372944f0b35272e0e681c9025a52820c8c19113952eb6a7b8bd700712ad613182650c6e1b7430d8d0d1e51272e4e586e5289e33aa559c1e90389272e4e58191881232c4372944f0aaa2acc26e84df0c6e08849d386dd0c3646e42a882e1175a0644a778b62956732c420485550dca513c559826304ca05c41618431151e0b8405182bb29de2ad47898b5d1e3e01bc9a1894103fe34846354ab5870e064419c8bec951f513c9d38b61044246e42a88a8e95670b8c31c863d01460af4a7786dd0daa186c64184432896317c0388bad06f256cc10c49cb8812272c0db8b34939732c420485550dca2acc13282631a46272c55a82e10146513c31b861b1906317a5aec39507a607a40e44ab5a9ce18dc78986dd175a2d724e5cab30dca513c31a945313962ad2691ccb104c60994372855508120e1c19c870927b206440db8b5d05c253bc5f6c39520752d7668686e5289e22fc31b81b30c36317a559c6e51962513c0b882c30aaa102417182e529de0c4431c863d0dba186c224814b00ae072c0e681b7072a07ec81d83870b9e3c6c5f6871110fa22248c688030b7e2acc1ef8b5c95670e1c1ef8ab298d731ac8944cb583fe348c65a93309e5346c401c81b3117d3c7e01c81b32411320e36e86db0366051c0b0813c98d73e7c86b8f1f0546181a559cc8318d62acc3784f1ba1c642e47958fa70536181a789c33916c53b6e3848eda8f0b051c3c24ef586ca1b82767c5d928793a567dd8ecf1f9e3a5276bc587071d) (ReplayFast.packedGroup 6 0x3ae40528efb23fe1cb477f85a903ba1292412c0e1005e0a5c0508eb903b2049c0528efb094a20942389063291a2032412c031003a2094335847513ca3bdc2bf844c904b25fc2bf85bf12cd12960528efb080613ac0508eb9006200740d587a70f5a495c4128459094a11c423a84bd08963bda73bc6d91a19245677786871e0512a605180a109521b641cf44a9a9ee24542548153229a47fc070802f0cc6435468644a9895253dc48ace7f0702038c06f8031003a17cc770857b0b0617f42268e9d12fd12a68ff80a5014602842548ebb1e1a3aa478885a91ced12a62548e7f23fe39dc06f80a5005a24547a78ea302de16344fe85cb0b0e275a751c0a506ba3c9248ad1ff0702245473bc0df014a00b405180a11cee0e7c0b7858d0dbe16ec4e04e77814a0284383835d06da102436d85bb28da270248ac40309d618fc07080a3005e028438284611026485c48a839f0dba58e248ac34b06da245475c85a91dfd12a61c084a91d69164e2ad844c89530294758840301423a8c27885a9013e39dc31f8ee70952129425e84c50b264c947564ee789e2583c40f4593814a3ac404f8e770062007425e84c51d5a112c2c9844e9dc3038c06f85850be53afe05080a32bc539fe3fa8e7f23b627e405280a31e0e3c9435086871e593a1e97b8f7a9cff1a84070802f246619824cace7f1dc20b2c7824381a9a60e044ca86a11d0d26564ca89f89d0f028c78580a51e863d2c34389f8932b02947a189e51d7e545c7a38995264a25fc20f8f368703027c00e80a3005e497c1c0826d1dce0b8c04f8e8701463c2c1648d3511960a9c78c525f8c7e0384017828f1df20074a6480a31e160a74a44925f24a552260518f0b013e522474354d3a9ba546ca69866d0cd6162446b54d381c2007401794d311c5546e4f293418cda23b2992c031003a265422784a32a1e27027a3c031003a14aca8b9341093d3afe07180df014a028499280a11d7e02947a385b7138154267a586431df1537647380e1003a00bca69c2911df20a74a64c26d1dcd4c6633a9318a9730b64180839f03de03c2856c677215952d621784af09b951963729464a967108caab54b19afe52c47375285a53621aa7eec1e90d9e1b347ee94b501e211b4a599284a96b1b3c366830b061e197a942c6cd0da24a12a59d3a30cb952c623d8e66a93308e4837548f820203fc71a51f98dde47e4ab5546995162f6412c8b1ca723018c9c8844c9897312cb218b66a8cb0b7413451a98dca0154136823b04d23b348d482e0a8b706dcaa05455a5b2418aa28c22d05d60a0aa23c76900fd50e6269844ea86b03ec83184c12b9150ce0ef88c2a8630404794542f8476452a9e9c5ef27a534ce6f68df71bc637846998deea2431b94373801d0062027c06a80e329ee11348908530a84f015c99f540f8dca1b9c99f540181da1c6427d91b2a7e7083407881f1038d0e2637183891c794fbe3698d0ca7c7124c76653e18a5a1afa534ca6902822faa9e0c20d01e204340e653b18d4a23229d4c6a50d714e26383837ca07b438c81e834d225116be12c9514882310442d784baa70b5384160537584ba1b029aac2bd073d4d0e0109384a1ab0d9c14750b588d21972856c25b0d8131ae63580389a47142469145f18e0217c43994d3f83e234fa394c5430e513bae85695bf1dd542b6856829f053642d2856d0ad054a43529a0c44f0b1e112a3a1c743071d3abe0338eae8e2b1c549c44eaf80d201b47574f01854e0a6478051e781fe0aac8f342098bf20822998c2ff06c20a54382931d8ac655d218ed20b054a0c723f6c6eb0fd9338e09081d319c54c66a5a9558a62b134402c89e8826304b409885b4a5c3028c18488c8a24f449c32290d6a5ab0bdc14352c58c8a472278ac4f31e292cee16484c516754ace07a8082a22742c485c91130532438a858d0b1054e0a7486850b1a1620a84854462b883e18aa44dc89b2a8d4a76011808e94f72c1c549825d14f54a0612b825917c92c465888b8704ae2caa588c25b04b22c4293cc9e5121209744935271aa6e03c2905c041241549961558086a49301040404f1b853e3c6a920c29505220d8c9025227824e06aa912c5010b6255f27a3cf470b523d0a90cc59d0a0255f218ed2c50639482e152807ea40300f404051f389ee27428f8c01f006a112a8f7c1731ed1479e1748320a3c704549f051dd80aa18dc13651d984820c1414751d580a605428e5c11b0926023a42cc6432b1a1f1c42c867ea393505422d919b8022005c1385191880e3312698c64108c258fc34d435380d201ac1a94ced861a0a52360cd310d8233b2698cd310e192d2e07f92c301052cee59d8a729693138c28b426f80c609ba59dc9f3169619c433b867b16922d1c59d84690e0a1864aa795fd087a49c4331517da5c255aa8b3c61f08d6198a8abc50109651bc6309885310ba1bc43165153865a17a28a5c06319b12dae03b89b316d544be3238643227539f61758e7c8fe71bcc3f991f4a24b0aec119511783ca028408c9248a1cf0ffc0278758a18b019c96a50bd807e048c07e81ab171e02022d3c4bf0b4d42ce0f088c2a14b028c18280f0a0c713ac2018458a0a7048c0e881aaa0070fa438d4ec183c20572599c87927fa21ca4ecc0ff0105274e0db86df0735273637d8956939312f425a49c3836e0e6a4d7c0fd040a)))) (q (q (ReplayFast.packedGroup 6 0x181c6c58d5f1b4636146c48d9f1b2a0aa427a82fb0e3e23bc91b4607808a24dc5998d631b7a0aa430349379bee359c6f98de900ce03d427a8c86924f11c419788fd811e024c0298ecd033a0732479c47111e611fc2408d7f04de391a479c47111e63b3447e88ff1cba12146ba48ff80ba503a47ec50d296211e42428d7691e71c6428686b708e21b9436986e7065e23f422388f309b60b8c2ff850311fe4bc248fc6d300ea141c07888ff9a7e02f247ec4711cba12146ba826f1c7923ce37286e7088e018c26d88f1880e1132473c2f5292d238e9118f2f11b7005422c48d7913642e4871829b1e55226e44d82a3053a3b9244dd0a905523bca44bc39f03de0e62431c9b316dd209647888fd1db91fce344834e8f572e14594825d18551d1614e82a31dd91ce639c907305463b1a39cc2a9053a3b22393c5f3135603c2344c1a123c50e0674983811d420a7c7ed438192fe0a84748434f9dd60d3c41283808b57045461f4435950229bc55b434f9dd60a9c154829d1de109be08981a101250716089814d80ae023a017c44d006e09ba012c02f003a035407080250e1605341a7843505860ccc0e288e70522129413383872161071621a81c50586007401785aa886b07140a6834f0d121c9c018801d12a210d461e4727813e028ca6380e101be12948ff952307460f4c1888435123e4e3c49b4689803a00bc1338726869f4a7c3a281c4829b00943f9866f029a0d3a21ac6a113c90ade2458636838b00944318675069e1fcc0a6c59d014a027c05085bf0b7a1a2415b8435029a1ce410e81c4856f1eac15b4863869e225c94f8862912f129401288e3003a00bc136870b01c203541478387222654141994863a9e608ca3f9d4f7004a225c43189b70fe625a433d88da90c7218c0124897869e160415b48638cee236a3f9c52313f11eaea8b899c8d1317042de89632a2e25b21a7d50d01be0354344834f04511ce639c898b0b7a261239cc5c10b8a26c2393c025119619dc33888ff2bfa2402344c98f004a1a24393867b0cea238a393c02512e619dc46b4689931e007434480d5245a11a47a34689aa3200922d5c2672bf90ade5f689990b82260a11bc38f06ed05fe44d8f34804b00b40bf88f3004a2704a878726804b23cc39c80df01aa477c0bf80250b3a1ce44eb80e301be0284a8691ff07c60ee44fe85f320d500960bf873911e616744eb80e301be0094052809f0062007405180a1124e1294686920923fa543449f833507460ee41f383e313fa17cc2e591f50fe6444489f8fa521fa225ca4f82c70b56218c3d582370d121f4415b48f38b0223ca4fcc0a5013e10dc26c49e58dca1cec35b93a70d7123ce0bf873911e526ae07180df014a028469348f393ae170c4d5417f82fe00c4016801d005e23cc2c4958691e71ce406a801d01be23cc2c68229013e02840e2802d0afe05424cac2f31ea125fe15182ab1fa523ce0188025003a02849ed89e524111ce639c95130fb600c400e8c3c91db0a3c32f473982fe00c400e802f005a160cac3417f82fe1294ae988ed013e028439c48ed814602848ff839f0db234c2412c2a305560aa4853417f82fe544c1a7d29f046505fe0bf882511da009406f80e301aa038493880a301420e7c4f5834e91db009406f80e301aa038493888ed06660e1c5b5482581460284af180e101be028c05084a927651bde3bc86f5a4ae418a0bfc4a50dee05fc0179287132905fe0bf86f50e8b0074051802f01420e7c13386dd0c711bd637b86f50146028447991ff07720e7c1f088250db21d144f848f3869e1d0473b809f01421c5c39cc3850332067c0e246f58e72035400e808f245a16641a7c09f014624fc4f888ed124e1bd413d833723fe0e8c171834f049a45f239cc0e101aa0074047922d06661ce48ff46f7a3fe39fc47986f692133f0c7d048f3aa460384017829701aa0074047922d04ce1ce42cc88ed070e444a39cc02f003a099c070829701c60ee42cc8c69127e27e4493890913fa27c447682570d26584a37bd1ff1cfe548c73d83b9003a00bc133897f1212240446587390dee2cfc33988f29cf739fc8ff80e101be028c05083d3073e209436c89f11a631d144f2c3e32a19265605180a11a6125fe04f80a3132a25fc73d82c51d0125fe16382c91dc5256e3d481aa904b038407186ad005e0a5ca848645104905fe0bf895b12fe27949a089f11cff038c07080df004a035405180a124e234c61cf89eb8db23a224efcf610c523db24adc17f12b625fe06a801d011e1664916495b82fe25fc0508ebf13be55044ad49df81c2037c05180a107aa4eca4bfc97f2a3627c406a801d011e1a8439d849d0d6d25fe06a801d23b625de0d0922c8953028c05083c92bc505fe0bf84a5814602849d54381ab563b7a0bfc4a9070205fc412864513e2129448ac0e101c61ab2412c0e101c61ab4070802f052e029477d80a3122905fe070802f052e0294051817f104a3bec48ac9151e0619044f548258c8a27c4252c645014a00c400e80a30b1215fc4bb844d08ea3c2479c8f4105e213ac20186871a6105fe0bf864513be27c42c4882482ff0384017829702fe12944f8482592ee19e447344a5806200742c4857f12ee113423a8ef682ff0384017829701423ae406f802d104a3a9c0b784a502463a440bf8ef2894b038401782970142) (q (ReplayFast.packedGroup 6 0x256a0d6cdc30d9a1b4c1bb8e3b051e384c14d822d1f390586013802d0da61b44197832702c206b407841619332057c19686e302c20e3c49b86e51d4a37f44a88e43020200d400f86e712e2113471e94ed1c8d26660af832d0dc605841c789370dca3a946fe89511c860404033811f004e00b4366832f064e05d40bc8dc31bce04cc98881e71bb2138459e8601068e072c16c8e2127661d4c71d4951865a1b8c1c7817d1c8e0aa44a8817502f2370c6f3898b83ce498a4a8c6e5141e281431484971c790e2683786b682c3058436986d1035905860b086d1064e009c016922912a21b3438c832f07124be435b497182be01042708077006a007c37287190dce11c44b880810ee620bc28b84bd089e127a4b8c5070d6d2546013802d0d9a1b4443892cf02c215e249bc6e3071e36c2479c6e3070e38fc3228e1282bf0cb4197801f0bfe057c00f841b8b16023a127c24f0c861914734424f9c3a190470b415f865a0cbc00f85ff02e21b94752811f00660c9c6b489630696057c6b188f31af61acc0be8d7f1b0224dc6b381d302ae1e6c90b824f08360a446b58643053a563220dc6cf0d9a42d2127c11f065a0cbc00f85ff12c6057c6b1817106960c9c4798d7b02fa24dc6b381d302ae46fc6bf86b300d21b947528d69006a00b436786cd0dc61b9c2268d75009e18a45d58cbf193e2b244b8824f0ce21d648738cbb083635e432e8c9110e2134449fc9511abd24de3598d811afe1b947528d69003e17fc01a8027005a1b3438c86e30dce48f46be872f126e11346ba8629198232fc564871f0ce235cc7ee8cba926f009c016851f041923ce37386e5127e4c5c25e801f11e624dc286832d065e17fc4b1815f1ac60d2c0b8811f004e00b438c86b71a4635f427381e102ae1e74417851701f602fc6af493f926e1434196832f003e17fc4b1815f1ac601a41a586e51d4a35a40b8811f004e00b40198719058635d40278d7f0d6e18a46918d7d03c2055c3ca87770f724f946af82d91ada026c117875104c20ff414e8d7720de35aa49bc8f3065a0cbc49f893692c71b8c1c38d70927f007c0a385fe926f1434196832f0712359c082801f0bfe05c46be888f0bf220b4493c7b51b9117fe9168984899b1b8c040808302e20aa49484389804e00b436987190da246cc0fa81f102790856947851682fb0cbc23888f3042a05f41c48e6f1cb2398c23e814d1af50e2619688f3042a05f41c484710d9e1b3436986b30cba133472e8e5508fa35d413791e31d9a062c4768378899b1b3c0be86cd0d66197419688f3042a0e2423886e50dc61b9c19785ff088e468428e84d50a4a13341c788ed123e028c978816308e21b3436986e30dce1b441be93a516bd247e37286e705c625b4b1948eda9de539c17144cd9c7e391c23e8d7087131b8c1c389731c7e38f4721847d234235c20bec21508e21b3c36686e3064e0cb40be86b307120e1c71e940f23460084476417d82fa009410a88f308e21b9438c86e7065e0c9c35b8e59088e23fc48f84da871305f4012821508e20c9c4388389064e05f401288710d66249c03a821508e21b3c366832f065a0b0c2668d75130a503c8d1816700c6244449f865e899b0c9c0be802510e205f40e7834b124e08544798471065e0c9c19682c302da25a449b896302b505f6493821511e611c437286e7064e0cb41618e5d1cde35fc4b98447281e23fc3598067097a133c00e803b1b4239cc736887101ea13bc0e7817d078e0bec729421591e61b8c19682c3042a01dc03384770906399c73789730696262c1c7818d0332067c2668db91bea048443993ff237e368416c82dd1c52382c4bf809b045e439c736498b842a260e2418e46842b08544938d7e842b1b8c1968215070e249c6b8421588ea23cc23886cf0d9a1b4c10a8e631aee478c359868923523b340c5865d06f253bc1714215869600944798327065a249c6bd86b310e2260c4c2816304292616371838f1ae1260e6c086e50dc60b6416e8d6d1ad218a44bf8d790d0e2c1433d8d5692ff1344a2149738dc60e1c723438991e6073c47f8ecd05ba0b641978327065a0b0c7118e011aea396472e809b05521acc72f82f50ada15944b489371cb6258c0ad88c309ea0d2c6d992370712064c6f5496d806e008ca7f493781be1b9436786cd0e321b8c3738dcb1b8e159435991a3088e503c47f872f0cbe1494010806300c2166c14789371b4925a6371817112d20e3c6e149698dc61b9c0b88177071e379c72186090b35258e8df876f0f36210c3ca87b9124e23cc23882c312d2258c16c82dd11fe388c7008e59008208bc15486b30aca01fc1308e5f1cb603f43358f851bd607a472549698f2a1ddc07a92ba92c7037c03a86e50d9e1b3437186e7065e0b0c6cb8d9d2346111ca0786b31222197c29280630b3624fe49f82e2842b05c40e78927099a056c10a8da10906357a266cd630906373a10ac049082e249c4798471065e0b0c3ca877712a21334056886b01ee35ec6b38215271925463ca877701da037c03a8327058612f426f84dd015a21ac20680f71ace48f40f294ce927f47641a594ef039e05c405189370b0e4e3425e8951281e01846b08d83127e36924a8cd971aea371c49fc86b27fa056a49bc1cf0c0f1b3436985870aca4e3425e86071fba067c1bb4607827e0d2c0b881a306b6) (ReplayFast.packedGroup 6 0x25c416b896d0dca53e40b0815f065e0c9c19682c3133a262c265899913831b8c4e0498b82021b8c37394f510d605c43be838f2942262a4cec1010dca1b8c3738063089e12f4a7a886b02e21df41c78b51131724dc41781750a2e370c2709310923f25a44b882d712da05840af86e50dce0cb4161898b133a247c0318471089e12f42918d9d01ea53d24cec6e512e253e44b48161064e05f44ce89d71b3a1acc6d184f509e6367c76a923c93af05f4196815f02c225c44c582c310ed26764b4897105ae25b437294f902c21b441978327133a36743598da113ae366c27b94710976148c4f281e503d616d24f2c6cf0d9a21c4976865d049d275e3598da305ae1b3c6d08d8f0dca53e436683270d0e275c4388d990cba1904a7389e7049e147c0d649d79b461b3438c86d103ca07a40f58d870b6a1cc46ca8d9f0e3e16a469e499d865a057c0b0897113160b0c07a899d29e9262e37186e702e20e3ca5089371c8605d44c58dc2933b25a44b882d712da1b94a7c8067064e0cb425e899d1b3a363c6cb86b30136010c6d08da328e20bd46cd83ff136e05c404087692456212ca4181cf10e236624dbc6e3071e364a4cec4bd12d225c416b896d0dc60cb4161899d136e131443b817113830e3c71e49b7933226c6371838f1c812676371947110ee05c41c78e4292e325a419682c31b1605f44b8499982e221da4bfc6e3252125a60b0895b85b21b4c0df839e90471c6435b47ad80ba1b94373895a835302f42854161864e0cb40b080fd01ea377c9468d8882c305f4411816102be1b943738327065a0b0c0d48e071cb237c494682d700c625a46ce896d2ba253d20d4c82302be0cb416187ad133206a46f5897f1b2d06a616b896d0dca1b8c373832d0586018c22784bd133a36240d494f4933b1b94031826d047200a416b815f065a25a437286e712da113c25e82c3039221dc6c6899d105649ac04382a31b41267644785171b3e13840f881ac9333362c4b8c99910ed1eb641186e50dce0b74700805d0f5a256e20394388f5b208c16e8e0100ba0b646fd809b065a377c4cc806702be1b9437386d1064e3814271899d0102001401f8da916a2070405f8dd10b721d4c223895b089e07446ff8597080a25c43d6878903560bd42d48e0d123638224b8ce03102a20bc96f888f0c7e3824148891b12e1267627187690ee648ac417888f0a2e382425e856512b6380c96f8e0b0c7e19141488df890470584193832d0586105c0218823133a0b747038481133202049358773105626c44d98e0493630cb416e89991c0e057c417888f1c1214044d895ef096d26c62ce85b1136237424ccc6e3133126c60e886e7010242f43b48da90f4601640a881ab024e06046de499d85860cb419381611046010c20b815f09be26746ce8d8b09020b5c4b4896d01021dcc417888f1b3e26c428489b31b3612cc2d881c8936712fc5a449b19b4613a46628517097e366a4cec15f065a0b0c0be80430dc625fc70393e50ef249ac040899982e24a424bfc87712d31b9c0b88179294224da411c0430dc6377c6f8928d090236249f2877924d602040d4c171071e379a0b0c6cf0d9a0c9c19682c30d6605f40b081a91bbe37ac6fb928d05ae36244b68de305ea208c291849128e219746f794e7098a34ca411c0430dc61b9c41184bd0a4a21ac2cd877902e24232411d4711bde13143438c94835305840be86b30d9e1b34193832d035218fc32f865d00e613e40d68491104521ee38f8c989047073c28682c310464a3411c920d27f60d2c0b6803b00be25a404087690ed648ec3bb897f02b621ec6e3497f9b423eec6dc487ba5821da43b5923b0eee056c6d28fbb1b09208e0e78e0b1c02208c8ec834b02da36f40bb815b243a4b02411ce0d0dca1b9c1718dfb05ea25fc70283ff0d0e32f46518423104506a60be86b300ce1b94371832710f601cca73829129de382c7068037045637ec0d493d51c0619044d841a98d66383417a809b0586148c28f9471035a38140e7868709de06a243dc16102fa1acc193832d13324a3416b896d10f62674014801b27f521ee9ea824f1cba25cc7398e1b1c52399c1a583fd09e621ec3239254849f1b94371824f1363330c565867719752676359817d02c2266416b86d30a3e225c0d649998dca1b9c7058e0d1bf2380432182a316062b2c573852308462b6a0b0c17d0d661b9436786cd0dce0c9c0b08447091619744ad829121d225c67058e0d1c0637e417c82a31e29256e37286e700424c3a266c2f905464bba0d6c6e5065e48a4978809f29f505860be832d058612f429184d5123e0b5c7058d8b007a21ac3bc926b0999057e371832d02c2057c0a3838e82bf05840af81ad01fa03d46f381c31b2506b6013802d035a48a40b0812d02be1b947528dfd00821b4c197832d0586256c0e482d9073d256e01a801f028e138437286e7038608a46c985f50a4202a4721877d105e146c2388481089a38f20d6c15f0dca3a946fe804102c204ac6e18027005a00cc36686d3064e0b0c07681ad02ee379c7a681c306ee38ec6c9828f01ea02a4709877905360d343e0889e835b03b40b0812b1b8604b46ec81d90dca3a946fe815f00ce047c01a801f004e00b401986d1064e06b40fb8f4d1c8a16d46ec80990dca1b9c0e482d9017e388422784b3045e38f472090e70b52))) (q (ReplayFast.packedGroup 6 0x17fc01b84e10b1611ba1c4c28b071106b636686d3049e0cb40b0859712c626140cc837702e2358c0be8d7b034e01cc1978d7709ca17fc0d3832d02c2165c4b188ed02fa01cc38c81ad0d6d17fe0e98105013e0b640e08d6d1aca026c09392311ea2491c17a87b31b02081c9d185f91af9165e0af86e70407080c19681fb02c20cbc9418596835b1a8c1e381ac8b2f106c2ff424f82c20cbc196824f0b2d05f60d381610d9e1b3419386b302fa15b432e88ed052a22941b08d7082fb05f435981a700e607ec0b086e50d9a1b4c38c832f064e0cb416188f309f212440d680df039e23f4398891f0c0e17fc8e5940f12c635fc6c08d691ae635d41bb86290332330438f93f31af9181e36687190e62124436986e305860084147829106ee0e3c0d081990b0e35fc6b0938d017e181a48fd309251a097c6b18d5f00be4ffc6b048fd80e613e40d6849102c20cbc193832d123e0084147835b11fa124401d81cf02c20cbc19689851ac6068c0b8858702b60164030893f2719247e8e5896306b635c2479c6b3034e01cc0b086cf0d9a1b4c368832f064e0cb432e94e711da53bc1488295013e008411585ff11e60ddc9d2857891e706840cc8d631aee3abc6b48d6d1ac2012c04d812110e61e543a883fd080635d43d68d7890b3119c62747b9845e3cf212fc6e52619069e0b0832d034e35ac10c8e12834f069c12f87b88f9f06346b847b9865a05842cbc98502ce258a12fc1a7065e093e04581fb03164ce40e642198dc6093a0d3c1a702c21b8c19682c304320e3c12f8d631abe4ffc0cc8d6084bf0cb437181a70432093e0d0838e843305840af86cd0da61b9c19682c306f2258c6c98dc327fe36c4101c19723a9069e0fd81610d9a1b4c19681a704320de4101896284331b4c16e82d9013e058436687190dc60c9c196838f070e05c41be8219049e1adc43881ef27c6097a127c16105ba0864371832d071e05c403a82d90a0e06b40f7824f04bf358c6b68d7f1aca0a749a4424fa76e071a10ccd690407125476641a782fa0b7416c81610dc60cb40d386b304060e3c0b88219049e0a740d08d68849f1acc0d08d631ada35ec6bb81d305e2041427292c4843335fc7148dcf1cde399c9db809b05e2074c08284e5043236e2101c6cd0d9e198c369837912e623cc6fe829d1549069e0be82dd05b2058438c832d0d6e069c24e8ecc834f069c36686cf0cc61b8c6b48d631ada36046bb8d7f045a0a740e9809b09e6191c127885915722c2c138852b04062bea10cc1211ea1069e17882f91c55058612f80fd034e0cb437183870b2e0d741ad834b071e05c410c82d902c205f49248769247648bc3dc93d1019a0a6c90a815b1b811ee66df8873257e36ac0e08dd284bf069c19686e3070e165c1ad825f06960e3c0b8821905b205840208de31bc20a6c90a922f0ed225a22cbc25f065a1b8c0d3838706960e3c0b88161008206340cc85971bd2369c6dd81df0242055c8df876f02fa37d415480848b2f1ee40d386e3065a0e3c0c687cf1b8a03f40b0822f0b2d1f3e07e8161065a1b8c0d38387071e0d2c0b881d302fa565492447b9865a1b8c0d38387071e06340cc825f069605c410c82d902c201046e08dad1bc621cc07e87b88b2f05c402082c31e7a1f3c93585968f7346fc3b7859782fa020215ac09b1329097e0d386e3065a067c1c741a78432256c10c8161034e17d43dc81710b2e379c48f82b501fa390c6e181d3017e081c936825e856b01c40d387b90b2e05c410c82d902c2019c38c8e211bce08bc07e891f1c8618340fa81ad09c214242828e491c7e0ad423d87692491247e37286e70a4a391c22394ed1c791ee6373815f043251fc1968de7126e05840e381a70bea1c644a8860d03e215a46e181d30f7207fc2f081ac8f7305e407e93812491069e10c816102be1b8c373832d1bce03f40d3947f126e05e42cd895108e2390c92487b90ee648ec417891f111e391248fc5691d32370a3dcc041104e1da407e86e30dce166c2388081111e05dc72285691b85069e0b0891f034d0ad617a809b05861f2c42582b5039e075c34381ad1c8a1404720425f8dca1b9c9248f2908e2111c71e41a782e2379c07e816104320b64710822f013e01041978311058601fc3b4876b0ee61f2c3d187b9105e098412f897112da04fc0e08dd91e7a074495083d90ffe1f9c1a28129034d25b602081711bce03f403f8773105e01dc0d18071038e07b44c5896d1c79262e37287190dce111c24b84711c86223c8d98e4492e312f44b68e3d0f5a13547208e4309c6145c238847b11fe38fa4b6c6291c8d25a60be8084923f0aa4723421982fa058402086e3065a0b0c10c8171071e26dc07a8e4705524b24959421982fa0cb4161821910ee26da10cc17d0586086443b81991b2508660be82c3043221dc6c9416182fa247c080896912e20b5c4b686e529f20584193832d131626dc0b8899913ae365c7948773105e145c27084e709ca367c76a94be93af247c4c5850d0e321adc4b489710dca018c13682391b1a247c28686e705ae25b422784db00520cb44db8171020253e40b0832f064e140c6d09311035a3d341518d85039e1a5c6ca49998dca1b9c25e899900c6113a4ccc4bd02e204046cb84bf1e52366c3b48999133b140c25a4999a456368ca2184e9274236624c5c91f12d2) (q (ReplayFast.packedGroup 6 0x4440ce91e301263dcc24a8d331edd169e2d38cbc9c5711c4241846f080a3db2711c0250c8a190c7b793591ef138767bc84e9020e18fc173856d1eb601a40ef82891ec60c147b294db10861a7c38f89c88513077c034834d1c3a496491f87c100260a2270ec00d001e407270bcde1041538360e981d51bef3d6c1b68f6a9607026c32c8f6f00da3ddc07980dd01b2036c06a8df71cea04540888dab1ee63d7c7b384e505d20b14153921303ae2c0c7ba4df78cb23dbc7bb80f3008211f415480830ed21dc46fb87e31ece381617482c5063d37de08d8f731bee13942748f6f0cb23de26fbc11b1ee6010431f8df71f723dba6fbc1171ebe03cc033809b0cb23de417a923710963d6c0eb89629bdf046c7b984e509ce258c7b74de9822639d408b8f5f02363dcc07980db1bd23d8c6fb8def052137ee90e92b89bef03cc0898e7502363dcc08b8f5f1bd23d8c06d8dfb1ede37dc1484dfb822e3d7c0898e7502363dcc0798f129bef03cc0898e7502363dcc08b8f5f1bd2355c7b14def9b0613942738f6f07123dd26f4c09b02ee074c178829b27a248dc34b834b09ce13a47b48f6b1eea3de46f1c3e11e6537860b881771bb305bc7ad45ed85d217b2643c1e103ba075c7ad8f5d1ebe4cac6438e749ba748ac599919523023dbc31f845f08fa3dda6e8c4e7234d37167b492351ec137063218f768be301bc3df87c324ba46fc0ad9269069a52447b580a1261207bca4a8f6101e23d9418085f11ecd1e6600a801724d21e641414dbf9022204c8df921724d236b600982829b5701bc08980f09b4f11ec2fe8f729b4b0754176884a9b47026c1799258830b06147b44d9d85d60bc47b392f51ec9366e7b483611ec53656205948a9b1f3da41b08f5a9b1b116ca41863f0c8a3de47b18bbb004248b2581c1d31605362e1378f689b1311cc7b6805708e22a940484d8588b636063228f76990f349c7b38107054a010404187692456321c7b18a811b09321e6938f67020e0a9402080830ee21f8c3b4922b190e18fc6c08d859ef2140c8318f709b033d9c152810705de53bc18f82c51ec9321e96f8f710a06321c7bc4d7b822252ac73a8d27054a010469e4d7985520104a034d65848208e41714d579b0609141218574993307a4287467d87d63da22d3c3fd1a4e139422c8629009e0ff440688090b4e19f47b8467f85520a9c73a8d331ecd19f640a8773102621046938d3d1cea19f469985031ece326433f4d3d8202020a64cc6411ef219147b1830d00e620543b99257004a1394036810727f2326473a811101e2073c0f4925905da3daa61ecc3d08b534ce8d68f6d033a4c7c7b0867d00de009469183fd1a4e139422c880d1012169c05e8f708cfb46b47b683fd033a349c7bc88fd0c82520c7b38813263e21044ef867d0e164aa47b44d31820e146a693c47b08e639d465ed1ad1ed9326631f809d1ee2026c7b28d8311fa3de418485032be21ab264ac3611ed1321e23d8c7b89e6117a627c6411eda277c23a9483187b582433f4bedac0a023a5b7c08505460aa47b18b6b9da23d825a4c18b23392cfe8ec8b3386b63da2594c09b2c152c0e2b48f5a95cf0a847bb4aa583423da2540c10705f20a7c23d8f1494973db44fec4cf23e527e60128f7693cf133c7b649e58b6247324adc0c30c860a8492987c70ffa27943438f7112b647324f2d39b13af13cc27a8f6f139315947ba49998c860a844b68995813602644c5cf65072a3d724b6c2eb00d609c4909822b04620b0c63d8f64899b190c4a884cc92b70a840e7895b0a1a25c4a558f5f03a2075c4b6497189fe01d432182a1292a3d9411892531f3248bc16287691ec2510c2678f6d27f24d3c73a495b8c86033c0e78f7311fa3dbc03a84ff081a47344b88f6b12b652547b292530f8e20bc4e4964a92e3078c0ed896d9eea16c47ae495b9ee623f47b784ff00ea256c7ae81d903ba25a67ad89638aee3dd24adc5b11eea07840eb8f5b1ebe036c012820d0a6e3da24a8c003001e443249fc09d09c64bba49bc7b91ed1247e1528f6091fb041c320847909ca117c92b882b2c96171428d48f3831a3da23dcc7b91ebe4ccc476c1331eba0774439c5691ee91ee60e88f5d0c0f063467f45ff812606260c48f688be308bc2f6c2c505650a7605981cc82c3058432c830d0a0e0a741e886ac8b2f063c35645758ad6158437043898ae215d4902429d8cb233b2127c5ed0361086607e92668407162c1c7418f8e7617c20bec17d1ff213147b9417d899612fc7b841618cb20c3428381610e761ab20b0c30d0cb2141c2f886ac82bf0cb40b0817d02be26146b3819f02c235c40afc17d0dca1b8c196815f070e379c0ce91ad1f064d948f1933912fe26dc4e089731c26390c26f8629053a132c56c415f865a08640af817d0dca1b9c1968de71b62063c6fe819d235a478c99c89b71382391c72184df0c52132c6678a4b02822ee20c7c6cd0da64c7c02a825f03060de20afc17d02be1b9c197937923aa063c6f3417d82c2057c373832d02fa0d2c1018962835b0ff4a4141a78ef2491c74c417d83f6058419682c3034e093c2cb898512c6358c0be81a31ac20d6c9ff88731ae6357c3ca82d905ba49746b687b91ad105f619681610b2e26140b8824f1ac605f46bd8963034e01cc36686d30e320cbc193819906ee06b41c488ed0522) (ReplayFast.packedGroup 6 0x3ac1478243048a360c2ba80eb051e008406c8127011e11c42d38f5f23b23d9404d82391ec20a5431f81cf1ede25dc7bb82a71ece1acc7b9810509ca117c471881105e646fc7b58ceda4d207bca48497781d60a3c122848905291fee3fd80d90516054c7bb87971ece0a9c7b48f6100aa25da3fdc0d901d6536414882951ec200849168f77054e3da47b3837f1aca0cca093cf771cea073c0758d831cfe0aa47ba8f611ed23b441b0835b06ae0d2c1b18f5b1ed6049c7af81e51eba524491887950f361e943fd8f7b03564b4c7b8859d22b63de266bc0eb05223ddc8378f6f051e0d2c31f81cf01b2335c6768e7508fa39fc7ba84f1192a3d6c73b845e9cff07d40fb81eb1eb6049c7af4ced9eee48b49c980551f1a277c5074cd781d60a3c0b18f5b1eee0d2c148863f039e056c3ce91bf102a1dbc5528e7508fa0214004845c82c339d40e782391ec2010440781611ed607a40f981ef1ebe3d6ca4880fd25cd05861208243074605847af81e5074105861208f6505e60e8c73a8239101e026c7b0804100ce073c07e921102c23dd47bb81f5024e3d6a0b0c4f102c23dba407cf6105523dda03dc79d102a117a03ccf771ed2275c34880eb00f63d8c03c8f5b06c20a3c14a82450ada122203dc64305460be40e7807b1eb6079c7af80fd099a11f434fc56d1edd01ee17c81771ebe07ac0f48f751ed60d3414387c70ffa3e1203cc1771ebe07a47b581eb1eea1c7c27a8f690d2201a434f810100f63dcc7bb9417101e335c434925708be01e456884911edd1a7e0f48f6b05f607ac7ba871f09ea07947ae8099039e03ac98387890ff21ff434f863f052a53bc1a58fad1ec9335e0f48f6b05f607ac7ba871f09ea1a7c407c0eb1b0618fc32082911d363dbc12285748f070d2c075828f048a0a543488d57091110460e782fb09e63cbc81b809b00223d94230863f29dd0c767bb81279cea03f47b581cf01d6039406f8d83024e3de418e841105523d847b482391da2539c407836306ae0d2c31f86511ede1b8423e87831eea07c47ae9491257e53ac3ce91bf1eda20543b78d950102152c004886d08b63dcc275949288230c740938f791cea03f47b581cf01da03ac0338d8319ae0d2c9068f61008233b414791d900fe18fc32b86591eca49ac9028f6f1b46501c2788f7108223dd266bce7501fa073c66b8f61008237ec03f4cd7824e3de473a80fd1ed6203c7b7847d0f06021c7ba876903e248ec477d2bf1eb90c7673a80fd1ed6073c0758f6705da0f5c155813b06964dcc927413b9cea3dac1eb82ed01fa3b447b0831d05860b147b282410581049e73a80fd1ed6073c0758e7f024e3d740f88f750e3e04ec7b382ab181222341a587e11da249ac9058f60827739d407e81271eba07c47ba84f51cfe3dac0e780eb01ca037c0338d8311de0aa47b08f6904723b443c194e706960d8c1ab8f6f0ca61b8409d8d951eda4b04a758cd70ed123be7ba84f511de0d2c9068f61246e388e8ec809b1ec923be7b58f750e3e13d434880fd039e493c4218f850c7e505ca7388ef246e3d82604c0fd07ae0aac99083ae901f03ac32c94d88f0703f40e7847d09e2203c78982fb05da3dcc7bc81f98d663d9a093ce7f039e39d404c81271ede1904279847d0eae1e0c15482391ec1049e0fd8153034a07e46c18389024e39fc0758e750f0613a42778f731ee2388c20681cf01d603940128e751b063b441a594eb1eda018c8d18cd917a2194c6044783824e02640e780eb0f0539fe07680d901d6039473a80c505ea0bec1778f651ed63d9c120955103e607bc7af8f5b1eba05dc4b88e239ec20104154930306960a3a4b8c3c7241909c603382f90c8609c44258007288d256e03a802501e25254173830b06023d947b18f67013608c4711828301fe56443e3895b0ffa12149cd8f730d0e25c47b84e7b85f20a8c270850509f213fc34f8f751ee63dc42428101127e173428d4de982024312581c2f51ef20ba47b38b031bd135e66bc863f19d935e60628e7b1ece48346bc8f609cf70ba47064b3f804a36347b58e7b167e3d926c6c2ed05f6363273dc2e905ea36367b38f79023613f497642b5869601dc03684e502020ad43b4926b245648bc73d818d1eb60a147b1835b29de3dac6c68f64850b11f4151864505090ad623d810102e2499404392491ece0a8c7b08f63047248341b082b51eb539ee2728e750c7e4b5a706d1d91ec90ad608082ff08f20094039817109ca0d2c1ad836306ae0a447b5863f03be4fd47b682b51ec249243b4922b247621b400a8156856b077c6c18d9500c6099c08f82d7056a3d926c6c1df1b451e5e7ad85a71ebe383408982ff06960a4431f8797245a023c0b884711b1a3ffc24e84951eda3dcc7b783fd09ca116c73bc811237e056a6c6c11312ed1e5e2d38f5f1c1a3ddc011803b00aa015c4ef8f690d1206847b68f771ee611fc2d38f5f0226024c24a8f6f09ca0ff46c6880d102220244188427097a05f466284b91eea16743cb4e599a7a0aa47b08f691c930d849064c4f822e4c4233fc5a711fa3d9c089867f00ae05347ff922c8cff3db41fe8c4e8b4f169c7b48e491ede3ddc8d78f610cfe1a247b94e4982223da40cd8495012534ce249929d233d32f67b18cbd1ece3ddc15085a79eee04440ce91e301264d947b984951ec2169c7b74cbd9eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d747b5809905ee4bbc13cc2a31eed05a608081050cfd049e31f81611ede049c73a849502d109c611d82d7058105a62d38f5f02c23dbc03c8f7300f63d8c07680d908de519c0118405081e3dc426c808d013a52bc0b881651eb63cc47b581ef03ee3d742dd8f750b523232093c63f02c23dbc03c8f7300f63d8c03581cf01da049c0b4846f28ce10147b8809d295e1dfa093c07b1ec60bdc13f82791ed609c44b8812682d318fc0b08f6f00f63d8c0e780ed01d612347bb8f6d054613340218f79218a02647ae81ef0b2d058603d8f6302c23d6c0f98f6b05ee073c0f68f5d013201e47b981e71ebe04140fa8f7500d605a473a847b1ba105a60b08f5b0932062c0b445f188e64e8224cc0791ee605847ad81ed1eba02640e7807b1ec601ac0f38f5f020a07cc7b582f703ea3dd42388dd082d30364049416180f23dcc0b48f5f020a139403d8f6300d6073c06c8f131cea12647b581ef1eba02642f8880b1d7a496492b845f08e20582405c5f100f23dcc0b48f5f09323dac0fb8f750bf21394082807b1ec60bac7b3884308e2202c22f484380f23dcc0b48f5f09ca04147898d8b1ce917c603d8d811ec5126603c8f7302d23d7c272810500f63d8c17b8d81051105a603c8f7309ca01ec7b18cbd03ca07a473a8f5d1ed60404441407982d23d9c03c8e75093a362a0b4cf7700f239d42d38f5f00f63d8c0e782a105d6040c0b48471092612647b78f6d0c8a0ff48e4937b12ed05a603d8f6305d63ddc15080791cea073c07680d92342024c04793091eda277c0b880231ec208b431e8ac908ea3dbc0c5919f1eb618fc2f8828282c305c404940dfa37e056203ccf7700f63d8c15180df01fa3d7c0f381e503d23d6c7ae8f6b069a01e40b08f9d0f3646fc00392170ede05a431f92d480f3037c07f8f6700f21acc7bc40df908601ec7b182a3039e037c7b7864508fa472420dc2f71ed609c420d8971a43a021a06fc07b1ec60a8c4b88f751086073c4d08f71013a037c1388f6b1f7a1f045528c3d8ada3d6a552c2f7069a0a04009923e84e307a40f98f5f02ee3d6a06fc9a11ee2027403d8f63054625c47ba8843039e039406f8d8304e23de455292c100fe3db401d840523461c142b0864f23621b82552c07b1ec601ac0e78769299a0bac0fc44cd85460be426649a1881a01ec7b182a312e203b48e681bb299d210e03d8f63054603b406389711eea13c42768f6f1ee21034421847109063db42678d3b1a49210e06389711eea13c47b788430ed213b47b8840d010600ec02184911eda133ca3e8d2492e301ec7b181cf03ea07dc0f58f5b12e23daa4bbc0d100f63d8c32284f1050e3dd40fa81f71eb60d347b54843a45e1e8c91d80d100f63d8c421863f05060a1c00989771eb60d347b581e902b23d7a4bbc1cf01da07b40fa8f5d1eea13b47b8840d11df4ebc25d4843a476031c03d8f63039e23bc7b588431eea07d40f58f5b12e33a147af48ef83d207cc0f78f5f1eb652440ac484389da3dc43fdc49128cd1e0e08180ff0cff3d7c2d38e748837073c0f981ef08363d6a208c2ef0641091607f920a82d301fc0428101090611f47b98f6d23463dba0b0c1e703ca3d6c9188f5c824f07a40f981ef1ebe23bc7ad407b82c201ec73a8c95024d01ee0b080eb1b0601ec03c8f791ed20d8414a8657263901ee0b4816103ce3d7c07e806703ea3dd40f98f6b00f6073c075807f0ee249ac3f18245051e476411c8f651ec226846d18f6709ea139c7bc831d8d663dca122cc9502c105a60b080eb01ca037c6c1804100863d847b6823905220a3c383836b02d236520b0c24502c23de403d80d91eee19fc7b78641063a104233fc12702c203ac6ab82910f2e1c1c3298f671ed23de417785a71ebe0d2c03d81cf1b060d6c1ab8f6b0dc20f5c44687dd0fee0ebc38f85711ee910467bb81270696169c7af81611ef23d6c33f87971ece040c208868996663daa33fc1611ef201ec06c8021047248b404781a1093a19fc7b9424582c23de47ad8e7500f209143c141619eb601ec06c80eb02c20a441478cd720de18fc1a58f6f063a39d40bb8f5f1ed207940f581e929223dd47b587fb1d810c767bb81711eb6169c91680931ebe015402b847123de3db44ef868907fa3dcc2728c3c82c303640108161154a48b20b0c31d1cea3d6c0bb81608ff71e543ce925d102a1fec115823904823d847b28f3d05860b14a6a8f668ff70a44837863f1ede3ddc278847d08bd1e0e7af81e91ed607ac7ba81e51eba01ec075831d05220a3c66b863f06963de4918879b10863e1218ecf5f03d2079412182410741091673a807b01fa05dc1228f7919ae08e47b0804100fe1da491d831d039e33b220dd49124d1091673a817701fa073c4eb8783048a000c00280411ea23d84177831d12e23d9a122c17700f61e0c07e81cf048a01fc00694e8848b01e4033807b039e03f43c1930324223d7417d81ef1ed5049e075828f01b2008420d922c80f70364075807b1eb6091409387fb051e00840c4c18924591fee03d8d8e848b01ec7ad80d901d605c41228e75245a008464a828e848b01ec7ad80eb1ed2203c1b08ed080f703ac122834b0ff639d4093807902ee01f47bc8f5f101e07940f5823929b252447ba906f0c7e3dbc76084f100f5091606c80eb051e008411c824502e248b44078e74848b) (q (ReplayFast.packedGroup 6 0x562476cd830e351efe59a85508f730c341878f631fc63daa035c06b03663d722ebc64715ce175a3adcd810baf50548cd846080d700b4013806b034a00d400f91b121e10e86599828e850f0e547b2427d82ee3d7a064c0c91ed9062614f8597000e0a0209bce7501934fe47bb406b8192047c01a81331eba026414388ed026e3de4181830d1ece3d8c3c1806b03123dbc2bb8f751fc23dc47bd84ed0eb5062614381371ef20c347b1827d06123d9411880c9003e036c1818f67031236041414189853e062473a427d850e04dc7bc830d1ec601ac0998f5d06063d9c3c188ed01de0264064811f006a1efc3e087a51a96496209bc287026e3d9c099830105fa04d41d04137826e04d40198d8304fa3d8c2eb8f6f13da05ac14945d784fa3d8c3c185d71cea1a247b481331eba04d409b80c900660d8449b82928d130aac7bb45d7850e036c00f818884fb2b9c3c185691eea13d4476806b02663d7404c80c924b2495c93f92170ada3dbc32395a104f90a1e0998f5d1b163dbc14381dd12c50a1e016802700f21ee407885d71ebe52ac1438f79189e3d9c2748d8501e632f47b586891ec604cc7ae80991b3a25b22ebc2871ef230240998f5d03a2175c7b8802d004e01e43dc80f101e61a247b1806b0132032408f8035260e1ea44774d9d850e3de43448dc11ec5362e1438f791b0a00b401380790f7203c407986891ec604cc7ae80990192191c2798d8b1ebe0744a0a95a29b1703cc2d394ab1a4e3c5473a45d7850e3de4277802d004e01e43dc80f101e61a247b1806b02663d7404c81350192047c6ce8f6f23a2362c7ba42878bae3614016802700f21ee407880f3197a3dac3448f63026e04d409980c9006a360c634863f27be3dbc7bb8d9d1ee233b425a84bd0a5241d47b9834b09ca11e428b934d050d3676016802700f21ee407880f30d123d8c0998f5d0192047c275887300d602646c5c1dd260e36263d48f7a8baf00b401380790f7203c40798cbd1ed61a247b1806b02663d7404c8137019200d438e872d1eea07746768f7109da16a498388310bad361601687b90d1235967b18d579a723dda66bc35d1ed11ee63dc80dd197a3dac3448f63026604dc0b48cd71ee613ec27b85bb1aae3d740b48f7309ee3dc427d8f750b5213e47bc86611ec605a47b984f91ede191c5794d5784f239d49da8f688f7332f47b58d571ed20d743dc4d579aae140405e4d5782663d7404c80c909c21a247b1806b260e1ea408f8f711ef621ca6a5c1ab09d6167425d8f709a7301e415082a31ece36ac73a4ced8b6a12ea66bc027005a01e4079816901e213f47b94cbd82660e8c09a839a981304d409984f509e63dd48e88f6e8d13325434449ed8ca6196c37049379b06032c7bc84f30c7e02647bb847d126e1d5a344c033051d032606482e700660a3c06489ed1ef20bec344415d82ba47048314b5d88f6362473a4aa59f6e3d6a4f6c02d05ce009c0648035003e00cc6c191b10a8e0a44065c65116b903261738027005a00cc03c8f6305d60bc47b38f65019248a416040c99ec60be47bc85031ee2141c7b784030a123dd401389df1ee60bc47b282eb1ece0bdc7b580d10196032408f8035003e00b48d883951eba3dec3d39257117e3d841168755008239d46c48d8493bf0be47bc807909fa36724ecc5c90a6e1f347ae811f0ada3dbc23d89d91ee23a1c83149d98f9a00d41ae853705ce27647b383e108ae3f8469c838c93b30bbc7f08f789343078c3dc835d1ed525de4178d3092e3075c6e847fd8c860be415182830f8e20bc3fe8e7a915f0cec6a58ba0910713a427984ef1ee63dbc7b880a510e1210e38e8f5f03a60d2c06a8f6700f201dc0bb811d1ed20d6c7b58d8d18123dda3cbc1df24d601a40b48da31eca1da49158153001a005442582f705da3d8c7b387971cea53bc31f865910da3dba3cbc2410f2e4762405c1df02ee19946fd867f82d209bc040466583be01a40b480030012001402081571ec21e7492394e7102a18fc4368f6f0cb23de42ffc4e905f649622cbc29f13b1133692b882b111d126619e81371de9106e28a84bd234a103e2ce85d284ff0c0c93a41f5830e498a0b0c8671ed1049e797845880f70d3445792d480f307d413f8e75024e11c403c8f7301b201ec0b8808d00ae3db423f8f7680f709fc73a812708e2036403d85ff1eb501ee03c8f7309ce09fc73a85a71ebe049c238816902c23dbc03d8f63081e07bc7b582f7069a126431f94671ee2027481b440f84fe39d4093847100f63d8c20782eb1b163d9a207cf5d00f23dcc27381691d7909fe09380791ee609be2428f76824f01e47b9812709ce07d67ba8161039f15947b7412780f23dcc0b481cf024e09fc7af840f1cea07d47b581f303de07dc7ad94911eea09bc934879d105e223a137c41b00f23dcc0b481611ede01ec7b181cf01b205c48f78495296e09bc7b086651ecd07d603c8f7302d2049c20d827f1ebe01ec7b1806b039e0bdc24c8f5b03ea37447ba449980f63d8c03c8f7302d20bdc144441b80f23dcc0b4807b1ec602640648f5d03da07bc7ad82891ed5103e13f8f5f00f23dcc0b4807b1ec6103c04c8003001a3d740f681ef1eb63dac0bb89ed27d1103e03c8f7302d2049c03d8f63039e3ddc151841b25dd09fe03c8f7302d2049c03d8f63039e32f40f281e91cea) (ReplayFast.packedGroup 6 0x1cc03d83110b4e39d403c8f77004a0aac24280f1056a23b47b788fd1ef220842848503052e3dd47b8834b11ce363c0ae9063000a20543b98184856b3ddc03d850d06220ad47b786590d750ad631f84e10b4e39d4242807b05561e0c03c88fd1ef214242818f751ee24b7c4099257102a1f8c41587731a62223c93285f51ebe05c411483d523ce0c8c7b2828585861a1203dcf6700f63dda13fc9a103c23d6a13ed1d9241a0b8a130c67d1ebd061623d8d3c82fb37847af4169a8aa020a0b0c29b045a010469e82610f761dc203dc5a71cea009403d863f0cae05a47b1880b29ce05847b0804102fa3dbc320847d1ef2020c28187690f723dc20bec2ff108505a603d802500f2190c3228f791ede0c0c9ab407b8b4e39d403d80731ec60a8c47285a71cea01ec03a80731ec60a8c03889eb02d21c1c1bc817d00e23d6c2d38e7500f2360c13e88a682fb1c1c03a807313d601c41bc86611ede169c73a82b5063905a67b4807b02d201d4039866101ce01e46f183e11e3a0f4a0b4c5a71cea01cc7b182a300ea3dbc03881851eb601ac03c8f6b21420bdc0ef86ab0d2e13940b88de11ed23dcc7af83eb24c501ee01285a71cea01ac03c8d83050a01ec15182a90cae3d8c7b08f6925da483411c836306c248d42708357030a36547b6848302d23dbc9fa81710f7e276c7af41699eda3dac7bc850509fe13e42338f750e6e13640be887a80f70a147bc80250b4e01e43fe81691ec6198413f92f101e23d9403d83010136494c7b587c10aca275c7de8f7482d31ff41428f79004a169c73a806b00f24bb4270846d1ede583423e81691ee613dc27d8b3f1ee23dd420183e5102a1dcc22d920d1ec2010445f8085030a05c40b7445b8b4e39d420183e5102a1dcc40887f9013a11f401280791b060d2c38388e7154a1d5c04280fd030a05c47af836d08b6143a0b4c5a71cea11f4012806b1b0605a445f8f61241a08e43838d951eda24dc02188150ee634f23fec0250b4e39d43fe8f6310160bfca738f6102c222fc4218f6e82c3169c73a806b01fa06140b08f5e927f481414848bf8b4e39d423e804109c2500a3fec2851ef200942d38e7500f20be413f92f101e23d9403d9253245e1da43fe8f6f09e61aaa3fec5a71cea38ac2d38e750106010c7b68405091a11ba13fc2f9004a169c73a807901de138413f86ab1ede21c428284ff1ee63dd47b88485127e1ff40ee81e304623d741438f6a8d5711f43a7427f8b4e39d413f8184850b00942d38e7500f207e41818f7301e205a427085070a0614247b78f711eea4b7c04e881324ae485c1428657280e01047b094e71ec63ef49298f6b1eca0e541c888be8caf169c73a82a305523d8ca738f60850b01e401281f91ee6169c73a85031ee2141c7b792df102a1dcc409921724ae02742848f7509c212140b483031b061aac1428f630cae2a9472c80811eb605c47b4827d93b609f2552c5a71cea01ac6c18005008601047b68f61241a08e46ca834b06d62a92142c5a71cea01ac03c82a31f7a0a140438f6b069637841e983e71ebd2b9e02b922c92db10142068f6d1ee211fc4d94963822a34ca2d3c5a7039924de272847326c523be0eb8f5e90430c447bc85031ee214247ba8b5d08060274036816909c208e41208f611eca0ba441088e7190d23b67b387830a0e13fc7bc8f71052208e41208f611eca0a9ca5348e783c2078c6fb48439b0615849208f68901701e43cc92ec8f7f05dc6c747999d66045c7af811b1ee619f67b4834b06c20d6c7ad880b1ed515de0c6816f0ac615bc5f9445b9ed60f5495b427f81fa3d7c0b48f7300f215dc0fa4185830a3d6c01287831ece05a47b9807900ee01ec4388f6f08fa031c06180c504fe3dd496784fb00e63d8c69c86450f3236fc22d427f830a3d6c01287831ece05a47b9807900ee01ec4388f6f08fa031c061867d04fe117c03986451ec519f623e8811102a46fc3b9815b0f1e0d2c0028b6e8aef1e0c7b380fd0cfa3d7a0c2c0fd1ebe1e0c7b381691ee601e40b8867d24c501ee73a87831ece0c0c17f82fd1ef23d8c7b286430546494c3e3881500f63dbc23e8f5280f739d43c18f6705fe3d8c15183031ef2190c17e8f6524a61f0c3fc83011ed603f47af807b030a01ac03c816f0aee0d2c9698f7480f703f47af87831ece05a47b980791eb63da41f5807b02e2498a03dc7831ece0bfc7b183011ed60a8c1818f790c86030c03d427f80f203cc0b48f73004a1e0c7b3827f1ef221c40788f6f09ee0f942018f7087430bfc1d047b9a456418a1f2c47d29050e9e03c8073214a3d943b887e30ed2206c033802501e24bb4186830b1ece3de47b58783055613bca098411074e239a1c4c1d7299907e608d827e82773d7c73a813b071207e209dc9f900f204ec18192ce871305dc06380cf00d601e403980751ec63dbc4378fe3053e13ac0ff834b1ed63dc40438f330e5a1dbc1ea87bf0f6a52447ae8e170bea23ba09dcf5f1cea3d9c3dc84e100f203c41f28f6311da04ec421941d06963d7c73a87b9019e138403c85f307121674a488f5d256a4ae209dce750f7205dc09d43899b060e22476cf5f1cea0f947b187b91b061cb44768937071315447b884eb1ede19641c48290926f52444778f5c91db01e4a0e43e590de3f8c7b4834b1ed63ccc1f288ec91df033c48d859d256a))) (q (ReplayFast.packedGroup 6 0x9847b08041054a09bc8624261847236520edc0170b4e39d408b8260831309e434b407b805609ccad3402b802e03cc2d38e7500ce01ac03c802b0236045c7b98f5f03b648ac0c4807b1bc21efc7b48f6306ba15b47b58f6f03aa0bdc23d8e968313005c6f7802a80f701ec7b185a71cea09e403d8f6304fe059c1a581db245e1fdc00b802b022e3d7c08d8f7301e6169c73a8067031222a49358cd71ed6075496a82f70bfe0ec431f8f790e3a2dea144c5f90ba909fe01580170b4e39d41448f630f321c1413f42898d3e076c91580170056046c7b985a71cea11ec2728d8108bd09fe0ed922b002e00ac08d8f7301b6169c73a8d830f3218fcaba85731ede37bc96b41db802e00ac2d38e751b06076c7b187990e0a158c90292871b36076e3b485a71cea09e40c4c0170056045c7af811b1ee603cc2d38e750ada15a47b78f7508f613940eb808702ba05c417b8f6913b23daa015c69f03121da47b3807b1ec60bac6c0856900563dd20c4c06b00f20624479816e83133d9c03d8f63069621cc17585a71cea0a7c00b84f102ba075c7af94ab1a4e06140c4800927ba1f1a0aec01701e61d6a03dc06b00f223cc64a816e805713c4915801701e6169c73a806708be118423d8011295623bc425401780563dbc14480170a0a09fc7ba4017856a3dac14481db00563dbc03a85a71cea01ec00b8f63053e01e40ae8f5b03b207847ae8f7501424e8c14b8f78856b0a2401582b51edd0a261448f7303b600ac7b7807500f6005c7b182eb0b4e39d414f878300d601e415c8f65063a3db40218481060a43144a88769013a003c31f922f1ee2519c14084ff069652547b5834d1eb6162c0b7431d85723d9405182891ee6076c0158f6f00ea01ec00b8f6305d6169c73a878300ce01e4202831d24b202747b884ff292a03c47b583091ef2387400b8f631b82247218ec2b91eca028c1448f7300563dbc03a807b00f20c74191846f292a03c47b583091c390c8e03d80171ec60bac3c185a71cea019c0ed802b1ede13fc7b8809d053e484c16180ef05723d946c185610ad64e1215cc2891ee6076c0158f6f00f6005c7b182eb0b4e39d414f878300ce026c1188b2929b6496431f87d124d60c147b68405063a519cac28f711ef21a1c15c431d8b4e39d403d80171ec60a7c1448f7324d60c147b6802b091a3dba182c043090234f2144c1db00563dbc03a807b002e3d8c17585a71cea0a7c3c1806700f213e41448f77004a03c41848f6501360c1492c8b2924d618fc9fc91a31ed90c16144802b1ede01d427c80791eee0094078830f06090a267bb82891ee202747bc802b1ede13e40ed807b002e3d8c17585a71cea0a7c3c1806700f2190c4ad8f6b060a3d5ca099243074a1f7420843059ed60ad60ef81e312d10a260158f6f0ff618fc00b802b1ede01ec7bc82b51ed6076c7b182eb0f060a2461e42b580563dbc27c81db0b4e39d403d80171ec60a7c03c829792b63dda0edc02b1ede01d403c89d71ef2076c7ba84e709da3dcc7b8849124961a94a3341db8056073a0aec69f00570574067802a82ab0d2c035807902e205546ec415d8b4e39d403d8783002e3d8c175829f1b021aac7bb402b805601c40ed84eb09e23dc40ae8f7483b701ec00b8f6305d6169c73a829f0f061d6a0aec15d1ee613ec2d38e7500f2492c0ed847108ee369c4f3853083b701ec00b8f6305d6169c73a829f0f063c547bc8f77061219147b292530f8e48bc40a876908ba00242cb402b82ba3dcc03d80171ec60bac2d38e75053e1e0c7ad8f69005618fc0ed8f791eee009423e86ab09e23dd409d8605052e3dac9d183e32bd90a5e14f834d25aa1f0c91791bf0ed255a4002859683b701ec00b8f6305d61e0c0ed402b80f6005c7b182eb0f0600ac7bc81db89e6175a015cf5b02ba3dcc03d80171ec60bac2d38e75053e0c4403c8f7709fa191423e891d1cfa49bc9288f711eea04ec302802b1eca494c917876927f23db424b84cf0a6100ae970802b12ea1abc9a88cc482bb01ec00b8f6305d6169c73a829f0f0611ec2728d810e9d0386033937e802f0574186807b2aee057403d85a71cea038434482e7061a3de41828f6506163dac14b847101de1e0c2d38e7500f20ad400b87690fba021c446832102e23d7c1ea9262802f026c3c185a71cea019c03c87cb100a206c4258da50d3a078c0ed8f5f0e3a3dd47ae86050be60ae42a8859d002e222c7b842b585ce0c347bc83051eca0c2c7b582970b4e39d427984ef09ea3dbc7b88f7509163ddc7b693f90ed24eb47ae85232ad90a5e2d38e750f0611c404d806700d61a1c7b889fd1eda010c04187690ee21f8c4468f691ebe219c7ad81df109613cc7b78523288503860ae83051eca0c347bc807b0f06169c73a8f77055603847b087df1c0a1a1c3f08f7124d627f49fc8f6c81c301ec0ae8f770b4e39d415582e700e61e0c0358d83047203848a58f6d27f21dc43f1831f05860b42070c23900f6169c73a82ab02ba0c147b2830d1ef20b9c07780e100e601ac7b88687074e4fe47b68063007210147b7847d15990576039807902ba3dcc9258f71056a0a5c7b742b582ba3dcc039807909f20ad214bc15d1ee601cc03c82971eea13ec15ac9f901e10a5e0ae8f7300e63ddc03d85a71cea01e401280f109fa3de432082ef24de09fe13f8f6882bb) (q (ReplayFast.packedGroup 6 0x1da43cb851280f33da40158f5b0b4e39d40068f5f02ee005c07980791ec24b1c3b9882f000a0bc47b282f71ed60be47bc80d713be3dcc1758f6701a2360c1978f7723ca1214447851b1eea17d46f1891b06aa20e203cc00505d63d9c1788f65002e036c138406b802e037406d80d51aca00347af800501a2005c06a85a71cea01e409b8f6b05da36347b38f730cfa0322006c005002e045c7b382ed1ed60ba47b282ef1ef20bac7b180d10b4e39d40068dd30ed1003600b81171ece001c7b7800505da3dac1758f631af63712003c00505da3dac1748f6505de3de41758f6316664652002c017000e04ec7b7800d000a0574a55400d83123d9c2d38e75053e00347b14005800e169c0c48017023a01ac7b88f5f02763dbc0158f5b1cea05547b180050ed248ec917852d28ce18fc6d6815880d700ac7ad85a709de13b403540059ebe05547b1802b1eb6169c73a81770312005c08e8f6702ae001c09d8f6f01e601fc03d80051eda468c31f80df1e3505560ab801701b62dac0158f5b0b4e39d40bb81891ece005c079920b0ed21f2c0e781551ec9073e3b887e303123d9c00b80f3050a0c7a006c1891ece001c2d38e75001a247a0c4c007002e046c0c48f7282af001c1a581571ec606240158f5b002e169c73a8f732956046c7af886f1ecd055e1a580cf00563d6c00b80f30b4e39d40ab8f6103123dcca55811b1ebe3d9c0bb95952415062609d8f6f02bb139c4e44157802e036c09d8f6f04720a4432c89d71ef104ee0158f5b002e169c27284f309e23dcca55806b9ef204ec7ba400d8472005c06d85a71cea0a4400686891ecd003600b80db00f2046c4418f731ef2139432c8f6e800f00340038f6300d604de59985a71cea483c407406b800e3d8c006802b1eb6169c73a806b02e205dc7b48f5f06b64d82035c06b039e1da43e5802b1eb607647ae800d000e3d8c4ca81371ece0e547b28dc502ab08bc2f6406b801a001c7b1899500563d6c00b80f30b4e39d40339211000a01047a88f610696076a007c1d30431001e2d38e75000e3d84116801701e60034007806b0ed248bc14081550f96055c7b385ed1eca0a0c0158f5b132a0e547d381d91eb905560038f61045a003c0358769245e0a04006801701e6169c73a806702aa2654425406b800e3d842d38e750082003c0158f5b002e03cc03f808302ee3d7c13794aa800f003c0158f5b002e035c2d38e7500d606240bb8f5f295609e43b483051eda001c3e39217102a057404d809d1eca50bc7b8415d8b4e39d400b802b1eb605dc7af94ab01e655c47ba85651ede11ec9be8184800f003c00b802b1eb6169c73a818902ee3d7ca5582790ed20c147b68063000e209c08b8f67001a03cc14182810c7e05540ae8f771ede26644b6848d2b0a3de2003c5a71cea0c147b6801701ae0354035822b000e00e40c284051edd09e600685a71cea00ac7ad8189001e005c0798067245e2654425815503b248544c54189801e005c07981571ece09e41ea876d001e005c07985a71cea01fc0e78003031109e60ab8f67001e00340158f5b002e169c73a8995031207640f081d31eba3dd47af94ab039e1da491782791ede2a047bc8f3306964854143427980563d6c0f089c8839f005c0158f5b03a63d7ca5581e11eea03cc2d38e75010e349c0e7418982ae3d9c0158f5b0b4e2e5473a4157801e00344ca813780563d6c00b81171ebe074c07985a71cea019cb0b400f802e037406d80d51aad00360158f5b002e03cc2d38e751ed6077c0078f67022e3d7c0bb800d03123d8a006c00f1ece00347b580c98b4e39d49068f610082005c0158f5b022e3d7c0bb811b1ee6077c079806723b23d946d1926b0cfd003e00685a71cea003c152829f026e3d8411c8f62801f005c07985a71cea019c0158f5b1ed6077c00792590f82491c0648f63069a055c0099568819300342d38e75019201047b081db8472005c0bec0db051d0326006802b1eb63dac0ef85a71cea019c00b80f3001e212c3b480db00d601e49088de11ebe52ac76882791ec101ee2d38e7500860322007c00d1ed600ac7ad801701b6035c035809b013a000c0078f651ee201ec7b0823b22963db409b80c90ed248bc0ab8ed11ec5055e1a68280826f005c06d85a71cea0a7c1478f628193005c07985a71cea01ac03c830500fe52ac0be407b801a00ac7ad8f6b0b4e39d4152807b1ec60d34467407b9c4600360158f5b1ed6077c00b80f301ae169c73a806b069601ec7b180c9013602740068f651ee2090409b8f6d22963d840ed8f732956046c7af8f6702ee055a0edc06b01363d94120809d1ee2005c06b914b1ec20034001834b00563d6c0ed8f6704f21da491d956884f3169c73a82a5002e03cc137808282af055c90e920a826f03240068003069600ac7ad81df002e03cc2d38e75026e3d9c08d81171ee63d7c240817729d2020209bc0c9013a3dc404d8f65001a0d2c0158f5b002e169c73a813729563d7c1eb9292826f005c07985a71cea120409b87710ee61f8c4178f770556145c18f84bd05863bf209bc5a7026d03260158f5b03be005c07985a71cea019c42587690f5e09fc0ed827901923d9a13fc02b1eb6077c00b85a71cea3dcca55811b1ebe3d9c1eb821884f300ac7ad81df0b4e39d400b80f301ae03540358d8303b63d9c7b4835706c6) (ReplayFast.packedGroup 6 0x5f2008c8e30022049a4b4c4e30982145494780ac92b73b6c6354951a01641041eb90309027204c802493f927e41342769050927f13c42759058926f126c11c849d127208e449b454b8dc215262a58549007124e602a826d0c324772421c6db108524de22a8bbb0d75230611c88c104d9248e2038696924313a428d491f80b609b2488d053171e01fa47ec48d28cd23ce04c931291df324c668842119dd23b607f82ab25864fe2473d187231e49120bec17d011d225644a8a9504b2096c59148e5a29244bc87148cfa36241fa45fcf9121a60b1c86748bd83e6079c9e58d1a80ff00fc07e817900fd22a604d82e924b1229e3f092f320c521ce4398a8f2a9518ae36c86dd0cbd184633586110c5517be38084050bde11ba3decf89249a1ef2361c6c32b75222e37686710e19220e91d8e9890f70f6c945870e90e721cc31b45958b2a19dc33d8c488b2b165455b4873a882099431e486f8e160e1a433c0f52a05210e09e881690430e8c1bb481b9fa224cc80544d98dba1362409c3d7207d0bce17b82f32199203e1c784d88bdf17bca56480ba3fe47aa398c1d10e6117de08c85f684330cf410c43a183a20e82402c4131fc11ff61528f008ff707ac9e147f789d2592a3b6c0330ed902d631280b48dff1bfc3fa47eb853e532a3f0c4eb2bd11d1624887448d3b121434e45f189ca17c20e7c705039d1f7e0898bec80a7065c02941f583ce07d23e5c0f524011f1e19682de8f8300f495947bf8e0a459a3ddc0732149098624e82608f731c049e947998e9258da3cbc06f12711e1e2a18abe8f071a8c69d476d803e2f5a37fc6ff2b151d7e07f8fe48eb71cec996475786762e823a7c675277d1d1627c85968e873b14461473780be47da398c0f7040d1b5e5bc95888d570b1c95d469f80ba101c269844a8d3b01041548d3c8d2f16c48dc468989224694767938c835b11d40d646878dae39e233fc1e30e3e1e1a2ffc51f0d46119cab245edabba44da2f4c14f0292205a185c30b052915c62b885e913e62fbc490892312222fa22f4c9f317de17a41d1867f0bda17fa2f4c68717e21c0439d85e917ba1ccc2f58cda8d0f1c742b8c5710bd22f742e180bd0b7a2f1ca6b8bd28cff17a45ee8b690bda2e742f48bdd0402537a33ec29129ce2e4a332c74906624f8232bc6a11d8518b619692b1199515c62e48571146617a45ee85c314b515c62b885ed8e9217a45ee85c30bd915c62f48bdd0ae22f8c3168b9d0bd22f740b88bf117de0e3c2e18891178e0e8c5c5853b0e120ce47658ca10c0b53bc1cc4571973a2a440b88bf10cae2fbc1c786770c0a44e472383a3171615a45e285708caf17a45ee862d8afe2da2302c70b17e22e7489c83a317161c2419c839929de34ba2b8c70517de2fc45ce87c522721a445c5865d0ae20ce437045ffaac62e722fbc4fd00f117b69018bc68bd31d1c9018bc70b7e199c5e945d78e8e566a0abc74902ad00be031802e8bab111c226805d09b50dee1bd816e8337066c04945a783ae075489c45978c124b2a2c9c0610b25145e08b82288a2713a486344d986ee0de4185893e88c341f480b81771de50be61dc82f919b9116e89c85f72ac51106272851684df01b4137442fa3d217a21d8c49b088d0e9e284830f03ee072405083b1039a04b421783a708b61b9c8f487eb0882507408e819923a9110639681f70882072222dd445076110be0fb872d039210bc220c1b724e510be0e6842f28320ec60e481b7123607341d8842f289d10de0ff933d23262602217c5872c0510462728f1287cb074c10343b1861e07dc0e481b7123614240e6839503660284a27941d0b06422c37386e50b0e136ca50844705c625fc3a189b7136227047238b3b1c410e9ea8593a2874305e485e43638dba0cf419d939686ab0f040c786a6869b10dc31e42f98e7e0fd41f98d230e610bc617882f915b10c8e5d58ba3063b108c5d242f9a9c60bc420e8ac885e322f4a7142b9854a4faa15ac4ed29450a5e0e48059038d0a1e02f9288850b06942e485a90b7628aa140d30b18d20e6213fcad10cee330213cc70122b909c6281957e8363177c0d8426f835a13cc3af4261832e16aa120c84f0fce556c316422b845643dc865829b1eb108ae3a28f03055242ba10cd54128ee0ecc09994ef06f9058e0b1833922b1076e220855c839f187c235865c831315b41bc415d814a1404a5e4157865a0fca0aac07304c1051e166932f068504ee1d18bb4826f051ca3940df885e1572064c6dd0daa0dd203dc4e703c6212a03cc30f298101aea22928c80a7014c9e6402b83de2aca00bc4d113d2008ca38400d820a4f1a003c05d19b10016035834b00f23d8c0158f5b000a005c003920d1ec22c0c706400780d60d2c03c8f6300563d6c2d38e75001a3d7c0bb800501a2005c0798f67023a0bbc17480071ef23d947b78f77230235e431f8f7127ea292a035c02b1eb6169c73a800d1ebe05dc002801701e601ac7b382e905da001c7b28f6b1ede3ddc23e9265072a1da49a28f5c80d701e47b1800500563d6c00b807b1ed601ac7b28b031ec208e41d0406b80f63dac03c8f6300d600ac7ad85a71cea00347af8177002e03cc12083951eba4c0c01d80411ec20b5c133407b802e046c7b980791ec601ac0158f5b0b4e39d40068f5f02ee001406880cd01e60bec3328f7900fe)))) (q (q (ReplayFast.packedGroup 6 0x21be00d939490af006c46448498036445a353c01b0d4d209600d8d228ffb006c5d647f380363c7a106c01b04191e1e00d87868443006c11047df803633623ccc01b1a511ce600d894285ab006c16a472580362f42261c01b09851c5e00d87988df3006c8d846f380364822363c01b28951a2e00d954a8d0f006caa8467980364bc2324c01b297d18c600d94948bf7006c7a645f3803648a22eec01b282116ee00d8f9e8b33006c91e454980364e8a289c01b23d1114600d91b281e3006c0784039803600e21f1c01b23090eae00d918a87070e0c1d4c96100361c041e587b90e761c6c63386d31a1a1ba4078852908a10e0e2c383a92a6a07fc0d8838283ff06c40ff80b48363006c0d843a98b7e092c65543838b7e171c6464347a88616ea0d8c5dd0a861c040d8834683ff149439d871b017e2d840af9485281903a633b86691595039e4e987a081cb32943188cbe81af006c7879437057a152203ac0f527a24b1c06694e880e70f9c64c40718e8e5552037c28b2715019608d92ec8037019400d807500e216142bf86fb0d1624d42e485790a8607fcaae40658b12006a013c3fd0849006e013801b0afa234446c40298e921afa013cbbf0037035c345806f005201cc032817101ce009c00d838b02a2088c3ef40d780de00a403981710bea166a039d52d01cd0196384806480df00a445a858700de00a4632406f8052160445a406581ce01cc038833907660df2014c57d0b061a2c014806500de56a4497406f81ce1a2c07480e500de17cc0db9541125d01be34580d7125d019603285830d16170c03789ac80cb160c34580650b86269a032c583005211c48c3887d110e463442483830de61c74073821b03f61a2c07480e500e601c403285c90be6170c39285fb0f6206dc45085c507460ea41d58d010a260e6c81386d327ad0e0e2c1868b0b7a50fc4b540d781ce01d403980710d0e1c24a2c83e31b6901be4a485bd132d00a6013801b0052162c0a8838b1f8e22e42df95bd117500a62c580270036054403780e7039a006c06b807300521d2429194290e360304136815f0fe60e0a037c01b004e05441a580e707aa01c4037801b00521d24a14826d0b32233438d8da91bbe35a45ea8dbc8b33266c07343bf82ee05cc6b0438380e601c436986cd06f10d0e1df837c81cf00a400d8343070601cc03780d701ce0ccc133834e86870e0c07383430c9203940af850f0b3219e4363928d03991b1e1a186f9004e49f4a50467980e601bc39c90791dba0a6c84045998cf21664100868b0c92192e0af944e8c930e0c039806f003600a41a7864927f6513a324c59907060d0c33c80e501ae01cc037868b0452080441245998df20d0c45a8589071d10de2728458870707fc46a83830b1223a21c1c6f90e160e3c1a1c58b0df216641c181ff267a2354487834303fe096c4b7824d0cf201cc038806f0ffa18e4afe86dd0daa25d41be86710dda2bd21a1c6f90b32243c1c1933d03fe235438b89750ce2222c376887f110a1f9c42b83430d8e0cd4ad4898110de192421b864a90df1a4c4bc443783fe56a44ba80730c8e10dc1d1903a8e2f07fc383959f215a25ba2ccc1ff0b321c5c2c6897c9003030c04045998df216641c3471790de1be640088e30df21c5c45c46f98b161be2471c6f911a3160c2e1868a900305c437c802700361c5c0a885832bbd1c5e2be86f88d0f01d403980710d0e516237cc8e30fbe009c00d86f912ca23440a846f98cf2243c37c933d03fe15ec2c095b910021c5c49648e38df24cf433c81fb03fe2004471892c900301cc038837311f20e8c0ff807500e60f6c400888108121c44376897491c7243c38bd1871112200ca0483df049a0c4438b48d18b86161c34548c18ab62d423efc07100de068c74a88b48df3570437c471780e601bc62146f98b12039c07291db07a619e48ed807500e607fc4968981074a1d0446087170df2449c4ba46798fbe253c33c801b00524ddc13646798cf201cc03788d711a11f7e31f87df0e162cc433c88e300ea01cc47248e380e219e4039893707460dcc49488e30fbd24de348867900ea01cc038893712520dcc343893912821cb4a2c49418fbe464c4ae49398c7e2cbc3ef49378fbe19e403988e39f922342460c07300e240f23efc9570e8219e44e687168cf325042c48202843f087c535467380c2507a1cbc3970dc10be61dc91ff05f119b63ef866d1aa619e4661466d8ce619b465f47df959e2c1c3358b0a8cb71b7436c86df0cc651d4b0644dda9de3b2a1e8c6b70d72557c06d80ef0a624a9a1e0c61d047218e21aac3d1031d09e61aa83c104f1058e260886a824f06840b181151d9a11b409385870aca14c405e84dc82c7196c32c86bb0fbe01bc089846d05fe023c00e816301e110ce625946884bf0284824417d8e320fe2093c48f080a05f43ef8c5b0866123c02b8127080a160412f4433891e327212fd5fd089905f602b848f011e10142478057281e01bc06a80dd17a211bc145865312b5049e03780550472097c49b808f02fa035406d94d9024e194c49c840518d5049e03780550472097c49b817d011e035406d94d9024e1944136893908661c1c460833927b1230603780550472097c49b817d011e035406d94d9024e19441368939086231aa219c4331569049e02a8937011e036ca6c82391182) (q (ReplayFast.packedGroup 6 0xc241b5874909fa1acc296801b07ed0dce3a486b7005603a41d9954128ee009428f852d224a06bc00d842e85170a2c1b9424f849e2be21e2ca0f0ce229821ddc5c71a0d0dce58486711aa90a5e334867715f6171456d428b8cd219dc586424f8ce2350210bc543049d03a63a780e90e9e243c564402b80561c1c14b8339076651dc10b947707660ce4383899b0d0a0a2c1be429780560ecc1b58233004a261c8a9829711150dae4cd8232852f0ef414b43678d4611b432e429d8e92009428993a901e10a5e1079152842f14bc29082170d0a0df40b686791259085e01289870d4a03c41de821722a50a2e2b48bfa84ff170c2e38ad6846f29dc54441a9877a0eec0c4414b8dce14f4370402b829615f401541898a3e14b4078414b8056162c0158707004a052c0c481a901ba147c351846711421aec457865d0c3e15a406e8d05167a140428f870b071e2f1411b91bd245a127c5b09316846f0a5c1ca80b913960b8a0d4c339005611a413f818902961c1c11b828b0cba15a4383870b004a0e3c1bb891b0a860a740d4428b8312009413f82370ca21aec2b4814b0e0e1c2c1c7829d06ed08de015827f051a0624383870b004a14b4078816d03ee08da13fc1890e0e00ac385846913d615a419f41cf878a0f1c07841898296062401541a98196067e38c86be831311a40c4851f0d4606a20c4c33908d243fc78e87070e1600941c78189051a0a2c0cf8651039e0db41e3857901e21b4429688e50112127c02e815504660a7417241cf851a0ce4383802528ae05b42b180f1019614b438c86bf02be2e6a0cfc28d08d21c1c01284890db625f45a7836d01e214b435d85f317350626385838f0e0e0094330840906ea0de434886a5102e0e8c9e28bb5011214b424f806311362c042e18aec8297160c015413b85be247c17041278a4203c2015c02b0a761b9c38381270d221a8410687b10b9204ec32c857906d6032a09dc02b024e1a44350820d0e1616041c78bb507461c1c1b94127805600942c0827f0056073c3858025071e062414681272c1a1c94236853b268e053c2ae867300ba07343a2801b022e1aea093c70b071e1c1c09385c9112215a441041278056073c2bd818905160a3429d8707004a049c87f8579007200940a7855d00ba018c11981cd05ca2cf462741278dce194c2ba402b8296172401586910d421ec4106402b804a09fc1b3816700560a340e7802502765834392835708da049c3c1413b8296172444883a30e0e0d9c0b3802b0516073c09d802506ee067c0cc87f3046602e40e6436782761c2c2cd427f8dfe08320a5c339029508361b3827e8297179435286a302761c2c01287db051619643288b5f0da2150c472859b041a052c42143678cf60d9a421c23328e633323edc5e50d223c7409d87070e161f6c1be83a3176a25942e189608fb7059c2cd45e582761c1c3858025039e166c0b3802b051a25f432e856108da049c2f288bb13da0d5c3c145e58bca208a3c1c20d0296068a2f2c0250e321ae403285d982be346a015c13b0e16166c0b38707004a1984315837d08da00ac35d829d878e17cc119402b82761764385859b031206640cf866108da059c383862b06fa23d4012829d01e200ac0f78842805703c49c680bb00550a7614e82328bb31c2c2cd81670e0e18ac1e2837c86cf19d4584413b86ce1a9435186910fb61d1c012813b0b9217942ec85fd0f6203c44988545a5d20434255413b8b0e1c2c1c783670d221c1c4a0865912f215e42a28c5f02761e0a4bcc3670b0e1c2c1c789410d4a1a8c3a3802502da158c1b580f112f24ba408b85d692f3111c4b782f11382032a4a0c6910e0e1efc3c18bb507460dce1b983750ada27aa3c1c7db0f050d9e8c484470b0e1f6c3858025071e0624146896f05e2270489983670bc217942b285690c0217f4078912b206a422435d912d01e613cc6d58f131e410d9e0c4870712f20db41b3894112fb1b6c329857892f3111c4b782f11a1e25844bac5c715bd062638386610c5606224b7c6770cf632442e38c9e91c72a0c33b8baa8f0715ec35286a30e8e009447185250f064f9c49845738db615cc204496d8e6e15724b5c6a308ce19824b3cbb10cea2f9a4b2cd470cea32e24b0cca70cea345a4aeca670cea29224add5010a123b0a4abc3c92b1d253e0a48038929317142e18cce90a349148c1885091e31494a308b612bde018c47849438a8a23624a0c575091124e605c844a926f05cc67149358b022912497c0bf039124b63a5822307ed24a619c81f1073506c639d92030361243e3388cba91f704f40ed803891d323a45414717aad65474126813f0e2d23e65c4887491d309745384717a8e65664a3043a9a32e15c21c1c3b923fe1c5c107915311f509e619881fe84bf0ee48ff873f195207fe3dc827883630ea41c18c9f12ce07fc4b38c8b0b8206c464d401b8036097a2a5c01b0a95210e00d884285f3006c17c48e58036256a39bc01b0e6d21ce00d8872919f006c46745e9803617a22fbc01b0bed0d8e00d836282bb006c0ae48e3803650ea40bc01b102d236600d8cfa885f006c2174279803609e246ac01b2495001e00d800691a3006c6ca48cd8036452a0fcc01b03f101e600d80789193006ca5c48bb8036310245cc01b28811c9e00d8726916b006c9e048a180365002445c01b2761) (ReplayFast.packedGroup 6 0xcb412f42038e16083410180e884271074477420d98ea0642101c2130dce513c1ee84650426114410181b10b2a08344718343066e0e943758581266e48843ea876702e6290a101c025151e080c6148220868700a4600867706850fd6373941887bb0f7423283630c7e0fd2218cc191e4e11f489b43f58cea19ec1fa859508620832232d52d0425114611989a30425110e3758722887b150c46c421384260f7638580250dfe06421e7c74725d1084e1098363804a1bfa109c21306c625844b3895d079e00a41b38c36879f00a433a8c0506cf1bbc1e7436384260f74a24887f0fce0fd41b3867b148a327c9528baa842708341b1863f07ba084c2ca944910fe22243f3880307ea0e94218867b175655ac15383d88863512443e918d1e6a239c27a83a51112200c3f8887f0fce2a34470956b173e1f6499b83d903a6560a1fac029154619ec6004213804a261c4cd8545065a1d2435286c707ee084c42b43dd805219d433b8a8315322b0c566861310ea14d4562866707a3170c56343cb844608ca1e0c5bf18450d8e1b1820d07461bac01483c107a20f2c33b8c9f175630040a0833713110f4633d867506862a3457283cf866e54c21e5ca8315922b0c5388c8915990f0601483c1289221fc3f383cb0cee2eac6008feb16810f2e5418343159256dc53843c18dd619ec33a834315ca2c1454683372a561d9c5da889103c2170c2df86950e850d8e106833f06c61c2c2ca94490b3621fc43e87e7231a02d41b383cb12dd0d9e1a18a8d15ca4a94507436380521c2c1c587490e0a0fd41f983310652202c67f801b0b360d9c2f0897d0d4611b4330427f8e9209fc1f9434380522a6433a8aa2867f161c119427f87ea084c2894155972e17145c8402ba9de09fa014c33f06860554381802b0e16009439d83550f720dcc1b180f1031219949f08113005210f41e783dd07820e3a1e7c6e5004a05ac45c856326950f0619f81550f720dcc012835501e20d0c39d802b27c219f41b183c9207500a631b863d093e1b6c30d858b0ada00a21a1c33f02aa00ac372870b004a1cec1e0853b0b0230a41e784450e4a3d5430e88b90aae05ac1a143cf80560cfc1e085810a76055439d87030dca1c2c31e863723761b742ab834302d60f3a1a1c7030686203a1e7c15500561b941e0853b0e0618f4614802512d90f060aa8355004a0f4419f81550e760f042f7802b0e1610c47df945323ae2d7c22186390dba0f3a221c1550e0600ac372802506722342218c33f02aa1cec1e085ef0f720d54012837301e200ac38186e50e16110c21884090e4a1afc35b867d021a114431a879922b6136a228c73b004a0dcc1aa84090d6e1c0c2f290ff0b361cb463843c182aa0d5401283c107a34bac2f185ba878300ac19f81550f721b9439d835506e618f431b861b078211bc30e86dd0db61c2c5af83cf8b361cec2ab87b906aa0094637903b06fe1cb41e885f30d710f0601284090d7e01ac26f4373879e1aa4b2c433f804a1bfc0aa42df8dca20e430e87fc84ff0a4417f82de82ab05542c1833e8407007c22286a118521b9401286370db61b544b641a985820bf480041558e1600ac19f81550e4200941b1870903520e3c1ee816b10e608ca0d4c70b00560cfc0aa8721040611940128749196a06a41198709004a0d8c4c38873151e2eec1e0420f841e0dcc2e185c50ce22b4a107c20f04fe171c3388ce684070554385802b067e1d3c31c816b0ca2080c31c816b0ca21b5436d802506c61b943a4837f08a217fa014c02506c61b94014880e88cb147c01283630e1211943c1838f07ba05ac2b18873240e1a2a3c1c51f08ca1c244cd8cf7240e00a42b1868a88a3147c07680dd004a11940b590ff101e1d24228455785222eec2ab468b8dca00948dd87970d16127a3a7c0250c7a2e4c34543c182d60df2014c02506c60f041ee81a907c200a22ffc63d092e32d2107cd090ce22b8a0aac72100560cfcaa795fd004a0d8c38581552a9e10f42ff95fd0cca0a741de820f22a64aaca3b47218b160cfa146c7070d4a0a3432f4653998a02f21e0c749004a194c31b80630e4a0f041be46538dba194a363c74907460f8467046518dba1942350c0250c7a18e422288b887830f045dd898704cd194e30e837d1776539c35c46518daa0f72302c4310c6d179601285738c7a10c436345459e7600944c3899b0bee055a1eec37907ba0dda233c70b032110be17f9240881314a428e80f087bb0f04636433f8e16064401541558c321c1c372802519422d940aa8573067d0f2e375874723124ba4292869106221c844fa909686e7170c2e28cd082f717242e5943f179d00ae0bd89c7005501c63a38544805700ac03880e902f614ac1b9944e878b0ce421743739046067c0af8c4682f700ac074802502f60f2439d870328de59641e5850912520624119824f804a0dca0bdc02b081201c419c828b0bca0f14127836b2892080444388890eca200c2de84670ce234b4ac794bb074604fc1ee82ab02f5119e01585e5049e0a2c2de846715e11796015828b0cd219dc57d85bd15e6119eac783a327da2242217c60520751026015858b01d10dce2f986be852f0a5c4a4824e86d731f43388ab684d700dc011826a80e30eccaa0802b004a03a41b5852b00e22fec0d782230a1210ba1b5c02b01d20eccaa0947706e6))) (q (ReplayFast.packedGroup 6 0x57f45c982930b36055631284710c7a42e48719393092e3cac0b091428123098c1068c7510e606cc1a0824301da41fa03ed203041a06e44398a8f185209942a08149068204f2038d5ef0fbe2d82027c07d009e04ec377870d1112200c0488071151a2f0c0aa8b1f252e16fc0fd824f179d05565e185c317b2160c0aa864b11e105565d58bc31772111c20e89c1289d01c6048807d009e04ec377870d1112200c43e918d10fe1f9c0aa82330e8e05ec292885100e2095468b41558e2e05540bdc6670bc5055610781259292341a048c07d009e04ec377870d10fa4634048886513462f9c5ec817b1e6902462a6807d009e04ec377870d1112200c43e87f110fe1f9cab5951d009615ec36588650e2e33cc5cf9221266e24dc0fe8a5c80fb02d409d807d00321bbc386887f109e555c42f85cf07ba0c8c2c1813b0dde1c3443f885f0b9e0c6a03ec13b0dde1c3443f884f2aae105c027885f0fce14ec2bd85450afa1574365813f0b9e219403e8091024a289c4238a24824b221c3b282011a564cdc5d840919752211c5db407d950a211c54140198dde1c3443f884f2a2a555c42f887d0fe21f9cab981250031013e09d870b071a05540278c5d00fa168c62a407d8a7628f455b857d268e3124048807d1e55168e0aa89a30b8a31ca0aac6ef0e1a21fc42787e70b46217c30995152aae093420b83ab02aa160c30241558c261bbc302857d0c1643040aa460b9562171c55746058c26181486088df1721181655788471559168e2d18ab7166e3fac5cc45a3aa2a14e6537843504b22c4a200c4c313850d0e2e187aa8567287c9528b5684ab2f9c9528a66824b461c43e86ef066e0d0a027c13b0dde1c3443f87e7147a4a945cc4019809e508430986ef066e547412a887506a6100409280190eb21f4429c85a305a6506c17a82b28bff16ac23b8f2a8bcb2e0460b93751649173eb2386132c9a154e12684170755153e1d58b7e8a8b502420b862711f10f1e1e3892881af54e406b40e981d219b2083c1071241150e07a86aa8513139c1444209820a0822208c0fd082101be310806e81c70374071453f82321fea29ac0350ed9135e0d88cc08913186c30240df8a7e037a231c06724211146033879e850b128414242b980820ae221ec1031b4900360eb800c8513075c144420983ae082221cc09d21cd038e07188a0885747fc43743dd8c26555ca8a88472632105c12683ab17650f3609d8c3326ea2cb21d5d21f0aa63f3a1b5c13b0ae2089c37794a886c744c489d847322850d0e309964d0a9e1d7216ed4f708790ade68b85c31a8d0a5e60b85c318550a3e5b385c316a50a2e60d85bf1849093e0db95bd290200cc0978cac841f170c5ec836714b9080e16e947a837310ec31e413b840615f410185430372093c29195ef087210ac9718b61133600a4012820f0276057caf8424f8372080c2a185232bde10e42158b61133600a40128363041f1be405e86970bfd06e62a18203005200940dc899b051621cc547801f006a083c07780ed0eb60f4c3f9420f8406150c012828b10e61b941078029037200d400f944f03660d04379839f224a0a3c39d86e9049d0a3e4cd80250d5a41fc26b86bb03d223240e4428b841e150c0dc813b02be513c14b413b8a86080c35f86bb0e760a2c09d420f8052150c0dc8203041e2a3c147928707b90a3e1018543151e00a435d86a508a1090e01a801f0fe6135c2a2420f8a86090c0148203041e1a8c01285cf0be5090e10786a50d46150c0dc82030bca009407880b305ca4ac404480630685083e2a180290372080c35d832706d6150c35d8203005200942f9820f0c5619842318025112e06bc16c864d0bf60722107c6bb004a150c2f98327005247641478243112d06e62a1820300521c2c012852d0a3e12241018543041e0adc1d582030a860094439851f0a5a06e41e6860a8373080c28f852d0a86009463481b8875700942a182030a3e083c439853507560d0432845358a86083c0148203004a21cc28f852d0d721cec29a8545806a007c0dc81b30682233c1cf81e905b6072229ac2030757125c31e42b7951e1b940148619056e196c1d593c8891315141c5821b0e72454a09dd30b18d220cc09d420f840614ac10780290406122438284690a6912262a182030912080c296851f004a1a9407885430bcb00a42e7c4690b161792244c02908d21222228c28f07b90dae4b5828f0c422162145c51f133600a43ad85cf05161c4443e918d06d63d1435d86910a06239c9f88450837706ec33285b70dbe34fa332c1bb0b710f361e681b88ca317cc16b8896837300d400f886f0de60aec0dc80f08c9b0094326862b073519368ec9287004221ba305c73b004a17cc35386b88bff34fc83f45e58bca17be369865a8bcb1c1469f8897057a0eac2bc81f319fe0e6a244c4890cc218848ec813a8bc75904b2243c18782305a2f0cc730b8631720c7c3cd031d0eee4a483bb19c90dae1b586690cee2ae218dc31b1782171c5db45578aae302c2e38c148b2b30b42e18c1a8aaf17142e18c068a8708cc2c182028a6b1accb00865c88db13d433f446580be00e2228c02908a219dc3b1445195562a7c32643dd8e0a54fa1a1c469093d01c68c486a90e8e4ba429291ed0666175c6908070827b06cc3f981cb073e071c09e80b30c160fa4ac0868684bf) (q (ReplayFast.packedGroup 6 0x119e1f184670b2a1c2c2dc838f09b9173e07d896889b305ac1c784d889bb1c0c1e484dd1ff516e61e483c482c31b6c0b0855c8b2b165465844d98db613622d1c5c515090f8e6588595003104f637c83e30072156c09e459584be57f42ca87c6846b18ec0b082348b2b261c4cd84fd261516462f591628af3044c1724553a50a219a2a7c25723f115161658fa085bf1b9441c861b05bd150684a83e10731149e53c85c314e912de45c854a896304ec38944a3831a15e2101c05b04051116222962488b7306c2e38c0e888b16f42e28ad486c744ec89885ff06c503961fc80e48863140c397442bab6a3f9a20fd3bb083d10869a1840b0c45107e3e68732830b01040c2441d982e171c6064401998e325c2518cae87a707cc1cd43ab8732225c1e9432387560c8c750421387f210043378212882b03bc9b54023804600dc052854b096d100633786751a210fe61fc8d15083a108467843f9883e108466a43478aca0d1a1e0c3c108290b4e10b82d30f0d0f761f881c8879b290452485cb14850f0650d803509710eae40d817902ee3f121b5cd43128600e21a6cf81204a0b1c8174343806a113219fc3f90bee0fca191c9331d6d0b4e25880f085330a6477942b39bd2431407a8fa2855f0abc321864522790abe86d864121c90a6686d847b21bd0a5e030844c85170b5c95e4005807e00f4002420b81fa082a113c2270516121423f8f2085173cac2409130849f10c412742438bda090caf98f26849f3cac8a1847b2275090eae684731e41089e8a18f27090644b210ec84f10be555ca2e82d280fb14f403e84070b710846a438817117504963819648809f0a942314019803204943858243044e08441278243009e087400c81250ae20f3405f85250bae35440e4892316c1093e12181250032013c60785c70b22306a121c019024a013c2c08594824b013c2c38243024a0064027813b0b020a5c2f28613068626f2092c1250032013c09d85810e2621fc42f884f052e184c4de85532aad090e14581258032013c2c085568033090c4c78125003215c409d86ef0e1a21fc3f380b5049d090e119812580321bbc09d82430e1a21fc44487e71006049438b8570824b049400c82af009e160414c8cd2855f013c2c080190b8a171c68542998b8633a2121c04f0b0e0064027858118c2170c63b40198e1600640aa824284ab3b347794243809e0cfc00c82550276013c377870d1112200c43f87e70e2e090c2c385811786170c5ec42438e1a090c43f42938c2659342a9951485171c2c0aa425584aa0cfc02742558e16095400c815582aa083212ac019009e04ec37785810b0e1c3443f85e10487217c2e742118b06064200cc019024b161c0274019809e0064385858b041900660278581027604942e385c306360064672412586360064092420faa0a17cc96e80f083fb4d7c67e963083732c642e18b1c82ab4d4c291834d0c3a20dc121826680fb14f4618889c809f04ec0278155154e2fe451d807d165a09542b8407d8276013c0aa8a3b0e2621fc3f3857100fa306c2e381410b2a0a2c607836b068a06dc05f833520fe08440e4407d809e055449d870b00fa013c0aa8aa7215a30ca0aac04f02761bbc386887f0fce07f45088155041e287a0aac04f03fa28fc508813b0dde1c3443e87f110fe1f9c0aa857114a204ec377870d1112200c43f87e70e2e171c5264155918a04ec2b8956b2a3a06e40aa824d027e0e8c53182351a9e11143f982bd085507f60fe813b0dde1c3443f87e7009e15c4952829305663fac574429383fa1b2a127cb051fd62dc20fec04f0ae207f409d86ef0e1a2224401887f0fce013c38587172ad64a94126824f2a0a263c03e8d0b0b8a334a127c13b0dde1c3443f87e703fa4a94027824f1a260554574424f82761bbc386887f0fce2224401871710fa1fc443289a3049e06e40aa83a51ab1093e57e85c515b907f609d86ef0e1a21fc3f3804f157607f459c820f9fd615c20fec04f12aa04ec377870d10fe1f9c38581fd18fe01f42b892a518c107f60278abb02761bbc386887f0fce15c40aac25b2ad5013e02781550276280c0fe8a192c9e32c451c41fd809e055450188b30e1604ec0fe8a39131e083a0fec1fd144105560aa804f049d09563898889100622143e48254849f04ec658824e84ab0c6494b8257055e05e4629424f849e1c4c43f88851112213c3f387c910060954588951516562e1c18c9297069205e41574255954629b49ba8a7e849f2a5c5be81fd17ed05560aa804f0e16263c8fe820f80fa083a121d2e30419083e2ab820d0a464b8a0aac04f0276083c0aa8243052e199c1e042438e2621fc42f884f0c2607f44de95571702093420b85c70a9d055609d804f02aa083c389887f10be21944d1824310ca04ec5c28b87171a1bac2e785c516fd090e8568c371856116c2e2876307461004606420f8e2621fc42f884f1546184c4de9557049a105c1d58a9b108e17142e38a991542163c54e4155809e24ac385838d0276083c5fb807d16fa2fd4389814110fe1b0c9cc824d02aa0832107ca9716fa07f6309825b137906e6377956b0a4e0a643ec417b8126562441a94f0812346e405e404f809e1b94a27804f0dca02441684161829e052445c4155abfa0b0c0aa8a8f052502468fe804f0e160244385813b071a013c8fe807d0586) (ReplayFast.packedGroup 6 0xe9a2f4d3a108be44cc32390d886e329ec2f4928106e22c822f4cb0725022dca19bc337074a51e22a8c13b200d153e1cd85510179147613282630071144e1c286fd071d001600280808a2314442898f4905423be2289c2ab053e43b2288d11d1e320a8c86941398dc246ec09c88cc89b303f4043449fa88618dc30d9471093d0d5e186924101960d5c2f7444580da02742759258886b32cc1008c48875307340e4812d23a90d4e26c84351732095c59b433d827610b40dac707134606d419e8445036e01f219ec33d1ff90d1636083a8867b1b9c216814f0292156411bc4a50a2506d637382370a7a54b4a879347003206d445d84af164d06d611b950f2a5a006429e9347102e17a40da861c846f08dc36d860f06a60cf42f4855d082e18ba19ed5170fdd08de312853b046e149419e8b27068a028ca7c921f0a210d169a386e7117610b219ec6e70a7608dc28e84bb28be10b211bc54f0a764d1c312842d0cce1b9c37088bb066a0cf406f8071027e513c389887f109e1f9c1a285712a2a08dc2de84328bef17dc47446678dce1d5a2a7c09f014a136a288c54f26ea42b446544458a2242b42224665847608cc3a39423212a3fd232dd58527aa1ada328cc1d0b8630ba326c6d3073d03e607c88a889c7138c25f8892888311cc22044399b1210e2321d23b245613c446d878e8c43073431081ca8687007c1a1463b9f9a3b640ba90088c67019c0368f228c57436c27890e088770af48ba41618876058431b4137891204dc2b94627a9de31b41cc4573951e00e413285728c43079428b45e38e12178a21fcca50b8e325a11ac43f0469187619e90f28c2b018c01c45cb89ae172c655460b8812137a302c08f11ad137657b84dc8bff2bfc2e18aea8bef096c12c8b148bdb17b457185bf15dd17b62de8ae08bcb02dc08e4237846e29dc12c8b1a8a7314e42f245e78ac64e722f2c9ff04b6285a2f1c33d1905175e0b681eb18be516225cd56f097116e60a786730ab916be6a485c519e908869a382208b472f7c2e18bc88b07318c2e18c788a9f245c2de89128a730974a9241278236049a289c33904211366312853888db4e9c26d401d803a00c42268c8e88b703ac07686ac88630ecc765442d8482006220ec44d052e586a1fac0bb20f50d4605f947306a207221e1d6292651090609d8240870705742184351825a2d42120c24106a20e0c1e183e907ce5534a30871b072a08ec14393fa87870e0c10d83510e160e2c0ab43bd860e1cda1c1c24106a202fc0e4832d22a60e54aa643538e9247821a8c2330446090429285d7016a02fc8a983a720850c1e01b90aa84ef4d0c8f8800684eb33fc0b7834107350906312824104be0d6a120d52d0e921c2c1c1832d041e179412683a304ea090420e42758dd61c3c8c9913910fe21f427a884f0fce1fc4a8a83070ae2116c19b87d925fa57e48cc863306a60d4413b8275009a048430a869b10d21d544d285c713210e0e312835b84d2083a18ec32d0a460c72169c03105a50d3e06f88fa85f30bec236426f88ea09ba112c10512e101aea32806a841f083c112895b1d860e0ca804225841e1cfc3858225065a4a7c19585e507861a9c4c3422584661b14107418f877247fc39f87010f7207fc0c782f90a260e2c11283f6841f04eca96820e8483136412d8241232e33e2120c25b232e171c68f420f841e2e0c1fa820f09b2090438582230f8e0d3c79d9153072a10b2107c241041e1d242dc952d19990d3e111832d19963cec8a9933907160d6c1a7431da0861a44378430795ba171c574420f8f8e0cb418e892d07460c1c1de9139041e17242908bfa863b088c38587c722a63cec1ca842d0715090618e854f0482160c0149375215a29f22c1c241177a160c2e28be08b07090418e854f134600a420e858326ea2d322c1c41d00524dd42f3441d9796171c5de42418a9e0c7401486eb083a160c3f6824114e64304307965684830fd401487ed0482171453c424180521c3c43f884f04b60904319813f082e3ff22c1c41d063a153c2f685830b5e168a2c1c54f063a10742f680290e1e21fc42785e30b062a122f1c0290e1e21fc42785f70b1e178c54145f78bda16be01485ae8bdb2c5c2f685c5163917b658b80290e1e21fc427858f162a178e4238570883b153c18e802907c6178c3f6861d0839178e3058029083a16be387887f109e160e2d785708a9f0c741f1952d28b6178a18ec13b2a5a0c7226cc97515d90c761f1831d083a17fa18ec3e309b20c741f189a3083a2bb453e8b0915be2aac54a84230bda547caf0441d8e1e21fc427841d0a9e1fb45438a85296615c22a7ca730b8e29d220ecad90b8e2b9218ec9a3063a0f8c2a785f7083a54f42c1842326ea2ef22fbcb4d0bcf171c5ad454f97ce30dc2a78b748b074dd45e5441d90a6221438693751fd90c764d183e30e1e21fc4278605083a1fb4a9e8583063a53145d9431d8bce0c7220ec70f10fe1f9c2fb85c7083a3fac5e146058c0a1876856860b9632171c58b460596a6171c5a345a38b462a2a2ffca7d16124dd454a45f797723fac60645ed94fa2c24ab98a948bcb0fdca8383f28b7306dca16871b0b921b4ca2691388b2b2d0c44744d9877642b418d44679c16386c14d8d7e87c757f42338cb10b2a0f8c38586390dba1b6ca8288730dca06cc3c286d509b1))))) (q (q (q (ReplayFast.packedGroup 6 0x41f402f90df021e03cc18d80671056209c935800d000602021a4c10f00be437c079851a81a7017c86f90e109ce043c07980970ada405c03481e101a50d06779803d00ce434404b805f21be139c08780f30982173c28a82c7104e4334479807b20ce0e5486b40d39096034c413859d0a2a12f42608340821f11c402f90df01ba384c08790e3090a11fc77990d90226042408884050aca43447c7907d08de15b42b090e10bf2075c80b806906920bb417782e921ae4394866839127bd0d2602f90df09ce025c0798fcb01a612f4260859d0683469486e410f80be03e686f90db08f2438a02fc11b021e04548688f8f1de603e402f87eb10cd0ade86c825f8906438a124cef321b606e623e90e280bf1dac3bb805f21ca0454779810f1f1e00f408d90d101e602a498d854321520b0c08cd425219903e608a8ef300ce043c7c7803d012e046483e811b21a2036406a8e1302e211840bc81b31faa04ac2b6856921b618ac87081d704be06e43b4926b245610f407c93a108b2435c86690d907f6179c12480610071097e08a8ef3023241f4230817102f23f542b6812b118255120dcc0f30fd6020a02fc1151de6043c7c7803d023203cc0dc805f21c20adcaa2825f01020c962b4846084bf0adc86d84f300be438408d90d105de04547798067021e3e3c04b811920fa03cc3b4825f1096074483342b780be086e2b290e080bf06e408d90d105de1a4408a8ef300ce043c7c7803d012e046483e80f309ea075c7eb87811096495c93587770f5e0adcaa2832508c6017c7ea93831f75017e08c907d03ae043c7c78097022a3bcc27a80f30236434417781b921b2019c7eb926b0d22495c15b9545064a086c06a8e1300be15b480b85610ad63aac8dd811f0072103486e93f70586481a192c11502320c6e2b68460856f3bcc3e584610ada17a486d42b18586508a12fc76b0eee1da408d90d1022a3bcc033810f1f1e025c08c907d04be10f486b8543051f0e54866425f89e613bc86d89e521b9086e04b8ef300ce1e043bb90d1263642a20dcc11920fa06e410bc1d703a643842b49016837306e486d84f30236434417781151de6019c0878f8f007a025c08c907d01e603647eb926b042e118c03f817108c206cc7ea816b1181085e08a8ef302361fac86841fd90f23f520dcc11b21a20bbc08a8ef3021e3e3c01e8097023241f407980dd01aa384c2458405238a15942b6856121c2405c23084f503ae118c7558b55023e46ec30a41b3a0fa3bcc230817926ba3f5209bcdb90e3501c603880e7858608ca038c2170436309c03880e7037204dc0d981fc843706e4038825f036e26ac07381b900e224bc10f943d04360c9415d954c843705742cc8b608373085c10d80710a4e06e48568555051d085e843807081cf01c44f98ceb199a516c120855707760f8c1269409063501c64f9823301ce01c46758ccd042e255cac78b8307464fb489c421780e227cc00c8cea80e327cc11980e7056e0d042e18217184e160c0388c1d0b4606dc4dc82b11a39085e4f98233056e02fc0aa80e72a4e0d14126946102be06cc23684ad042e17ca1a0c9f304660adc038842d0ca2160c61382b701ce06dc4dc85a31a9a0ac6497813f29fa07eca8e824d0fce51843ff929880e327cc11982b700e20ac42c1407193e608cc15b80e700e106ce1e190ad0bd901c619c84a506820aec15e83492be24064374815f03661024038946086930d0405f8345049a5184197815f08da02f42a78d3f0a0218c21a0d21f073e09340db86c107850ade0aa80e70bc2423c1a0815503fa06dc4ab958f125e0adc1d181fb10f50d060aa8019211d039e09d8ceb02aa423c09d858301ce0ac62d18ceb184e06dc4dc958f125e04fc1d181fb07b61ffc3f3834904b617fa073c13b184e33ac2c180250ca206dc4dc892f027e07ec2d1951d0fce1ffc1ed83df07460c444e180e728c21b7c36986d9068212bc39b4263a2ca064211ac0292271086e5ac85c316d908661318265096d01c61fa8070842705d42a9415593e6055209bd29f151e12242b981370426007c11a863d28521fcc1f48350842712242b9821328e604b449742138912099454786e520061fca09bc21b026d055e10985af042608cc0ab8d4913e202fc10c8d190b7a34dc0db853d098652d41cf82bd0441086610985c31a91084e3a3862f02ae321410982b1134634641d98d5d074a30ec19c82810a0608642908b60876754bc109c2b10426268c68c874713e221341d983b9285a16fc69b43b98a120a021d9c72d0dd216ea109c21307660832109c3b31986513c373815f1ca623c422382131c950ece3258f448563192c4d187470d7a149468c82198b8e33d20abc15707720ac44cd898709fa31a20abc2b10432055c1c582b10436454a1c0c2bb05c10b3e0b0820c856308cc3a5862e84331c24a3b82b106720ecc3a48b0b29de10c41bf8beb0c6e08648a983f716ee0c442a082cf04921f5cb2b87e91a3229a41a4421987960ce41d9916b28ee53bc62883eb2a821c2410c8b0b0e92480c68c8a690c8e52849b283808c8f06fc17246378e92096ca148d528c5f50a405a8d52833704440cd44b38b62455a1ffc0450246026403684f305de4c1c3c087a90eee06ac055859d097a12ca15ac3ff098a0ad4a9080aa8c3b03b43c843a7916e0e9a30dc549013e) (q (ReplayFast.packedGroup 6 0x4247c7804900be437c26585f1101a1ddc0fe434f8ad2035486c805f21be159486d80dd01b2036c23085dd1f1e132c1e140d580be437c06a84e50693159486d4289872e4332097cef3021e1f2c26c8f8f021a218a06ac00300be437c06a85650ad2436c80b812f06923bcc7ec91bf05110d2609790db0006043c07981130222434483e81d300220ba418dc391219904be0b8939302e2000c77981751faa04bc4604289a6b60e4c83340d5a1ae035406e80db063641f432490d105da0a247c781111de600f403380970006043c07985650ad2436c80b81df00221e248628175102a2d547ea9063047a04bc46690dc8637435c08780f303aa0c6c779811321a20bb42b2856921b6405c008817127250c6e02f828121bd0a2602f90df0212042c779907d0503159418d90da83fb04247c780f30155000e001828121b60d247c7828903fa436402f81130d7601b402f90df09ca132c1b790d7021e03cc1a7891b0bea0e7e1dd851486df044483e811321a2025c087805f21be03cc17681d50efd0d3e02f90df09961394036810f0b3a0d3c83385b1114e43721a7c04900be437c265811120fa044c868925b05da0e9c86b41fd8512044483e811321a20d247c7805f21be0a0486d800301e6037402b849b069e12f426090dd080e12cc22490670ab607447ea83ff03fa43921a7c289022643441a48f8f00be437c14090db09ca043c079834f215208547c4434f8512000c08780dd01b20354709849b00ae159c2b4855f1826102c3cb86e10c6a06c49cf844b0b2615ec5ff834e85130d247c7805f21be0a0486d84e50006037406d80d51de60dbc83e864921a20e7c14443c380be437c0798441077720ac92b85f0877349ac1d9439f897a000c1a48f8f00be437c26090dd0996464486c436f9de6017c18d90de86a3419c91290dc8693017c86f80030502436c0848ef3021641f418dc5690822405a182d22b0be10a062b2800380be437c06e80d901b6438427380030bf241f408885dd022e3bcc7c790d105020a26087805f21be03cca4d83b28503000c01190db01b2036c06e805f21be43842fc907d0bba3e3c25e84c128864372011c0d901b6037402f90df21c217e483e85dd1f1e0a0486e828901b2036c06e805f21be17e483e85dd1f1e045c868802301b2036c06e805f21be17e483e85dd1f1e044477984e7021e03cc10a886a8503017c86f85f920fa045c86880d901b603742ee8f8f02223bcc08782810dee058a140c0db00470b0c16582c72152508c866400380be437c87084e7021e000c86d80231f1e0a0483e8111022e3bcc868803d016e437426083410b9e0c4c7f440b782223bcc01e811721a202dc02f90df09ce043c07982890a2a3fa44148b550eee21ac16182c702310a2602f90df01ba12f426589d121b10a0604b806d00be437c0878225016e017c86f84e7021e04c4779811321a20ba48668349105620a492b87770502418c86e428180be437c07980db03fa3e248549423058602ba0fec4bd0996267420390d88263075c02f90df09ce043c07980dd026220ac41f8515097a130426590dd21b2103cabe413180ee07ec087805f21be495c93587cb02e211840bc8fd5025617c4083c8c121b102de87280b721a2045c83e806d021e017c86f8107111e20ac4138131107a1a641444131821e495c63d4107a0fa025c02f90df021e089205bc09700da017c86f84e7021e03cc06e80d91c260c441778107044a20ac414882720fa49ac3bb884b00f623cc088813103c2435c8338ef30682405c01e87cb21ba04cc0558171097a132c0b790d906de1ca48dd88cc8047000c86d90e10046438486e8403021641f40eb810d21a201b402f90df09ce043c07980b7219a106445440b7a1ba0434084805f21be036c05b8131030b0b6ca1141319de62d540c290a8816f100c02f90df09ce043cae54023821a434402f90df09ce043c07980230ed21dcc915882f016e145408383fb097a2674872402380be437c273810f01e6008c28d40b7821e017c86f84e708b1008e085907d00da017c86f84e7021e20ac413925700463a3c0064023821a43440848ef300be437c06e8e1305da0bbc86b90e5016e12d448c83fb004621b4395863f050102de08690d105d2433417790e502123bcc02f80b721bd000e02f90df21c2139c00181fd21ba10340988f8f0212043477990d105de0ba41a490e5219a20ac4ce926b016f02dc269942521b22d541824131a1c2017c86f84e702621df441783488263438400181fd21ba103406a831b1de6044c08890d120fa0bbc17490e5219a267425e91cd1f1221e48548fd5026208ec232431b83fa437402f90df09ce0d44868811706350d46206810f05de0d24872882b133a49ac25e87c1062621aa18dc1fd21ba033402f90df09ce043c079831b0ed21dcc41e882f08350c6e03b810f063507f602f90df09ce043c1a8882b105249ac3bb81fd21a2043408b81131f1e3bcc18dc31b0f9507f6087805f21be384c17682ef05d2435c87290cd073e3e3c2608f89215208ec68190d900c60ecc7798111077207f483e43b981ba0354202848f007211bc8e2864f16890ece3f587c0873f433402f90df02123bcc871869d21520b6c8e94351821e017c86f80f30a2a13047c7810d1a624342001c05f21be438427380d31f1e042408583491de6) (ReplayFast.packedGroup 6 0x17c779829902ea00fc80b81e7015e08a405b80cd83ba15a487040b79de60264709900327ae435c86882ed10c637a2057c00320fa384c9b4405fa472003202cd0db20c6117c86e8271055d00b6006817126720034001907d005a070c7ea402d9de605d4069400d82e2384c00690d9005a405c02f80ed016e3bcc0ba8fd50ab60164202848d052e47142378619168a230202ccf8f000641f402f81eb21c200b480b81e921ae016403480fb012e384c87193b9015d02de00690d902e2000457340afa1ca0abc17c405f80b2000c83e81711c26143c02c800320fa0fc4709871a805b15b47c7800320fa079c0b8805f26ba3f54022805902de007c286800121b600b486e943508e2023414c402d800641f40f38171000209d40f3816f005a0c041f385fb1f261054380873d0705017e02c800320fa05c470980731f1e003486c805900be3f5402285e3000641f40f3817106f60cec2b690e3004a000486d8479286a43743ef88cd00ae235c7798fb9055e0c0c281931080bf003486c817100a901660008171001a4364573850d00be405c02c80ad8ada0a6202ccf8f000205c400690d915ce3bcc01e90d100b242a45aa931b253634f202ccf8f000205c400690d915ce3bcc01e90d101f6018c1d9876b0eee150c02c80a880bf3e3c0008171001a43645738ef3007a434407d81751faa01848718863090a34f43b587772636150c05490a900b3433416192aa80ab04ac460404981f60854055400d82e2000400684710902024c779400d9f1e000c83e81711c260034024807323fd0126001907d0046132c07d82151a0500360068ef321a23e3c1dc84cb0ef220ac4358f890fee0b0c16390a902324392023c56d21b500367c7804700aa42a48718629001a012424a90da801b05c40064049899601241fe8427060a201a023c171008d008e27484e721ca2094870400382e200040018ef30046405c0b992d11fa9011e000922c8047438c0b880031de6008c8f190de804715b49c9856921b643648708475099a17c2009d3391f1d00360008092800707ec03b84610ada000c03b81fb08c2008c1e9802300ee07ec192862b21b6000c0bc8fd508c204ac07e81710002384c0d987090ac62f6c0068f8f013e016445c947f118215f486c954500864e8440a877301060ef4302400da0ce18ac86d90e103ae03f401e812b0132019c00088c1001a43649d082b5101a495c00990dc804701dc0fd83250c5643840eb81791faa118407e817103823e3c86d812b007a008c86e88c1001a436483184c52b91008e04b81ed0256019c00088c1001a43649d0880d24ae004e3bb92591a060b9c46a90de80070ce4001400d8256230403b856d2a89000e0018f8f00ee07ec19281791faa118409580fd02e233fc0839067007a438415a80bd21b9000e03b81fb064a43840eb81791faa118409580fd00ce000c0f981ed20ce15b431590db0132435c02c809f1c260034123803907f6004c22c925724b20bb417d90d127724392009c0011c2611c414c954509aa1872006d0db0132433417987531b4649fc00a801324ae1f4479e845905860a645fe9544800705c419c81b2800300047c7810d21a20354870802320fa017c86f85f909ce043c00189770f6d000e0008f8f025e0434868810901aa4384011907d03ae017c86f85f9000603cc06c8209040e0f5c0b890d706d206ca000c0d521c2008c83e81d700be437c2fc84e7021e03cc04b80ad0a2a20a4413882d0eee1ed41048207015605c40008047007a00348548ef3263e434418a80ae815b017c86f84cb21b2033402f90df01ba12f4260957d21b9008e06a90e101ba036406d85dd022e3e3c868810b1faa008c3d380ad03fa419c0ee9304815b008c3bc80d901b603742ee8f8f02223bcc01e80cd00be437c07993e502c602b486c90dd097a55f2011c10b1faa036406d80dd0bba3e3c0888ef301aa4384087925724d61f2c0ba90170ada436c0119063016d042e088811701aa43840de906703ba218c00180d901b603742ee8f8f012e0444779803d022e434402f90df01aa4384273810f05660bb4174831b21ad03362ce805f21be035487084e7021e03cc0858f8f026241f408881171de64344066802321b60d042b690170626489c1a79066862700f403380970f4e1ea4935877b260e1f0418980a8869f045c86881111de6043c0fe81bd10ee05d47ea434181aa008c86d90e103c2034e2b69016819b04c483e81170222042c7c780d521c20d3c06680d30682436c05bc0b721b90d3e079805f21be043c06a90e109ce174c418882d0a3504c60858f8f00be437c06a90e109ce000c08780f301b207ec2fc81d70262435c1a7901706de43642e9883f108a491c3db8e99040e3f54144846086df132cb2f8d028263035487081d700be437c2fc81fb02163e3c079836f040e08241eb90d102263bcc230856d0262436a1b7c0d521c2017c86f810f0b29042e02f90df01aa4384273800301e60364086810b21a241f42fc81d7025e0d3c86b83d704121ebc41e85d2869f04d40eb836902de174c0b888450f6e081a097c05f21be0354870810b20fa17e408480f3202e11841f287b324d604ba144c49b032e20d20fec0030dba1b6436f8e13058e0a2206ac05f21be035486c834f03fa3bcca188769245617c41a4434f869e07f61a480d521b2))) (q (ReplayFast.packedGroup 6 0x2be0058fd509a202ec7c787790eee025c07b924701b6419c057856d01a9036e001935b202e062c8f140af80163f54057856901ab3a6480b40afa1b601b40058fd500060004870862b03ae1e0446182e7202e07b446a405389ee000470980531de612743c8405381aa436c07e80db0ed21dbc91587b50006000406e90d921c606b487286b3042e02bc86888d52602014a06ec4f7000600042038497096614c487085f51b91036e07e800b1faa00fc86d80030372020206ac1fb0016071a05dc00b1faa12f426888791f1d02be0018303061e434498090d6815342cc80b40938b5255ea045c4bd0982112402e8f8e810f12540ce809280bf50c496684e280a707bc86b400b9c26513c005402d81ea000c3e580530ede249c87040278f9603d49de400ba1c6009c0168f8f010e436400584710006124486d83fd04c23bcc3e588770ed20b0c915948321ca1acc05490d0805b009c016808721b2002c709931503860704161907d0e364e9c83381d121c61abc868809921ca040c17788ed04de0352016c08721b20004016808b1de6010c86e800b08e2000c02f8f8f0f9603d426293bc80bf00b40c0856921c24374013800b0922436c27590e30002022c779808721b2000c0e181c120fa419c2db80fd0b524fd450582af0d66218a016d01721ba009c0058471000609842488ef321b600b48318f8f102246fc0e0805e810f002c24b802680d748ac91d8459002a49a2029c105000600f43e5876b0ede1ddc3da80ab294a1cc425e8350804f002c2c580268013438c2298ef30006495c93587cb0102021c7c7800910c6235c43682af060601aa013d0df0002014c0138003015e4364a18876f0f6a41f40828f3f1f1e070483381d1040e17e414090e0815f41f40578055202d02be005848d21b6126c2088ef280a7437c005847100a6436424d848d21be3bcc08090db0006070c0de8f8f20ce00f43e587690ed61e8c3bb80ab294a12f486e88c100aa047c80b81d90c8606ac90c90e080a7014c96d8ef280a7000c0e180528017574c00540539e7e3e3a006d2c121c5002e00690d90016000c709859b2356065c0c0907d1de6405c07e8043017602043b48773247620bc9ad805320ce437c0e093a71f1e434405788768177002c2cd81971de6003415b40538502223c870400d80a6436c005800105123bcc00684470176064c2c6818120fa405c20890df0a621ee40c840bb801602ec5a8400d80a6436c779800d21be3bcc00184d51f1e133c86e81b90059003602990db000611ec006907d0502104487090170bf20604521400d8006014c86d810108f6139406d88150019036e25e805321b6002c001906308b2437400489dd01024ef47c740bb8256405c096906700064d6c3ca87770016475c25e834300a6436c05d859b2356065c83e8ef301fa104486f84d522f63e3a05dc0030002384c2c686fb187e2d14779863521c6235c23e8a0480a7002c030933f080a0554224400b8afa002a013d2d11de5002e00590df0176160400590df0ab64364029854d000600045218c3f1de6010ca1887690ed648ec4048027084a10a486d80150c4a06c42b28a490ada43842e69269202d014e00084730902436c0298ef28177156c26490d88017000c000800b0ab602ec2be938d0a622f348708c1f04c255142c087b90799036683190da81ab436c2498ef28177002c00084f70afa14c205bc2cb0aa5017e9ad9066801b1dcc3e581c31f1d002e25e800b03260032016c40309d6572c3e5400da0fa1534130855b1de6436412f80fd0086000c04087690ed648ec4048027084a436c00a856d02b2405a005c57d0ab616ac77980031c2643649d390e310c6120c502400380be000c83e800d21be18240168ef302e2438c005848308fa436486d856d202e05d47ea855b13e6166a005c05f000641f400690df0c12002c7c7802d1de600f407a8e13016e02ec3a284bd01561de493583b3019b4e9c86840bba1ca438c012800b1f1e00b477980f500ce025c00690df000641f40b88e130cc20abc565886300e6435c17c90e10a7e0ca42cc40b780163e3c0168ef3007a03d400690df000641f435984fd21a24b2c1d984bd2779017e0058f8f005a3bcc01e800d21be000c83e800108e2124424b90e3004a147c02f86b300f2434443190d705da2d2c057c2c301530b1c16590cd0cca42a202fc00d21be148c86c90db21c611c40058f8f005a3bcc01e80f521ca06b440688150eee1dcc05580a90f821314161889b21ba127c1359470805b003486f817123c5002e00690df000641f401680bb001646d4779400b801a437c01684d121ba12f4001907d037e419c0e18fd50246384c0ba901703ea03342b4900327ae438486b90d109da16a417680ff001500b6057800320fa070c7ea800d21be0004709802d1de600fc3a290db00be14c427b84fd274e437487290e321a219043af405f800641f40e18fd5005a3bcc0ba9017001a437c0fa856921c21d140f3809f21c6017c0fc83e707e2080c8728735055e3fcc86b88d725fd017e00690df000641f40e18fd5005a3bcc3a290db092e43641fe90e308e205d480b85690c5606fc83380cd03ce00fc04c8123013e434443180ff08a24314a0282e710ae0aba016c00d21be05c4451400d805a436c272800d0a1a000c83e81710002070c0df8fd520ce) (q (ReplayFast.packedGroup 6 0x2c7ea801121b2013400290dd0006003480b80151de615b486d954500ad00560069017002a434401390cd05ea1acc8724027801a405c00a90d105ce004486c800521ba002c7ea80a30d66439417d90d703e621c486d88a51f1e13148718879281606b200ac00105da0ba417790d7219a43940519334801b001486e801121b2002c7ea80071d32003477980db1f1e3b340058fd50242001486e84ed000611c4249801521b500368df876f018a004486c80030019004600381d703f6002c7ea8003002211c4013901702423a643ca9247237e1e343d9876f008e03141f282050bea468477981a3007e01fc0a283170a9a43442cd86b52a75011e0038027202e002c7ea8121002211c400290dd09da075c04e800324463aac07e90d1038a3bca013c01123423bcc871847d008d004600890670142009c0f6804916923bca024c00521ba001c0058fd500060004033803f01fa02043b4922b07120b9c07884f901b1009e0058fd50006405c0138ef3007e03f404088830ed1009e24b800521ba467406e8f8f09aa16042c6820d07610046003800521ba002c7ea85a90742414c77987a7233a491c0c580d4800f43842b28011000e009c02280490531014e446843d0fb9009e00390e10aca436c01390d908ea438a024cecd1f1d009e87084fb002217f40008531000e001486e856521b613547c780272726062c06e402783723bca003c00721c1004e07b80fd04aa3e3a003c56521b6001486e800b000e3f52008c56521b6001486e800b1faa11c4003c56920c601e480b4005800a004c10d400580223e3c002907d00163f54022800721b201340018053097a02bc7799545004d004e002907d03ae00447c7800b1faa011427b80f700060004248856d005a405c3ca8f8b0eee17d405d85308023004c26890df000a41f400890e10bf2139c08284bd00924c9a008c349001600140e3806b00b2004c26890df000e436423984e5000a41f408280a5000600040f880f105ce15a480b81d3002101ae00984d121be001c86c847309ca001483e8105097a43842fc839e80b3004c26890df000a41f408280030a020162009c01321be001483e800721b2002c7ea806b0aca15a486d901709ca11cc9d08079a3823a62035c00520fa004c86f81050006016687081d70bf2081c02487ae8027001483e80011c26014c248806a800b002c7ea800721b201340018e13000a3e3c00984f709a21d142cb90db08e212740368ef321c6016417395ff21ca3fcc15781ad09e624749fa80c31de6000c92b881524b21dcc07f808521a2080c44d4059802613dc0028f8f09a2165c238874521b6001c86c80a500163f54001800102ba212498890e10c56419c80b81230029004e00990de804703ac86f8ef30202019c000805921ae077c62280230cf2368c8664059861e17ec35d4013800e436400180490ed250c4779819d0025012600390d9245648ec2f8804921b5004e0098005800a01e402240059de603d4053800b000e43640018e13008a016486d954507fa00143b4922b21c61174aff82ae80b301140058fd5000e436402687450aca12f48708059015501e60ce91e2802b1e3c3ce88152741001e00380151f1d01ae27f879080af515404040498aca00b48704045a1be03ec0058fd5008a01ac02b90db009243648d69393002a41f40c590dd202e130474c93fd01550126272804880af03ec0058fd5008a000c24a85650ada438480b802d02421e543bb878d1a0602ac0a290d9097a153402b93868093132c239804880d7437c0058fd5008a000c7798f3f21b201ac01384c1002a4372035d0df00063bcc79f90d901f60a64056856521ba4384a5280598ef2491c016c00b1faa000c2b680a8800f134ca2184d3000e277413b857f0419001e86d805d09a60004a72840700163f5400184710936125c2be8ef321be438c227803f0202139454780810012001c3b4882b023e48ac0858059202e15a44f74015880e02940018001012e01ac238848d0936125c86d8ef30c66437c87181010f9613940048769105648ac22c845f002a0abc0858503202e15a4870802d20fa01e4988406b880e002c7ea800300d602b42b2856d21c2405c0f088c30f2a46fc3bb876f0f963bcc02b91ad272641f42c08e9f10f101ae03590df09ee133c029859720f901ae03d8ef300d616049c9407b81f603cc86d84e500163f54022840700063f6404087a90ed21dac3b9922b0eee20bc22c80150216405c2b490e1005a41f403d906703ba55ec055859d097a3a2a016c5f9005901ee20390db01e603ec001800b1faa01140408773105e13943b4922b08b20054085901703da15a4870806d012e0294000810d0a0603c403cc07905ce01ec86b410da1b61394001800b1faa011407d80810ed248ac22f82af21c5042e0018fd9237e13949ad878f20ce438497284b280d727747c780f3080e436c272800100ae023422484bd00163f5400191ad031641f480b887903a601ac3ba40f3880e14340058fd508e20a6402b86d7235a4e4c2c084491f1e41f40c584bd10f2069c80b40ad8aca4384079944308e213fc00084bd099e134c86f8f8f01f6139c0839017029a02b2083c09700163f5400180010242078491188c305ce1e5400d877710f241f2079c565080e13fca6740dda02e036e0058fd51d321e543bb84c710f1) (ReplayFast.packedGroup 6 0x28dc349801080471bb40118015144e108c4328a28802728d43758013142d01a639c81cf0031017e02f84ed09ea45b202fd16909de45da026ccdf0c71012e84f83d722a901260258747009208ca025c0490096013202ccb1114fe29b412e8aa280af22545848b7504ae2f9a02ac18100a901461b88dfc801714e4005404d836e1934168404b809a0124025871b0da632b415f80bd1a7e1f92025c5b1017901260258049009b1c6c36887a080931c64025873b0e8e26ac05f8048809750fc25685b1014a055405f892f03d617cca308287256101260dd84db08da0e04204404785c20e540e44045ab120ea2016d013054a40c2013c2bb076a0e72011c5710276593200dc417002a28dc5168ffd0afe28d409d870f10fe217c0e0801b0942558419e8a3080374c8c2de8a2a802b006c458801506e61cec35f83550811006e00a88b100361bfc0118a3114421cec500838b04f6000418583f28047006c00c8a348037005439d86bf23b614a445881ff0709005600d9511002a28d200dc01b003228d4aec801b916209e200ac8b10dfe28c437680290e1a21fc4448803002a0cc4a808ec3078e1a9a00aca230ae20c4439d83d90746596434886b3043a50a451740138ae20fbc5004003803215c400195fd145e04ec385838f2172184c45886ff146e1c3c43f885f10fa463400886910dd659345008251115a004c1d191390b9208fc8a088c7072a41b414284390a6604a43ae4013867222c437f8a370e0e44a41bb871f0ad2451a008c4430d1a0e8c2e840038ae222c41268003145e184c2a886ff146d000e385813b071e391c00c870711621864aa786ff00c628dc387887d231a000c348844307463b2c19c823906d5000eaa780630c320a34383806f0cba197c13384050006151c28e400d9a0a346c33c400b943a28bc12b8a0e801305ec1d487610112006a003d36d0f81001668681fe800722ecaba4001800211c40068ef30012001486e80030922123486f90d9020250c43b9882f136500060068ef30002436412f800721c2000486c800b1faa003477980090006384c01691bf0ede50c4610801121bd001e2b28008800300347798009000e41f400290dd00163f540008e130026437c27c8015202e008c7c780f50aca1d1487084bd09da078401681070f2a419c3d280928047135402440158ada0022009c00901a6000c0068ef321c612140058fd5007e04040408769247649ac286802500121014003907d0002230c9ad81e120ce43842828c590046006a006c009000e41f400080868013001c83e8009001a004c0c191e28027436c77981b900163f54006800521ba436c0018e1320c620543b98c21002303fc066400d81f2001c83e80451f1e437c004801102020032008c00521ba436c83188150ee6001c83e80451f1e00240058fd500063084006d2771de5002686d800521ba405c004801300221e5440e87e120c611c40068001261242a400a85a520cd0056036800521ba02740058fd50242100c025875100163f54025878d0eee001c83e8003037e050c7c782530161004600290dd21b6405c004801320c611c420184eb001a002c7ea812100da027400180010f1e4d6ca1990e120ce435c98490a900960044253881f0eaa08bc1474011800202842a480050021004e0058fd50242001486e840309d6000c000880d102220748df84a70f1e4d6ca1990e120ce435c050854900230e54aa1400da02e436c00290dd00163f540018ef3007e092400990628013002c7ea9017000a437486d84eb0006002486f800d21b213147c780111de6551402693a10027204440a91bf0ee620044614011800e41f402891b4801b405c00490df097a001c83e84970b2e13f44f9866121c608340744009897a001486e800720fa000426084bf1f1e4364a7281bf20ce002408091ad1de500260ec800b1faa048486d800720fa001486e80090f2a491c3d2844503560b9c2d490e103d6177428490e505de0bd486882d9219900260ec800b1faa000c461400780163f54001800703ae003486f81050bf2081c3d992470012004c0544009800e003486f85f9020a01147c7801121b2000400a84bd00ba0304004809f03f6001486e800b1faa1014045844b0a9a50a40e38027202e24dc01f8254804f04cc37c813d0a3a10ea00ac00d000e437c2fc8105000a437427681d7000614645a182068027002400680451f1e436c009829903165622009c00521ba100c92b800d086e437a008c009001a01147c7800721be17e400290dd0006017c12a4009800e003486f85f9000a4374001800921b6004486c805f092a3bca008c009091a436a004c4710022002486c4011800a43742018007001a437c2fc810509da12fc28a882b24ae10da004c471001a001c86f85f9020a075c001849b00123a0a006c00703ae001486e800b1faa000c00890d9009a00340098471093a124477990db01fa020493584448027004486c8007000a43740058fd500263e3c26288790ef21ddc9238047005a436a009c00d0022001c0eb800521ba002c7ea801521b6004c2228057248e009caa24015801a001486e800709da075c04e856d005a405c8df8069002a4c1a02bc00d000e075c00290dd00261bd42224049a89e4e32023c00d000a437400384ed03ae027403680130f01009e45280d4802b03f412a400d818a)))) (q (q (ReplayFast.packedGroup 6 0x6dc0a781490055011e17e955e804f13444f4401b8036161403980270036088c3a583b7076a506419686d3008e0b54059860d0c361e4a039c90713ee249400d807300f7263c4f14073812e026ca10942b1dd1009e492801b0446454c00d892d0622088c3a580950132027404b809b120e23ac12b82cd028e1f4c364833510760e6c1cc89c3035e0bf44df812711ee16b200dc027003626fc2df952d1351009e2c88099013a08cc0db8027043e5114a1e86d31bba34fc280872680bb278ca1089f68073251c4af824b129500c6373859a802b54b429d80310aba00540e580bf00fa15ec4f9801100323042018c581002a14ec2dc81490ab654b44f9857d041a549c015808d0af600e409f88650022006405081c9016600c47698bcd00f500c609f801900ba01cc1c6803102ae19ac057938d010102be1c68226814304fc00c8073011a0e3401c8b3d2596089a046c92f2bde3f3c29f80bc806300c4382881708d60f0203dc07b011a0e341218072811b087c01382d280e7000c6268cc9196e300c19b8bae8073470c04681090391005603981c1029e1604432857d002254b401c832f064e09f461f857f041a268c00c8385027e005446b82d704da08f41d54015802a2af45878aff15260cdc554403980e60704172814f02920284030803924061d042be820d060d021e215863a80e754b429d855d0af6160400880a10afa01cc05880870af6160429d80bf0442188403040878896021c52b862105c901ce2bd857f0032037c0db8c1080c34abc172405d97ca32045328c351a8a0cdc6ad402b80721be49aa40118dce1c24008853b237602c452b826c802316042be853b005615740088061067214ec373805d0196261a02ec061002202c4015853b0f7e01740ed862d09aa266a02ec44b00ba332a008c02b0a7615740308339016214ec373801105ca0174a4394610895004600880610162017419c853b0dce521c05f844a802314ec0158061067227cc37382e31eaa521c38d801120ee02bc4f6838f27260cbc9d3824f000601cca2b816d0ad2142c3dd407386da01cc74a40af8e1219842b680bb11b9021e49c855c80c300ac05883390e1214ec373806101be3d54057862280c300ac29d855d01620ce438486e708423d52015c14f2a0a1c2429d86e700560184902894e80c30184384833906fa3d5446e86e70e2a1c6a015c3391eaa018437380370c3e1c6c01588dd0e120ce4060402b86723d5430f803700550186a8280b106721c2429d86e702d6021c030840b089600e4057d4e1243d021e2bd816b2a0a02c44f983390e1214ec373814f0ada15a406180c51eaa084490180af05c60b94a7086270e9a021c1ca80c8815f02bc7e781c303821e2c074913b010241b48988f2b2282451c8488023008603f420085a902d242b45d340c586721c2437380c5017e12e2062c16b016214ec37382e32cae08dc15e94c28187053c0b580b106721c2429d86e702960b742d9889d29860704a7082e2818300ac05dc71506f902c62be89f30419021e16c81c907ba021c28b40afab1215e404640ad82be067a055c4a91ff61bfc39d94ef0e060ce41e4946f0ad20df2054c0290e25029e6d8871a812708e448f4091826a350a045c57102765452001c9f3000608345238023215a02264f98015802a283c5098089142a1baca24887f109e217c0458a090b8e281c508813b068a0a4c005408b9426022450a944910fe217c42786eb00060054507857d00de19d4360800b1422211c1498a068113022404585eb1da5022e0448a0b0b7a283439e92028113282403885bf011100564c789f3002a31d450a40158e3a01c445580148113092c50540118022194a043c1e90bad0216251859a810311c41b1404f8082013a03dc561068d01be037808100f60f42040c57f158501ee2c2806f95060204126806f15822b3c09d807a810301bc5608acd159e04ec1f181b100462b44375964d05e21b9c2e2944f158d01ee36080230b8a263c5634079931e008a037ca83159e055409d81b115a21c3c43f885f109e008c375937514e20a4c566406b80521c3a011c023193e171c2df807b1921008e26b86e72a5a31240118c01289e01e40bf84351269008e19c8023009232ac4d1806e8047008c64885c10b3e32aa011c06b1892008c8438cbe804701ac624832d0e92135c09d870f2406327ca2286d3010217240118cb3125a2fec1da83b705a9020643e918d09ae47ec2df83a3138632aa03cd44f004632ca035c06b07aa27cc00c8cbe80df16f4659406b80d61b8c037944f196501be2e1857f193d01ae65f806b074601e43a38cb300de32442de807b809232aa03cc06b074601bc64892030e3601c40af88f080df1704ac78caa80d7135c11a85c9004632cc3a389a3193e50b42df8caa80471724a1f85ca803715fc038401582c20642009ce6708ee3972008c0490121000e00180150036263c51685c5144d000e0018011145e27cc0c84003800615f451440038b1228d40018a2f131e004a00dca2f000628d400d857f1451006e5178003146a1614009c5c31459004600189f31469000e38580030e1610b40088a310ae2184c09d8657146e1bac009870f0aa259341968885049a0b94107831d079e289498c801b1451000e51a8011000628c2008c5710c2628d421694d110fe21f442f918d0046) (q (ReplayFast.packedGroup 6 0x53b2034c04d005a13b427884f520ba4154248906500de120c4fe904a809b00b427684f10b9201cc03e806900f640ac2489031205a01bc2419029099e013203dc4e1058601ec49f809981323dfc5fe90450922416c241806e81330b0c16582c7201e5094811407b858601ec04bc0972042509400b900d05963df204bc2c3058e0b147be805b201901ee248840d27aa0b0c00b89fd2886533c05286a50c1621240f7895100f6204a034c4ed09e2172403480bd2269016e02d802680bb05e402e4091a77a4fe2046c40d133a01248e6406980fa01cc01683d509da13c42e481f5012215b4034808c800f120c003408d858647948419099210a0b1c48c84d11f0d01a60c6856d0586479404b8919100a133c26881a50c0e14dc1a5808d21f244547cd8069000e120c88e409787aa4464046830f06ba115ca88838c8123026c2b683d5012e06340fa84ed09e217246f69099210a024404c8bda812307d46f6818d17b602441ac8577071a16242c28d25213a133c03d909281370f5404b84ed09e2026c2b6808d1c662f6c1ac85ee811b0f5c046914e813715b41ea809709da13c404d911907ae453a04dc3d5012e13c42e4808d1c66026c5ed409d824a4c2a04dce33012e063404cc359026a0e342bb8fef08b502361eb808c812f06341ae87cd26ce04d45ed408d8586023400b8fa8811b0b0c16582c721765094880407d80e600b427684f109ce13842e4807d0ada44dc62b8e63223606342b1856f012e1b8409a80950f9a023204bc2c323ca20148828537058e45447d783d7037e426a04ac359026a4cca046d15107ae426a03ec3d52072415c827807d0c9e195482f902f0ac211a403d9047011a40441658f812bfa1a7a046cdcb0586509409c834d13ba2274abf40818506494c1169025284a404203dd3f909061dc4420807a80fb417c6e5902f058623f4a33904708e216242c5856b0ac24fe41c687710052210434186250c524044a12937100b60d32039c02d07aa13b427884e7018e034416186b300e640e482b904f1b96158404088fd28ce10bc82384710b12162c80d8043071a01f4041834b279d020635985610ad6103482f8dcb060601dc31f865908d2406c0378483208e02049178769011a404496391ed2bfa164c043408da37651aa03ec23100f90206141925300fb08b4812828b202101ee31f813b0d0101ce35986b109e2139c2b68e630e3500b61ea84ed09e2139c1618319005a01cc03d86b300fa44dc82790bf22e20a8c72490ea80fb139c03e82a30ada417a03ec56d2022406c32c94e680f701ec817856d223501ee03d902d20561244a3390310cb20a8c80a407b80ee15b48878e330ac60d5c2884073805a13c427a8065206615b488f406589e2139c27a84e11a6a346c03982a300ca41848a290c91c9243d2032c065203e15b48774073a0ca15b48bc406ba0c215b48b9402d80ee13c427384f5049a0aa401691231a6a346c11584e709ea1384032917e805b0aa403582a9049a00b42b6911c80d71acc82f856d22e10136816804d205501a6869902b20d20d84303405d83ae03dc03f876f0f6a081c3b587770b8a21e2026c40d133900ae0268a5900d20174026802b149e149405f8b61095602f2034c5bd14bd017605a8cb114c901360248a4f0057171c2e28a531346297a00dc06b00ba2644039887f0036171c4d2401b909e01a4026806b00ba264400d813b00560f5400c858f12f618440da891c80d301ac02e8991003600ac1ea801901ce240c2e3806880bb013400d813b00b901ae026801b027601ac02ec05d284101ae00d802b07aa006403580e7120601a42df8049137501ae02489bb289e16fc37389a480d300444d2404d80d201344f0898f0092273c2de89ba80d3006c01583d50032013404c833913c21b9409d809507c6263c4e785bd137606dcac7853505a241b41af8218809b006c09d804d00bb4584430404d803600ac1ea801900d22474383809d01360174026898d0d1e183c2e089b50672052c2e3899e809b006c01583d500321c1c09d809d012e026c37286192bfa0a3419c804d0972442c0c28fb4809b1864026954f2bfa1b9400d802b07aa0064383813b012a027404d83390816152c329823b2215017602e8069123a01ac02489b50b7e16f44cf89a3138901ae00d870b04c501a604e809b0c2e1a3a02ec01b00560f54055801880731c2c055818e805701cc015855500721d2400d80950132027404b809b009206dca228d87285a1b4c6ee8dd50a02270c78b806905b60caa01cc87f10be1d2401c9421137616fc90189a480731d244da85bf2406267a015c01b003200ac4c7894d0e8e17d400d8953284221849018881128a01ac2df80388057017403d894d0056243203dc24d07c6006a02ec01b12a604ec02e894d00360064385809504660ce41678155128a0f8c2df826505be251a039c4b100350176a8a9463284100ae12d88d2803727cc015801b0fa6216c4c7805c803727cc03989070056006c4ac8097131e278caa488ea80e700ac04c809700e606dc03d8d87289d01ee4f9801b00e627dc03d885d113200ac12589fb12b2025405c80b301ae17242ed85df1e6a03c449e82bb2c2101ce4f98073137d01ee4f9802b284201ea039c9f30b7e00544d4402b93e6275404a80e7120e01c42e285bd132626fc05f89b9296a) (ReplayFast.packedGroup 6 0x32d2006c00102be001468d800d0d9a1b4c37183e106fa06841c540058dc605940b6838b1179000600680230002001201dc8710a0e208a002c6e302be1b94134897f130a0e3c1b8800b06a6001408b811b1bce00660bb82011b8610cc2b490a2800b1b34369949d06ea0062000c6d30662001437180230dca057c1348329001a1b3436986e7000201040ab802b06e235a46fc8dfd00ce53541f08ddf06fa37fc0bc816b02da0bdc6d4805528fe15a42b695351c02182c7048e0307f2039401d8645031239ba020c15f001a008c00086e504d200a4705815f001a008c00086e500ae008c0148d7f00520d2c0068e1b02be1b941ad83d5053601043e28bb503c60bdc44f87c30ff20eb2020c6e30dce1a4441191890a46166a000c6e30dca09a4373838b1ae237f4000837100b2002c14d824115ca0d9c5464023801a057c37286e302e2008c1ea832906624fbc0ff82690b1603a46bf84671c1601041b880571c8e53546fa85a72541008e01186e50dc625cc2c580e88067057c37286e3004a53e493c8e0a8047057c369800d20760c045b1837f25461b941348167069605c437286e30b1606640748e1b1afe36e47058da11b9e048403a400d82be0034a7382ff0dca1b9c14a8291004200cc01b80230b1605440238d691ae2002c1b094d51ac60efc6b340478b16057c0248029008d01260af86e50dc60dc4015897f1bfa36a40bc817507d60d846dd404785fe1b947238e0b06c25354191800a80471b9438c86e30dce000c074844d1cba35fc32d84771ccd003622a81130042023c2c591ce800727cc023800d00f21894001842c801b01c400a82328007008c00685870005011e0248047195e15ec2df8ca48093011c65785bd196d011e42a8049002a10fa01cc04700720f243fa83c4807300e4385838f09b9011e01c80188087513c038401b8036014a01fc01b009d00f600d80e08077006c112403580363ef2016c01b0f11005e00d884a8023006c92c400d801a1d1c03785f704b609640088ba50b8e2e8c29280ad0e3500460088b14801b00a4006887f01510036427808b2a2a57ac0a089a31945001e006802d006a1acc2b784f109c213b401d856d058600fc02380170096001c2b18356800f172427084f109da00ec2b6803f0586011c00b804b031a001c33186af007a2f6c09a8577083e116a01ec35d0932049422d8576800f13c42e484e109da00ec2b682c3007e011c00b88bf00ee14444fe80c7100a181c1a58043007a43e488e80072229010e7d88f971f56010c241936e807b138427884ed0076246425e856d0586011c4fe80c7007a0b1c88380912205012e6cc8e25058e38ca023c309058200dc25d8049133900fe161910f007e509400b8545216d00fe88782c321f62424162805b216d00ee2b68e612bfd00d6016856d001a00b401a82c30b9213d42788073002e00fc7d99109058e0b2488f84f509e244f486189fd22be45e4241803b22de09aa01dc4e1096a0fb4291806500dd00d62e484f509e201cc01f84e1058600ec89e80350976012425a4035806e00d420982c101d615da01fc56d1cd100b627684f109ea00b482e9055007747340249442805b003401682c30b9224fc27686b3205a416c1558098805b0034278808d005a1acc815402d8586025a006c00d09da13c427384f5018e034427082c30b9200b481c905720c2413c206803b1f82011c01f803d00863e0482384d3091a156c61c4047833210340528dcb0586519c2b585610afa011c5a28737202251fc0a88f8100420b241659025212a40ba023c805036e471a01fc19920be372c31f86550c9e19645a2901b0546020491787690106120c46090468077139c27a906109e2413c27690571b96034416185c9007600fc80480470c9e15d2023c8fd0aea24640238804807f415c82f8179009a519c2c4858b027600aa01dc03f027e139c27a906109e2413c276905720be01dc06380cf01a2138416185c90076012c8048087009a519c23889ae809b18fc32c901b054601fc90d808080971b7436c86df007e417c6e582c303ca012c31f865920360a8c040922f0ed2020c241904702724044a2184d31f020b2c164902f204a045c33c404b91fa510c023c1bf09bd00ee36f840d19d900b62b682c309e2139c27a80c7019e034427085c9226e45cc62b8e63031a00ec3039071100a158c2b78bdb026a02540b7909b01d64e14882802d0afe011c7f88179252a4cea023d4a128fe012a016c02d226d00ee1b0835d06b20d9487580470696029473182c30ac643fc5ed87570422479448c803b22e24414151936f1fbe134c468804b9f5e0b2485f4047a2a243ac1a5809d220a011c90a87c30ff20ebc38e86ad06063e5488d4047a1d60a8c8b8402d831a0e2a006c4f109ce13d4026806b009a00b40068068804f04ec1b8400d87aa13c427a80c7058607d402384710922125c89e909f22be063402180830ed248bc01387cd0096447c08d8e69266243bc02e834b242a0034884405d831a16241c6402789e2172402f84f5003e04ac0138ff700ba3eca023c4f10b92011c039c56d00bd011e27884f5058615b40238fb317fa016c039404789ea13c42b6913d031a39a41ea81f5213e0294161805d1fee04ac02394a10ab2144c9038736808f0b0c86182cb0592447c023910880e7457c86191790c7a))) (q (q (ReplayFast.packedGroup 6 0x37c400785d51cd600dc27580171c0e00440bb85691b95005e3728306802337c40008e35291e019c00282a5048a006c3b88e4f0fc615241878e050bca0b04713400f9be2000471a80050dca1b9c20387ad052e58cc08e8db71c0e15240bc82b91c9d001e01986e30dce1b9400e800308fa166c0b880050ad2000438c8529099e135401086b91c72373c736854909d6394c17681df007e004c7054005800a003c01986e50dc61b9c0118007088e135429295b30399001e019800f000a001c00c8011002e1b9c37280030a4a120c23b80010e32007c35c8e6705e20a7c1528e1b2932382a00fc0011c71005e0028003003200cc00780070022120c01186cd0dc61b9c36880850b3606646fa801725f64e3200bc00f000a1b8c373859b0332000c00c8033000e00442418719026e001c0eb80050dc61b9c2cd8171001e1b4436680850ada000c00c80330022120c00b807f0ed248ec4618dce802f003c00286d10d9a1b8c37380850ada000c00c8033000e00442418dcf097a00140078003003200cc003801109063a643ca92470eee21e46d080330002134471c800703ae006407e8067053e0a9470586e5255a024c7078e1909da22a2008c02300021b9436686e30dce1b447188deb002212f429280850b3615b40b881991b8e36cc74c8795237e1ddc3b78879048a49846cb8e0101263852008c6e700e2004400b84ed2886395a00bc0231bd600442b68dc702ee148429780011c62000c03386e50dc61b4400b8e5f1cba0094155801b1c960c3c07881ef0b6a376c3448e570b5224446d98199005619d452a40178ada371c0bb85f503ae000471880ff00ce1b8c17780170f5e00e41ea8ed68023002c0014007800a000c007801900661b9436686e30dce1b440038dcd0ada021400f8e64800f39c40008e3700061b94373847d09060aac7328e5b004623fc20284471be6367cb1984bd02ee00a2002c00f003200cc00087190a5a124424b86b9000a38dc72d8e7101fe4fe415587710fc63a340008e37005a3944176888d064237cc1ea81f4800b000438c86b9092e124429684711d1a054c01680051c6238cc71783fd09e2078c22c880d24ae1e9400380fd004237940e181bf1b5e4c146eb400783c6019c0008da3006a387c1b091d8800b019c07f800709e2004472e8e532742078c1768004802313c415580111c964e8496c93f8802313c407f81e305da00f2003c0ff00ce39547338e4d27f2078c176926b11da001c008402da7de4cd2007c019006600b4722800f1bce00ec29680011c5a019c38c84910d72391c71f8025055613c499a801b1c7500ee0078de71c8a00b400c80330dca1b9c001803b0a4a111c71e84770ada38fa01dc00303ae000471680ff00ce1b9438c86e30dce00c40c0856d02ca44840538e3f08ee38f422384cf097a00342048e4110f20b9ca668774801f00cc01681f5000205f40c380010e321b9ca9a800f0d7100b60198e8d0922000c00c898300663a34248801900021b9438c86e71b8638b471e88ff080a111cb198d93052e12f46fe80a7054a0b2c1094029816e382200fc4770a4a111c72d4019803235f4019850d0dca1b8c3738e8d08a61244001801f0a4a161c2238d751ae203941c5802901522064243401f8922358c37186e70b3635c40b8849103c200046b780230332359c6b0810311861e6c3f19217000235bc38c86b91afe00b431f86a50cb235ac00f82eb28a2494c18f8d69056235b2016cd7f0dca1b8c07440199afa00046b780330e321b8c37387cf0ada35dc03684f10076166c238852d0a3e125c35c8d7f1aea00949d09335102a35cc17681e3005a040c6b381f503ce215c14e830d027600646b5403b8dca1b9c29585250006111c004c0091afd00d600081e3006a00441768e108073075c10540338002067a013c6e700e1008e37186e70c1246da010c00101fe03d46c8401f80020a8c1508d6e803319140ab401380c6000437286e704d20c1c9fd844f09aa0182007c0010e320cfa006ce3d09aa364a005c0770026002600486031aed002623a847d1ae9001640a802c8003002c366800500021b3c2b68662800b002c004800500021b34369837907c24e22005c00904e60d2c00283d506221b8c00583e107d60dfc1b0800d1ca637d46e781d5003200ac044815b0152491c44287b30f92003c15640198e3205dc0b98d7f276e04da006c00900160d84002837f07d61b9437180290056057c13483711bbe36f40bb81731ad24edc6d4400b8012391c014815f0dca1b8c134805080131b940af82690dc6002472380271bf9002637186e70716161c0384005800a057c2ec86e3070e1b941348dfd06e20d4c02c80390b42015c1d28e3a800b176436686d30dc6001418082ff1a5d00160af955f23da34d46828dab000a162c0048d351a0a066445a400980061b943738e431ae2120423d8e3d1c7e111c202841c800b1b9413486e3071e26144bf8de706a6006400540018dca057c00080a3013e0094a7c80331c1638a46d0803905922454482890b12021a4c73940018002044c38c8005001200346d5867906025672006c0ef01c600ec74640098002044c002815f0e32062c8f191cf254e008400f8333035251dc0b7400581da03ac000811302be1b9c68d8005001a008c8e793390011008e0ff80ed0e3209fc0fb8e8d12c6) (ReplayFast.packedGroup 3 0x1e543bb88791d9a364a005c0050dca1b9ca1340098dca1b8c37380330a5614940018e47088e38f409d83f8800b00040cf80050a56009a003c0010e321ae2002c007000a000c00486e50dce001c007800b272200046b78d69054e35fa007c6e50dce111c00084d5033d002e37386e5088e12f400393911abe00046b78d6905ca1ef417582e91ad61a146b640058aca0012003c0050aca001c00186e50dce111c00540078006002c25e800500021b9437186e7000e38cc01985fd09aa166c6cc8171001e154c16182cb005e380a007c0011c660a940098e02800f1b94373801d00060014000871908f6001c292860124f6)) (q (ReplayFast.packedGroup 2 0xc0cd8004801700143738044800700140008003001312740cf40039c8e002437180310006001437287190dce002c71f847508f238f47218261235a062c1d880a71bce370c25e800d1d324ff443c400b80121b8c0188003000a1c64283800b1c7a11fc7218261033a062c08a80a71bce370c2988e99097a) (ReplayFast.packedGroup 1 0x105a200540218001800e000c00280010011000e0028ecd000a000c0058195001a0732005c00b001b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42971 : (runProg 6 (evenMask 217) (s42971,get4 s42971 0) p42971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h78 h84 h90 h93 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R Z7172 u116 116),(R u1 Z3 1)⟩,⟨Z777,(R (R Z4752 u84 84) u90 90),Z777,Z777⟩,⟨(R u1 Z1668 1),Z5448,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u108 Z2487 108),Z6370,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z163,Z3860,(R Z7421 u116 116),Z163⟩,⟨Z938,(R (R Z5075 u84 84) u90 90),Z938,Z938⟩,⟨Z1831,Z5641,Z1831,Z1831⟩,⟨(R Z2691 u56 56),Z6720,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4236,Z7653,(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z5177 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z5764 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6816 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4510,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1427,(R Z5317 u90 90),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6026,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3384,Z6912,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3666,Z7231,(R u65 Z22 65)⟩,⟨(R u78 Z799 78),(R Z4784 u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1726,Z5481,Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z6454 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3935,(R Z7477 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z977,(R Z5095 u84 84),Z977,Z977⟩,⟨Z1871,Z5667,Z1871,Z1871⟩,⟨(R u120 Z2856 120),(R Z6746 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4298 u90 90) u117 117),(R Z7725 u116 116),(R u1 Z389 1)⟩,⟨(R Z1207 u56 56),(R Z5206 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2064 120),Z5788,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6840 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z592 108),Z4570,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5351 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u46 Z2297 46),(R Z6094 u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3437,(R Z6994 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R Z7263 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z4841,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R Z5505 u117 117),Z1756,Z1756⟩,⟨Z2619,(R Z6546 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z296,Z4030,(R Z7550 u116 116),Z296⟩,⟨(R Z1072 u117 117),(R Z5127 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1928,Z5697,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6773,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z456,Z4422,(R (R Z7757 u28 28) u116 116),Z456⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5252,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6862,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4644,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1588,(R Z5375 u90 90),Z1588,Z1588⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6186,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3501,Z7048,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,Z7286,(R u65 Z70 65)⟩,⟨Z887,Z4889,Z887,Z887⟩,⟨(R Z1791 u43 43),(R Z5613 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2662 u116 116),Z6630,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4167 u84 84),(R Z7594 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5149 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1977,Z5730,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),Z6794,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u107 Z523 107),Z4470,(R Z7810 u116 116),(R u107 Z523 107)⟩,⟨Z1375,(R Z5288 u117 117),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5958,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3328,Z6887,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R Z4679 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R Z5402 u90 90),Z1637,Z1637⟩,⟨(R u107 Z2432 107),Z6298,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3547,(R Z7126 u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7197,(R u1 Z7 1)⟩,⟨(R Z782 u14 14),(R Z4758 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1694 65),Z5456,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2498 108),Z6390,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z180,Z3864,(R Z7445 u28 28),Z180⟩,⟨Z943,(R (R Z5080 u84 84) u90 90),Z943,Z943⟩,⟨(R Z1844 u44 44),Z5652,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2738,Z6725,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z361 71),Z4248,Z7672,(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R Z5182 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z5769,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6821,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z580,Z4527,Z580,Z580⟩,⟨(R Z1443 u90 90),(R Z5322 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6042,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3390,(R Z6944 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,Z7240,(R u65 Z26 65)⟩,⟨Z809,(R Z4789 u90 90),Z809,Z809⟩,⟨Z1738,Z5487,Z1738,Z1738⟩,⟨Z2576,(R Z6486 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R Z268 u14 14),(R Z3979 u84 84),(R Z7491 u28 28),(R Z268 u14 14)⟩,⟨Z986,(R Z5100 u84 84),Z986,Z986⟩,⟨Z1897,Z5680,Z1897,Z1897⟩,⟨(R u120 Z2860 120),Z6752,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u1 Z404 1),Z4318,(R (R Z7739 u28 28) u116 116),(R u1 Z404 1)⟩,⟨(R u120 Z1217 120),Z5215,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2072 120),Z5821,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3246,(R Z6845 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R Z621 u14 14),Z4583,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1571,(R Z5356 u90 90),Z1571,Z1571⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨Z3446,Z7002,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z7270 u116 116),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z4848,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,Z5592,Z1760,Z1760⟩,⟨Z2634,(R Z6566 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z309 7),Z4046,Z7560,(R u7 Z309 7)⟩,⟨Z1082,(R Z5132 u84 84),Z1082,Z1082⟩,⟨(R u46 Z1935 46),Z5707,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2947 57),Z6780,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4442,(R (R Z7768 u28 28) u116 116),(R u78 Z473 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5263,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5845,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6867 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4654,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u93 Z1592 93),(R Z5380 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2401,Z6206,Z2401,Z2401⟩,⟨Z3512,Z7074,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,Z7346,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z4896,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),Z5626,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2668,Z6650,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),(R Z4182 u84 84),(R Z7610 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5734 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z6801,Z3018,Z3018⟩⟩,⟨⟨Z531,Z4484,Z7820,Z531⟩,⟨Z1379,Z5293,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5974,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3351,(R Z6891 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),(R Z4695 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1642,(R (R Z5408 u90 90) u117 117),Z1642,Z1642⟩,⟨(R u107 Z2438 107),Z6314,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3566,Z7145,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,Z7210,(R u1 Z14 1)⟩,⟨(R u78 Z788 78),(R (R Z4764 u84 84) u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1703 65),Z5463,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6406,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z191 u84 84),Z3880,(R (R Z7451 u28 28) u116 116),(R Z191 u84 84)⟩,⟨(R Z966 u84 84),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1849 108),Z5657,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2825,Z6735,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),(R Z4274 u90 90),(R Z7694 u28 28),(R u71 Z365 71)⟩,⟨Z1182,(R Z5193 u90 90),Z1182,Z1182⟩,⟨Z2041,Z5774,Z2041,Z2041⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6826,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z584,(R Z4539 u117 117),Z584,Z584⟩,⟨(R u93 Z1484 93),(R Z5341 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2281 108),Z6058,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3417,Z6964,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,(R Z7246 u116 116),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4794 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5493,Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),Z6502,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z272 u14 14),(R Z3988 u90 90),(R Z7512 u28 28),(R Z272 u14 14)⟩,⟨Z1023,(R Z5117 u84 84),Z1023,Z1023⟩,⟨Z1908,Z5686,Z1908,Z1908⟩,⟨(R u120 Z2913 120),Z6758,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4338,(R (R Z7746 u28 28) u116 116),(R u65 Z422 65)⟩,⟨(R u120 Z1228 120),Z5237,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2078,Z5826,Z2078,Z2078⟩,⟨(R Z3259 u125 125),Z6849,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u78 Z629 78),Z4624,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1579 u29 29),(R Z5362 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2336,(R Z6130 u28 28),Z2336,Z2336⟩,⟨Z3470,(R Z7020 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,Z7275,(R u65 Z62 65)⟩,⟨Z868,(R Z4864 u117 117),Z868,Z868⟩,⟨Z1764,Z5600,Z1764,Z1764⟩,⟨Z2652,Z6590,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),(R Z4138 u84 84),(R Z7578 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5137 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1954,Z5712,Z1954,Z1954⟩,⟨(R u121 Z2952 121),Z6784,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4452,Z7777,(R Z490 u90 90)⟩,⟨(R Z1364 u28 28),Z5270,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2145,Z5852,Z2145,Z2145⟩,⟨Z3319,(R Z6872 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R Z4660 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1598,(R Z5392 u90 90),Z1598,Z1598⟩,⟨Z2417,Z6238,Z2417,Z2417⟩,⟨Z3524,(R Z7080 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z7378,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5061 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1818,Z5631,Z1818,Z1818⟩,⟨Z2675,(R Z6702 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z333 71),(R Z4190 u90 90),(R Z7621 u116 116),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5166 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6807,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z546,Z4491,(R Z7825 u116 116),Z546⟩,⟨Z1387,(R Z5299 u117 117),Z1387,Z1387⟩,⟨(R u107 Z2226 107),(R Z5990 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4704,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1652,(R (R Z5414 u90 90) u117 117),Z1652,Z1652⟩,⟨(R u107 Z2446 107),Z6330,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3572,Z7153,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,Z7220,(R u1 Z18 1)⟩,⟨(R u78 Z795 78),Z4769,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1713,Z5468,Z1713,Z1713⟩,⟨(R u121 Z2535 121),Z6426,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,Z7468,(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R Z5090 u84 84),Z971,Z971⟩,⟨Z1857,Z5662,Z1857,Z1857⟩,⟨Z2843,Z6741,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z369 71),(R Z4290 u90 90),Z7712,(R u71 Z369 71)⟩,⟨Z1193,(R Z5198 u90 90),Z1193,Z1193⟩,⟨(R Z2054 u56 56),Z5781,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3200 126),Z6832,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4560,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5346 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u108 Z2288 108),Z6074,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3427,Z6984,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7252 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4807,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,(R Z5499 u117 117),Z1751,Z1751⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6526 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u78 Z290 78),Z4010,(R (R Z7529 u28 28) u116 116),(R u78 Z290 78)⟩,⟨(R Z1049 u29 29),(R Z5122 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1922 u117 117),Z5692,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6766,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4354 u117 117),(R Z7751 u28 28),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5243 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2105 u43 43),Z5831,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3291 126),Z6857,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u93 Z637 93),Z4631,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1583 93),(R Z5367 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6162 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3489,Z7040,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,Z7280,(R u65 Z66 65)⟩,⟨Z877,Z4881,Z877,Z877⟩,⟨(R Z1787 u43 43),Z5609,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,Z6610,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),(R Z4150 u84 84),(R Z7589 u28 28),(R u71 Z320 71)⟩,⟨Z1105,(R Z5142 u84 84),Z1105,Z1105⟩,⟨(R Z1973 u118 118),Z5725,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2957 121),Z6788,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4463,Z7798,(R Z515 u43 43)⟩,⟨Z1370,Z5275,Z1370,Z1370⟩,⟨(R u108 Z2166 108),(R Z5859 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3323,(R Z6883 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),Z4670,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5397 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R Z6254 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3531,Z7104,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3841,(R Z7409 u116 116),Z158⟩,⟨Z924,(R Z5066 u84 84),Z924,Z924⟩,⟨Z1824,Z5636,Z1824,Z1824⟩,⟨Z2682,Z6716,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z337 7),Z4226,Z7636,(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5172 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R Z5749 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),Z6811,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,(R Z4498 u117 117),(R Z7832 u116 116),Z557⟩,⟨Z1391,(R Z5308 u117 117),Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z6006,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨Z754,(R Z4716 u117 117),Z754,Z754⟩,⟨(R Z1658 u94 94),(R Z5439 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2463,Z6350,Z2463,Z2463⟩,⟨Z3610,Z7158,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7192 u28 28),(R u1 Z4 1)⟩,⟨Z778,(R Z4753 u84 84),Z778,Z778⟩,⟨(R u1 Z1672 1),Z5452,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,Z6374,Z2488,Z2488⟩⟩,⟨⟨Z164,Z3861,Z7427,Z164⟩,⟨Z940,(R (R Z5076 u84 84) u90 90),Z940,Z940⟩,⟨Z1834,(R Z5643 u117 117),Z1834,Z1834⟩,⟨(R Z2692 u56 56),(R Z6721 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4239 u117 117),Z7660,(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5178 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5766,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),Z6817,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z577,Z4516,Z577,Z577⟩,⟨Z1430,(R Z5319 u90 90),Z1430,Z1430⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6030,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3385,Z6935,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3668,Z7232,(R u65 Z23 65)⟩,⟨(R u78 Z800 78),(R Z4786 u90 90),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1729,Z5482,Z1729,Z1729⟩,⟨(R Z2556 u117 117),Z6462,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3947,(R Z7481 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,(R Z5096 u84 84),Z980,Z980⟩,⟨Z1879,(R Z5668 u117 117),Z1879,Z1879⟩,⟨(R u120 Z2857 120),Z6748,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4300 u90 90) u117 117),(R Z7732 u116 116),(R u1 Z392 1)⟩,⟨(R Z1208 u56 56),(R Z5207 u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u120 Z2068 120),Z5817,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6841 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4571,Z593,Z593⟩,⟨Z1553,(R Z5352 u90 90),Z1553,Z1553⟩,⟨(R u46 Z2300 46),Z6098,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3441,(R Z6996 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7265,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z4842,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z5508,Z1757,Z1757⟩,⟨Z2620,(R Z6550 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z304 7),(R Z4034 u117 117),Z7551,(R u7 Z304 7)⟩,⟨Z1076,(R Z5128 u84 84),Z1076,Z1076⟩,⟨(R u46 Z1929 46),Z5700,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z2941 57),Z6774,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4430,(R (R Z7761 u28 28) u116 116),(R Z461 u14 14)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5260,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5839 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3302 126),Z6863,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4650,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1589,(R Z5376 u90 90),Z1589,Z1589⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6194 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3503,Z7050,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R Z7290 u116 116),(R u65 Z71 65)⟩,⟨Z897,(R Z4890 u117 117),Z897,Z897⟩,⟨Z1794,Z5615,Z1794,Z1794⟩,⟨(R Z2663 u116 116),Z6634,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4168 u84 84),(R (R Z7595 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5150 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1981 7),Z5731,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6795,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z525,Z4472,(R Z7815 u116 116),Z525⟩,⟨Z1376,Z5290,Z1376,Z1376⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5962,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3333,Z6888,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),Z4687,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R (R Z5404 u90 90) u117 117),Z1638,Z1638⟩,⟨(R u107 Z2433 107),Z6302,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3550,(R Z7130 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R Z7200 u116 116),(R u1 Z11 1)⟩,⟨Z783,(R Z4760 u84 84),Z783,Z783⟩,⟨(R u65 Z1695 65),Z5457,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2499 108),(R Z6394 u116 116),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R Z188 u84 84),Z3866,(R Z7447 u28 28),(R Z188 u84 84)⟩,⟨Z958,(R (R Z5081 u84 84) u90 90),Z958,Z958⟩,⟨Z1845,Z5653,Z1845,Z1845⟩,⟨(R (R Z2740 u54 54) u61 61),Z6726,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4252,(R Z7676 u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5185 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,(R Z5770 u117 117),Z2024,Z2024⟩,⟨Z3071,Z6822,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z581 108),Z4528,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6046,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3412,Z6954,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,Z7241,(R u65 Z27 65)⟩,⟨Z811,(R Z4791 u90 90),Z811,Z811⟩,⟨Z1739,Z5488,Z1739,Z1739⟩,⟨(R (R Z2581 u54 54) u58 58),Z6490,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z269 u14 14),(R Z3980 u84 84),Z7496,(R Z269 u14 14)⟩,⟨Z989,(R Z5101 u84 84),Z989,Z989⟩,⟨Z1898,Z5681,Z1898,Z1898⟩,⟨Z2868,(R Z6754 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z415 65),Z4320,(R Z7741 u28 28),(R u65 Z415 65)⟩,⟨Z1222,Z5216,Z1222,Z1222⟩,⟨(R u120 Z2073 120),Z5822,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3255,(R (R Z6846 u28 28) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R Z625 u29 29),Z4584,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1572,(R Z5357 u90 90),Z1572,Z1572⟩,⟨Z2313,Z6118,Z2313,Z2313⟩,⟨Z3447,Z7009,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7271,(R u1 Z43 1)⟩,⟨Z859,Z4853,Z859,Z859⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,⟨Z2635,Z6570,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z312 7),(R Z4124 u84 84),(R Z7566 u116 116),(R u7 Z312 7)⟩,⟨Z1088,(R Z5133 u84 84),Z1088,Z1088⟩,⟨Z1937,Z5709,Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6781,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z477 78),Z4443,Z7769,(R u78 Z477 78)⟩,⟨Z1341,Z5266,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z5846,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6868,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4655,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u93 Z1594 93),(R Z5381 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2404,Z6214,Z2404,Z2404⟩,⟨Z3517,Z7075,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R Z7359 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u84 84),(R Z4899 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1805 107),Z5627,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2669,Z6654,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z330 71),(R Z4183 u84 84),Z7613,(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5155 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z6804 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4486,(R Z7821 u116 116),(R u107 Z535 107)⟩,⟨Z1381,(R Z5294 u117 117),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5978,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3352,Z6892,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z740 71),(R Z4696 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,(R Z5410 u90 90),Z1649,Z1649⟩,⟨(R u107 Z2439 107),Z6318,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3568,Z7147,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7213 u116 116),(R u1 Z15 1)⟩,⟨Z790,(R Z4766 u84 84),Z790,Z790⟩,⟨(R u65 Z1704 65),Z5465,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R Z6410 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z192 u84 84),Z3881,Z7461,(R Z192 u84 84)⟩,⟨(R Z967 u84 84),(R (R Z5086 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1851,Z5658,Z1851,Z1851⟩,⟨Z2836,Z6737,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z366 71),(R Z4284 u90 90),(R (R Z7695 u28 28) u116 116),(R u71 Z366 71)⟩,⟨Z1183,(R Z5195 u90 90),Z1183,Z1183⟩,⟨Z2048,(R Z5775 u117 117),Z2048,Z2048⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6829 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z585 108),Z4547,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u93 Z1485 93),(R Z5342 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2282 108),(R Z6062 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3422,Z6966,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7247,(R u65 Z31 65)⟩,⟨(R u1 Z825 1),(R (R Z4795 u90 90) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1746,(R Z5495 u117 117),Z1746,Z1746⟩,⟨(R (R Z2586 u54 54) u58 58),Z6506,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z287 78),Z3992,Z7514,(R u78 Z287 78)⟩,⟨(R Z1044 u29 29),(R Z5119 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1919,Z5687,Z1919,Z1919⟩,⟨(R u120 Z2914 120),Z6759,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4342,(R Z7747 u28 28),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),Z5239,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z5827,Z2083,Z2083⟩,⟨(R Z3260 u125 125),Z6851,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4626,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1580 93),(R Z5363 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6138,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3471,Z7021,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R Z7276 u116 116),(R u65 Z63 65)⟩,⟨Z869,Z4866,Z869,Z869⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨Z2655,(R Z6594 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),(R Z4139 u84 84),Z7581,(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5138 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,(R Z5713 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z6785,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,(R Z4455 u117 117),(R Z7780 u116 116),Z493⟩,⟨(R Z1365 u28 28),Z5271,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2154 46),Z5855,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3320,Z6875,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z710 7),Z4666,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R (R Z5393 u90 90) u117 117),Z1604,Z1604⟩,⟨(R Z2423 u43 43),Z6242,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3527,Z7096,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,Z7398,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5062 u84 84),Z917,Z917⟩,⟨Z1819,Z5632,Z1819,Z1819⟩,⟨Z2676,(R Z6710 u116 116),Z2676,Z2676⟩⟩,⟨⟨Z334,Z4208,(R Z7625 u116 116),Z334⟩,⟨(R u7 Z1143 7),(R Z5167 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z5742,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z6808 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z547,Z4492,Z7826,Z547⟩,⟨Z1388,Z5301,Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z5994,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3359,Z6896,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),Z4707,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u94 94),(R Z5417 u90 90),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2451,Z6338,Z2451,Z2451⟩,⟨Z3575,Z7155,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,Z7222,(R u65 Z19 65)⟩,⟨(R u78 Z796 78),Z4776,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1717,(R Z5469 u117 117),Z1717,Z1717⟩,⟨(R u121 Z2541 121),(R Z6442 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,Z7469,(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z5091 u84 84),Z973,Z973⟩,⟨(R u108 Z1859 108),Z5664,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2848 u56 56),Z6742,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4294 u90 90),Z7713,(R u71 Z370 71)⟩,⟨Z1196,(R Z5200 u90 90),Z1196,Z1196⟩,⟨(R Z2055 u56 56),Z5782,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),Z6834,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨Z589,Z4562,Z589,Z589⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5347 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u108 Z2294 108),Z6078,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3428,Z6985,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7254 u28 28),Z35⟩,⟨(R u65 Z843 65),(R Z4809 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z5501,Z1752,Z1752⟩,⟨(R Z2611 u118 118),(R Z6534 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u78 Z291 78),Z4018,Z7532,(R u78 Z291 78)⟩,⟨(R u93 Z1051 93),(R (R Z5123 u84 84) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1923 u117 117),Z5693,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6767,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4356 u117 117),(R (R Z7752 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5247,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5833 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6858,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4635 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1584,(R (R Z5369 u90 90) u117 117),Z1584,Z1584⟩,⟨(R Z2347 u125 125),Z6174,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3495,(R Z7043 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R Z7281 u116 116),(R u65 Z67 65)⟩,⟨Z879,Z4882,Z879,Z879⟩,⟨Z1788,Z5610,Z1788,Z1788⟩,⟨Z2659,Z6618,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),(R Z4160 u84 84),(R Z7590 u28 28),(R u71 Z321 71)⟩,⟨Z1108,(R Z5143 u84 84),Z1108,Z1108⟩,⟨(R (R Z1974 u110 110) u118 118),Z5726,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z6790,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4464,Z7800,(R Z518 u43 43)⟩,⟨Z1372,Z5276,Z1372,Z1372⟩,⟨(R u108 Z2177 108),Z5862,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3324,Z6884,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z719 7),Z4674,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5398 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6262,Z2429,Z2429⟩,⟨Z3534,(R Z7105 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z7412,Z159⟩,⟨Z926,(R Z5071 u84 84),Z926,Z926⟩,⟨Z1825,Z5637,Z1825,Z1825⟩,⟨Z2686,Z6717,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z338 7),Z4227,(R Z7645 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5173 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z5761,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6812,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4499 u117 117),Z7834,(R (R Z572 u28 28) u44 44)⟩,⟨Z1392,Z5312,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6010,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3376,(R Z6907 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z758,Z4731,Z758,Z758⟩,⟨Z1659,Z5442,Z1659,Z1659⟩,⟨(R (R Z2479 u44 44) u64 64),Z6354,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3611,(R Z7161 u116 116),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7194,(R u1 Z5 1)⟩,⟨(R Z779 u14 14),(R Z4756 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1689 65),Z5453,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6378,Z2489,Z2489⟩⟩,⟨⟨Z165,Z3862,Z7437,Z165⟩,⟨Z941,(R (R Z5077 u84 84) u90 90),Z941,Z941⟩,⟨Z1837,Z5645,Z1837,Z1837⟩,⟨Z2731,Z6723,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z343 7),(R Z4240 u117 117),Z7668,(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z5767,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6818,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z578,Z4524,Z578,Z578⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5320 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6034,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3386,(R Z6936 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3670,Z7233,(R u65 Z24 65)⟩,⟨Z801,(R Z4787 u90 90),Z801,Z801⟩,⟨Z1734,(R Z5484 u117 117),Z1734,Z1734⟩,⟨Z2560,Z6466,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3955,(R Z7486 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R Z5097 u84 84),Z982,Z982⟩,⟨Z1893,Z5670,Z1893,Z1893⟩,⟨(R u120 Z2858 120),Z6749,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4307 u90 90),(R Z7733 u28 28),(R u1 Z396 1)⟩,⟨Z1210,Z5212,Z1210,Z1210⟩,⟨(R u120 Z2070 120),Z5818,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6842 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4575 u117 117),Z599,Z599⟩,⟨Z1560,(R Z5353 u90 90),Z1560,Z1560⟩,⟨(R u46 Z2304 46),Z6102,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3443,(R Z6998 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,Z7266,(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z4843,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5588,Z1758,Z1758⟩,⟨Z2623,(R Z6558 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z305 7),(R Z4036 u117 117),Z7558,(R u7 Z305 7)⟩,⟨Z1077,(R Z5130 u84 84),Z1077,Z1077⟩,⟨Z1931,Z5701,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z6777 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4431,(R Z7762 u28 28),(R Z462 u14 14)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5261,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5841,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3303 126),Z6864,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4651,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u93 Z1590 93),(R Z5377 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6198,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3505,(R Z7051 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3809,(R Z7292 u116 116),Z88⟩,⟨Z909,Z4892,Z909,Z909⟩,⟨(R u107 Z1796 107),Z5616,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2664 u116 116),Z6642,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4170 u84 84),(R Z7596 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5151 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),Z5732,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4474,(R Z7817 u116 116),(R u107 Z526 107)⟩,⟨Z1377,Z5291,Z1377,Z1377⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5966,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3337,Z6889,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z733 71),Z4688,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1639,(R Z5406 u90 90),Z1639,Z1639⟩,⟨(R u107 Z2434 107),Z6306,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3563,(R (R Z7135 u28 28) u116 116),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z7208,(R u1 Z12 1)⟩,⟨(R u78 Z785 78),(R Z4761 u84 84),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1698 65),Z5458,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u110 110),Z6398,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z189,Z3868,(R Z7448 u28 28),Z189⟩,⟨Z961,(R (R Z5082 u84 84) u90 90),Z961,Z961⟩,⟨(R u108 Z1846 108),Z5655,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6728,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4263 u90 90),(R Z7688 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z5186 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z5772,Z2030,Z2030⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6823,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z582 108),Z4531,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1445 u84 84),(R Z5326 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6050,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3413,Z6956,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,Z7242,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4792 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R Z5490 u117 117),Z1741,Z1741⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6494 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z270,(R Z3985 u90 90),(R Z7499 u116 116),Z270⟩,⟨(R Z995 u28 28),(R Z5115 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1899,Z5682,Z1899,Z1899⟩,⟨(R Z2877 u117 117),Z6756,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4322,(R Z7743 u28 28),(R u65 Z418 65)⟩,⟨(R u120 Z1223 120),(R Z5218 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2075 120),Z5823,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3257,(R Z6847 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z626 78),Z4586,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1574 u29 29),(R Z5358 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2321 u61 61),Z6122,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3449,(R Z7014 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,Z7272,(R u1 Z44 1)⟩,⟨Z864,(R Z4855 u117 117),Z864,Z864⟩,⟨Z1762,Z5596,Z1762,Z1762⟩,⟨Z2637,Z6574,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4126 u84 84) u90 90),(R Z7568 u28 28),(R u7 Z314 7)⟩,⟨(R Z1097 u30 30),(R (R Z5134 u84 84) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u46 Z1942 46),Z5710,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2949 121),Z6782,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4447,(R Z7774 u116 116),(R u78 Z479 78)⟩,⟨Z1358,Z5267,Z1358,Z1358⟩,⟨Z2136,(R Z5848 u117 117),Z2136,Z2136⟩,⟨Z3317,Z6869,Z3317,Z3317⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4658 u117 117),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u93 Z1595 93),(R Z5390 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2411,Z6222,Z2411,Z2411⟩,⟨Z3519,Z7077,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5058 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),(R Z5628 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2670,(R Z6666 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z331 71),(R Z4184 u84 84),(R Z7616 u116 116),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z5156 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5737,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6805,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4488,Z7822,(R u107 Z538 107)⟩,⟨Z1384,Z5296,Z1384,Z1384⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5982,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z4702,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1650,(R Z5411 u90 90),Z1650,Z1650⟩,⟨(R u107 Z2440 107),Z6322,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3569,(R Z7150 u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,Z7216,(R u1 Z16 1)⟩,⟨Z791,(R Z4767 u84 84),Z791,Z791⟩,⟨Z1706,Z5466,Z1706,Z1706⟩,⟨(R u57 Z2515 57),Z6418,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z194,Z3882,Z7463,Z194⟩,⟨(R Z968 u84 84),(R (R Z5087 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1853 108),(R Z5659 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2839,(R Z6738 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z367 71),(R Z4286 u90 90),Z7705,(R u71 Z367 71)⟩,⟨Z1184,(R Z5196 u90 90),Z1184,Z1184⟩,⟨Z2052,Z5777,Z2052,Z2052⟩,⟨(R u108 Z3116 108),Z6830,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z586,Z4548,Z586,Z586⟩,⟨(R u93 Z1487 93),(R Z5344 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2283 108),Z6066,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3424,(R Z6969 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R Z7249 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R Z4797 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1749,Z5497,Z1749,Z1749⟩,⟨Z2596,Z6514,Z2596,Z2596⟩⟩,⟨⟨(R u78 Z288 78),Z4002,(R Z7520 u116 116),(R u78 Z288 78)⟩,⟨Z1046,(R Z5120 u84 84),Z1046,Z1046⟩,⟨(R Z1920 u117 117),Z5688,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2924 120),Z6761,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R Z7748 u28 28),(R u65 Z427 65)⟩,⟨Z1235,Z5240,Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z5828 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3261 u125 125),Z6853,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u78 Z632 78),Z4627,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1581 93),(R Z5365 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6142,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3472,(R Z7025 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,Z7277,(R u65 Z64 65)⟩,⟨Z873,Z4877,Z873,Z873⟩,⟨Z1768,Z5602,Z1768,Z1768⟩,⟨Z2656,Z6602,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),(R Z4142 u84 84),(R Z7586 u116 116),(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5140 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z6786,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z499,(R Z4456 u117 117),Z7781,Z499⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨(R (R Z2160 u44 44) u58 58),Z5856,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3321,(R Z6876 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),Z4667,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z5395 u90 90),Z1606,Z1606⟩,⟨(R Z2426 u43 43),Z6246,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3528,(R Z7097 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R Z7401 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,(R Z5063 u84 84),Z919,Z919⟩,⟨Z1821,Z5633,Z1821,Z1821⟩,⟨Z2680,Z6713,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z335 7),Z4214,Z7626,(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R Z5168 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6809,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z548,Z4494,(R Z7830 u116 116),Z548⟩,⟨Z1389,Z5302,Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z5998,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),(R Z4714 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1655 u94 94),Z5433,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2454,(R Z6342 u116 116),Z2454,Z2454⟩,⟨Z3579,(R Z7156 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z7224,(R u65 Z20 65)⟩,⟨(R u78 Z797 78),Z4778,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1723,Z5471,Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z6446,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3895,(R Z7472 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,(R Z5092 u84 84),Z974,Z974⟩,⟨(R u108 Z1862 108),Z5665,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2849 u56 56),Z6743,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z386,(R Z4295 u90 90),(R Z7716 u116 116),Z386⟩,⟨Z1203,(R Z5201 u90 90),Z1203,Z1203⟩,⟨(R u120 Z2059 120),(R Z5784 u117 117),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3211,(R Z6837 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z590 108),Z4564,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5348 u90 90) u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2295,Z6082,Z2295,Z2295⟩,⟨Z3430,(R Z6990 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R (R Z7255 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z4832,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,Z5502,Z1754,Z1754⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6538 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z292,Z4022,Z7543,Z292⟩,⟨(R u93 Z1054 93),(R Z5125 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1924,(R Z5694 u117 117),Z1924,Z1924⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6769 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z436,Z4363,(R Z7753 u28 28),Z436⟩,⟨(R u121 Z1277 121),Z5250,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),(R Z5834 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3293 126),Z6860,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4642,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1585,(R Z5372 u90 90),Z1585,Z1585⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6178,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,Z7045,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,Z7282,(R u65 Z68 65)⟩,⟨Z882,Z4883,Z882,Z882⟩,⟨(R Z1789 u43 43),Z5611,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2660 u116 116),(R Z6622 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4162 u84 84),(R Z7591 u28 28),(R u71 Z322 71)⟩,⟨Z1114,(R (R Z5144 u84 84) u117 117),Z1114,Z1114⟩,⟨(R (R Z1975 u110 110) u118 118),Z5727,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),(R Z6791 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4466,(R Z7801 u116 116),(R Z519 u43 43)⟩,⟨Z1373,Z5285,Z1373,Z1373⟩,⟨(R Z2187 u110 110),Z5868,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3325,Z6885,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4675,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5399 u90 90) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2430,Z6270,Z2430,Z2430⟩,⟨Z3545,(R Z7116 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,Z3858,(R Z7413 u28 28),Z161⟩,⟨Z928,(R Z5072 u84 84),Z928,Z928⟩,⟨Z1828,Z5638,Z1828,Z1828⟩,⟨(R Z2687 u56 56),Z6718,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4230,(R Z7649 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z5762,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),Z6813,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z574,Z4506,(R Z7846 u116 116),Z574⟩,⟨Z1393,(R Z5314 u90 90),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6018,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3380,Z6910,Z3380,Z3380⟩⟩,⟨⟨Z775,Z4732,Z775,Z775⟩,⟨(R u1 Z1663 1),Z5446,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2485 108),(R Z6362 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3613,(R Z7165 u116 116),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7195,(R u1 Z6 1)⟩,⟨(R Z780 u14 14),(R Z4757 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1692 65),Z5454,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2497 108),Z6382,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z166,Z3863,(R Z7442 u116 116),Z166⟩,⟨Z942,(R (R Z5078 u84 84) u90 90),Z942,Z942⟩,⟨(R Z1843 u44 44),(R Z5648 u117 117),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2735,Z6724,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z4247,(R Z7671 u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z5181 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5768,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),(R Z6819 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z579 108),Z4526,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5321 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6038,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3388,Z6939,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R Z7238 u28 28),(R u65 Z25 65)⟩,⟨Z804,(R Z4788 u90 90),Z804,Z804⟩,⟨Z1735,Z5486,Z1735,Z1735⟩,⟨Z2570,Z6474,Z2570,Z2570⟩⟩,⟨⟨Z247,(R Z3978 u84 84),Z7490,Z247⟩,⟨Z983,(R (R Z5098 u84 84) u117 117),Z983,Z983⟩,⟨Z1894,Z5671,Z1894,Z1894⟩,⟨(R u120 Z2859 120),Z6751,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4308 u90 90),(R Z7734 u28 28),(R u1 Z398 1)⟩,⟨(R u120 Z1212 120),Z5214,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2071,(R Z5819 u117 117),Z2071,Z2071⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6843 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4582,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1563,(R Z5355 u90 90),Z1563,Z1563⟩,⟨Z2306,Z6110,Z2306,Z2306⟩,⟨Z3445,(R (R Z6999 u28 28) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,Z7267,(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z4847,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1759,Z5590,Z1759,Z1759⟩,⟨Z2632,(R (R Z6562 u28 28) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z4042,(R Z7559 u116 116),(R u7 Z306 7)⟩,⟨Z1079,(R Z5131 u84 84),Z1079,Z1079⟩,⟨(R u46 Z1933 46),(R Z5703 u117 117),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z2946 57),Z6779,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4439,(R (R Z7766 u28 28) u116 116),(R u78 Z467 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5262,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5842,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6866,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4652,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u93 Z1591 93),(R (R Z5378 u90 90) u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6202,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3506,(R Z7072 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R Z7322 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z4893,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1797,Z5625,Z1797,Z1797⟩,⟨Z2665,(R Z6646 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),(R Z4172 u84 84),Z7605,(R u71 Z328 71)⟩,⟨Z1129,(R Z5152 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5733,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6799,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4476,Z7818,(R u107 Z529 107)⟩,⟨Z1378,Z5292,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5970,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3339,Z6890,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z736 71),(R Z4694 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,(R Z5407 u90 90),Z1640,Z1640⟩,⟨Z2435,(R Z6310 u28 28),Z2435,Z2435⟩,⟨Z3564,Z7142,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,Z7209,(R u1 Z13 1)⟩,⟨(R u78 Z787 78),(R Z4762 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1700 65),(R Z5460 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6402,Z2507,Z2507⟩⟩,⟨⟨(R Z190 u84 84),Z3875,(R Z7450 u28 28),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),(R (R Z5083 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z5656,Z1848,Z1848⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6729 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4266 u90 90),(R Z7690 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z5192 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,Z5773,Z2035,Z2035⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6824,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z583,Z4535,Z583,Z583⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5340 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2279 108),Z6054,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3415,(R Z6961 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z7243,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z4793 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5492,Z1743,Z1743⟩,⟨(R Z2584 u58 58),Z6498,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R Z271 u14 14),(R Z3986 u90 90),Z7500,(R Z271 u14 14)⟩,⟨(R Z996 u28 28),(R Z5116 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1902,Z5685,Z1902,Z1902⟩,⟨(R u120 Z2912 120),Z6757,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4330,(R Z7745 u28 28),(R u65 Z421 65)⟩,⟨(R u120 Z1224 120),Z5221,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2076 120),(R Z5824 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3258 u125 125),Z6848,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4622,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1578,(R Z5361 u90 90),Z1578,Z1578⟩,⟨Z2332,Z6126,Z2332,Z2332⟩,⟨Z3469,Z7017,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,Z7273,(R u1 Z45 1)⟩,⟨Z866,Z4857,Z866,Z866⟩,⟨Z1763,Z5598,Z1763,Z1763⟩,⟨Z2651,Z6582,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),(R Z4131 u84 84),Z7571,(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5136 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1951,Z5711,Z1951,Z1951⟩,⟨(R u121 Z2951 121),(R Z6783 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4450,Z7776,(R u78 Z484 78)⟩,⟨(R Z1363 u28 28),Z5269,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2141 46),(R Z5849 u117 117),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3318,Z6871,Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4659 u117 117),Z705,Z705⟩,⟨Z1597,(R Z5391 u90 90),Z1597,Z1597⟩,⟨Z2415,(R Z6226 u116 116),Z2415,Z2415⟩,⟨Z3521,Z7079,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,Z7370,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z915 u90 90),(R Z5060 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1814,Z5630,Z1814,Z1814⟩,⟨Z2674,(R Z6682 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z332 71),(R Z4187 u84 84),Z7617,(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5165 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5738,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6806,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z540,Z4490,Z7824,Z540⟩,⟨Z1386,Z5297,Z1386,Z1386⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5986,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3355,Z6894,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4703,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1651,(R (R Z5413 u90 90) u117 117),Z1651,Z1651⟩,⟨(R u107 Z2444 107),Z6326,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3570,Z7152,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R Z7217 u28 28),(R u1 Z17 1)⟩,⟨Z794,(R Z4768 u90 90),Z794,Z794⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6422,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R Z7466 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R Z5089 u84 84),Z969,Z969⟩,⟨(R u108 Z1855 108),Z5661,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2842,Z6740,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z368 71),(R Z4288 u90 90),(R Z7710 u116 116),(R u71 Z368 71)⟩,⟨Z1187,(R Z5197 u90 90),Z1187,Z1187⟩,⟨(R Z2053 u56 56),Z5778,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3119 u116 116),Z6831,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u108 Z587 108),Z4558,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u93 Z1490 93),(R Z5345 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2286 108),Z6070,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3425,Z6975,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R Z7250 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z830 1),(R Z4798 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1750,Z5498,Z1750,Z1750⟩,⟨(R (R Z2607 u116 116) u118 118),Z6522,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z289,Z4006,(R Z7524 u28 28),Z289⟩,⟨(R Z1048 u29 29),(R Z5121 u84 84),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R Z1921 u117 117),Z5691,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6762 u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4352,(R Z7749 u28 28),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5241,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2093 57),Z5830,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3263 u125 125),Z6856,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4628,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u93 Z1582 93),(R Z5366 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6150,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3475,(R Z7029 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,Z7278,(R u65 Z65 65)⟩,⟨Z875,(R Z4879 u117 117),Z875,Z875⟩,⟨Z1771,Z5603,Z1771,Z1771⟩,⟨Z2657,Z6606,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),(R Z4144 u84 84),(R Z7588 u28 28),(R u71 Z319 71)⟩,⟨Z1103,(R Z5141 u84 84),Z1103,Z1103⟩,⟨(R (R Z1971 u110 110) u118 118),Z5716,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z6787,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,Z4462,Z7797,Z514⟩,⟨Z1369,(R Z5273 u117 117),Z1369,Z1369⟩,⟨(R u108 Z2164 108),(R Z5858 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3322,(R Z6881 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z714 7),Z4668,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z5396 u90 90),Z1614,Z1614⟩,⟨(R Z2427 u43 43),Z6250,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3530,Z7100,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3837,Z7404,Z141⟩,⟨Z922,(R Z5065 u84 84),Z922,Z922⟩,⟨Z1822,(R Z5634 u117 117),Z1822,Z1822⟩,⟨Z2681,Z6714,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z336 7),Z4222,(R Z7632 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5170 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5748 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3045 121),Z6810,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z551,Z4496,Z7831,Z551⟩,⟨Z1390,Z5305,Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z6002,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3373,(R Z6899 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R Z4715 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u94 94),Z5437,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u46 Z2458 46),Z6346,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3606,Z7157,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7226,(R u65 Z21 65)⟩,⟨(R u78 Z798 78),(R Z4780 u117 117),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1724,Z5472,Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6450,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3931,Z7473,(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R Z5094 u84 84),Z976,Z976⟩,⟨(R Z1867 u116 116),Z5666,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2850 u56 56),Z6745,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z387,(R Z4296 u90 90),Z7717,Z387⟩,⟨(R Z1205 u56 56),(R Z5202 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2062 120),(R Z5785 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3231,(R Z6839 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z591 108),Z4567,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5350 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u46 Z2296 46),Z6090,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3434,(R Z6992 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,Z7257,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z4834 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R Z5504 u117 117),Z1755,Z1755⟩,⟨Z2613,(R Z6542 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z293 78),Z4026,Z7547,(R u78 Z293 78)⟩,⟨(R u93 Z1060 93),(R Z5126 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1925,Z5696,Z1925,Z1925⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6772,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z440,Z4364,(R Z7756 u28 28),Z440⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5251,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2117 121),Z5837,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3294 126),(R Z6861 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4643,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1586,(R Z5374 u90 90),Z1586,Z1586⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6182,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3500,Z7046,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,(R Z7285 u116 116),(R u65 Z69 65)⟩,⟨Z885,Z4887,Z885,Z885⟩,⟨(R Z1790 u43 43),Z5612,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2661 u116 116),Z6626,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4166 u84 84),(R Z7592 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5147 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5728 u117 117),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z6793,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z522,Z4467,Z7802,Z522⟩,⟨Z1374,Z5287,Z1374,Z1374⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5954,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3326,Z6886,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z4676,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5401 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z6294,Z2431,Z2431⟩,⟨Z3546,Z7121,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z162,Z3859,Z7416,Z162⟩,⟨Z935,(R (R Z5073 u84 84) u90 90),Z935,Z935⟩,⟨Z1830,(R Z5639 u117 117),Z1830,Z1830⟩,⟨(R Z2689 u56 56),Z6719,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4232,(R (R Z7650 u28 28) u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5176 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5763,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),Z6815,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z575,Z4508,(R Z7848 u116 116),Z575⟩,⟨Z1426,(R Z5316 u90 90),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6022 u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3382,Z6911,Z3382,Z3382⟩⟩,⟨⟨Z776,(R Z4751 u84 84),Z776,Z776⟩,⟨(R u1 Z1666 1),Z5447,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2486 108),Z6366,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3615,(R Z7170 u116 116),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42971 ok42971)
