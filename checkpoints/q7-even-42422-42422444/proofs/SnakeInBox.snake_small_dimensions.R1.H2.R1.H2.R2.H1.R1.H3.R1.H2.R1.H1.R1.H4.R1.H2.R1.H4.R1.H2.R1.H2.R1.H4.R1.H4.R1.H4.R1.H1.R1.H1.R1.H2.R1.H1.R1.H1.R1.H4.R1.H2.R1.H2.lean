import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s39418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 8560262115688654241824) (lf 90117)) (node (lf 88859811120685952352403462) (lf 954848888546885656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 8043699252721969889338) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025212121) (lf 7010483398720960593928) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1155085) (lf 3318163) (lf 8560289140584953397286) (lf 1155085)) (node (lf 4228243495) (lf 1008926169741606936) (lf 4228243495) (lf 4228243495)) (node (lf 14832738501) (lf 116561655005256) (lf 14832738501) (lf 14832738501)) (node (lf 131407143297191) (lf 8191327221019652587528) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 7516389383) (lf 8781650082664010203198) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 8265060165114212745244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990910679573217476) (lf 125358553464916) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1957999) (lf 8560199054298754662412) (lf 1957999) (lf 1957999))) (node (node (lf 14832378013) (lf 963882479503720524) (lf 14832378013) (lf 14832378013)) (node (lf 1153027620231119024) (lf 9150539918246993887276) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008925627905638600) (lf 1044912087619141644) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1153058409375531192) (lf 7010483408616565243930) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1204359) (lf 3424567) (lf 855780690384781348) (lf 1204359)) (node (lf 3288637449) (lf 11543085080) (lf 3288637449) (lf 3288637449)) (node (lf 13490512069) (lf 9150611983537613340730) (lf 13490512069) (lf 13490512069)) (node (lf 6913040483) (lf 1044909887320260616) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046286980775231620) (lf 3309935) (lf 7453340386469849055280) (lf 7527046286980775231620)) (node (lf 7583703087) (lf 917528) (lf 7583703087) (lf 7583703087)) (node (lf 1958095) (lf 136352864600136) (lf 1958095) (lf 1958095)) (node (lf 66527500755017) (lf 6272586616372495335436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84023517438318590189256710) (lf 85771236016156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178115550791936065562) (lf 8412697168098940895260) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976631495) (lf 9150621006130030886998) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007715) (lf 828750302432985110) (lf 1007715) (lf 1007715))) (node (node (lf 12819112095) (lf 1008923973335646294) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 7084387493895012302902) (lf 15235375299) (lf 15235375299)) (node (lf 999920078253867210) (lf 972874284387729456) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249018049) (lf 882806692369694746) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122437) (lf 3178821) (lf 1044943972181000228) (lf 1122437)) (node (lf 11611234467) (lf 1026926274868150296) (lf 11611234467) (lf 11611234467)) (node (lf 14564270217) (lf 9150503900445091135552) (lf 14564270217) (lf 14564270217)) (node (lf 107598678076773038304280612) (lf 7010555456314998652936) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1695883) (lf 3473785) (lf 909831590682116158) (lf 1695883)) (node (lf 3959873587) (lf 8043600157037493141532) (lf 3959873587) (lf 3959873587)) (node (lf 113263389507728) (lf 981896876469731404) (lf 113263389507728) (lf 113263389507728)) (node (lf 136904835899593) (lf 8560009903114404757516) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1261056276323049480) (lf 918834388602028086) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 35738356244535) (lf 7084369473998944649260) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348809) (lf 9150612004428334268512) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 7305658333195195957270) (lf 2023543) (lf 2023543))) (node (node (lf 53330676293657) (lf 1035951068658057312) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840344261) (lf 7896161326730020814902) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305051) (lf 7969624018563054534664) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4899151881) (lf 3539277) (lf 891813892429758502) (lf 4899151881)) (node (lf 90673421238059478307602444) (lf 1117004865827602456) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 125357211287616) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798886) (lf 7231979435594699227144) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715085) (lf 100064886702104) (lf 999917876880851032) (lf 10805715085)) (node (lf 65425170161687) (lf 7822284264148849655836) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698569923) (lf 8486466160781729382484) (lf 14698569923) (lf 14698569923)) (node (lf 130857723052202) (lf 7969759128750899150860) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 8043618171440365453450) (lf 12483354682) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 9150449846254446313516) (lf 35738356162593) (lf 35738356162593)) (node (lf 103972048137830297584173128) (lf 720650715424620552) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1693419988264583272) (lf 972878684648833046) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1008911880453062800) (lf 15436144742) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687899719) (lf 125356540198966) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025195727) (lf 6125012661583527231496) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326231) (lf 972878685319921696) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3408169) (lf 765703198936973348) (lf 155659)) (node (lf 127005875364007) (lf 1035913683047514136) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 8043735281518988918842) (lf 48933166964805) (lf 48933166964805)) (node (lf 123710025179297) (lf 7969714090555602108424) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 8560081977201117233194) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1035951066443415576) (lf 11879702695) (lf 11879702695)) (node (lf 15906480269) (lf 119860189937736) (lf 15906480269) (lf 15906480269)) (node (lf 8781695141208057757862) (lf 8781695088973470040072) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161240211) (lf 196619) (lf 8191327254005001420868) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 112160655638556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 1117009263874408532) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040911023) (lf 5903651740395191353366) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214846491) (lf 1026932874555457612) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 117659287601196) (lf 1597507) (lf 1597507)) (node (lf 1117015867454554312) (lf 792721503602212896) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1007709) (lf 765696601867190298) (lf 1007709) (lf 1007709)))) (node (node (node (lf 1597579) (lf 3440955) (lf 972874282441244708) (lf 1597579)) (node (lf 1333122667527847972) (lf 1116992771199516696) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14564270279) (lf 126456320278586) (lf 14564270279) (lf 14564270279)) (node (lf 15369789635) (lf 828753600028393480) (lf 15369789635) (lf 15369789635))) (node (node (lf 385035) (lf 3457393) (lf 7305793455477668479024) (lf 385035)) (node (lf 4362477585) (lf 7379472334386467536924) (lf 4362477585) (lf 4362477585)) (node (lf 14966972615) (lf 8412670172889455689804) (lf 14966972615) (lf 14966972615)) (node (lf 62129454227529) (lf 7231817308207136849932) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 118209782210711) (lf 900814492534374444) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816351084699) (lf 8412724189696705167388) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609976533143) (lf 136353804124246) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 8191075027137100775446) (lf 679987) (lf 679987))) (node (node (lf 14966579355) (lf 1117010364392734806) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 7379562420672666271798) (lf 55531042054213) (lf 55531042054213)) (node (lf 999919527894007962) (lf 104465953677374) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 7969849208440028119066) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3211591) (lf 6494019617145101828134) (lf 1613957)) (node (lf 12550791339) (lf 12885426200) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 8412670166292385923136) (lf 1663051) (lf 1663051)) (node (lf 130307766132933) (lf 7969786148149640167432) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1433759) (lf 3219847) (lf 1071961177267748926) (lf 1433759)) (node (lf 1466531) (lf 7084387479601361141788) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 9150593979034708475980) (lf 1728595) (lf 1728595)) (node (lf 136355080093896) (lf 909804095509135372) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 85232590831888008332066826) (lf 963870384875814966) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405495) (lf 7527109346167288709164) (lf 106115691405495) (lf 106115691405495)) (node (lf 48934106505241) (lf 15033303136) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986798679) (lf 6494019608349008805910) (lf 7986798679) (lf 7986798679))) (node (node (lf 87046201075363972785569808) (lf 1035953267949748324) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125907571875973) (lf 9150539923744552026166) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305045) (lf 6124994647185017716744) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 8560036935707285307424) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900799099506311300) (lf 3473749) (lf 1044936279760633894) (lf 900799099506311300)) (node (lf 96768634470540) (lf 1026937269984591896) (lf 96768634470540) (lf 96768634470540)) (node (lf 12249124504285601153092) (lf 12885819456) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 128108608643239) (lf 8560145008904202862600) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 11879456905) (lf 112159514787864) (lf 1071978769453793374) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 864776897878818844) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726248130400632900) (lf 8412697198885266473044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194661) (lf 7453277316283856453644) (lf 7584194661) (lf 7584194661))) (node (node (lf 33537319477275) (lf 963875882433953856) (lf 33537319477275) (lf 33537319477275)) (node (lf 1441187618913386528) (lf 109962706092076) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 103972048137830297584074776) (lf 675616918174089228) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141303956299961) (lf 7231979443291280621590) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11476983971) (lf 917515) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 1116992771199991862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 122610245099679) (lf 7010456377123196321800) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195163) (lf 7969849211738563002400) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548883) (lf 3195179) (lf 891803990382395428) (lf 548883)) (node (lf 1035927981531652230) (lf 900814488306286616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 116560715481146) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101305049) (lf 765686706262540296) (lf 15101305049) (lf 15101305049))) (node (node (lf 112711552868493) (lf 3391845) (lf 855785096081817648) (lf 112711552868493)) (node (lf 12819226795) (lf 1035953265466703896) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 1026930673720262728) (lf 6375989323) (lf 6375989323)) (node (lf 1908841) (lf 6272568601973985820684) (lf 1908841) (lf 1908841))) (node (node (lf 1286277) (lf 819740903148535836) (lf 8560262136579375169606) (lf 1286277)) (node (lf 136902151184567) (lf 8412670146501176623132) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311441748167) (lf 9150566962934502342742) (lf 119311441748167) (lf 119311441748167)) (node (lf 1657386792662171752) (lf 7010456384819777716246) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2080595991) (lf 963886877818667092) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 1026915280557473836) (lf 13356277955) (lf 13356277955)) (node (lf 104576584825608357357961242) (lf 96765278027812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 892989) (lf 828753601236353050) (lf 892989) (lf 892989)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 108863999754276) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1008908577555300376) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 15504007331) (lf 8191102041038283653128) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 8191246178216592326704) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 8264916049926136627228) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101190349) (lf 116561923440716) (lf 15101190349) (lf 15101190349)) (node (lf 7047258185) (lf 8191048000041778364428) (lf 7047258185) (lf 7047258185))) (node (node (lf 963870386419851398) (lf 963864887317676076) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 102816283967642) (lf 1026906484464451612) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076770979996205891734) (lf 1026940569324912730) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 792716001010810902) (lf 2023603) (lf 2023603))) (node (node (lf 8191210140627843104918) (lf 1008926172627337306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 8412616117599299239990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241869901) (lf 5534653800828964536328) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 765699900402073632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3490121) (lf 7010555472807673069606) (lf 319495)) (node (lf 26941055131685) (lf 1008916274136809496) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256455500754599946) (lf 963875880890449984) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129757741859012) (lf 855785093397463048) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1187857) (lf 3441021) (lf 999906881764573252) (lf 1187857)) (node (lf 12282388627) (lf 8043618171436002656284) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 125358016593996) (lf 6107619411) (lf 6107619411)) (node (lf 16040960171) (lf 828753600296828940) (lf 16040960171) (lf 16040960171))) (node (node (lf 120407060603027) (lf 1008906378532012043) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911309471) (lf 102266124582956) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287332377) (lf 126459138850916) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130775) (lf 7010555464011580047382) (lf 16712130775) (lf 16712130775))) (node (node (lf 106113677893777) (lf 1117018061242564708) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 9150548930943806783542) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832803997) (lf 7010438362724686807048) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 7231916398394055458848) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106507) (lf 3178841) (lf 8560145025396877279270) (lf 106507)) (node (lf 129754184654988) (lf 14227767320) (lf 129754184654988) (lf 129754184654988)) (node (lf 13758980293) (lf 9150503904843137646664) (lf 13758980293) (lf 13758980293)) (node (lf 135805324288199) (lf 7969876220142187741192) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1450129) (lf 119855827861528) (lf 8191237178713918963774) (lf 1450129)) (node (lf 105015777091751) (lf 7822320292945868685340) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262711230532) (lf 8412724220483030745172) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7315693613) (lf 972878683977744396) (lf 7315693613) (lf 7315693613))) (node (node (lf 10478020867438799962124) (lf 918844280247222283) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115691323553) (lf 8412634126500250615852) (lf 106115691323553) (lf 106115691323553)) (node (lf 136903762043093) (lf 792710508485935116) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956185305) (lf 8191210135125922136086) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15235113123) (lf 16643981323) (lf 15235113123) (lf 15235113123)) (node (lf 118211393167559) (lf 7527136375461634375738) (lf 118211393167559) (lf 118211393167559)) (node (lf 1008928926708908190) (lf 7969687068957837836296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391773) (lf 7969876233336327274528) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 855777391849848868) (lf 1204357)) (node (lf 7046750245) (lf 1008900880973791256) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 119859250413626) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101272225) (lf 891787497707962376) (lf 15101272225) (lf 15101272225))) (node (node (lf 6346382602072256233604) (lf 3539301) (lf 999900284157935664) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 126451354222616) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 9150620998433449492552) (lf 7449862223) (lf 7449862223)) (node (lf 7047274597) (lf 8191029985643268849676) (lf 7047274597) (lf 7047274597))) (node (node (lf 116558702723204) (lf 963856091224653852) (lf 8781695132953935151192) (lf 116558702723204)) (node (lf 34638576115755) (lf 8043744272225569259548) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610110881943) (lf 9150593984532266614870) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007735) (lf 8559982887014198624278) (lf 1007735) (lf 1007735))) (node (node (lf 6375596055) (lf 1117009264881107028) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 126455380754476) (lf 13624729795) (lf 13624729795)) (node (lf 122610245066955) (lf 101166881873968) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105565) (lf 7010555466210603302938) (lf 2105565) (lf 2105565)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 972881979022753828) (lf 2483134469)) (node (lf 10994520700901422022666) (lf 900825483422728216) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668906181) (lf 109964048269376) (lf 128107668906181) (lf 128107668906181)) (node (lf 55531981545509) (lf 7305676339897124077576) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433745) (lf 3375481) (lf 8560289146082511536176) (lf 1433745)) (node (lf 864788446912544912) (lf 94568469331996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101173905) (lf 9150548943038434689100) (lf 15101173905) (lf 15101173905)) (node (lf 8121032777) (lf 6493974566855176880140) (lf 8121032777) (lf 8121032777))) (node (node (lf 48929945346057) (lf 1116987274648551468) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575917) (lf 1116978477548830748) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348821) (lf 14630649946) (lf 53332287348821) (lf 53332287348821)) (node (lf 135255098540210) (lf 999881586956861462) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 35736342732825) (lf 14630838362) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289283) (lf 8043699250522946633782) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510321693) (lf 6272523563778688778248) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 909815090625413152) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3342667) (lf 8560081975002093977638) (lf 1368199)) (node (lf 26941055082509) (lf 13422362648) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 8412724209487914467392) (lf 14698520779) (lf 14698520779)) (node (lf 61029942616103) (lf 972878683709308936) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731785) (lf 3383707) (lf 999907981276201030) (lf 2214731785)) (node (lf 1507506) (lf 9150422815860589019164) (lf 1507506) (lf 1507506)) (node (lf 14295916691) (lf 13691125836) (lf 14295916691) (lf 14295916691)) (node (lf 16040681643) (lf 6494019602851450667020) (lf 16040681643) (lf 16040681643))) (node (node (lf 120409073868947) (lf 1116992772206690358) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 7896071249239915102252) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66526963769417) (lf 1117019159479058534) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577650871) (lf 8191147084731138834454) (lf 16577650871) (lf 16577650871))) (node (node (lf 864779649745649808) (lf 15301959780) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670170696942895236) (lf 123157516910646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 105784551419033653416149022) (lf 8191029983444245594120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 8191147090228696973344) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155211) (lf 3359067) (lf 8191246172719034187814) (lf 1155211)) (node (lf 7449485359) (lf 1035945568885194776) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 8265096218100487585864) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407143526567) (lf 7969885227341442498568) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1237139) (lf 125351036649479) (lf 8560181067388035842110) (lf 1237139)) (node (lf 135802102669479) (lf 109961632350236) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916741) (lf 123159530176596) (lf 14295916741) (lf 14295916741)) (node (lf 1941677) (lf 7453376395475658784780) (lf 1941677) (lf 1941677))) (node (node (lf 10478164998020239958028) (lf 13422878792) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 141300197695665) (lf 7896161321232462676012) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709622493385) (lf 909804098395127820) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153058410315186392) (lf 8560262110191096102934) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10773348923200854310916) (lf 837755296490422296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044291) (lf 105565599039546) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018337) (lf 6125039683181291503624) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 8191246169420499304480) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 8560289137286418513952) (lf 155653)) (node (lf 100617059360931) (lf 963856087935844376) (lf 100617059360931) (lf 100617059360931)) (node (lf 8486466157489772093574) (lf 8265060181606887161914) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15101321437) (lf 7231844327605877866504) (lf 15101321437) (lf 15101321437))) (node (node (lf 42333143965709) (lf 3375457) (lf 8781650069469870669862) (lf 42333143965709)) (node (lf 7449468967) (lf 1117012562409111576) (lf 7449468967) (lf 7449468967)) (node (lf 15906480325) (lf 8265105225299742343240) (lf 15906480325) (lf 15906480325)) (node (lf 135805189808295) (lf 8560262102494514708488) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013723795) (lf 9060614168) (lf 7969885260326791331908) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8412634117704157593628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1035944470044786772) (lf 1761367) (lf 1761367)) (node (lf 1648379043718479918) (lf 8781559983183671934988) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14832345229) (lf 981896874993221643) (lf 14832345229) (lf 14832345229)) (node (lf 1153027620231119008) (lf 116559775957036) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117015867454570708) (lf 792716006044074006) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1007707) (lf 7305631313796454940698) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597575) (lf 3522871) (lf 882802288551657508) (lf 1597575)) (node (lf 7046832165) (lf 864791188308672536) (lf 7046832165) (lf 7046832165)) (node (lf 119310502125765) (lf 125356808634426) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778806307) (lf 1071931485487136776) (lf 6778806307) (lf 6778806307))) (node (node (lf 139275) (lf 3342703) (lf 7969849220534656024624) (lf 139275)) (node (lf 4362477613) (lf 16643981336) (lf 4362477613) (lf 4362477613)) (node (lf 13893198023) (lf 7896161338824648720460) (lf 13893198023) (lf 13893198023)) (node (lf 8121032807) (lf 6493947545257412608012) (lf 8121032807) (lf 8121032807))) (node (node (lf 84023517546408279848181766) (lf 10470088732) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911276715) (lf 981870488190664732) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631447) (lf 126458199326806) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007699) (lf 7010483406417541988374) (lf 1007699) (lf 1007699))) (node (node (lf 14966595743) (lf 1026938371845161046) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 7822257256844736544822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 999920078253867162) (lf 972874284790382640) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17248821441) (lf 909828290133966874) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 999917870841004068) (lf 13221568645)) (node (lf 12550774955) (lf 1035933474257109016) (lf 12550774955) (lf 12550774955)) (node (lf 15638012041) (lf 112163071557696) (lf 15638012041) (lf 15638012041)) (node (lf 107598678076771388835266596) (lf 7231916385199915925512) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302663) (lf 3506553) (lf 972881985465417790) (lf 1302663)) (node (lf 3691405331) (lf 8412535038512355262492) (lf 3691405331) (lf 3691405331)) (node (lf 123159128408208) (lf 119860458373196) (lf 123159128408208) (lf 123159128408208)) (node (lf 1117020816129425608) (lf 765688905285795852) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1269787) (lf 918834388870463542) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 7822239236948668891180) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769431) (lf 125359358771296) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 7969741119849947774998) (lf 8121147495) (lf 8121147495))) (node (node (lf 87046200935750735069642768) (lf 15033491552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713432342661) (lf 8043735279319965663286) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853205) (lf 5682272789415183171592) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 909828290939273254) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 13690830872) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1035933474928508992) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214755541699262988326) (lf 7305766411889671651336) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11879456909) (lf 102263909990424) (lf 1044953873154637912) (lf 11879456909)) (node (lf 11437260579116744491030) (lf 7896071240443822080028) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569875) (lf 963886876006727764) (lf 14698569875) (lf 14698569875)) (node (lf 129757540335786) (lf 8191120057635816423436) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 8043618172539877081226) (lf 12482723851) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187619047702576) (lf 105564659515436) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 103971162662587912732344344) (lf 747672313188892680) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1693419988264583256) (lf 999900282413105174) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1335331) (lf 15435874315) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1035927977370370102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025195679) (lf 6272586614173472079880) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490073) (lf 999900283084193824) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286731) (lf 3457321) (lf 792724797103849508) (lf 286731)) (node (lf 819750800901554310) (lf 85769423388696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 8265096210403906191418) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248821471) (lf 8191075019440519381000) (lf 17248821471) (lf 17248821471))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 1044936280029069354) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 123152819290136) (lf 12819243183) (lf 12819243183)) (node (lf 8707854107422429315212) (lf 9150593976835685220424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9076843046387410583718) (lf 5682272791614206427148) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1286291) (lf 1138712) (lf 8560262135479863541828) (lf 1286291)) (node (lf 9076653868811560468630) (lf 7896161312436369653788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 14227996756) (lf 52232641372183) (lf 52232641372183)) (node (lf 131407076245678) (lf 693636808403271702) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214846487) (lf 13690830859) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 119858310889516) (lf 4765294659) (lf 4765294659)) (node (lf 1794139) (lf 855771897982861344) (lf 1794139) (lf 1794139)) (node (lf 1007677) (lf 792718200034066458) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1044931877552914468) (lf 1335443)) (node (lf 1333122666856742920) (lf 12214255640) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 15638012103) (lf 1116994970223247418) (lf 15638012103) (lf 15638012103)) (node (lf 15369789603) (lf 7010510420318724866056) (lf 15369789603) (lf 15369789603))) (node (node (lf 647179) (lf 3482023) (lf 7969876242132420296752) (lf 647179)) (node (lf 7583834161) (lf 7527046286976412385308) (lf 7583834161) (lf 7583834161)) (node (lf 16040714439) (lf 8486457149184428113996) (lf 16040714439) (lf 16040714439)) (node (lf 7584161893) (lf 7305604284502109274124) (lf 7584161893) (lf 7584161893))) (node (node (lf 819742003734659206) (lf 900814488306286603) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155454634) (lf 1008892085954936860) (lf 104466155454634) (lf 104466155454634)) (node (lf 9076798002144061571270) (lf 8412724223781565628506) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111830139851395718072385586) (lf 8560009908611962896406) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819095703) (lf 14362402902) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 7527136373262611120182) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810525) (lf 882809988824203326) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 8191264180520473935898) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3227975) (lf 828755801064947750) (lf 1105927)) (node (lf 12550758563) (lf 954873077803057176) (lf 12550758563) (lf 12550758563)) (node (lf 50033081294923) (lf 954868681635692608) (lf 50033081294923) (lf 50033081294923)) (node (lf 1062977070778040516) (lf 8191147077034557440008) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1695903) (lf 3375485) (lf 891820490707484740) (lf 1695903)) (node (lf 1466515) (lf 7379535384781250838556) (lf 1466515) (lf 1466515)) (node (lf 5839167571) (lf 123158993305676) (lf 5839167571) (lf 5839167571)) (node (lf 136355080077512) (lf 972854491231846412) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 102815008792731) (lf 981884783385329718) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 7822257251347178405932) (lf 106115691405487) (lf 106115691405487)) (node (lf 66526426882073) (lf 136354475212896) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798647) (lf 828755799991205910) (lf 7986798647) (lf 7986798647))) (node (node (lf 106113677910173) (lf 125353386180708) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377247941) (lf 116560447045686) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305037) (lf 6272568599774962565128) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 6494019613846566944800) (lf 3162383) (lf 3162383)))) (node (node (node (lf 109960357789828) (lf 3490133) (lf 1071957877524906022) (lf 109960357789828)) (node (lf 129754184655018) (lf 1035944469373550616) (lf 129754184655018) (lf 129754184655018)) (node (lf 12249124504285601153036) (lf 136352327729216) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 135805726957799) (lf 8781505937789120135176) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1187977) (lf 116557292929048) (lf 1071984267011932264) (lf 1187977)) (node (lf 11437512784544503480342) (lf 9150449837458353291292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12544308438262711230546) (lf 981901274516242516) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7584194637) (lf 7969786150348663422988) (lf 7584194637) (lf 7584194637))) (node (node (lf 51129505521691) (lf 12886007872) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691389105) (lf 7822338316140471222316) (lf 106115691389105) (lf 106115691389105)) (node (lf 103972048137830297449857048) (lf 720652914045222924) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905775456473) (lf 7305766419586253045782) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013854883) (lf 1138800) (lf 12013854883) (lf 12013854883)) (node (lf 113812943986883) (lf 12214730806) (lf 113812943986883) (lf 113812943986883)) (node (lf 1008928926708973774) (lf 7231817306008113594376) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244315) (lf 8191210140623480274976) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 972868784883023908) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 918828887084204056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 9150548933142830039098) (lf 57729259986953) (lf 57729259986953)) (node (lf 123709890961569) (lf 792708304429416456) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 95118293049477) (lf 3424613) (lf 882806693846089776) (lf 95118293049477)) (node (lf 16040452267) (lf 125351842578456) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 9150611991234194735176) (lf 7449731147) (lf 7449731147)) (node (lf 62129454243941) (lf 6493929530858903093260) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14295474309) (lf 819740903416971292) (lf 8560289158177139441734) (lf 14295474309)) (node (lf 16711688377) (lf 954848890426392604) (lf 16711688377) (lf 16711688377)) (node (lf 119311441748119) (lf 119861129461846) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510992432) (lf 7305604289999667413014) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4228112411) (lf 981901276328181844) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 9150611975841031946284) (lf 13624713411) (lf 13624713411)) (node (lf 104576584825608357357895706) (lf 792724801734443046) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 761917) (lf 6494019610548032061466) (lf 761917) (lf 761917)))) (node (node (node (lf 872488965) (lf 3375425) (lf 118759604551716) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 102262098051096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270277) (lf 7896107289032050409536) (lf 14564270277) (lf 14564270277)) (node (lf 1859779) (lf 8560036922513145774088) (lf 1859779) (lf 1859779))) (node (node (lf 1187979) (lf 3473779) (lf 8560181059691454447664) (lf 1187979)) (node (lf 864788446912544912) (lf 8412490002516081475612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101190345) (lf 8265105227498765598796) (lf 15101190345) (lf 15101190345)) (node (lf 66528037642313) (lf 8781343810401557757964) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7896026205551422750854) (lf 1008900883859898412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575931) (lf 9150611967044938924060) (lf 4362575931) (lf 4362575931)) (node (lf 9076798002144061472918) (lf 9150612001129799385178) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859795) (lf 101165136379926) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 1026940571136852058) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 9150485880549023481910) (lf 112713432342723) (lf 112713432342723)) (node (lf 6241869853) (lf 5682227753418909384712) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 792721498568949792) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3162443) (lf 7305703377987562766374) (lf 581639)) (node (lf 26941055131661) (lf 1026930672914726936) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 9150548936441364922432) (lf 13893214411) (lf 13893214411)) (node (lf 129757943210180) (lf 882806691161735176) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 1140957193) (lf 3473789) (lf 1044942878038360132) (lf 1140957193)) (node (lf 12550824099) (lf 8264979100320919928860) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 9150621000632472748108) (lf 14430150867) (lf 14430150867)) (node (lf 15906463915) (lf 7453232280287582666764) (lf 15906463915) (lf 15906463915))) (node (node (lf 120409073885339) (lf 1008906381418037302) (lf 120409073885339) (lf 120409073885339)) (node (lf 7084410014100092207262) (lf 7379562415175108132908) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 66526426865737) (lf 1117018059967430756) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130743) (lf 7231916392896497319958) (lf 16712130743) (lf 16712130743))) (node (node (lf 123705863938193) (lf 15301640199) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172896167502018) (lf 117659958689846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832738461) (lf 7305586267904576503816) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 7305703374689027883040) (lf 3293455) (lf 3293455)))) (node (node (node (lf 221195) (lf 3227993) (lf 7305793449980110340134) (lf 221195)) (node (lf 1433647) (lf 981902372551442456) (lf 1433647) (lf 1433647)) (node (lf 14832738507) (lf 112163608428616) (lf 14832738507) (lf 14832738507)) (node (lf 135805324288167) (lf 8191237149027105013768) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1204243) (lf 119856096296984) (lf 8560172060188781084734) (lf 1204243)) (node (lf 105015777091735) (lf 8043681221830785957916) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530437) (lf 8486511196778003169364) (lf 119311307530437) (lf 119311307530437)) (node (lf 7315497005) (lf 7453340366678639755276) (lf 7315497005) (lf 7315497005))) (node (node (lf 10478164998020239958042) (lf 954873077803057163) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 141300197744817) (lf 918828889500385324) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709622509769) (lf 855760903269236748) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956185273) (lf 8560145016600784257046) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1017911383730471075) (lf 16644137080) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 127007486189767) (lf 7822284280641524072506) (lf 127007486189767) (lf 127007486189767)) (node (lf 1008928926440472734) (lf 8559982879317617229832) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440925) (lf 8560172043696106668064) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 972870983906312228) (lf 1335429)) (node (lf 3288653833) (lf 1026915279751708696) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745161) (lf 9150593969139103825978) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248821409) (lf 909801896485879816) (lf 17248821409) (lf 17248821409))) (node (node (lf 7526974222789667537028) (lf 3359079) (lf 1044936280431722544) (lf 7526974222789667537028)) (node (lf 1450033) (lf 1117019159478976536) (lf 1450033) (lf 1450033)) (node (lf 1695947) (lf 126457259802696) (lf 1695947) (lf 1695947)) (node (lf 66528037642343) (lf 5903651734897633214476) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1237015) (lf 981870489734168604) (lf 8781695136252470034526) (lf 1237015)) (node (lf 34638576050203) (lf 8265105201110486532124) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415303) (lf 123159664394326) (lf 135804250415303) (lf 135804250415303)) (node (lf 974947) (lf 720658406167543830) (lf 974947) (lf 974947))) (node (node (lf 6375858207) (lf 14228185172) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 1116987273641852972) (lf 14161600707) (lf 14161600707)) (node (lf 122610245066907) (lf 101166881923120) (lf 122610245066907) (lf 122610245066907)) (node (lf 1941725) (lf 7305703371390492999706) (lf 1941725) (lf 1941725)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 999903577189629988) (lf 4630618117)) (node (lf 102816082665643) (lf 954868679756480536) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502109321) (lf 7822338327135587500096) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731139018789) (lf 7969759126551875895304) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695889) (lf 3408249) (lf 8781695110963702595632) (lf 1695889)) (node (lf 105564995960976) (lf 7084369465202851627036) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101141137) (lf 117661435084876) (lf 15101141137) (lf 15101141137)) (node (lf 136904835916005) (lf 7010483400919983849484) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 48930482233353) (lf 11543085067) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362575901) (lf 10469900316) (lf 4362575901) (lf 4362575901)) (node (lf 48934106603593) (lf 136354072559706) (lf 48934106603593) (lf 48934106603593)) (node (lf 991349) (lf 1044917583901655062) (lf 991349) (lf 991349))) (node (node (lf 53328528777241) (lf 14630469643) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 8265060179407863906358) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241820749) (lf 6493884492663606050824) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 972865486348124192) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3375437) (lf 8781442903887011250214) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 954875276826345496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 1008911877164236864) (lf 14698537163) (lf 14698537163)) (node (lf 57731273252903) (lf 999900281473581064) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473609) (lf 85771235328024) (lf 1044943977549987910) (lf 3288473609)) (node (lf 1499191) (lf 102265050841116) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 136353133035596) (lf 14698602707) (lf 14698602707)) (node (lf 15235375275) (lf 828755799320117260) (lf 15235375275) (lf 15235375275))) (node (node (lf 6862900449933387776138) (lf 12214919222) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144030826654) (lf 8265006130714777223212) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332287234073) (lf 15435956326) (lf 53332287234073) (lf 53332287234073)) (node (lf 1117028512710705334) (lf 8560081966206000955414) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1008894837821505680) (lf 126452897808486) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 8486529194683838267446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12913153249393488019486) (lf 8559964864919107715080) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227927) (lf 8560081971703559094304) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1269899) (lf 3391835) (lf 8560181054193896308774) (lf 1269899)) (node (lf 3154468903) (lf 117655261069336) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 8412670170690432434248) (lf 112713566560397) (lf 112713566560397)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269907) (lf 125353386082328) (lf 8191327250706466537534) (lf 1269907)) (node (lf 135802102669463) (lf 7822338307344378200092) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832836821) (lf 8486529211176512684116) (lf 14832836821) (lf 14832836821)) (node (lf 15906676941) (lf 8191246158425383026700) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805813403) (lf 13422362635) (lf 10805813403) (lf 10805813403)) (node (lf 141300197695649) (lf 8265096202707324796972) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904298930389) (lf 909804098797781004) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058410315186360) (lf 8560289131788860375062) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1368103) (lf 864776894657298456) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 8412616119798322495546) (lf 127008023109831) (lf 127008023109831)) (node (lf 1585320401457348696) (lf 6272613635771236352008) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211553) (lf 8560181050895361425440) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3260711) (lf 8781650066171335786528) (lf 286725)) (node (lf 127005338427555) (lf 981870486713761816) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 9150503897146556252218) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15101321433) (lf 7305631303900850290696) (lf 15101321433) (lf 15101321433))) (node (node (lf 42334217805837) (lf 3408225) (lf 7010555475006696325162) (lf 42334217805837)) (node (lf 7449600047) (lf 14630469656) (lf 7449600047) (lf 7449600047)) (node (lf 13758931085) (lf 9150548940839411433544) (lf 13758931085) (lf 13758931085)) (node (lf 9076870068535266394310) (lf 8781623031379431981064) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161207443) (lf 136348502523928) (lf 8191246189211708604484) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 918820093407363100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 9150621005030519259220) (lf 52232775721031) (lf 52232775721031)) (node (lf 1648378493358686254) (lf 8560262104693537964044) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 990879889489084556) (lf 981896878281670732) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231053472) (lf 963864885774172204) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1117012018962530504) (lf 765696606900404250) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1007675) (lf 7453205266386399789082) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1204363) (lf 3359035) (lf 891809487940616228) (lf 1204363)) (node (lf 7046733833) (lf 954863182198259736) (lf 7046733833) (lf 7046733833)) (node (lf 128106595147973) (lf 1035930176393625658) (lf 128106595147973) (lf 128106595147973)) (node (lf 15504023779) (lf 6272640657369000624136) (lf 15504023779) (lf 15504023779))) (node (node (lf 647185) (lf 3408241) (lf 8191210149419573297200) (lf 647185)) (node (lf 7583703085) (lf 6862963500321660567580) (lf 7583703085) (lf 7583703085)) (node (lf 14966972619) (lf 8043735291414593568844) (lf 14966972619) (lf 14966972619)) (node (lf 7047274569) (lf 828747003226963980) (lf 7047274569) (lf 7047274569))) (node (node (lf 84023517546408279781031942) (lf 10469212171) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276699) (lf 9150566931048665137180) (lf 105015911276699) (lf 105015911276699)) (node (lf 118211661586583) (lf 1117010363386036310) (lf 118211661586583) (lf 118211661586583)) (node (lf 811091) (lf 7231844335302459260950) (lf 811091) (lf 811091))) (node (node (lf 10671579287) (lf 1035945571099918422) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 9150422830154240180278) (lf 1613893) (lf 1613893)) (node (lf 999920078253801626) (lf 1044931878828441648) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 141303889002688) (lf 999900282681540634) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 1155205) (lf 3342661) (lf 1044953867785797668) (lf 1155205)) (node (lf 102816082649251) (lf 105560632983576) (lf 102816082649251) (lf 102816082649251)) (node (lf 128107668906121) (lf 7896161332227578953792) (lf 128107668906121) (lf 128107668906121)) (node (lf 107598678076773038304034852) (lf 7305703361494888349704) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1433735) (lf 3539321) (lf 999903583229689918) (lf 1433735)) (node (lf 1499315) (lf 9150404801462079504412) (lf 1499315) (lf 1499315)) (node (lf 123159128375440) (lf 8412724216084984234060) (lf 123159128375440) (lf 123159128375440)) (node (lf 136355080093924) (lf 792710503452672012) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 50031738724379) (lf 954863185621057590) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 100067101294636) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287348761) (lf 1035951067114553440) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147479) (lf 8191102048734865047574) (lf 8121147479) (lf 8121147479))) (node (node (lf 87046201075363972919820304) (lf 15033171979) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377215173) (lf 8265096208204882935862) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853197) (lf 5903633718300100444168) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 7969741125347505913888) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79174032212100) (lf 3391829) (lf 972878685722574886) (lf 79174032212100)) (node (lf 130304007577771) (lf 963886874261880856) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132458639373) (lf 126456722931776) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407277777123) (lf 7969849198544423469064) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187981) (lf 109960223064088) (lf 1071975470918910040) (lf 1187981)) (node (lf 11437512784544503578662) (lf 8043645193033766928412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8043744303020015894674) (lf 9150548947436481200212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 130857051963562) (lf 8560054939110678544396) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1286173) (lf 12483387450) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702560) (lf 7822320301741961707564) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 103972048137830297584173080) (lf 765686711698407432) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1693419988130267224) (lf 1044936278686892054) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2885984291) (lf 136348502524016) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 9150620988537844842550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025162911) (lf 6493947543058389352456) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522841) (lf 1044936279357980704) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548875) (lf 3522857) (lf 101166210138148) (lf 548875)) (node (lf 1035923583015338118) (lf 10469212184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 954865383100809274) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321377) (lf 8560009900915381501960) (lf 15101321377) (lf 15101321377))) (node (node (lf 95118293082253) (lf 3539297) (lf 7969849217236121141290) (lf 95118293082253)) (node (lf 16040468655) (lf 1117015860944044056) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 123158724870216) (lf 1695823) (lf 1695823)) (node (lf 9076870068535266164902) (lf 5903633720499123699724) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295474323) (lf 774704906874748956) (lf 8560289157077627813956) (lf 14295474323)) (node (lf 12953526455) (lf 8043735265026314502172) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151126) (lf 136353669906516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856913457) (lf 6493947550754970746902) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4228128799) (lf 13691347020) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 9150593961442522431532) (lf 5033730115) (lf 5033730115)) (node (lf 52232909840411) (lf 972865488697360416) (lf 52232909840411) (lf 52232909840411)) (node (lf 958557) (lf 891797393312612378) (lf 958557) (lf 958557)))) (node (node (node (lf 1597587) (lf 3277119) (lf 1071953475719790628) (lf 1597587)) (node (lf 1333122667527847944) (lf 864793387331960856) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 13490512009) (lf 12483166266) (lf 13490512009) (lf 13490512009)) (node (lf 1892579) (lf 7305658325498614562824) (lf 1892579) (lf 1892579))) (node (node (lf 385055) (lf 3539313) (lf 8560172052492199690288) (lf 385055)) (node (lf 7583703057) (lf 7895981168451274506268) (lf 7583703057) (lf 7583703057)) (node (lf 16040845519) (lf 954875278705459276) (lf 16040845519) (lf 16040845519)) (node (lf 66527500738633) (lf 7453178237092054122508) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 963857191810515078) (lf 900814492802809900) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 104466155454618) (lf 9150593952646429409308) (lf 104466155454618) (lf 104466155454618)) (node (lf 8191327264458147414166) (lf 9150593986731289870426) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 747680004066017302) (lf 2023651) (lf 2023651))) (node (node (lf 14966579351) (lf 14362001419) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943860034904130) (lf 864791191529979958) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321755) (lf 1044939575409836094) (lf 6510321755) (lf 6510321755)) (node (lf 3482023) (lf 8560262112390119358490) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 3260743) (lf 7010528451209908797478) (lf 73735)) (node (lf 6862972516324592599178) (lf 963880277192015896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 9150539929242110165056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129757943210210) (lf 8560081958509419560968) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 1695919) (lf 3391869) (lf 909834889216999492) (lf 1695919)) (node (lf 12550856883) (lf 7527109337371195686940) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 1026932872743518284) (lf 6107603027) (lf 6107603027)) (node (lf 16040960227) (lf 1044912086343516172) (lf 16040960227) (lf 16040960227))) (node (node (lf 120407194837147) (lf 981884783653765174) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405471) (lf 8412553061706957799468) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287332425) (lf 1035953266137808996) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986667575) (lf 7969759134248457289750) (lf 7986667575) (lf 7986667575))) (node (node (lf 123705863954589) (lf 125353654616164) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 8265105215404137693238) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101304989) (lf 6493929528659879837704) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 828759099197227040) (lf 3211535) (lf 3211535)))) (node (node (node (lf 109960827576454) (lf 3539285) (lf 7969849215037097885734) (lf 109960827576454)) (node (lf 1062946280693907596) (lf 116555749425176) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939107644646129676) (lf 7822338331533634011208) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407277777095) (lf 7305793433487435923464) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879587985) (lf 116557561364504) (lf 7305793463174249873470) (lf 11879587985)) (node (lf 101717107957927) (lf 105563585773596) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308436063486623812) (lf 9150566961834990714964) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7584194605) (lf 8560081960708442816524) (lf 7584194605) (lf 7584194605))) (node (node (lf 33537319477261) (lf 12885426187) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115691389089) (lf 8043699245025388494892) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622509781) (lf 720652914447876108) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775456441) (lf 7453340372176197894166) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15235080355) (lf 16643981319) (lf 15235080355) (lf 15235080355)) (node (lf 118210990497987) (lf 136351656640566) (lf 118210990497987) (lf 118210990497987)) (node (lf 8265145767599913156766) (lf 7305604282303086018568) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293467) (lf 8560145022098342395936) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1044926379994693668) (lf 1106053)) (node (lf 3288653861) (lf 954857684640038936) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745221) (lf 117660227125306) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101304993) (lf 101164196855816) (lf 15101304993) (lf 15101304993))) (node (node (lf 112711552835717) (lf 3457381) (lf 891813893100847152) (lf 112711552835717)) (node (lf 12819226791) (lf 1117018059967332376) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 125357748158536) (lf 6375989319) (lf 6375989319)) (node (lf 66527500755045) (lf 7453160222693544607756) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1745053) (lf 900805696441352220) (lf 8781650087062056714310) (lf 1745053)) (node (lf 136352328261814) (lf 9150539909450900865052) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610110881991) (lf 8412724221582542372950) (lf 122610110881991) (lf 122610110881991)) (node (lf 1657386792527921200) (lf 7453178242589612261398) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 6375596059) (lf 1008922874092453972) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 125355869110316) (lf 14161584323) (lf 14161584323)) (node (lf 104576584816600607743361050) (lf 792724802137096230) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020074998952721350716) (lf 828755800259641370) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 127555697704996) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 1116994970222805016) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15638012101) (lf 8412616123096857378880) (lf 15638012101) (lf 15638012101)) (node (lf 1859747) (lf 6494019600652427411464) (lf 1859747) (lf 1859747))) (node (node (lf 1187975) (lf 3506547) (lf 8191327243009885143088) (lf 1187975)) (node (lf 105564995961004) (lf 774704905331245084) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101173961) (lf 8412679180088710447180) (lf 15101173961) (lf 15101173961)) (node (lf 8121098345) (lf 6125039685380314759180) (lf 8121098345) (lf 8121098345))) (node (node (lf 18143619768329) (lf 1026915282369413164) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094124077) (lf 125354795368476) (lf 4094124077) (lf 4094124077)) (node (lf 9076798001593970114710) (lf 125358956118106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 891795194289356822) (lf 1859763) (lf 1859763))) (node (node (lf 18144022470681) (lf 119856096477274) (lf 18144022470681) (lf 18144022470681)) (node (lf 117111478853827) (lf 109963377180726) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510321749) (lf 630578717038575624) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 101165807468576) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122439) (lf 3195211) (lf 7969786164642314584102) (lf 1122439)) (node (lf 24741897609229) (lf 109958679560216) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 117660629778496) (lf 120410282221763) (lf 120410282221763)) (node (lf 1892455) (lf 891813890416492552) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3506557) (lf 1071964475802632260) (lf 2214731789)) (node (lf 12550824083) (lf 8412553052910864777244) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 126457528238156) (lf 14698586323) (lf 14698586323)) (node (lf 16040878283) (lf 7969741114352389636108) (lf 16040878283) (lf 16040878283))) (node (node (lf 120407194820755) (lf 1026920779927552054) (lf 120407194820755) (lf 120407194820755)) (node (lf 864796144299327662) (lf 7527136367765052981292) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 48933972287513) (lf 15301738596) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577781975) (lf 7305703369191469744150) (lf 16577781975) (lf 16577781975))) (node (node (lf 123708011454621) (lf 15301927012) (lf 123708011454621) (lf 123708011454621)) (node (lf 7822338331541218279556) (lf 119858981978166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 7453160220494521352200) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7453277327278972731424) (lf 3326223) (lf 3326223)))) (node (node (node (lf 352267) (lf 3277145) (lf 7969876236634862157862) (lf 352267)) (node (lf 3288719403) (lf 1008923970718318616) (lf 3288719403) (lf 3288719403)) (node (lf 15906480331) (lf 7896161336625625464904) (lf 15906480331) (lf 15906480331)) (node (lf 128108608413863) (lf 8560172030501967134728) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812127763) (lf 123154362794008) (lf 7969885257028256448574) (lf 1812127763)) (node (lf 135802505339063) (lf 8265042150715703230492) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368595) (lf 1008922872280514644) (lf 14564368595) (lf 14564368595)) (node (lf 1941733) (lf 7969849200743446724620) (lf 1941733) (lf 1941733))) (node (node (lf 85837127663781805736280076) (lf 963880280480464968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197744801) (lf 9150503889449974857772) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904298930391) (lf 882782501033508876) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956054201) (lf 8560172038198548529174) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6778298403) (lf 774704900767711256) (lf 6778298403) (lf 6778298403)) (node (lf 127008023060679) (lf 8412580091001303466042) (lf 127008023060679) (lf 127008023060679)) (node (lf 1004422578034032798) (lf 8781343808202534502408) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490077) (lf 7453376406470775062560) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1044928579017981988) (lf 1597573)) (node (lf 7046832167) (lf 94565516541976) (lf 7046832167) (lf 7046832167)) (node (lf 99135754527523827993837576) (lf 123157785346106) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9445746397716005191840) (lf 972852292208590856) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 7231979457584931782704) (lf 7527046280383705464964)) (node (lf 3288719405) (lf 15435874328) (lf 3288719405) (lf 3288719405)) (node (lf 1695943) (lf 1117002666804641864) (lf 1695943) (lf 1695943)) (node (lf 62129454243913) (lf 693631310845132812) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 30238650343447) (lf 981870490002604060) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665770) (lf 963856089681149980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441649815) (lf 9150611998930776129622) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 6125039690877872898070) (lf 974931) (lf 974931))) (node (node (lf 10805829787) (lf 14227767307) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 11543642156) (lf 15235342531) (lf 15235342531)) (node (lf 122610245001371) (lf 855780694075883568) (lf 122610245001371) (lf 122610245001371)) (node (lf 17181802716) (lf 7969786158045244817434) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 1044939574134423588) (lf 4630814725)) (node (lf 11745468587) (lf 963875879145439256) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 8043699256020504772672) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930162274341) (lf 8560054936911655288840) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1302667) (lf 3424633) (lf 882809992917844030) (lf 1302667)) (node (lf 105564995944592) (lf 7527091322972686172188) (lf 105564995944592) (lf 105564995944592)) (node (lf 123159128408264) (lf 8412697194487219961932) (lf 123159128408264) (lf 123159128408264)) (node (lf 128108608659657) (lf 7453205258689818394636) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1261056276323049494) (lf 11543863340) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 4094009373) (lf 136349911810076) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882133) (lf 8486529217773582450784) (lf 66526426882133) (lf 66526426882133)) (node (lf 958565) (lf 6494001593950499291158) (lf 958565) (lf 958565))) (node (node (lf 53330676293661) (lf 14630871130) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 918834387058524214) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241820701) (lf 7231754255613330292744) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 999887084515000352) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3391821) (lf 855785095410728998) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 1026932871938015256) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 123158187999296) (lf 14698504387) (lf 14698504387)) (node (lf 61029808365639) (lf 1044936277747367944) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288604689) (lf 94567328481304) (lf 1071965575314260038) (lf 3288604689)) (node (lf 34638307680279) (lf 7379562406379015110684) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430134467) (lf 8265105231896812109908) (lf 14430134467) (lf 14430134467)) (node (lf 130857723248842) (lf 7010528436916257636364) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 8043492070650799079562) (lf 12214255627) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 860289795624386718) (lf 8412580083304722071596) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66526963769369) (lf 136354877866086) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 855785094336987158) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453079196) (lf 126453166243942) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8412670172896167501956) (lf 1026920778115612726) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12913148743045081579550) (lf 5903651732698609958920) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277079) (lf 855785095008075808) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1400971) (lf 3244383) (lf 8191327237512327004198) (lf 1400971)) (node (lf 4228243499) (lf 1117010363385823256) (lf 4228243499) (lf 4228243499)) (node (lf 121509793849485) (lf 954873079682203720) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805726941383) (lf 8560181037701221892104) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1466515) (lf 125353654517784) (lf 8560262132181328658494) (lf 1466515)) (node (lf 105015642841255) (lf 7896125283639350624284) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368581) (lf 1026937270790029396) (lf 14564368581) (lf 14564368581)) (node (lf 15906676909) (lf 7969903243938975268876) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537361549) (lf 13422911560) (lf 10537361549) (lf 10537361549)) (node (lf 141300197630113) (lf 8412670155297269645356) (lf 141300197630113) (lf 141300197630113)) (node (lf 136903762026697) (lf 972854493581082636) (lf 136903762026697) (lf 136903762026697)) (node (lf 1153058410315055288) (lf 720660605190799386) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3691372583) (lf 900805692213133336) (lf 3691372583) (lf 3691372583)) (node (lf 7896134315035445444742) (lf 109963645616186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 12986944728738600517664) (lf 6493974564656153624584) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 8560199065293870940192) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 8781695102167609573408) (lf 548869)) (node (lf 127005875298467) (lf 1026906483658555416) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 112162668904506) (lf 1646665) (lf 1646665)) (node (lf 141302345490649) (lf 7453205256490795139080) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 7969786166841337839658) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1026943867054456856) (lf 11879702699) (lf 11879702699)) (node (lf 14832738445) (lf 117661166649416) (lf 14832738445) (lf 14832738445)) (node (lf 9076870068535266394278) (lf 8560289124092278980616) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013756563) (lf 1105944) (lf 8560181070686570725444) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 9150503880653881835548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775720983) (lf 126458065109076) (lf 52232775720983) (lf 52232775720983)) (node (lf 16040911055) (lf 8781650055176219508748) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302559) (lf 1008918476045942860) (lf 1302559) (lf 1302559)) (node (lf 1153027619828400288) (lf 9150548925446248644652) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1117015867454570696) (lf 792721503199559712) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007725) (lf 747682203089272858) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1335435) (lf 3391803) (lf 909823886718533668) (lf 1335435)) (node (lf 7046832137) (lf 963870381587218456) (lf 7046832137) (lf 7046832137)) (node (lf 110514274869385) (lf 9150620990736868098106) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876195) (lf 6494001586253917896712) (lf 1876195) (lf 1876195))) (node (node (lf 253963) (lf 3441009) (lf 8560145030894435418160) (lf 253963)) (node (lf 62126769446957) (lf 7084324429206577840156) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 8265096220299510841420) (lf 16040714443) (lf 16040714443)) (node (lf 66528037642341) (lf 7010456379322219577356) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 118209782145171) (lf 10470121500) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 119857237147676) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068487) (lf 14362214486) (lf 135804653068487) (lf 135804653068487)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059))) (node (node (lf 12819095707) (lf 117656804786262) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 102266795671606) (lf 55530505183301) (lf 55530505183301)) (node (lf 990912328639266970) (lf 104465953628222) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 1044936278955327514) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 1071984262045827108) (lf 13221601413)) (node (lf 11745452195) (lf 1116998268757737496) (lf 11745452195) (lf 11745452195)) (node (lf 8560262138234951729288) (lf 8265096213702441074752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474425541) (lf 7453277314084833198088) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695879) (lf 3187075) (lf 1044939579503476798) (lf 1695879)) (node (lf 1532083) (lf 100066027552796) (lf 1532083) (lf 1532083)) (node (lf 123158994157712) (lf 8486511192379956658252) (lf 123158994157712) (lf 123158994157712)) (node (lf 128108541542600) (lf 855760899175383052) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 85231410240267290920763402) (lf 954863185889493046) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893667069982) (lf 7084387488397454164012) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426882121) (lf 126458870415456) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147447) (lf 8560036930209727168534) (lf 8121147447) (lf 8121147447))) (node (node (lf 87046201075363972919787536) (lf 15033524320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111478853765) (lf 954863184077553718) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853149) (lf 675614713312362504) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 8191102054232423186464) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900799099506311300) (lf 3424597) (lf 999900283486847014) (lf 900799099506311300)) (node (lf 130304007577741) (lf 1008922871206674456) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 1116998268758130752) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608643271) (lf 8191210127429340741640) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805715081) (lf 109960491499544) (lf 1044957171689521246) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 8412580074508629049372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 117661971955796) (lf 1744981) (lf 1744981)) (node (lf 1941613) (lf 7010555458514021908492) (lf 1941613) (lf 1941613))) (node (node (lf 18143888236557) (lf 900825483422728203) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 9150485875051465343020) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 103972048106303450790821912) (lf 972852294557827080) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141303956299993) (lf 1071957876451164182) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2886000675) (lf 1106032) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 126456051843126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122610245099727) (lf 828747002958528520) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162395) (lf 1071957877122252832) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3162411) (lf 855775192826560548) (lf 286739)) (node (lf 1035927981061849222) (lf 864785690750451736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 9150539925943575281722) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345490593) (lf 747672307484622856) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 112710479126669) (lf 3375461) (lf 8560262121186212380714) (lf 112710479126669)) (node (lf 11745452199) (lf 15033171992) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 8486529204579442917448) (lf 5302214727) (lf 5302214727)) (node (lf 9076870067985174806694) (lf 675616912335618060) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1745043) (lf 774704907143184412) (lf 8191327255104513048646) (lf 1745043)) (node (lf 16711622839) (lf 8265096193911231774748) (lf 16711622839) (lf 16711622839)) (node (lf 103367511405016791359471638) (lf 981902374027870294) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129722695729) (lf 828747003898052630) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6375612447) (lf 963886877550231636) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 123156845821996) (lf 5033746499) (lf 5033746499)) (node (lf 104576584825608357357961290) (lf 1044923082735419424) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 893021) (lf 972862187813240858) (lf 893021) (lf 893021)))) (node (node (node (lf 1597603) (lf 3309887) (lf 104465953177636) (lf 1597603)) (node (lf 1333122667527831560) (lf 954865381221548056) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 128107668906183) (lf 136351925076026) (lf 128107668906183) (lf 128107668906183)) (node (lf 15504007363) (lf 7969741112153366380552) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 3359091) (lf 7969885249331675054128) (lf 647199)) (node (lf 106114751783085) (lf 8043555121041219354652) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893214409) (lf 9150539935839179931724) (lf 13893214409) (lf 13893214409)) (node (lf 8121032805) (lf 7969687071156861091852) (lf 8121032805) (lf 8121032805))) (node (node (lf 963870385950048390) (lf 954857688062918700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 104466155389082) (lf 123155772080156) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076798002144061571222) (lf 123159932829786) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 765694402843934742) (lf 2023635) (lf 2023635))) (node (node (lf 14966841503) (lf 14362435670) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 105565330604086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241869909) (lf 1044953869060997208) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 747685501624156192) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3342663) (lf 828759099599880230) (lf 188423)) (node (lf 1417261) (lf 981894675969933336) (lf 1417261) (lf 1417261)) (node (lf 12175202411205714526218) (lf 116561118134336) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 127558718603460) (lf 8781442887394336833544) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 972885284000301124) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 7822257242551085383708) (lf 12282388643) (lf 12282388643)) (node (lf 5704933443) (lf 9150611993433217990732) (lf 5704933443) (lf 5704933443)) (node (lf 16040960203) (lf 6494001588452941152268) (lf 16040960203) (lf 16040960203))) (node (node (lf 102814874558611) (lf 1008906381149601846) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309487) (lf 837764096207568940) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526963769429) (lf 9150621013826612281444) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 828759098526138390) (lf 16712130791) (lf 16712130791))) (node (node (lf 123708011454623) (lf 1117018060974129252) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 8412679167994082541622) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832804045) (lf 828744803935240200) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 7010555469509138186272) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138699) (lf 3359063) (lf 8191210143922015158310) (lf 1138699)) (node (lf 129753983303820) (lf 1117009263874179096) (lf 129753983303820) (lf 129753983303820)) (node (lf 12249124504285601103884) (lf 918844282663174216) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 131407277777063) (lf 7453367386077380771848) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1319057) (lf 117656804573208) (lf 7969876249829001691198) (lf 1319057)) (node (lf 101717107957911) (lf 7527172387765978988572) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879364) (lf 119860995244116) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7315693645) (lf 855785093665898508) (lf 7315693645) (lf 7315693645))) (node (node (lf 51129505521677) (lf 12886040640) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197744825) (lf 8265060173910305767468) (lf 141300197744825) (lf 141300197744825)) (node (lf 119311441764553) (lf 765688910721662988) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905775325369) (lf 7969849206241004863510) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013887651) (lf 16644104312) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 7379562422871689527354) (lf 127007083520195) (lf 127007083520195)) (node (lf 1008928926708973726) (lf 7453178234893030866952) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375389) (lf 7305793446681575456800) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 792726996127137828) (lf 1138821)) (node (lf 2617548809) (lf 963864884028997656) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 8412697184591615311930) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248821465) (lf 855758700152127496) (lf 17248821465) (lf 17248821465))) (node (node (lf 112711552966797) (lf 3506533) (lf 972878686393663536) (lf 112711552966797)) (node (lf 16040452263) (lf 15301640216) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1035937872975020104) (lf 7449731143) (lf 7449731143)) (node (lf 57731273498697) (lf 7969669056758351577100) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1745029) (lf 918820095219302428) (lf 8560289168072744091736) (lf 1745029)) (node (lf 1531963) (lf 116558702215196) (lf 1531963) (lf 1531963)) (node (lf 135804653084887) (lf 1008923971792142422) (lf 135804653084887) (lf 135804653084887)) (node (lf 974965) (lf 7969687076654419230742) (lf 974965) (lf 974965))) (node (node (lf 4228112407) (lf 1026937272601968724) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 9150620983040286703660) (lf 15235326147) (lf 15235326147)) (node (lf 122610379350219) (lf 882798993707925546) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105581) (lf 828759098794573850) (lf 2105581) (lf 2105581)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 130854232637476) (lf 4630585349)) (node (lf 10994520702001000833034) (lf 12482723864) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13490495625) (lf 900825486107148352) (lf 13490495625) (lf 13490495625)) (node (lf 1876069) (lf 7010528434717234380808) (lf 1876069) (lf 1876069))) (node (node (lf 1302673) (lf 3252619) (lf 8560262124484747264048) (lf 1302673)) (node (lf 97318457409680) (lf 9150359765465805717532) (lf 97318457409680) (lf 97318457409680)) (node (lf 13758963857) (lf 963882477960216652) (lf 13758963857) (lf 13758963857)) (node (lf 7584161865) (lf 6272613637970259607564) (lf 7584161865) (lf 7584161865))) (node (node (lf 48930482233367) (lf 94567060602924) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094124061) (lf 126454307012636) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 126458467762266) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 972859988789985302) (lf 1728691) (lf 1728691))) (node (node (lf 53328528793625) (lf 1117012563415990362) (lf 53328528793625) (lf 53328528793625)) (node (lf 125907571876035) (lf 7822338321638029361206) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510321741) (lf 6124949611188743929864) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 855771894291660832) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3244363) (lf 8191147093527231856678) (lf 1237127)) (node (lf 59926403964941) (lf 1117002666804314136) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980291) (lf 119859653066816) (lf 13758980291) (lf 13758980291)) (node (lf 61029942616135) (lf 909828288926007304) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 3539325) (lf 972886383511928902) (lf 3288473613)) (node (lf 1515699) (lf 837755300114546716) (lf 1515699) (lf 1515699)) (node (lf 14295916739) (lf 1117004865827897420) (lf 14295916739) (lf 14295916739)) (node (lf 16040878251) (lf 8191102043237306908684) (lf 16040878251) (lf 16040878251))) (node (node (lf 120409073901723) (lf 1035927978913873974) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299327646) (lf 7822284272944942678060) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 66526426865689) (lf 136354743648356) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781943) (lf 7969786155846221561878) (lf 16577781943) (lf 16577781943))) (node (node (lf 123708011454609) (lf 15301640203) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 1008906379606097974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690034775) (lf 7969669054559328321544) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 7969786161343779700768) (lf 3162391) (lf 3162391)))) (node (node (node (lf 614411) (lf 3342681) (lf 7969885243834116915238) (lf 614411)) (node (lf 4228259887) (lf 1026938369496236056) (lf 4228259887) (lf 4228259887)) (node (lf 13758980237) (lf 8043735289215570313288) (lf 13758980237) (lf 13758980237)) (node (lf 131407143526599) (lf 7453376393276635529224) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570224147) (lf 123154631229464) (lf 8191246185913173721150) (lf 5570224147)) (node (lf 101717107859607) (lf 8412616103305648078876) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804051) (lf 9150593983432754987092) (lf 14832804051) (lf 14832804051)) (node (lf 1941709) (lf 7453367388276404027404) (lf 1941709) (lf 1941709))) (node (node (lf 10478164998020038606860) (lf 1008916277022687304) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288670369) (lf 112161729380396) (lf 106115288670369) (lf 106115288670369)) (node (lf 136903762043081) (lf 891789700288266252) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904835801273) (lf 8191327228716233981974) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6778363941) (lf 819740897712504856) (lf 6778363941) (lf 6778363941)) (node (lf 118211393151171) (lf 9150449853951027707962) (lf 118211393151171) (lf 118211393151171)) (node (lf 1843297) (lf 720650709586149384) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 7969885240535582031904) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 101166881308708) (lf 1138823)) (node (lf 7046750217) (lf 1116987273641295896) (lf 7046750217) (lf 7046750217)) (node (lf 12101532535098123517960) (lf 1026922977138868282) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1859683) (lf 999873890375467016) (lf 1859683) (lf 1859683))) (node (node (lf 7527046286980976582794) (lf 3285391) (lf 7305766433879904206896) (lf 7527046286980976582794)) (node (lf 4362477615) (lf 136347495825432) (lf 4362477615) (lf 4362477615)) (node (lf 1827023) (lf 13422690376) (lf 1827023) (lf 1827023)) (node (lf 7584161895) (lf 6125012663782550487052) (lf 7584161895) (lf 7584161895))) (node (node (lf 47832447000599) (lf 1026906486276390940) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 117658213859356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804250415255) (lf 125358687682646) (lf 135804250415255) (lf 135804250415255)) (node (lf 974899) (lf 6493974572352735019030) (lf 974899) (lf 974899))) (node (node (lf 10805829783) (lf 14228217940) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 136350985551916) (lf 14161633475) (lf 14161633475)) (node (lf 120410684874907) (lf 855780694478536752) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018081) (lf 855785094605422618) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 972886377069330468) (lf 9463472261)) (node (lf 102815948431523) (lf 1008911876090232856) (lf 102815948431523) (lf 102815948431523)) (node (lf 15638143177) (lf 918839884616663104) (lf 15638143177) (lf 15638143177)) (node (lf 107598678076773038304280644) (lf 828759097586614280) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1433739) (lf 3449251) (lf 891817192172601406) (lf 1433739)) (node (lf 1466419) (lf 7822239228152575868956) (lf 1466419) (lf 1466419)) (node (lf 1008919579920498832) (lf 8486484170782192386124) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 136904835915977) (lf 7969714092754625363980) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1261056275853262856) (lf 837769595577647158) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1564735) (lf 6863008545114027376684) (lf 1564735) (lf 1564735)) (node (lf 48934106603545) (lf 1026943867859796064) (lf 48934106603545) (lf 48934106603545)) (node (lf 958549) (lf 828753600967917590) (lf 958549) (lf 958549))) (node (node (lf 53328528744465) (lf 1026943869671735392) (lf 53328528744465) (lf 53328528744465)) (node (lf 117111747322053) (lf 112162400469046) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 7453115184498247565320) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 1044923081459793952) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1677860873) (lf 3440973) (lf 882806693175001126) (lf 1677860873)) (node (lf 90673421238057828838834188) (lf 112157702848536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8043708269824413548682) (lf 1026926275673751616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029808136231) (lf 1071957875511640072) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 100064618266648) (lf 999910180299456586) (lf 9731940489)) (node (lf 34638307581975) (lf 7527136358968959959068) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 8412679184486756958292) (lf 14430134419) (lf 14430134419)) (node (lf 130857723248810) (lf 7453250294686092181516) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 8043618172539944263818) (lf 12214951990) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 864785693971841068) (lf 1581121) (lf 1581121)) (node (lf 66526426767385) (lf 16643981424) (lf 66526426767385) (lf 66526426767385)) (node (lf 13872496543863466164312) (lf 891813891356016662) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1008911880453079184) (lf 1117019160485757030) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 9150611981338590085174) (lf 1630279) (lf 1630279)) (node (lf 123710025195735) (lf 693629111821877256) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293463) (lf 891813892027105312) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1663115) (lf 3277151) (lf 8560262118987189125158) (lf 1663115)) (node (lf 7449468971) (lf 14362001432) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871693) (lf 9150539933640156676168) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805726941351) (lf 7969903241739952013320) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1728659) (lf 126452897726488) (lf 8560289153779092930622) (lf 1728659)) (node (lf 135801968320663) (lf 8043699236229295472668) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 9150611997831264501844) (lf 14832804037) (lf 14832804037)) (node (lf 15906480301) (lf 8191264172823892541452) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805813389) (lf 954875280517398604) (lf 10805813389) (lf 10805813389)) (node (lf 869299194036617376) (lf 954857686519414828) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904298930377) (lf 999876091345354764) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531562716496056) (lf 828750302701420570) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6912663591) (lf 918820090991050776) (lf 6912663591) (lf 6912663591)) (node (lf 8486430125394151096454) (lf 7822338323837052616762) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1585320401323098144) (lf 828750301493461000) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277089) (lf 8191327234213792120864) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p39418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f61cc917ca2430164890529385324862948c13b03854a3e3198030903322ac40c528d8f4644d2945c057033e04aa944c5770ea21de2943c0f900ae489c09552858f4644da8b9c60d22e54a0e30c81dc880b016c2025281834617d293fc5f10be649f626d85a6a4f71be4136527981de130242cc83110b11f9e46387e681af01c406b82590072021a93bc07b035249c293ac0fb006147de02a91f6a3db067c06747d181c247b2058c7d10161482e01f8055241549ce078849d019d49c6078926f893e033a900d2010115485e02d9216a4db015c8fb526b8c1214c20b1c07b02c549a642387b4915b22b441f883d06d11f3605888550f99499e1c78450a4cb212442ac8c910a9212e03e8287019d1f3e0308a848f9703b40ed400781621f2c3e788c7116e1ed44258063000e0f8a931c0e300b20a240675261a422071a92fc49f0be94976019808aa4b702ec15d47d58faa02c292cc04d026a04828a1c0b705c3032415b42dd85c20b748a15257854631a2918c7cb016122c646788b10e55201e9188806a4ab0d0451b5253809a00dc20c8062905b227c4165251816e032415d524f851648723f5c7db0fd5201602b819f1009204e4408812a49b03e4417484f819a1312417c057035a14640964345832601cc1a247ed9062213a1a2c345028e20bc44087eca4034804058524b8f9a02c28f5c31b016247ac0a35249a45e0da2923c0ed0575491602680d3010e018c921c7b90f8508ce18d8232a48316b426885d70b2148fe2eb8d42a47b0a2c1ac523b80ea08ca91cc1a7061548de40588c0a46b0ce41518368904f233c41352338fb61ff290ac0552429209602a8824a46322043e3522f917a20da916c289041548ae3b092298f2a22ec46788cc901722ac4055227816e030c8fb47638e7613342ab85af0ec51ebe3d7886a90f7233c43d522588561302911c2ab06c548860e085fe82c703ec0b148bd917e22f23e9c7d3016121964678864904b03a48fb47b386c61ecc412521f83aa0e1290ec1a706b9486e34a913ea3b703848ed52198942033a8f4c4ad0be1019602a8064a3c7015c0d591e2902308d405891e91021203e463880ea42f10b40364803916e200a90ac0e723ed484e02a804100cb03ac03252118ffa1ee645b87b8a41f015c402520d80ae06ac1798804a417037c03251f3809e02c48f98124a4132364412520781960d72033c04100cd1f0646487c0a2871cac3ca9143115d48164648810a40707541c352018f96231c3df47a9909e02c43d487d4a3ff1f3c05851fd81620f943e791fb916e212a8fcc38f0a160fa28fbc04100c947d603f849b019d1f6e45b87daa3e71f6c45b87cea3b701e40bf91da8faf231c3eb51dd816247743da51f188420f5a8f7c8470ff147b60bf81d88fd323243f44847918e211a8f5c7e923d323243e6415f80f6057a8f3c0b70565201607c812a8fbb1f7444f8804a3cb1f5c46387b4a3c70bcc09551e1887601aa8efc07b0202058a8eec8c70f95476e0228098a3b302e41ae406b80aa01aa454c7130f5b1eb445451d780c228828a9c04322a50d5e03d816286ab0d5c0648354a3ab032c1ac51d3877e208e2e785008f631ec441151d18ae21df28e7c1eb03da1ce28d8c5d3236147362be91cb8d7e1de23b1c4eb10d61d8c3d7c7af118547262dc81bb0bf9471e0a281728f5722f43d5883706c520ce3a9830f0ef91ece3d98832a38b0d9417391c39066207646c881ca38303342f951bf8e761d8a8dec5c50f3946ee08f82e6a3731fcc433c8bf10cd21e643c88d90fdd1f8e3d787e2a36f01842a48dd6a36b236443c51b381da0aca437c8d910dd46c60e8808f030946be3a68545235b047c28651ab852209328d4c72d234f15ec3cf8778a34b1d7c8d1c5fb098f22f445f8886897b12f405d84c6a343192c3cd8500a33f006401683d4a33b015407480648a670e64299519b8cce1ce28ccc79f0f01465e8bd877ea32b12a40d685290bd9464e05d80cb03b5464602d83ff0eaa0ff2033c05501ce019a8c7c84d231b227c3ee518b80b6128c8c4c3ff230f199c3388738a30b0b1c16c51838182031c01851818e7a19148bfc795112622fc468517d80b6128c1fe517b8ea217aa8bcc05b0ef21d3c3a88404a2ef03fc27251758e5a1ccc2975173893e068c2f651718f421e028b7c74f0efd45b6073916b80aa01920f0c0f9023107760f080b703b945a62bf8780a2cf1bfc3ce51658c1a458e24f84c4a2c3015421e8068a2bf0a34385453380fe128c22f452d8a661cbc296515d8c3618543ce515b8c16180c3ce5159893e131405b85f0a2af14bc29687550bdd454603f839322a117be24e805b08420e441ff45eb8bde032c2f55155893e17c28a9c05501d610dc033515188e2126c22f514f893a10b41fe514d8e6e0b628a5c79506c623344678834a2931d1c2ae8762a28f174c3ce51458f2a21e48a1c8d9119545060f4824ca27f1cec3b08641227b22ec448c8cf112144ee12d91398f2a206445588d2a26f1bfc89ac5cb0f3944ce25984bb019d44c639d87450a961d8a897c10902b944b6399872f0d161a1414b820aa2571cec3a38762a253312c19c8b7ea24f135c26c8030a24b1bb41538714a2471e14160834106660c72880d10121ee197c837512183d20a3c109511f854e1bb412d511d83fe08a23afc73b0ebd) (ReplayFast.packedGroup 6 0x1404399864aa75313548e953a783424e96148835aa747135428053a181ca130a1eec39907fd0f4e1e9801d07b94e7e45a939d8f5a1c529cdc0e501394e663bc872d0c994e5e39a8650a72b21ac46853938c3a126c93c53918f3e1e729c7c5ad0bf94e3622c9322a717054c94c538990ca224431f872509d111b62dd83ab08d94e1e3ac8534a70b0f2c3285383858e4e061218330a6ff189c36e537d8f4607541c1537b8b8a11642d053798b8e4dd29bbc7f511a14dd60a985a2a3430f148d053738c5600c29b8c86709d54dbe1488358a6db2214443886526d722f4275871d237d11ae375846aa6d30e9431f53678c5618a401853478b724d1a9b2c54f09d54d8e26a85a0a68316bc9a05361a45e0d929afc1d3039a033a9aec8bd22554d6e153825ca6b31bd43ce535784861b7a9aac7f30fee22f49a9c7950e3246fa9a8d2290ebd4d3e121832aa69b090c9a5c2c706554d2603b807108d54d1e0398071067606f40ba5345917a46fa9a1c7a30f394d062668594a43b0a44193921ca67f01dc2498852a363174c8d880cf00f2061299ec5c50b4d108e1c8842307f94cee023809aa66f4cdc72082851c9d49be0d180ef24dd22de027850b116e463c09253398c5a1b7299bc27904ee39aa99ac037081a0f94999d26900c542a699990af082e42a2999c40d082242aa998cf030cbe3be2997c03f0135179e2f384db0b414cb60d2810102b54cae37f848aa653166c89752b5810e4ad40e1532781d245860219160a64b0694095532389b617042ef85a0a64303ec0ce817b02b54ab637a92aca63f056c0af81090b414c7615b80cd09814c6e0d081dea63311040365317835e17ca98ac0f1056d4c4e37c82b6a51f18d49475311851a0aea33bc6770cfa1ce2987c58b0be94c362e8879ca61712d40345309873a0e6c39c51dba3b605fc0228267261147ae03a827d23d54c260c1915d26060772983d15d03b94c1646b83d4a6070df43ce5301893a0ffa97fc429080549ce1339272a5fb0de43ce52fb858a0b6297cc4a908094bde21283fea58b03c496252f580ae06ac06752f381c60aea978c06325df490c04452ed8c1a077a975c1ad02554ba637b86e2a5cf470c1b152e5802e45aa971c6270c954b862d688b2a5bf0a3415952dd851a0ada8f6c05723d94b6e2168068a5b3011404c52d78192076296ac0f105754b4e1b880ed25854b4606684bea59f03b426052cd8b9e1e72965c35925930d6c963c2cd06614b161b592c385160aea960c34d019d49c614581af24e14afe08c80fd05b14af638592bb8c5a1b8a95cc56f09a6474a95bc38b07c54a4e0d5805725254ad63e087faa567235c1ec52b18b761e52957c4ad11014ab631386e2a55718b434552a989520ff2953c43d00d54a9624e83fca547127425f52a1817202dc1ac418381ca060c243809aa53f4824465529d805e0f5a919c5f90a0e070c919812091030a6438547eb82421fac0a4470391021c0a94dc39108094a661638330a52f0e441ff5295893a1012939c4890139499e37c826aa4bb06ac9075259907a1e52922c1a103b148c6374888aa4030a641ac51f9872210941ec518b8dee1e728c4c0e5090a027288fc39107b123663ca883d06c9235e1cb83950e71235614c835a91a703bc25f4309861204b2467c7770d910c263ac830286030c043988308919b01c490048c980b64622463c399231508ce03a8232917f01dc93348b7892247e2455c0712489228e02d92729143062c92c464380e24972031c04d00c5164e3c185928b1f1e0c2c7444f8e7a190a0a3c073028d022e038808a847301d411c423580ea08d20a4c07302910f9602983e4810f01c404343e980ee113a1f1c05307c50f9e02983e88403014c1f3405180a20802092c04f0249048602781208247013c091444d80ee1132044c071011113b639f84ec89e31cfc27844ef8e7e13ba275c73f09d5114603b84508ec31cec3b0431d8f0a0c722cac7830b2916463c1859086431e14190431f8f0a0c7a3b2c73b0ec913a639f84e8846f01d411b489f8672447a322c73d0c8918fe39e863e8c831cf43204821917e2082449c8bf1125222e46788cc90bb233c42e4815919e20523f8c8cf0fe121ce45b887290a7231c918483f918e214a41ec83f107920ae41f882a903720fc40d480d907e20323fbc83f0fed1f9641f87e49113222c444486b911621aa428c88b10a11fd644587f4913b22ac44e4895915622523d3c8d90f4d226e46c889a906320c44514877906221da422c8311089220644088a090032204400487f913e21fa43ac89f10e91ffe44f87fe8027232400948439192210a3cac8d70f29234646a8794919b23343ca48cb91961e5245ac8d30f2922ce46887948e5722d439548af91661caa3d3c8af0e55004e3d38012a45b016491652418f0649028e6c74f239947463a891d0a35701f48d5514f80b6453a8b2c0ef22c9117e03f845e814301e4050409d80f20272105c0590415084e02c8212841f0164107420d80b20832108c0590421093603e824ca28301f48a043ff80b60ffa095c057025504c602b81308267015c099406d80aa01b204dc0790135026603c8098813f01e404f412f80ae04ba096c057025901a602a8068a25f01ec897415d80f605720adc07b02b5058603d81608803016c200440380b6100a1fec05b07f9)) (q (ReplayFast.packedGroup 6 0x4ab448f48e992261cec03f807b124e23a42d585b50b5a23b44c99149248616942d388b913221754264886f235d23a62fb83350f0a23a44aa854f1299255603f807d28621bc49568996929b06cc7c48947911217fa474c5f7066a1e1406080bf017a007c03d91b111d21bcc9b59430922717dc19a873b0f0a25544898115285a251c2da88d110d6222447085b500f201ec7bf81b3030a171c4a64f7f8b6a17fa4a6d44b1299242e48b90091216251ca23894d028a05942fb80bd016601ec7bf88e0921716e480b873b127a0cd43c286f1111622ec8a4890aa0931c2c372501780fe01f495689d8a01316e449e83350e761e142a78f9320121d1c8df88bb11161bc44ec500992aa4daa7c9c07f00fa4ab27c4c3350e761e1446188d1225625527bfc1db03763dfa48bc9171c4a24f2773c48b096a0f62763c07900fa09ba71bc07900fa1bf41374e2580f201f437c826e9bf701e403e8268930b15e4280497f837615742ff4917922e2592490c07900f6513a48bc31313e6509c4bf89171bf602fc013820b049e005c03e807b1f1240244c29017043638448b68920930b01ec03e8f89017e009c105836b282626126fdc0bf004e082c12780b300fa3b1c7c98dfb1c4a088415b90489bf702fc03c807d042e3b9c6e58db906d6504c71b8dfb05be059c4894f9381664b92763c24f017e02cc03c807d00f63e4c7504e9d8d5e276248bc0bf049e02cc15b89170f3202fc05e8ec71d393ec69a288b29d8f01e41b68ec71f613b9e10b82151c693b1e18d89439d8e09541288ee6922f509c18989f312fe250c48b9228936b0a944c4d451273a2302490c07d202e26241528920930b51344c48912922f093c05f80b3056e509448b8747288a244a48bc07f00fa4ab406080bf136a245c37b9432922f245c0a28984936b1bcca2a89b51365509606080bd00fe01ec92185f30b4948a691494251f633ec4a1f5229817e093c059807900fa01ec7508f891f27096415b8f929f6301e403d825504a23a8a763cec704a64082761c73b2451250ea13831313e625fc3d189430f393a761ae8384931301e403e8ec302ce3ec24a1d441288e02cc8fb8027017e082c03c807b1312244c4a681450dee250c04294531d3926263739441288e1d1c37b8989284a26d448b8985028a07dca1f49b580f2515448e89b5010a0a940fb8ec4a8ab0cd43c2873b0b6251544909229a4525142a2ac07900fa01ec0a28085287e3a8c1288ea0a84b093ca124989849e02cca209447017e0adc37b807f00f201f403d92ad1312247c4d989cd010a05141528ea2a8a73a7c10b8db2a8a31ad43b0497f80f201ec4bf944f8b9a07540c2497f8166005c8b580bf004e082c19a8785018202f400f807b12fe23a42e991b106ee0db41bd81150f3a1b9c37d944f26d6254c80789bea89f02fc013820b128e265c807c1f7201d4dae2da936a92ff25fc37983350f0a1cec08a943126d623dc4a9855726ba22ca9b5c73b0a9e2344459886b26d550c639d88ed128e2654914914892ff16ec2db8115132923a619a87850e7623a44a18987229222f4a1888b30b6a04544bf543180fe01f43789430a01f01f4a1f944d0636403c70b821b2041513680c8f2f05be4022a25c55128931334275544780fe01ec2e1943ca88b05144a651bb8e9a46eaa21c4cb0a7e13aaa20c025002e0462a1fc07900fa01ec74e8f8904a63e2aa1ec4d50b4d50ee3cd8184a53f0b7c6e182171e15199633287389b0b1e1403e807b0642361494f48a9915222d2a1cc8b5112a18faa1bc1f7277525be4b7895ea86b02fc05982baa8674af43705431a55a26227d4c7471f5150be413881e92df0d044b74fa985ce46fc3d8c7b11189255603f807d0de2255277acfa91fd2059c77a524380fe01ec93e46438066018c921864292ab4ab44aa51c586664712a16c9470a9e254a8e2c74705820d048e2542b8f5e13aaa14c7510ef9509e01280bd0255509605f80b3056d508e3d688b4a6e34dc44595395a72a13a2a10c73b0ebe22eca0fc89111161c84320541d851e07a4106541b81da0a2415b41f183de07c439c541980ea09d43e954178be602dc261541581e2130a97bc39125ed504e07683770565504632f8200a81f01dc2488852a81b089c834540b808a502607182630139501e0d3832702b550160d080cea8070ddc15a540181da4ffe0d180cea7fb12ac20153fb850e0ada9fcc49d09814fde01693cb224e04629fac6ad0d4e325a9f9c6e927754fc634d86a10d2a32429f7c6a70c8a4fb689e87608a4f1374293839d0e710bae02b82eaa6eb136c9ba53eb86720a9c8a553e98e264f9e3d688c0a74f0d5416393a706aa06840ec817b06614cce99983e2a7cb1b9437b845ea7c715a49f0c8770f790bae02d852c85c70b8c38f82eaa7bf16342264147832203d40a353dd85160aca9edc28b06b54f6644488d0a7af01f414880cea7ab1bdc36f53d3852a082a9e8c48909854f3e0838356a79b079412a923aa79718bc9e4c7570e714f1e15886ff012209b29e2c4970cae0f929e1c1a5020204ca1eec4a307b94f0619f823106550af613380e301390ad615e80b905694efe145835ca77b49c41c34acf959e0cec5f953bb8c4219029dcc4cb0a7213aa9dbc7a10f394ed62e49342a767172428053b189b6168a9d7c0fb02b54eb68dc8176a757) (q (ReplayFast.packedGroup 6 0x1302a64c68d080e184430b94c7818e02d48c584c0a8ff054ca3f54498b5e5122a62c617228d530e3af87a71171530609b850911dd52fe3d7875ea97b189432654b98b9e52e2a5dc7330e5a14c2a50d4a11c6552e60108015296f451c08c54b590a2230aa59c6cb0d92189432848ff8eaa23fa346c40729091a26346872d0d1152c67b081351fc152be22c86dca95b140c2f954ab8b3a17c2a54c38f089952962e1879ca94719241eb43b1806e018c1d888430f6d271e37889c6a93b04540ed43118ea60c447cb549b8dfa1e72794c21704363ca41bb9028a933132c27453358ea60c3ca46511b85560da288ac5091e59420e1c59334a10325a415589a6a023016c02c80551c5a255e808822120a523ae10a82171c91237e46f88eb12ae031c061805b00ae17cc84085f09e53015c02a89c19e6e387409a8fba934b016402b80551c5e25d67a181351f89253e02c805700aa383c09c8f2c91ff016c02b88f589a614c2475c0c701861d442f948dfa1060c4c4ab88df12ea261c02c907d018a086c472d2d52169237e4ab897511ca237c4c3805700b23d14062821b25aa3d6246fc05900ae23947a2895712ea420c3d0831111be1d3c3bc86bf2909237e46f8545129e07fc4e048dfa93a237a472c95712ea261c841805b00b2142409c9079134a1e8418888f511be150429c81ff11ca23ac8e688fe934b25d42848957130e016402d9079018a086c4d0d2d52161261e02d805700aa3a046ec85091cf525d602b895700b614b48418055134244544ba8e81130e25a447780c3016a01540e081df1c15261e02b80551bb20c444778949026e261c1b68e0a92eb255c841911500ae016c29680591e520c44477894900c207fc4ba89a50e9e1afc9554f2980ae255c02d852d134225a488d88ef018602d402b81c103be3ca288dc05712ae016c29689691342030c05a81df11de070409c8ffea22b015c02d852d00b2015483e8e311e8a436609c88eea107255c841805700b614b402c90e121b23d8c8338509222a1d3c3a989a503fe252288ad0e100b6436402b8f630a1214b4062877d0f42269c4b492d505564262841c0c70186016c02b85f30be21d44840c4db0a613f1e72c81371b9d1f7602887dd02493dee09a8fe292af255ca42498780ae01546ec82df1ccd255e48380c3018e15dc2f9843f00ae42047bd94a3294a255c4c389a49ef7030c06385770be6241c21f8fc700aa015c8418dd9043e3dea841c0c3018e15dc2f98907087e01548418e870626030c06385f31f8e031405a82bb2935420e06180b5026a0c4c0ef94989f8f030c05a805900ae01547188f45026a419c7e3831303bd420606380c500b6016432a870b222a420483c86572105445688d91130cb2445288dc65b0cbe446aa53d0d90cbe43a2a52c05b00b21d3c95554a3818a030c02c805706021d4c1838f97059a0d62a50c2151c99521ea4391aea93f0b7c7f6549d83fe23faa4dc05504320874709549980b201547e38e0b043e400aa4bc5c70f39525602d805700aa3d7c72a9493826a3f7aa48c21b042e407aa47c6fd272f4e5c16c548d80b2015c1628306a9171bf432954898c4a1a2a84ac05b00aa395410d9094a90f21bc4415485818e02d42625483888a01b28e1d1c306c95206399873703e551fe166832ca8fb0e2c20483e2a8f717442805479807e518a8f0c04323c151de8c183fea8eb12ac1ff5473819602ec0ef54718726117a2cdc59b06ad51be8e7820aa8db064407a8124a8d70db4195546989ba519e1d08738a8cb1674299546381be01a2a30c3d10ca1517e9b08764a8bb15cc175913282c7058c0c2545b80b2083401380cea8b322ec448863e90f321e40ba54578e861d7aa2ac4d328a71d6439c5295a52a111aa27c04100d5474e2be91d2a89b06849eb544b8f3651160c28045013950fe22c848a932b18944ca54318eb214aaa16c6ff012e09b2a0dc3b7079200c2a09c6f1067207dc1518260a73b011c05052bb80fe01f495d536b85361c4a972c6c71f2d48a6714905f081a41828d8c899101a08a2712ce2504ad405e44988a6a0131d3c7cbc7a10ef525967a7904f05be424212bc25712c93e5606080bf00fe01f4396874f20913e262de94429dcf172c3d1918a932b1af43254257932a095c4f94d85923a19324e3c1f70c8926c639f9370932f01fc03e86e1018202fc03f807d257926563d08917017e02f4059835d056e0e024c9c5772851264603f807b0b8e16924c3c11f1ec5257e4e385d71379255605f80270415254e06080b30989242e2ea85fa91d315d4a14425792be509c48b893d11d2242c4a99447124e255412b93b51361095e39d80bf00f201f4013807b0b66051416083350f0a3e547528f0f04ae1e54415831f05be082c7c84955927a23a4a1389171216249c16083350e761e1403c807b0dce1e5c4aa85b3028a1e546c28ea51e1e20ac129831f1f2e0cfc16f838328363e424aac953288e26f24a9c8e9121651024a6c07f00fa4ab403c8029002e1bdc773491d8e6a0b62485c115124226544a982c10e8e1cec3c288f70aae242c3cd85ab0ba6171c4c389b1099a01fc03e92ad0dc626fc30f83ab0e571cac489c86b09d1242e490899511ee254c3a394250ec626c2474c93d1216244c4749447066a1cec3c2807f00fa045448e88db0b5a452445d888b0de2) (ReplayFast.packedGroup 6 0x55c643584eeaadf188434986e9287152c635d94b0aadb1d442bb852aaad71d3c34255398aa254e2ab4c5430ab231d2ab3c03105aa559626f8738aac74e2445d522fa45e1d82466c285119955868da9340aabf0ac4138555d8192077aaadc4c70ec9556634786870d7e0ff2aabc0c5006155561e08650aaa74d848955551879e1942aa7c19d019d553651e83e11485552e4139122aa931ba43ca554785564e7aaa2c2870575550e45d875eaa8306ec52049158d1a24520b9d1b902e554fe21f84290d1154f6215868f0d8954ee2a6854f0a723212a9cc54d0a722932a77c54314c9058e2e68162a6ab1cec9aa52b581aa4ad2919c18f246547ae0c991ea8f5312543d454598d2a5162948c0d92521505e24f9416916f066445b51c7866e471a81fc6f929dd26864d0903ea87f1714a1f53d181ca4f42a08c49728214fd634a93f4a6931bac9a4423384fa08ca45fc48f117d22ae01988aaa32f46648cb49858b922612a99c5c72a65548e0f59522a95706a4a555537835253824a6c5cb129954d60cf812ca7e71a4c9f953b98b6a4ee29bac5c726e94c960809324a4e7039493951698f3e45a28a4c73b22914dfe37a937e8b3706a42cd48e98f3e23a2994c1a92651060e0228182a2830a3c8a049838b5a16dc4c1553382a61692a98c1532a5f168c39b8330a04f0a4c0674e1baa5e386c10d9026aa5f085410b8e4690bf1d7c45e885eaa5b22f43b0552b8af61df2a94d4311009549e2b78500aa4b1a640fb86f127754cce144821084571a640fb86f104564eec4488808800f001c000800d2665548e176820eaa431ba431f551f8c4e1bd432653e5a7ca1b7a9f3c71527ce1d92a8ec737060d4e9e1b693a6aa370b1c196409f81ca027aa8cc4ad2a2f06bc2f84acf959e0ccc19b8ae0aa2b2c7c19b8c14aa2721942754aff8b5e16f42dd8afeaa232a4c52f83ab14d91ace3ac875708011a76354869d0d66353aa87c7570c4a1a1264cc6b50d3e3262a86c0e90575542e35b86b51925334e68283ab19a54fc634986a90d4e3262647cc9327e2323a2cdc1090b35518e01f844328c54cbe06f932eaa1301040f0550789aa168aa82c1a9275d471e2d991c6aa071ce446b95018c6200c2a7fc391254953f6198835ca9f719b4a3a54c98212167c1ab495792ae086ca64548381ce520aa7cc19f0fa152ae25294aaa9ef04048f154f58dee18cc22b86dca9e703e4177812aa9e306ac1ad54ef848609aaa76c53f0a8a152c67b47a980e6014c28281950f5251f2a75c0e9290553a6377863ea8b31d0c31094590ec1539e10d82211e5953962d784cd09d14f669ec85fea9c7162c2f654e18b3a0572a0cd23b10265062a6fc4e50e7153762f98e80a9b70da42ff88891075536637d9146a9a31cdc18554cd8332142c09054cb854e0ce41b4533f84f24cfa83cd07900b64044a64c217204952d62318088883b52d420e54c780b601643aa868a8d1b532434654b98c2e18443ce54b18c4a192aa42c8c10ec944463d78764a21f016c02b87330e5a14d2884c5d71355432e39b87310a693d067a08e55082e432a7a0c4110812394a346c68d004200547a088e58b9a2392883c745237d43660109081802a04627a0c68d0f36101c06380b5097e1e64a5c4969837a17fa472c5c902311a364b488e500ae1a347a0841121b2420410d8f56a10323947a0850b0baa420286cc5d505d6016402b8f430a1626aa7a0c8e50baa0bac02d805900ae436483b91071e8143664b4868d00b6015c86c821b1ea9436647289690baa0bac02d90d9215e441e28389aaa1b3086c3464e6d8436425a346c68d11ca175402d805700aa39b473c8dd70a16420617589aa9cdb23944b49080882b103c20a8e6ca10317541758407018e02d402d805700aa130486c8e451ba6141c840918aa1b317541758505135542063d1908092d323942ea82eb080e031c05a805b00ae01544b490d91caa373c72c84091ca61314839915d298237fa86cc5d505d6101c06380b500b6015c262910721ae3d7c28390d8a20f1754175840700ae10342088f61219e142c839915d296223ba4b4c8e512d20de4881c0c5016a0aea81fd03f2206106c883503f882e106488849a1881a104c208910a92d3175420389690c3a52124b4c79d018e031405a8377259e1bfc15c48e5880e1a34a6489691342103420888e529b2180c88448e592d21a34a6488e5080e531a4d0c9692992016c4d0805920ee085c81f5073818e02d4a6549a192d2105c34694c91342180c4728407018e031405a805b0982443c83990a922ce0ada839c05b00b2086c839510f816a101c06384c10d1a53244b489a10c062394882c4830f3941e614d821b202126864728407018e02d402d910f082e4414a6894cc91cb031402d87a320f2239430589a091cb1e8c06284110c16239283cc05920f2104410d860b20f941e602d80590436182c83c54d98046005427f85cb07a925a620380c7016a25a426054d79cfa102473a54d5881239124b4c68d299225a430586032315534e10a8e44a99f04dc0c581c69ce7094c12c8e10930f095471a4969880e031c06280b500b601547408e7b05d6261c2048e7329a2533c3cb87a325aa25a426089a71c9612141538271126153460118015090213fc1ea54cf80aa016c73d8e81081239cc20380c7016a53363ce94cb8906)))) (q (q (ReplayFast.packedGroup 6 0x14fc64356dd9902339c2a48a70adb73394537854918fd5b6652b853b14f92e1e5c08b870a7e287ab6bc53125d614aab6ac74717d524a63468928ada7054c2d356d18e5e1402b67c0b9016e0d6ab66c6971ab15b2e2d785bb17715b263ab8686a35b132c8d6557d8e7a55f2638c3ab18e14dd62ef9374ad8f1ce429885270cce4c02b40d68104c15b1618a82d8ad870c4c1c156c19122229489256bf8e9e1e7c2bf91caad7b02ec2fa4c71875231c2b5cc4b90962033a68aca870a963452b54c5432d7144c6b549130ad77153c2ae8a68ad73157453b56b78a86337a9e0d3c106c55ad63aa87392a0318bca8056b3965a00c2b58c15306595abe2a58a8ead5b155c54756ab8eaa540ab54c8bb10ca510aa42d4850c815a9e08f8f20ad4b137431795e48f571a9c15387aaad475624a7256a1907e1efaa42c89529095a7e2a785b52cb1506613a9418ad3b155c29e8a74a85750ac3af569b862a4612b4cc899101a4472b4bc49f0bd95a4e058887f0bb1598645a881903ee0a8cb309692ad2b34bc2d78cf8ad270ce4151914aad2316d42d68ceead1f1ac4030841f138d5a364498886a62b0a2c98a568b875232c2b44c5770efd5a1e08a8ceead0b34e49208d26ad0702dc06584c4ad03206c44c5675acea1c52456c8ad0e2959fe15391252cfb59d41b15017a02e1c52b3dc11f1eb556661558fda8cc307fc330543d895e5662272c02f09c921462e881532879107e44b8851083d59e69848404acef0eaca72964bab121912b24c52f0a6212a42f84c75852e51ba525d64918ea15145254c83ac96320c29f8a50aceb1eb441c56738b5e1334abbd5770ca159c606584beacdf0a8c3ca914b1036598619f966104b559b6a0a80f1019a0ae2b35c6b505564f9ab34c105025d521ea4385faaccf03bc0ef96658196130ab31c33f2cc308c49a5565f85562d4ab2ec4dd07da0e8ab2dc55d2ca55966a158764ab8f0ce40e095c70f29595e1528712acab137439c56538d6a594615293e6ac9f050ca8d559588925652b26c2c706260b62b25c53b0aaa29d2b24c5410ab62992b23c4d10bae46bab22c2f106554e9619893a50659590e1558712ac830a9c389563f8792193ab1ec72f0b4d56ae31295aaac770a5c10556398c4a193aad5c3f52b5556063a29580ac6f07041b451a3a34646fab1ac01b005e0f529e4c625279158ce2a785530aae2942b18ccf90ab23202b17ccf92c5b1574538562b854a096a888d11109d958a64029156ac4b0a8c1b15569894a17caa9dc07b003e5872645cc8b2a7655a4b125627ac2a0caa645d6292c4e322ab14ccdd19ee151c63c56278a7a154c6414c8b991614ec68c4e6da0ca39b472c562599ca150463f56238e8e1d0c5f34fb18e763ec2b10c5870a01587e05a80c709855876196832f00fa5852b0dc07b00fa0cbab0cc55d0a8615645265617ac2e152c2af8c82ac2f29442a38a74ac2b0b4c16a8030ac2718ac0f9561183be0612b07c0cd01760ada9a9c8c526a5583624580e509892f363a287471799582e19586d70e715826169862b0e71581e35d877eac0b18ac3129476ac07134c2b88500ac031a2c34384ab07f9265637d8994abff222c41a8368abfb00c416995029a5b134c69655fb91321902afcc4d10b1d56362eb8bd29a5b15c4ac64b2d8eae18c439c4b25964a34b42d98b2c964b16b42dc8b24abe71ccc39795f2abef57dc2d685b7198557de66585b11a5d57d61669454abe7081c34753518e764d42af8c735065557be2e184d50a0257b61c995eb80920f5aaf4cc43010a2d8aaf3c23f04dd57963aa8738abc70b341a7832aabc3578466585bf165d57862db85b91611577e67785b119611eae3d58760abbb1bc444549139226225a688c4cd09963442aedc5af0b7632f2aecc62b0ca1575e2d785bb198557564498836aba70eac9c455d183f61a2aae7c1f7227d51a63ac9468ab9b2d145c4811f1441572e3a88738a5930574964832eab6b56d444b55c98b7622d244dc89b1171486e310874324354dce329864d079e4dcaae3c83d246950c626d9430ab8b167c39c53958e7e4e52ae1c08102f1570608f886d0fca04f2adfc75507ea14aaadec1b9246956be3a195aeaa63171ca985467873e519aaddc53d0a9e3452653c2cd06920cb2587c4c909d5097e89c825e96032c046538afb0b6e2c3a653c5b90b7e329a580c5bb0b6a16f45804c3b962a16fc6574ae1987616fc57055b9853609aaadbc0e5013556d643584f0ab671d1462a55b189c605642d155af8d2a1d82ad6c6ef28b135066a085391a3956ae3aa8684aaeb0b349e552c982ba4b22759c32b034e0572755d17f0c813a7e03880731d663aacaba807300e2278ca0e865f1d3d54a6a94852cab53126c26255a78e9e1a3aad2c1bd03722a1aad1c7550d1d5506aa08ae6ab43032c1ad559f8bfa131c3af527580fe14041c9927492f31a344bc559da966194aabec6e92af94d962a793650ec9566e0a18184ab3312dc067559789ba00c2924d249237d56560a19340ab271d1c3b05591829606129b2c8bb10ca4d92ac7c0ef030956363a8852aab1713bcac4c86b112d45168a29340ab0f1ccc396852a932b0f044ca5585834a04040ae558381de1312ac0c53d1f6155fe3538712aafb1a9cabdc88b2af322ec3b25577874a13baabac6bb0c4a55aaab9d37702f1) (q (ReplayFast.packedGroup 6 0x604e37b93b6b02311742d0580f89be14c2c06c3371115602e18692faaaf71cec2df833b2af54e8623b93a0b0131e7c2bf8778b00f0cdc9ec58058cbe196486d5803833a056ac00c6ff05695ffe0be815caffb473c10757fb8cea4bdabfcd523080a59e401782f9041d5fde24a947cafeb123c1c783e2a5e3105c23192f0afe717e40c79290afe30404a9b57ef9fb23f4c2858f1eafdb189c36f55078b86541abf5c1351e6d5fa683282df21855f9e3bb8f2aafcb18b49ab57e384363d62bf0c1532fbf1cdc19657dda1ae142c7b057db9eba142c85f57d98b6e222a7bdcf631ef6396abebc75913555f56864865f217d5f4e2db85faafa316b42dc891aaf9f0b0417257cda422018ab0fc4752c3d45fe8bf94e88007000c09057cb80b2015c39a872d060d5f262de9350af8f38a432f8e54af8b15dc17557c3899650aabe0c2c106820b92bdfc2cd269d5ef608f8f46af7713d439c57b98eae5232bdbd357048657c29abc6f926ad5ea63a897a89933025c64c56d38b8e5b4abdac6ff2aa14e1637d9384a87f1bdca1f53498b6e4d229d8c5c127615db62e3976caf671bf4bc253a38b864e8aa9ac0f92a694fde01793f6af630b4c19555dd8e7a5772a0fc73d283d5ebe15882af019d5eb62d888b2a33f01248cf8118af5706e48dc57a98aea1de2bd3c5790c395e960c18270af470aac8a557a181de48629b0d3610ec15bde34d96f6a37316cc26684eb2372471aa00c28d28015e7e0de85b90bf9557e046955eaf3b1b7c8a0868eac2301ec03c9610af3701e403f848aae8b268473897451d055e6609397978a625d3c297579589221634a54573ba3125ceabc9c2f50e7154ee03d807d017a02fc965953aaf23037c04e578b8c520ef432555578b8e5e2a4bbc0bf2aad23de47b85590aba239a47bc8f70abe25dabc7c67f0e715e360d78358af175c0c2d385e70352033a25fc49b097d5e263ab868a89b3135426c8356af0f4dbc0d081a703095e16315864caabb02e4aae574bae9631aabc1d05d042e3942233c4671ddd5e06018814f2c395dfe26e83a2acab1d64b2a577da08a3a0c10b907eaef705ecbbcd51b03424e92bb9c18502165dcabbbc2c527954ec62ef93b0aeeb1e0c3c28c18aacb1d54ab2577380f600c267bc07b00fa0cc2664ccc919ee16dc6574cc98b6a16ec6644edd9286421476e82592031584605980bd2c215c7eb8f8cf90b76332abacc3570309421e03f9758a03717c4a558eeb835e0cb2765cecb210e3bac12a90289d973b2c12882591dc13b2e7658253203549f693e97270b495dc605980bf05655dbe07681deaedb0544b7c545389b6514abb5c287051a1b7abb4c28704995d9e021806aaecb0c548615671816e59c2bb1c1a502595d86151822ea3cf03248f3575f86662d429eed2a127b95d761b6951aa5a302e4968575b834e0d5a740ce8120fa086c85a5759872600c2babc04907a928be2a78a2eaeab0e7c22f5753860e0c0c0d5812cade7189cb79562586725892b5ec0b72d795d4614a820cae9f12a41ff574d9d0642dc10d907eae9730bc1a08becae6f0444b9b57498e7655eaba3c2c528a50c261848300ae8b102c73c5743829a168aba0c33506722fe2b4ac75723121ce2b0cc6f304c152461c89732a213442470a94912019585eb0c9616a11b428c81c825121195a46b489694ae7f0c1cb9ec1050e715cee3ac9564ae731934314862b2e6f042c018573385920b2c0185189859e5cca023c0472311147e06583fe8a27147c2898738ae6b136cb815715971e2e2c2eb8b88a2134424b8a56f3ade61b7ab99c2d100615cc624f84beae5f376c2858e7cae5b3d6c28590b2a0af5cb482b82271c615cb610e821f1c955cae14b820cae53423c87e831b1f595c9e24f85f2ae4b0704b91c5b70bfd5c868329033042e3962b8fc5b50b6e32c2884c221042a38a2622c9c3221226e2523cc45148d5c6e3ac84df05a21ce2b19ce5d2136086c8345631ae3658ccb18571d8e6e0c0ab8dcca11a1a15346a55539a186425c1b08fe0949754e45255719950a5c5e2eb8a7eae2b413ca488e3e800f014c003571180925c441ea5713979630448918c4eae230b1446b570f82524e1ab86c33306415c2e2e69390ae1303f407f8738ae0f068c2f9570583420d62b76d6ed209e087c71f4c998ba64caa64bcc99192e1a8c64e57038b8e1682b80c9ef0d462782b7fcbeb068230b2b79c6f92de55bf60818530adf702340c256f989c6168ab7bc6eb26a15bd63a287431a455bce137826b011a4c42b76c21d044e38a2b72c6eb1d8554be31386f904861b7cb7296ed02a6171ca97832f053206bc96556edadda1be4b78c2432ddf025c13756ed8c4e1be412186df0dc6129c22f83930ca14b061a592c0add71be4b74c5cd26855b9e04682b104d95b9612182c726960b641b5903eabbf2a142aa8c88989b575caef4a47948e3132622cc450a7a31142ab8a3cadc7152c5364c45988a152c51d4c539a122a7c29f8d24948f314c29f8a4696cb2d942a9855714212d965b2855f14295b865c1855714412de65bc85532dbf155c52c4b799902157c5384a6596f25b7c2a9855f14c95b7e5bc8c810aae29325bcc53d0a8e320250bcb790a7a155c50b4b7996f2152c50a56dd88ea1e72b6dc7550d0d5b66b6d96df2db114eeb6e96df14b214ec53f56df8aaa) (ReplayFast.packedGroup 6 0x1724002921d046e051c79b8dc708223cd2002c08104d200141eb86490aca2ae2002c317035e378c44080050aca19ac29888d70bea0c942d340058f8248140438005006608e470848fb80520f5a439c5c90f4613f430e849f07ca0e141c384f92a0a169c43948db8066021a2b2c0811d96159446d48738906127c43984c091b73884208904090e702e40d796bd06ba0bd42984565881e106c7398e4481e715ac0d987a30b9213f430e849f09f2020402d8391232217bca7f85e50bbe03cc49088fb030903ce079856b072206cc3d185c909fa187424f919109f217bc02480d502da0d7c2fb81c90ff61f04019808908c20f5c312873900b6236cb9940f382da03cc49088da81e717243d181b309fa18742b594ff0bbe179428185ef0722127c8c8805b11f20d7c2fb816d01aa07243fe88730fb637d427c91530102139c47d8185120615946f880f301fa39fc0c581209cff1ce4b6386251bb61ab45034df18722016c02480310bde127c8c882c92a05240e6eb8df10316240607a812091f7012407d95fd06ad23e60b6856b022a27f22b5cf0d06be17dc0b680d503921ff43dc8df509fa454c0408071080e0f1421a8421307a139c2fb835f03921ff443984071e2e06cc2e491fb0ff21e8c30e8f8d124206140d488f912062404549913304e639fc357856a91f3248427385f7080e3c5c7cd88fb11f244cc1398e7f0d6a15aa73fcdd71cf239fc0c5848f10a53e6e35386930ad639e4c1f8e7e9f1b281c3558a0a9e2f376c74198471cf93c362e487a3036613f430e915102da02042ce8185141938e607a81489beb172427e8df4930f00e406b8987010d37d63d181b30c3a03e4c0592ea9be707c41264d65834e0c9c98f48bf894a51c20dac58b02b905b67c6915302ca059c0da840703661e8c1af85c90bee139c02484fd09f2187424f81af07ca37cc18b879d06960d241c3848320e6483411b807b01f6501c0ae83252a6e162c99194ff1b8637d40b68dd3081e376c32483d711ae1db4365416d82da05bc06a835f0316533c09b87fd0ff61f6c439920510aa359472388bf1c8935963738d650a1238e413a93cd1c31359609081230aca003c3a38cbb1a4e02141508ec3247635926fac0d51bae39e473f8e491c76013c0c5848f04a650640f181e7041638ba6e1c049080e370c6f1c6f50dca0e5c1eb4dc3a55e540c335867f12ae1044209977c846f48342038483009203542fb8dc31f1e013c0c581c70ff61fe490282371e1a0e4437a83d6846f379411b8de30da61b446f7933f1be908de1298275046d3c3e0f891aa9be717243d181b309fa18740b29505036a101c06a915302ce3e3424f83e500920d7c2fb84e70f3a0e1c241920d1f1e370c0c581c70ffa1f6c4398f1729fe3c346f68df11be6142432485650eba1b2a786cf0d08223c3a78bc483035e127c203850302460b6c6eac35d017213026e1c4071e2e370c6ea841b0722528c78c4f8fb07637c409a8f169f1b06cc3d185c91f1a13f430e4f8d8f4606cc2e481b5080e127c1f283849e2706347884f0f9be23e741108f8e9be73c3c208840f1be53c3e6f884131f593c366f68f8d04423e6a6eacdc31e2e104478943e58f3a120c4ea41b582ce05948a981b30f460d7c2e485f709ce13f430e849f276a120c08781b507060e1418680f113aa10841f292eb30820354be698431b863c44c1e818d24c10f960d493af306e4d2c0628265056d06d608793b50b9213f48a981b507c9275607884c087cb41cc24187a3036618740b3835f0bee0f944ea984114b127563d1861d23c60e1c4be927087cb0594040807b280e49c41349838836b17243d181b309fa18740d7810f093e05948a985f709ce0f1421a84bb08423c3403d93af280e0574a9b834b06924b0499192f507ca06d4483895b13aa279c4d5811f0d4e152c7bc41b580b2012c0da890512b2047c4d443e5862646620dac1b51bae3d0c10f8f78836b03540388f0f1bb6374c6e58dc91baa196c13d838f091e0f9442691fb10ea47fc0da856a9e1f035409d983d27c215aa786c7a3036618740d781670bee3c34c05812a9e1b0d7cbe698431e1e0dac786584381aa04dcc214f0d9b863c641138f0cb08f14242b15845884253fac21d4cf0ffa1ee4439983d0ac614246f65841b0765f32c1fc38f091e0f92c1ec03300c560ee09d81371b855f3606a8df11e2e00cc0c581352f9a071a099c0b701961302082c105026529362848a4cb0732da40428c72863f0b0418f583790964d2ac1ac1a902b560ce0d68130b06301d40398ea0ab9b57340428bbf14c6047c65d582fa0c20b7c85f531981d64c62c16c6f92e1545560d69154aec7189435d864c851f07a4147820a9a7b5ff41088105019204aa080c1012ec52b8e69e8cfb0a9e353a51ec4a307321012501ca3d038206f45014a3d947a06ec571582bb056317452481bb15d960aec158b2f03722a3ac15c1c1037a2832c14c28d24b6457a467c439119d609e24c85faafdb1bd4bf658258d2a198ac11c4592679608607c812eb03f0a5c108581d835604c2c0dc5e109361682c0cc5570b7a3ec29c7c5d7271d605e3d79106af531e7cbd456898ea25a22c0ac5bd09e1508635386e90e7a508438d87191d552e36252845e96f72dec50c854f14292e1e5c08b8d0aa2287a5bdc55d0aae2dea50bca17170d))) (q (ReplayFast.packedGroup 6 0x165e23c8597117d3a7626995e49b771cec8a549c9903209724b7c5b727b1257e265853d09d524f637d85cf07965e6a48ec3c51b950ace7c98e9d13e624740608029004a005c0138691056651dc202857725121e6449e84d30a020f144e4493d802e0094348986f123a030401482b3080a009ca3b928928821e8482b42b3927a61bc48e80b31b76005c05e895f0d22030401483fd03be01e4013807b12de50ec03480bf00fa082c15950578f3258426ddc95f018200a448e893d07fa1d3cc3780bd004a1a44a2094470ae2134cb24812b12df1d3c162830f30c60c1428e916e92bf1a444af493d8d2224f44afc313201124f648e83f530de10a44af42b384de0acc49e900b1b7524fe4b7893e92bf1d3c06080bf017a02cc03f8017004e01ec34887790efe17cc3cc830f057645ac2d2820b20ae257c4d7586f923a0304014869113e65ea41fe96bf080961b637c92bab0d71bfc8a358698e621cd434249d18dd23e4c4e853eb8dda4faa237c08508dd619e7ee81351eb96196162830f05b1618e05f80bd258e0d62805c21f044e08948055299817e02f494c586189a21642c2ec6fb30b9617e05984c2b0bb254c1e0979aa58f01f403d92c69b7701e403e89cd939a61746da82511b75617612982551c2524767c9891ca55701e403e8edca53327741ac491d923a2722824c0c1017e01fc03e9048916f03d445b4e1189a615b4298495582ce070a48ec9f30d2224744aa4db989fa0f624aac74f12aa4aaa48ec74f018202fc03f807d0d220c3c3bd8797257a2474ab549dd80fa01ec94c49cd9b72384412c8e349393272434c869f139927264e486ab13b94dce37d9372b0b71cc416c57e78df6192a793cf272fce3c82c1ac02d09c24cf4c1a85a0b0b3098c1458331034e033ac2bcb270b7234bac2ad855047e589a30bc4d50772185c9d9585580620564b0e58538dfa5182c28c243207e613e13780e30135613619e85b9111555fe374957eb0970a6436f584988a61b72c21c23b06554fbe37493eeb083211c438583f82a6329a934d2692fe960ee2db8a5ab073075430e57fb888e5fae072848526755f3e3109438996b1ba43758cb4a6c31d1c9b057cd8d362a4abc8ccf30aba29aa544c54f0aae2a22b9dc54f0aae2a2a682ccff1a121a4c682571d8d361a9c67d4d0399fa1a5468157198aae29dab7ed719151d5be63ab830aad8f5b6cad183f50d95582e37c95c58c5a1b7a330c74b0cc156e68348f6505be431aaa5c3292652582aa93d54b1069540e07d9536a9ff0ccc1a0912306c608c4adc54cf8556528e1a094a18f0a0ccc8a55407adfa5b5aa00c29527f7082c0f582d8a6b30a54a37533fa67a54142d05323a712550a17ec7390d1e473c17e52f5847e0cc2975c7010e214a7600d929c85fb0a5417e820aa4c348b491dc2c905b1487615a91e38dfa52f28dbc6fd0c9946ae2e783cb0a014696b9d8030a0e712b4a005017a02e191282dc4592a653bae0d48eeaa083136cbaa501583fe5f3a7e3cfc7294238827e3cfc70436085c8154fc7a02a088482c427f809a3f1a13ac27f04f609d482d4fc7809e014c6e94f9d844608547194f9b89aa608a7c6c7450bae46927a6c5c10b9a057201fc03f2f213c5e2e4856d1e1b01242804e7fab8a0cc2739c74728a137d637c8243065e0cac39a81072a6e1b8a6f8c6fb0ca5378e07d96f89b97134ca934dc39a422a6c29f8d04955b1cbcb8e4aa981ba1ea24c3c25508c62dda487c74b03fe5f02486c49d0805240e89183410f6523e647c90352136085483448f991f2088c10c904e91f3407c10e900c90e70e9ca74480f81de1872400c73f0b7a222a3e3d2ab0e1515962b2856b8d461abc35a8d4c8acb08dc6a9869f1a9d08de34c86ab1ab107163588d5282db20043e34035806a018a002c115000902b610d8f42800b454c27e8df5000a05b41af85f7046e093c0a380d50072021c3df87c5101e1ffc0e28187015a06340c4818b1f1e03ec9d78317279a159409d8f4d064e3dba2b2cdd1280e372a11bd15309fa37d40028237028d08e67e3813b026a3d8211bc2370b921e8c0d984fd0c3a159421a85f706be454c0b684fd03661e8c2e4861d1bea001411b803904720954078856b026a04dc9fd8e3a8ad715ac9fd8dca8ad704ec1128f7884730354486890f010e49c43e287ff038a06340c58dd102763dba11bc237000a37d427e816d22a6072411c814704b22aa41108223086a376a11cc0d522a613f46fa800502da0d7c2fb88f8846f06cc06a915309fa37d400287a30b92187424f816d06be17dc20382390ad608dca7f81c910e623e60c581c50ff61f0406b814690e701846eb855f028e096410a8ab71b925fecbd441c9839204ec09a8f56839307246e6456b880e159624f83e4847313f42e487a308e245449ac95ee846f08dc3d181b30c3a03541af85f7070a06bc0a380d704b21f143ff81c50312062c7c791b701f605749918aac828f051c09d97ea846f08e409a81c9826e39220a3ce1d026e371a079c211041a0be48e74005a76a045407988f90ad63c341af85f702da03540e487fb0f821fa46fa81b30f46172427e861d093e13e48a9848320e60f941c3838510e60c5c1a484c10166001406b8239028e08dc07d8325064e370c4c342399eae37342088f54800b120c24f8049062e1fa427c84fd01aa) (q (ReplayFast.packedGroup 6 0x140402483d7005a0e5c1c8852b0a6206b409594f328a964065c18551144163fe37b9146b1fb06f445658fb8dea629a458c785058222c2c7cc4db26f563de3d08313132563d69fa87333045441e2a19106b1e732846468543190d63c635486a7194163be21f84bcb1db132c3a2942a9b8304d409b8dc0b1d7062c0e158e989aa116499f56c38df6629aa48c7a12d852b26337981e954b2b24553833315492b2619c833515913d2602d949082b7056c0b081a90b413cbe0408e931e5e09647a458e7a6120ff2c72c01b0056046296bc0b925ad638e015802f2c6a4dcc1ec58e18222042ca8052b380924acac06c7853019610624a85f90a0a0f8cc208562b1bf0d0461c58dd882e5fcc908989aa7bf12449ef58db808a0612c6cc8b30e4218faacbc0ff2b2d635e24e852caeef1be49db56b3858a5ddcb5958d5a6ce62ea9bbc33726ee471a0aec0fb02b93b0676084631fe556de02295b6b1a703ec0ce815c81c30384b66c04501353f869848400928f251c4614c8fb05607747f046a1ae661ce215cc6f905711a76647869d2d9a1ab43508d4cad9b1a74b668d52b1a3178cba154af8dee52bab66c6370d3a5b32c67d8cf31a237f410b8fc0b1a3088410a8df8b19f3ecc6fb821b1f5d5a06b408640b19b1e1419b8fb0b1974d9c32758c98df2090c13758c7868206e49b057c38e9a1abc29e97c2b18b0eaca7456ab8e4244fab1fc6250d7a58faa76c62d003a006c347820b051e03349f2523783720d9441e85bf0f29384638e87191dd91076a768d2f083a34d43a18d370e8e2f543a28d130e820b14542980b18ae1abc91b8b2703720cec16c96ab05ee38443b288c5107a0da41558d389c231d0c69b87451a261d0470856ab858a5aacb7c833f28be38462af8557191233bc1fa8e10ad570b144de89b90236049cbc885370aae33bc26993b3022e5aaabc8c765027a1f8c46152378e3a0454677855722220eac1d48cc3096a3222845c6af03ee1bc41518641290a226441e880d246a04ec117441d8e8634dc3a38bd50e8a344c3a0841d03f62a1484586910d7a34e4644855f00c21d94460880b045a0aacc058c56a1171894542868523c60fd45c58c890d72157c0308d39054a1d9491b822c883b1d0c69b86250e8a344c3a0868f2db60f7c1fa86911912422c1d28a850abe018420e8764a11734e4644874717aa1d14689875d2966422c373980b2cd6315a845c5532116134c677508b8a6e154c9d98cee9f4f431c845831b1f4d59f61fa9488a9db53b435a8d38a9db34e4380874717aa0b143a28d130e8634dc316945519de0b643a38bd50e3a0c3462b8a850556155c3b288bb118221943d687130f1e13aa9ffc0611cb94dc6b3e87129ddb16f49b84af38b7a2bca772d4ed318a155c2ae8cdc95132a24bc84ecd80fe12949ff425584aa3bb476682511dc96316a768d1929da154467258c38bae349aa77cd430dd2352229cd4ef151a29bc29c8a7cad3b06a41ab54efa9de5a7453354ef8a9e53bab95d72b0dbd55ce064820c9adb18b431386c29ad735ac6b69572b1831bfc26045158a2a12a498b588181e2458a11cc239310162fe26991aa84bf0cf437980850b7e097ac5ec2cd2ad162ee37e86508fd703d43f555958e5a1cc412198b52b2a0cc2b05c53d31714dae37c960b04d61c049b556218ba25882c5cc4cb075616ec2745569a6f25b4c7759568b16f0ce4aee58b58df2090c37158b385ea0dbc1ad57ffa87e0ee4a02c0310c6a092c9fac45925d102663cc87970916039404c53f18e6a1cb418150898532501280ec0fb2ffd095680e908904aa40aa80ec25904a64072647cc8f27ea4fc464e58b18e16129c37158af88a662b637b9338b1570e441fe58a18982628426286ff2685010e021916ab153110ca2752a780864a9ac53c6270ca1629607892d525fa1bfc15b58a38942457ac50c4c10b961312c4fc6f904e1486607892188d0719ec3418738af1f04948c797f48cf319e4bc7589d88564a92af9c2cf2be62cb290cc28d2431626e06c813b00c5626637f94b892070ccc48158978b324f92c4ac4ab0809200e105802b025d1f761c683e88017065c02782df001647fc8f98803001e0142005c00900161f72074c05501d2033ac49c07504fa47fa8a7d309229d62460d6812cb11f197c1c5849707cd49ae93585348ccb19ac332588d8d7a1bf4a595825966a340461191b91a6956be2ab855d19e1226ead7889b3049622e1138221208962266328c2906822f9ac43cbe118c20d0461158858a36144439c588396c62d141a08b50a4ab28ac92a8a48b1033f846ff81391e4161fe8958be0b04b1884c124e93b0fe09541288e92b0ff3a3c1298f30970f2dec5c3587d82521d6429757438b8e5d0a9e2c38b2789334e6698d4e8c87034c321587b867616e4a6d587982ae546ac3bc01107c540d6c3a903520d2085c72e5875b0ea087c10c8e14b0eb40341128e28addb0cc40d3832aac675bb4b195873a632383a82bd0571f5e087c6fb549f9e56527c7e45057844a08646fc500b8e6a1b5ca7e4fc78be250940674107820e056a707cfc720ae402c7079872b07716d4c1d58739f8e415c8058e12b0e30834185586f979630441a08c4eb0c730545e9834118a9415e7e38223044a08647134e0f843a383a565cc3906760ccc56548bf8f0a2ff20b7c16f2825) (ReplayFast.packedGroup 6 0x1cf4ab759c989aa44bace3c739065237cac34c7450e8e252263ac7350e621cdc3458c7530d1671636e86e3052637cab04c0cd06b9559e80f877720514eae36083c50afa1de43cb87992755447634c911ca3431cb4397857d2341553e2de895eaa175e141075015ac12559a3d8c341202a1ec4cc44c9d80f6553a648cc8b21c507160e286af2a161ae464841c5b38a071464e59c58d56542ace1c4a3208245f2ce0c3d907aa1beca5e4ead80e201dc75645998b321294baa59bfa4ae2e727fec7590a6252ec39b8ee49d833b047fe59bd85460aac5cd59bb8e7a1cfc67f59578e8a655a84fd0a30a12427a8d2cd2705563152772d655234914e67728538a163142428390b0a1ef43dc285850721e943de87b850921f547f6029849723f95b7623996dcb37314147af4b078e722bf627184e100612bee57d8b0715fa2bfcac05007a00e3fec32f8fc8b36f4b5406699a6b2fb65f429759b58c4e65ec79759b389f245da234d8b5094e4d5a13dc6eb074e11a211ac785185d079e0f3827b04695cbeb978e869f031be431a82410dbd3c4e09c8fc49e133c240c8818b032e3e02784cf090312064c7914f099e263c22b71c24324f5543e29e96e2a4571cec91553118d7a543a192c5071201041e0d38325020d4b7607892dd094262849885969b2d22b6acd8c5d7190d242e485937aae9f5d3c8ba59af831e066479559ad8b7e16ec57859ab89b614bac02c69d0d86438a52dc5bf14b543ae875980520d130ee61d85bd0b762c1a5e0c63308ba1b92512ca25178228a429e8a26978314fc2ab8bd0944b28945e0854b179166a668685511a955e4e8c49792a31f463c48059a781e21312932d4a924ca5fd2cd2c2432fd9668e19c86f1054607dcb4059a18b760eacada98c4b33f14142838f6ab33b667466786f31725667637886ef16e9666e110836890e71bac46546978d2e1884439599988b262b2ccbc2410c6a07caccad51f07821b228dcc1bb0aa246e2cc9c73d0dd26032cc8c34125ce243aa17d96d285e243ac5fc571317d663ebb592d4911b06ec2ae91c70fee22342ff598d8a9e5122cc5d189006218d4a2a48fb802e23eacc4c7430d461d8284bc6bd297940ce8199097042a4192cc3cb2f0a9e2c5acc2c6270e71660e253845eb3031bac3748cd0b2ff0834a0e828904d15d3eba794bab2fb18740cf880eb2f71c2499c5977b2ee1ff2cbcc5332eaa14c2b49c0730b1a1244b4959778fb62402cb4d96915d965d626993b2901f203c0ec861ca5ef199c97b48d98682236244dc743113565ce3c29748b2e3357c1558c6a81170354045596f857609a2cb6c341063d65ae58b85b919f165a61a08ac6b2cf342c2da8d48b2cb09a4a0e8e0e95a707040dc8ad294bb29743748a5eb2c71b6c39c5961837a4d82cafc28104fa412acaeca8b148a06f4505595b9ca240bc110821721224ccc82e581bb03664aacacc15b0b4d655e3a38bd2b2ab1d14689495583122552b20c6ed2c81574e37795d2b1bb00dcc6e5953862650d2c1ac45530693e761108f9ca5db068c976581b8b82606aa06c21b281952a624794a8ae8703c4ba158398f4660e2ca8c5f70839653e37f91bcb1a703c496f526380f2498ac1ec0d330794e8624d93a0afef1414bfb553b805254ea9b1c5c326c503860bf80e0b06305ecc6952e38dea4b8ab9fc07130613c5e2698f16a3bf06948ef53f780524fdaa9ed53d0d955bde3a196f6ab031cfcac0472b8e7e1caa80dc4a520350b46168973eacff0ce4b3f53538e764d4ab29c6f32ca555663a79558acef1bbcb3b594d8dda594ab2dc6ed2cb554ee00b953aadb32994b6c446b8b6e11aab02c6292c092cb61678b2ca04f1b7437184ab204d652e21092a292ab03544aa49018322240246dc25311b565260d393d686e70dcc3ce5233826e48ca9e2c40b27895476397951cb20b1e84c825947852a0842920c6210d2a14f492051f1872247c2991c5b70756153c99155638aba556c8e44d8faac61d926b0cd611b1e11146c6587b837a61eaac4d589318953ce2b894f323a164b63a885710ef15e461a09936a9f7047cbc8448189024bf29c7c42f29f5107e43983a7083d4906c96949882d349040b4938eb28b1d142a799438b6a468a804c6bf201165062be93a8b27f127c05b85f2abab5494aea9234b27b4ca4298593b8dd61c42c9cc20703e564de16091bab26b03e409653bd8f464ef49be53e9a7d21d82c99c625270964c61d284f0aba716ecae94eed8e7e3bb2c1cc5cd307164be310866091670cf437688b2af470cecbd15629ac524ecac96d5890c7d44c62de9130ac571bb4b15592b901e1302c94cd39028a2ceac33d8671ca1649e7f38f67026a397aba1c4a10989555eaab845b019e17a62f49742a2730cf404285bf2272098263dc73d0e7e31eac92c75120821ce2c91c459267e138c08c992180920114a1f591f99ce155c53f4f2f8dc61b74641c2930e15292e5258c8318f2299c2a48cdc902301d44084db9809236e2749cf2f1d263a42b14d6290c39647636586c932371894af259198a6203e4b6b5917823e0ba2c8ac28f3227084414a832ab223092c0f9590f823e3dbac86c28b056e02dc9df590b9f863cfc09a8e28b2130a3c9a58331052a069c1ad590786aa4242c82c31332070b64398877ca33315ec8cc58a78dea13e4c5354f389a6))))) (q (q (q (ReplayFast.packedGroup 6 0x16402a89a9134e268c3a386b513123e749f744cf8c1a0aa200fc2a9003e0ae4306836780b2015c02a98cf03924c8c0a342b98046015c02a837706d626947948dd705be399214fc01f0046016402b8055023e0ae401187a3018a02d42a5853f133217243ce9313023e016402b829f29ce677214fc05900ae015414f42a9803e008c3d1805b00ae0154154983905d60d9c4d4811f21b2172430e8377015a133c6ec85051ba5133e02c805720f26774282821b1e8902b602b8055015a375a1b3c2eb0046016402b80551356152c08f82b99bae3ca47a142a98a6e15cc2bc82a9225622ec15c89a7131e1ad425a94b9329a260449895d30dfa268a15cc11f057210fc02d805900ae01547a3972f042e3cea15cc0c5016a016402a86910d6a1a8c35789db1396478c15b8e0e855315cc06280b500b2015c02a89e51352047c15486910d3e1aac4ef89cf23c60adc49c82a51e7a087c6e642a980b2015c15c82a9087e3d1a15cc05700aa10fc6ed42a9842e015cbd6401f80b2015c02a801f0ae6241c26782a91352047c79f8dcf043e0ae2154c5790ae614dc203805900ae015489582a906ce047c79f821f1b9d133e01187a3018a02d43048601070e4c4c3ce43678a6e44ac2bc8573080e015c154811f057310fc7b242a991861f8c45d88650bee016c02b898f06ce0ae41548f5f05be133a15cc11d1ec6063c09e42a98bee008c02b80550042005415c82a91ef5133e01194951ed60dc484a436780b6016402b8f3f20c2419c08e82b9892a133a00fc90713de008c3d180c5016a016402b80550042005411c82b903aa04642e4879d003e269c35a8e731176230444887ad06ce1bf415b910886cf269c373805b00b201544d18367074a2614223872f0e664baca9e4367938e1be4498401f818a030c00f860d28b90ae602b80550472047c30689408553075408c404b91261fca011d82f0572012c3bb89ef057260bc02587770552675419f85370d2225ac3b288c5107a008c1b3896b0556279a011c96b057260bc02587770552675419f86910a6e1d94462883d2c4a241c0e089c3004624a42b98579126e24c449782ab0e8a132c1b187932855008ec17804b12d6241c0dc843f018a02d415d82a9057260bc02587770046005436589150c4a04548e283d531751a362ea91c8855360bc15c804b119e1ddcc7d86c48097012c02a82a91c3a4c8c8818e4885530aa410d910333bd0aa60258907018a01644d29013248e4c8c82a404b920e0314cf192470096677c10d8221129d012e06299e3248e016402b805500960a7e6e681e79b9208546e3404b818a678c0619247016a07640bf817b02ca3c7c483896b00b2015402581e71c4e37846db894f05520a7c039819101ae1efc429860d1c61079e06299e30186491c05a81d902fe05ec15c805b00aa387c10a8e451bca14240f382db05be4e9c72041e781ea064402a805b1c8a1a34092978f0fb21f8470d92050fda504472786d9139a079c71a4e1f818a678c0619247057202d40ec817b1e3e25ac02d80551c32384c6ef850905560aa414f82a300e6064407a99e5062a0b6c8f984950c1a387acf2d70b0df224dacf1d103120e016402b805533c3633c0e4813b026e051c7abc2151b913c7e483896b018a030c05a805900aa270c0ef81c125aa633a056c05900ae02b47ab4dfd9bfa3c7c09c8fd6b3bf241c02c99dd027240a410b9054b3bb016402b8f3133b7085c79e59d9939a3b2c09c8e92b0d3016402a9057a0ae3efc70682171f9160be02c8055018a02d415d8e0eb02f0c2c39b8530afd30b1c9d2487d822a160a2ecc58b08bd133ea2485d910fa47ec95b83e3099e13b2718c05b00b2015471884951c595eb621f8f3aaaa7553c48854998df21e72991c05900aa088410a8e2ea3cb1e0cbd650f7a1ee3dc28e2c0970dfe09c28bfc50b1ead40de8f289009e431bbc9914a258a7a605c2de949892cb1bbc310917e92c30ccccb6494180b6015c7af8f610a0a3d8a15cc2b9120d0d96bf48f6085730d9415c899a92330b1cb5842b980ae015448c823906ca25944a08583297203144bc843f016a016402a82b92c65252602d805900ae54749c3494180aa24644b5897900ae08e42b989c3038216d429b894126da17fa4a0c96513dd24664b289ef1292250416d80c3016a07640bd81b312d603141ad951b1232047c4d54949818602d40ef894912f1257e2ab899a9283030c05a81df12f225044a4c57325da0baa4a0c0c3016a077c1b2897912ca4becc348949128a28948df88bb10ca257c2dd84b5128124668e2896086cb030c05a8365022a07621b2c97912ca25ac06380c300ae015411c94950ade15e408a89c303823c841b289a90a1617cc7bd436580ae270c0e08f2100aa08e429b949500b2642c06390372aa60c04a46833f0e8246fc98b88c51ef620f4285836506762462aa9d869237e230c44489491222142c8e45037823e0b7c48c833b2aa5259699a8964a06340dc8184f6b80b6016402b8f6a92cb031405a82bb12d6030c02c805706b6279c4ad82ab12c93daec178f6aa9ab390ca6a8e48a06f197c81b4e8180b2015474059d78b666032a4cc53d2931675602c8057062a0b14b7c59d3844238bace8d0f71edd673e31086930c7d673639b8afd3397092c19848d584864e041978735059a06bc46a9356aadf) (ReplayFast.packedGroup 6 0x5b7c65043498a1a32346508c9f0f06322445f86650baa19dc640811515f21b5464a86f5294a1e941a48bb514b244ac26391c88dab045457c8ca10f121c64c78959f0376296233bc1af0baa22fc6468ca10f06322438c93451246221c64a97d30c4e31cc2e28459295e4fd4256832724fd199628687831912199464084d526f612f2332c8bf12fa1e0c64489150a1a328464f8923192a189c48884bc8a1b1e0c64486d50bbe321c2ea8c9f117e246c64084d5022e045457c86650a1a325437a8627334a5294a578b690142181c63980851af9143645f87831912045c26a82c7194225f4391871931e21d7c45c9185021e21bc267850d14b21ce408f82f51769199657c88bf058e06bc3c18c890b82327c95782990c5a19e433b86652f120d6c3d1934305721bd437c8c73192a2da405098f1010a360248dc78319121b542ef8c870b82328464f8719268a248c40b8c950dea4d0c3ce8c390c1e246c57c913114b1246e45f82c70f0632243c3878b02a654bc0c2833116d20204118935a8dab22fc3c18c890b8256c464f897d058e245457c86d51236320426a950726c6045c9bd832708b6117447884cf18e65fb473f8f812bde46445b480a10ada02140808c871afe35dc2858d68923722fc4be87831912245465084e71246325431397ed12220c9c49485a28dab005445f878319121704ad8897d0532246c64084d52a0e4d8c08b8157064e116c36786d511e2033cc589343165a5b3a48dc8bf12fa1e0c6448915058e328464f84e712361e5c4918c950c4e244449485a10e72116c326866b110124a6270975731f5248e3c498f10169246e3c48719268a229c27387010f0632243c582b90f3a31cc37a86f90da232541e98b69284255fc1d582511b2d245600a815326f20444ce649118b8a11649fa8d650b49241e2ce951a920b1b2432648ff849623c600a8afd302200c2477d37b30352396a9994970da654c246fc01507ae608c0ac940490fb133c39c47f3802a170c26a8501288e0e4c22c9615330a57ba300c1bd14a1133e00a928e85530444154436d85564dc2175d5d311490ae637b91bc85530054a989379047e2bf214fc19d02f607620cdc3b91045030e00a97368047005437c96e3048662d437087352dda4862010c0ed2a89007e10396c8802b00540618023003e066c1899335320a46142bd92bf00424efc9be419b803e237c2ea89792f8a066c0118015320a0b648c2857d0e6e4afc14f932103020db214fc01f0046066c3d084cf070d066e00f83130045031e1c583ae818b152ca7d40b58e321c8ca1540ad8dfa361202dc6fb2519016686b90650cbe439202bc6ef23c900860118021002a046402ac7a32405007e4bc8907018a02d400f89c300b2441c4618889117621942a1850300aa031c02d858300ae252c4a285c72aa5015e02b811f1ec20ae4056405b8b56270c2e885c300b6246a063d1071186222445c886f0a86175c26891c9235e651448885d11289031605a850300b2015400f89c3018e030c02b890512b2151408f80c5136e17b42eb8f7709f6160a062c5c30b8e436205ac9ef00b201542d5801f1386241c4d5895b0aba1d1c8a488bb1186219444480b50baa0bac2b7899b331a26e42e3805b124502d62ae85ab2345016e0dd85fe80b3008c186948d2fae27bc02b8023061a0164be5951d2e8e5ee402a801f1386150c06180b513c25c04a2b88bb10ca4ee44cd85d109f613fc0ed80c480ab016c0cd801f1386030c05a80550d220aa46e5829e8553016c02a819b003e10e406180b5293a180202ac05b00b2015481a429f822a076c21f80c580ae015411c93a3120a23bc47897d10a863e3202dc05b087e02d400f80c3033604540ed805b0552031c062805900ae01542f9843509864e8cc528c45053e633c74094c11bb25f8c7a242a98ade247447f86c480b7066c00f805900aa383c011805b05524bf202dc0c7016a016c02a8447077e130a267c02301864bec8c293bf07050d0e28594dc8553031c06280b508664f44b0f82b72656130a0cdc0212102241c4cd801f13de0aa40cd834286db168c6224343938616d42ae81b312b60d0c9b685fc8687008c02d805900ae17541a189490eb24e1c1b694d08687008c02d80570b0626ac18697dc8337007c4e185b513de157415481b3128e44aa08ec11d03363ea2154c01f099e0aa42c185371386016c02c89070686443c4f7895b133621f43f987012b4627840ff843f00b6016402b80551c663d1c09a900690fb1a44a6397008fe744ac460889d117616d4432805b00ae1fcc33089e10eaa2c3c29a47f38e4a13aa304c6f90dbd0d0e00f89c3099e0aa429b85d513de0d0c4ad436786de1e721a1c7473286266a0fec2c103fa0d0c17242a980ae01541548907003e270c1b3855d0aa226621b3c3670572256a300c05700aa0aa2267c01f0046015c02a830d291a1d6443e82a98472241a00fc023003e0c3401187a305525264010801511c90aa606280b5056e0aa200fc01f12b50aa602c805522110a7e02d805900aa255c8088e45042a386200fc9070552175400f85370ae615e44f78747225622e443789ab235a266a00fc01f053e257c4f7429f899e007c14f82a900461e8c06380c30b921e7437386012746372c2fa460180ae01541d28435078a180447f856530d204ec09b8dda8c03)) (q (ReplayFast.packedGroup 6 0x549280ac1f7243540462dc922a90f321e42ca4e939d2604e44e6500789a635d25fdd2e72f212ec627a810f1aee1ce257bcacb17f6324c61a8af714a6631c5d84ffd9c9a0d847064fd7833e04c27e3c0bb019607627ddc14b13b537de0a38df71f7604e478d4df7828e37da7d4c4cf0dc93e769cd975b03093e360e48fd69ed70d040e091c3326d3d860a1996c8a3f147c9074f45835614d2794c26b25e609ba790c74524553c7e04299a29dcb07dca9282a31132203488e4c9d8372575200ac01519393b3600a8ffc960f00545834afd802a2bf2740c0151dc938d600a90149c630054cc54e1f802a5e4a70dc015204d37d600a95569bb30054ca44dd3802a4ef26dbc0153195365e00a98d49b0b00547664d7f802a638a6bec0152b2d35de00a95009aeb0054b5a4d65802a6382350c0150d41311600a96b2978300548fa4af5802a4862579c01521112bbe00a985894a30054c2a49ef802a5a524f3c01526cd279600a8fc693c30054c1b49df802a589a4edc0152f5d273e00a907293970054bc049c3802a5ce24dcc015210d26de00a97729357005496049a9802a5cca4d3c0152d71269600a918893470054a1e499b802a58524ccc0152bf9263e00a93729303005493a4979802a506a4b5c0152899212e00a884a92bf00549fb495b802a4f5a4acc01526bd253e00a926e929700549384949802a49da067c015019d251e00a9132806300540184945802a449a4a0c015225924e619d81b906d124de04a826e92630cec91b492f899e4d5a494c5bd0b762bba491c6f708b21714b06491b8b7a16d457a491385e66072488d31f0b49241e35387930756239438d871d1226548247fd3950e3a3ec2477c5bb07563c8438d871d122653a2472d5d32a8519f62ab867c91bf16bc9d69448917f18b4bce48938b5e2bca443c5d33025214644987250c811fce37f96ee8dab1d1c91544e58056139233ed5d32af11436199956e898f0cdcb7b4329848657c4c5a41078db60cc2025c015117e1e0c64481070652012c37a862728c225f4263850d08ba1674b0e450d802a13542e186f50c4e518428692ad26fe169c12582492a9612b40ac80310e1619f41de83a28a1b00540a9885108ba58721e6c2d304960caa025c78319120ca426a810712fa22fc64a850d08b24decc118851028605646fa8af9079a02040258887008a133a1e6c0152ffe0f34a1f450d897a0054639878319120ca42e184d5020e25f445f84c70bc6177c643850d1bea2be45b480850daa15ecc9a95ef0a02169c94e939d009205646be8d69006214241c88d768dab31cc45f87831912041c19484c70a1a2be46fa8b69010a3254b27804b993e63c43c18c890652170c26a87890f0e1c843c586d50a6e14041d28177009618fa36ad8f119421e2438c878b0ebe22ec3f881768a1b13540a988510fe61b4c19744c78f06322419485c3020e25f445f95b12696045c47f4329802a1e0c644897d117e131c313832908b24ba412596c3079e0eec57e803102b2608a194c3290979131e45f878319120ca425e8c9f1902323464a84c70a1a041c22c86d51bea2da457c85c5302630e40de82a722ca62046c44887b046116497494af0492671c256874f0e151b56bf096d28a1b320465096311245131e3c18c8908b217144be88bf26f6416c2d2873309b62be40ab92e9295e62d4643824916d21b54c098c39037a0a9c00a97a131a63622194c0150f0632244be850d0bc6178426386f506521164cda96b88653131c37a878319121704194939119410ca62638783191224a43c18c890a1a177c6438c810a7a31cc26386f50b8222fc9a18c390bc2041c3f98df515f22da40428907193e0a9c31386f50f06322445f87870f164ab479785a704620ca49e4825d176a4d7440b47f3802a17040a996d3292e117430798db2c39131e3c18c890a1a177c64385c11902327c64a84c70dee4e4436acca10a7a248a263cc950f06322428685df190e32040838c9f117e31cc1e983ab0daa1e7c2638153292e5ac419786d30e6e5b4a263cc73117e37d457c84c716d11b563908ca131e25624b05450d802a327c3c18c8912fa22fc36a86270a1a11649bd92e90e5e1cdcb61824b079e2c1a286cc9f0daa14343c18c891252328431386f5117e32043c4864d0d2202d429e8c87058e647236ac0150f0632242e0897d117e325436a845926f61694399815725d20924b5c46d59902143463987190e423284c7893ed31891996256927e820f19940d781070f06322445f84bd0b8a116433b832724f919de37b845927ea1b8431692ae8ccb041c3c18c89117e12f41a4d37b20b61ccc488410786921e0c644897d117e1704332867709aa15ec28080490daa237c1c988510b4e041c19388d717821d3c95746d58dea4e4233bc783191219942ef8349193e14ec64087831912177c64385c10f3e1c849c882b90dea31cc64a98b910d2225435598c48ccb1e0c64485c106921e7c33284d50af623ba332c3490a1b320445f878319121e7c4728af90b824e4415c86f50df231cc64a83d316d20eac263c085013e35d21a4cca106921434263834919421e0c64485df190e152c52c44c786923284263850d991a157452c44c7869214dc3c18c89117e17042638c8109aa541c9b1811726f6055c193845b2bde1fccc9597ed053262cc8c244c78692) (q (ReplayFast.packedGroup 6 0x54f619e833515b554ce19c8ab8aa5f1d541fa94bb0d1554061a6934a889f1c9422754fb8756310aa74c7552cf9539e1e789c2a9bb06f491a54db8bbe4472a68caf90b7e31caa63c5b915f1330637f92cc960b330458285b1164533062df85b319815306c948c2ca93b0ef4a4ac2c9226552362078e62977316fc2d98bb887af0f5c1fc9918a8c32c842d88b02997b0cf45ae47af8b6632f2274c747237e1ebc27451bd8df646f247fcf4918e913a627488fea8bb16f42dd8b0497872f0c2d88bb689d31c8c274533d8b7a16d4597415595fa055499e545786660ce45a6544d9aee1a1aa1ec0f9312150c61dd97e6a7ef50749fb531fae120462679c03113ce5952663c3bd263d32ae6558cc70b7633ca67ad73b19ea15745365421897647daa0dd8b12fd94fbe9f790d90dea436434894bca8231bf413853878c524e1aa02c0f906154fde106828904d54fbe35a86a31ab54fb607682b6a7af02e406684c2a63f18941e8931ea7a35ecc8994cbf966e16cc2df8cbea77b5074b9553ad8f0a30429cac7592f3148060d39200a7135d9c32953878c5644ca9bcc5d71a8d4dce314974ea6ab04b41824c7998f25c6466f4ce186720cec559453d8a7a33842a58a6a8a7b155c29e8a7882f34d540bc527196ba0cd45fa4cab8b6a16dc65545ff8b7217fa543ca870a9e29a25a3c6ef2fb12a965529271066e0cf45a353718b7e32a29b6c01901394d9e269853499e316ec67853618396171c0a694448bd3136c2f4535f89aa170c9aed95901f6169a9a2d2a52e894cd659a8b95010a3342995c5b116194c8e26a87388c5f18c4317531f928a27ba960d6b719e14a3e0d59934869f0d3c1a880ce92bf00744af52778202546a4c0cf0d130118be3179133822e44ca93ac1a90b4d49c619d8aa4a4df1ccc2908684a46f0cec7084173867606e40b943d79e2e0f5ccba521f8abe321a90cd91f0a7a152c5385203a406346c2ae8a7ea407150cb5751f5893a639a8f9c1af019d472607d8160a1b31abc4944d178f0a4362545d1c91a2e152c54551c98aba150c53d51c3824e3b328d7c5df286144e63799138a267043c018509589963bb2844c5c10c3a178c4a34c798a9614f45344c6d840e5e22578c5b70b6a32a24b7c6eb12dd1c3e38794da92fb2bf4622430781f20c1a168c2d12ea524a635a8d5492470cec400491b9afa5792483c0fb02311b0e4a2819a8133115c04c468d9d065df4c45922d216d198648d8c7915e1185e49499ad18d90c7e22e98b485cf248c57c8c95193e1ba45da8747212a185c025831f12462be40b5833d16d21a340b58c95176a327c84a908912462be419e8b6905ce198464d8a59058e045c45c881d0dd21d1c361913f0c3e1c9c74e91bb190d1b0e52c816b058e42545da897d021e513c6bb86cb1d3a321cc10811f05c6085c6ed4661822e230444e897d0c42043c3308701125d0b9e4918af9067a2da40b582e70d1b0cfc9a642e792462be464f90952112230c44488b9103a22ec432816b058e2ed464a86170d862964640833d16d21e4c3a385572a9e512448384eb190e322463984c90e521d542e286ff0e720b9c9a1811b191a162434691748d8705ac84a8bb50d86326c8c298e5289e083c70781ff06d641c2491cc95193e1ba45da8747212a185c0258923245644cc8d6c115190144ce2da85bb191a31cc3d198fe9247425430b81150f26327c5da8a592112230c44488bb192a1ba43a38c810aae4e2448383a518e663fc3d18c8d2266248c64451338ec6296230bc16b13ba44cc5da804b192a327c57c909518721ba419d90890daa23142dc85bf0b7a16cc41e8c8d18e63204644811714b206e49b094cb067e2da45288617329d462616381112702053c497513382d6425408a8c81211222eca9d82c7226632240a98919274a06bc48a51338b5e1334b6f9512a263054c1638919055206bc9d2512d834247640ed511d89a6172488e51278ada65d288ec56d2c51443e2e0934298f3246c2dc8c78a20f177ccd550d9866a577263bc45d0db92bde04b85d3030905ae65081c5176a1d1c63b90d9009605ac64a8c9f15f21ba418fd22b0b7216fc2d98c8d18e6449c644416b976a31dc5fe90d917522bdc0b588bb211105ae413831f193e2be461c999302d64d82881c7a5228d436663b91029ec31e8c90f4c77822a32840e28c77220e43640258c95176a327c6408af90e8e1ba4be44c77838a31dc88e910f223a2ff48838c77176a320461c96310a7a422464388bb2762209c7b0511d98ee441c88e8c95193e1ba40258bb519021d1c472935118e616d464691278f460ae288ecbfd220e2ea464a8c9f176a320461c8747058244ac47288bb118a31cc413883d063a0d8c118829b054e50b45b45107a20e3282887d6310a6e60e42ef96d8a20f071463b8bfd21b20cd419987930f2232545da8c9f190230e45b489070e8e31cc3af994f1176230c3d19389111232341d289238f26242c4918733094252ba881cbfd066e2be263bc1c518ed374e0ea89211ba660e263bcca118ee4366b6f8c8098ef3224640908911762194a244893912631dc5785095992a63c464f50898ec21d1c5da4c778b7a16cc63b4bef8e0e1c240674ba9a10e2ea484398df17dd421e5fe834117693dbe7b78e65026a3fa2840c0851ad541e698488c8a0e71bc4ae35027ad32) (ReplayFast.packedGroup 6 0x4c76741988b216d3466078931c951b2a342ad854114f92a3654685491a31610e1e584bcb06f1bec966583589064b32c09d8131a9160bec5082b6afc3047c5ef4bc999ca047c5e450cfafc2433ac0ecaa33037352c0dd8b3cb033669cac18386b027630c69c5207819a481ac08c4a907fa5b0c2f657ff81de130abf1c3c50d7a58e2bf0ce59081a435ab04d60909895f76c10944f1bb55f6618987a127955f5e08f8f3e9763045c5d84eeda326560a459c4fd291d2146374873f067a07dc45988511dd956d6ada96deafa30e1cc868382af971e8418986c72797616c3bd53518d26311e31099a0987b279c4d2945496db2c5c2d98cee95cb347c2a58a9695a32564c6d4aaf95a216fc2d88aae95a32aac2d98b6c959b2b342df85b115a12b3660085b315992b7e5728c3d0b662b7a4d9caed0b7a313a48fd447123e16cc4d94bb9a79635dc4f747178e2e4d4251fca3f0aba155c6234ac197722af42d88ac0ad972f2c2de8ac697875b2c5e157c983fe3652b5bc761117622f444896b6af8b5aac91557b98f0a1b52bd7c89110ca18fc39284eea9d31af4a744ae58b7e16c45724afb8f1e2beabd6c73505960b2432883bb079e00c2bd0c341244534ae69585b316512ffe2db8bfeaf3b38dca4782d9076e0f244d45799ab6e09c2bc9c2d3047e5e4619896ed02b95e3e1dd89a89be31beca598df0af1725e4c5d5781ac2a295251fca3b0a9e28fabbfc3c517e55dce2ab8c4eaebf1d74b4d574193520b625adc1bb16b55cee3128e9cae732df4a47573783722ba2b99d49d05b12e161518b84ae5f0a9484d572b87f25c662c496d696b30a945ac57018e621624a034021a38a00843f953ff8d96513c9ff56f3a5a20842b77d4491a6956962dc9748aa83088449c542f8b7a02d44004bf18e62501a5a4c33306722d225aacb55066a2fc29e8c731280e0fb44d443d78eaa134c2b683d6938738dc37e89c2994b16f46525387b0423de24e1c11113852cae9c2893d270d2ba657481c116552fce087811717e5316671b86fd2f164f42573cae72b4a550462c52f181a64bc29b9c62526e50b9e3ae82e6a31327748c4526f8eaa49ba7b5c3331ed52646199942e922b264448a42a993220aa2477c54f11dd1ec63a187b091b7034c46d56ab8e325aaa6bfc0271afd0a062528280931f50c44c7401f8c62007ab6fc6e9339d468636091a0ad930e54cd956c38b8a60d2976c0ef25d950c631494309d5b01cc75656b98e7666ea4f0c9ab13c15ade39e98d8a6ef1e149bb54f38ea253cab40c5c53245384637896808e2f1c5c708500b8532402a577c07915dd4bc601d92f09beb136c6fa56ab8f0e5aaa6bfc01b1afd4cfe2e298e885030e7cc4b400b8502002a74fc6f930a1370e2e2933e8a7b14f46e14d978df25bca624ce9f2e7d2fce71b8d9694a3586c52849dfac36277a573cae7140e07045944b7d80924afa5a5cb4b16ae0cd45f94b4b86720ccc5a54a2d96fa0ce462449f9945a0cec19989f8945b27ec19b8a2cad6b06ec06256b3aa662bb419e8b62ad5f0ccc6085113966a0cec630510d826a5bf2743d10d2226103474350f3a1f239a420690f2ad530fe4bbf5597ab2e310ab4cc53921c55a5646b804907b559f639c88d709f25d5ab27d8870de2620ab14d5d11309589e2698f17021e35d2b0fcbbf0b7e2b1ab05c3692c160d8ab0ecaed0b7e310ab05d60b24a958562a9855f14d9490e92184db1ae9583656d85b31831582e0dc9968abfb34042da8d42abe33d246ba5553b0ae16b42d98b2e964316b42dc8b20979b00b41fc9552944f5d2491587450e8e2f342ae8a26aba30ed489955c38a0256fe26b9132aa7f07542e680fb0309291e19c8a46963b1abc60f4b1396262c74a218a0a969b54fc56a833d169954fe19a833715652fd6a9f8ad506762fd2587cb0f0e7156ae30f83df2ba12b5ead58ad7066a2ad2ad5c337067a2d3aa9fc333066e2b9a91bc73b246e606268ad6a91a29543e66885bf16692bfe2b98afea6c302dc9b054e9a9d258ecad5546182a64e92276c4ed09e132de66c85bb1a1513b627685bb099632da98ad31526f94cae017839b128149263aa83f53231338e8df924911760a6c3f895c304e11ebea3085bf0f5d32962dd89fe95ff136c2ef95be94f7543c671855714f52bee57f8afb0b7e16cc6524afb8f121e4c57f932b15f55176a2e953e979f1d143a38bceabb7610c067553f995a16fc58946878d1254fc34398452da156ee9a596ed06b556be34a9888aa871d7418a5457aa364d2c960c14b0492033a938c15724e2169439b8eeaa4e3055c2d34ce99dd64e9253bc69514ed32a6aed8ca90b6233a2678d45724e12c46aa18b10998b56ec9604af195e233c466253719a02155c54b4ce19a0e155c54e4b11a6e22c4265ecce1197a2b9a543d5af150d57be19e8b50abcb00b400e8118ab631d541fa856f2b3f134cc8c559794c632ecbc88c06ab132efc2dd8bcaaaff61bc2dd9579977e55be6218341180d2f1666885bb1a012eeeab78bbb0b762f12ab7c5b70b6a2edaaabcc5d0b6a313a395c3ab0e55554e26e96d6a80f1cdca03554b97b2153c5e54ba185b204444d44b41ae825d7c5b14b3f96820ce41998b3e96832e8419a8b40aa8b551458b85bb161155162de85bf19612b8657085bd0b762b7aaa1c5bd0b762c0aa99c33b2a65)))) (q (q (ReplayFast.packedGroup 6 0x32464dc8c8504f6245c327862b8c5618a40614c85937209ec64281d50b9a1e8c6e99839061a127c02d949b026613040728c8b830a60e42e681d50bea054cc634c85897a26e437d94b2976712f437d9396951b05fc24549b984f604544dc87a319161b2c3cb8799151a5d148b8830d038a3242546c4bd22fa1274245808f0989294624e84c4937326e4c7f827a937309ec08a96d9097a60e424f84c10d960714078931c916717442e983d290bf04541e942fd822a161213dd44f04f50abe8099207041509ee528885f04f60bf4459830d055e00ac097831309fa547c0e2976905ce2ecc642811f1e765f749c38221027626e2528c85f055e0b24459831305fa1b2c36486490c8e13e427f84fd0cf22a3439c92fd25b9217e13d82af1e1e22cc186802b025e00bc00d8917062636dc0e2816b2ed20b9c5d98c93190a047c79d97dd044207dc7ad8b6706d62944bc9427b85fa22cc157831304f613fc27e885f268a4a740e28483251a4bf4546931ca68b217ca8f5343b1163a0a42fc2fd116609ec27f83130d960f2c25e867986261b2c324934284f70abc017802b003622cc48b83131e1e36dc0e2827b30b24d1213dc8b30626161c7738f0f11660c4cad385870f460c3413d861931e6614213dcf0f11660c4c157801b122e00ac6db81c505fa569c2c387a309ea14dc186812f0592078c31897bb0e825ccc0f482050cf21a0c13f95b70c32181474399af0df204cc0e28d191f521b9412a838501a211241ae83171c7a018450f885f04f538f671e8e7d1c9a1254a0c427b9436287450989f50b7e09eab99c2af05923c3c31895a703e6383c1328d1893733cac1bb8f5a855f0bf44598917226622cc15789b9061a0c4c16b875b11ad26e617e8117321a0bf445989172b7e043c1579733061a26e40188d7707220ee463a84bd09fe0f94707828f0cf21b92c86c2fd09fa0abab99c917062623fc36542af91660bf448b95bf055e208c37b95a6855f3c3c459831305fa245c18682af2b7e5ccc2c385c926865ddcc79c6f91a315dde1078e0e9147045c6db42af85fa22cc48b8313055e56fc4118ee70b0d0abe78788b3122e0c34bbb922d1a320abc15888a2b1e340f483882171cd1629e6ed82df1c655cce17e85010f365ccabbbc8b305fa245cadf9776b0d31864c0857779e1e22cc18982fd061a5ccc3cb879b0a025ddcc08d0131c1d5dde30c8586ae670bf4ad39617a76612f2ad3c8b306260bf42c384fb26853c3e459831311f763ec36548b3a89e0bf408b82d905921cd43988737301646140878f0f2a3e569c4dc88b3338a1e5c9309034916713f427f811705b20b2437c93b51166604447d55a7a30a602c78797d92a3e05ac0e282d90e6e0bf4ad393b32c2d569ead38f0f2fb2161c77387a330d1569e8c2980b1e1e5f64a8f816b038a0bf437c93b531e2585a787c2fd1e1e1b2c7c9973331f53c3e17e82d905921cd43988737230a602c3d0990524c215ec27e84fb31f65ddc9db86c704ae44ccad3917d0cda1b941268f0f240e5242ad3c7350e6e0e8c36795a6a7fb45f49fe937eaf970a3c56497eca6b3629c9e45261a4c24d641c0425793ba095a8b8c2e71941445e41184bc91a7464c4694a8d951a63ca49ec823127a251247fc3bd226522ce16c82c93016461471291331166641436480ad222e0ee425e48b391665f2c2c348fb8e6e602cc8285010d9623ec47f5117a2e21a749d19117151a632a88bd8f330b617ac88b58f18b0e13ec9db58118772254c8995617b0222a36b0b8a8ca19f419409c8f3e9e833d04867576985ce295a86ec4bd2d065d0c5e098ac8caf195c32c865b21b9195e830865720d55566c7d89b925593ea626084a1178203047d448a3898204cc45184a10d110bf6a2782fc9adb189c309d8df31f50bf6c0598e505fa1614b6c86132a3e1dae0e2868c8c270bf436598fb0c261dac6b686c92db21614c6f92dd8ce623aa3b5c2fd0d9663ec5be86f525fa11e48cf461385fa1b2cc7d8d6d0d924dfc33598de85fb6394c0583130f426414bec82d9230a2df43b585810e6e1cd495f98fb002e007436392dd0c26075c0e7977717de0bf4aac917d07025da437242fd8f42569c17e922d07014b76bec831316fa63ec36392bf003a641416c87350e6e1dac8c2980b2922638c96e9558b16362c436f5277a2fa19b49bf4913922649dac74c2930499457ec73915f316218cc8c158e78dbe1b8403f84ce909f02e442758e386261e841c358e1a0023a0c09a8f78a02748b49e9838491d7404c4758e1d043640a2809d05533a6404ac6fc049263d636602495e507b112fe02483d888e711cc25f4671921a19c4c4e5075a0ea38bac6ad0c51ec60b7c8335171862645c28ecd1d906fd632e4869744b0233a0cba284bd2d063bb4952813130224004b618f79221a445ac63c7a30c3a3464099849f1baa0e12587c2d7161d41de6f884bca0eb41d42069076a40f02e4c6351d9a40e5a0c8ec84c4b18f03240ed58c3851604cc1ae58b9897a254c4c758a593ba0b1c5835897893a669a170c0ed05c2076ac40d3092306639a338c671261161a668c8619070d55669ac92072ab1616e64499b119190dc61b897d0838f03640e3512da25a0e02c2cd2a529af2684a6b43e58f460ddc1f29857893e1872c2ad20709816146c3999470709245e18689dd122d) (q (ReplayFast.packedGroup 6 0x744b04436f8ea23e5a170c11500b5075ea48925d0a6a06bc1fb405bb0160b843d180d100b644dc0eb8387057b0384c4f41d780b6034417087a303ae526cb9c84ff17e5075e17080d1007223a4365836e80b7034416c87310e6e461417087a3007223a415e8381070e49840eb837100b661521b8c6cb20690af6068918505c21e8c1b880d105b21cc439b864f2c1e095c39a82e10f4600e44748383100a03b493582b7057a0a34893931f003a0ffcb63805b1a310b8606892fb05c10fde24098e285c3034401c83f70f4247445be80d1176603441fb803905c21d4497242e181a20b6425e83f701a20b8437f85ef012a09bc1388287056243722f7c0390ea21e8439a91d1263d0b863d082d9058e0b8489697d087ef602c1fb4527a57637021fbc3f7097a034429383dd87ba12742f79819098a1e5c3cc80e50915149e1fb852710bd121e365848690bf00e41fd80d1230a560c8ec4527b12e0fda243c1c5090d0fde1fb80d100725c0416c44878b1258c487143f781a2121c4a98039230a0b64a4a83f71dda669c8ec4487897a00e4068918505b2043c71281170e620b2401896c32d0604ac8ac936685c30b84be84481a77e52421b7c2d9206a0b2491642bd80923d22157c33d2b49058e16b92b281a30344773891702c6034401c8313055e174ca6c837b1be20eec1e789a906de042c061898f079a1b2492185d3090a5a0cbac416381a20abc0b1837930d60996b0799a682c70c4c15781c50d9604542c49631216e1b2c0e2934281a300e415780d1097a0ddcb74836b02220af468c82b104ca4d2c2e684c1093604cc2f3816287cb187407881e3893e1302068c2af061a03440f184bd022a3d84b74963527a6192470741e3b1f60346157885f09020c4c15781150b1252e47b0860501a217340ea830d00721be40f1810b02223e720f1c13309b6168422d8dd481a30c4c1578481007204542c486cb0c0a52e448b82c701a20444c42810b099d03461578f610696075418b8133062607143d18115061a1be408898110216483c9cd81e304963ea413f825501a20f9474399af23ae38f2240c039055e045448b8313061a12f40ea85cd0f463d8430e81af093e1b2c1f284150a42130405c80e506ba54fc16381111aea149c98043e5855e0754189830d038a5da41738c9318fe483c63881f8855f0abc1f2848709061202243c3e5120a0abc1bc83130072121ca18805b306e46f4bf385890c4a4dcc98091552b0d121e1f28905055e0de41bb83131eea44dc37f81c5259a1624b18910b20023a0c06c804d006e0ddc800836b21fa0634158824f08c262842439743091a3c1446691189eeb0f94157960f1dce669a787ca93075229b2243c489090e4bf2708c4fd233d25260428e108c9f0a24a37451f826a3d1a1f2c3e50a3e12f437c94b88a3f346415743e58c9e252448282af061a00e41f2879b0c9a52f428f464f80720c3448289490c9e58e428f4949855e25241e984ff07cb0f9425e4949920a0abc1b58313061a00e407893f9082a05ac9a5951b050e4c944a4852c9d7f0cf40429618920b3afc48b831300720b5c78798e51eea016c2c489049eeb00e418982af1d7e0b5c787919f0d92623468c4f0fae761b2275fc3130d9525d64e0821712e93a5e3aa919b3231268631386f51c351056ba289a1082a535a6e0c62d12351dae51581ff153919e61ee947526fd15b63168e9c855f0abc7738dc10cf20abc18680390ed615b4c72919f2c725dda3b5c2af061a00e475f8039055e370433c82d70f46245c1c2920d26e6193c8cf84d32c4e1daa33cc2af1b8219e48cf98fa8cf300e42e48679224d37061578ee700720abc6e0856d31ca0c4c36587a3061a61a26e0c313055e1e8c18680391b82639474b8ebf83ae20148b298d709813a5e36598109b830b5c18986cb055e245c1868039021e3c5c893900719174a74bbb4c8584aa106c4e64a1596ca2e042aa8a1e855f245c1898039097a0abc595858931ca241637d8df107760f3c4d4803101f24dccab289048a3f1ccc396862926e6147cc8c42af86261b2c0e282af0b1258c498e42af80720abc087811705ae245c80383130d961e5c1868e0f051e607cc7349b9805a0f62157c31313721624b18830d31ca0abc47549b99dda00e418983850d96134c08b810f05ae245c6ba876b82da383a17ec5010f3619420fccff31cea04d47ba416d852a03ca06bd80b230a0d7201cd44f04f600e4443980b04f6044401c84bd06264df402a81d5230a5c2c15e924f287500e613d82fd320a09ec06b85d3007207e46e9810b02da61744c741f984f626e401c80d7122e05b437d94e682db09ec08a96d9137200e46bf980b0ed5035e13d89b910be00e44e1980b097a07542e69839093e011c0998c8a807326e413d80391ba632142e986cb077661745d0403984f626e43658649022a5b64b748c850ba60d9c97e89170776030c1e6830d021653641bd8691007247142e996d9008e11c4b4181852e4e0d5cb8184c911d60a3c7658a19142a5a7c50f403984f619242e992fd122e0eec06181e3061a6084a6c837b0c6e05944e08f8d0072121464840398072096406b816d03f1324674b8dc11d7d321613d86cb13721924b7484bc937326e46488c8504f60c346e9810b317132464dc8c8504f632446e9948f04ae2e846dbc02d3171) (ReplayFast.packedGroup 6 0x333467e8d3117222cc460f808511bd343e7c9949d31f5334e37a820f2f965e125c0d07f208a5df410a8825216d2b7e087811715be52949df84cf170130869998211052a343a5fbc1f716473efc79d81351c412c561088e0e94df29bc3958b75162a34442758869112a2fdc4e3952519a523364668b2303ee51245bf4bf7966634cc6108b9317ed401e25d916a9e33547cbe58c09b1f6233c21e88ea98031d8491588bb0f061c843c28c1711223024c628c009d9f02147674ed583fe3b52695c2a527d1343e903838499d70adc1c24bf7828a3c62395c72b15292c8e6878ceb2a9e2c8a509cbf7143a1bac5094bf78de61bb452f4b21964234aa575c117200d2b6656c8aeb066e2fda46fc14511bd52461219790a6ef08ec4d14fa9a8ce122a615d4310ca1309e2d99376980b1bec39a9551135129be3908a6e95373ea40184a6f8f061e143918c17180249846044a61858e524474f4a29984e30146078c2126a230aa395ca29146a0b045148a61153629f4537874b0c42132c3955559921a1052a9cd3bf172f09047cb4b93afc2347256cc33b06662b625c0c6d303e52dd65ba8b9717024d445c954e785ae59f2629cc5310bd537e0188d7d01f214baa6bc45707665972a61c2c729234e040be98c89d3f3a7c02298c8a8eb0fc426141e3901e5af40f1543191ae537a1cac6270dea3e4c5d082d907260e5439899c4901f64ac065880ea84b011408c46c3822e1b0c89953698c3e4da2a0cc5832d313ea657e8fa898ef639c03e84cf18ee00c2a03c10f022e00c446b95c2a77f36dc8995397aee629221b8c1c106e14e1ea23914c945b512451653738e36288a9b3c4ad1e5d32e699e996a96db2db42de8cb8a6bf163cafc8cdf899a337a9aec1450b294b764b092dd22452b7e26a85c3022a4d723d5cadf155e2c1456687ab15814d163a388e48f570d043d553438b76302a04cc9dd022e44cc37b809886e306e455841d783ae0dc2513ca271f614c7698e86ed0de2317a98ecb5f0dd22d7298ac73b0aae1334a6152e597f20cdc57652dd8462050cc7a50138f0634ea71ece3d20262d828a6c4cf2645404e71e901294af453452b52bb8c4e07ccaac526b97f20b045d752618756562cc624ce982a633a448a524f94c629c44778a8ea45b1d8445d922d245548fe99293a503560cb2916d5dd241b1ba45ce4f239e4604ec09b8dd09e47380409c8f22a3b3565c5df4ce58e620fd4a034cb98b5e2c9a545ccb90b763392513ca8b1a2a1a9c5134a25b2d261bcc318a252e95475e53d8c52a37b04d47b9519b89fa63628bec0cd042545c69528414a2b365a42d98c572c1a0d045ea51559a522a8c08f8bec992332444e082591f19453654a83a914dd0dbe1b78b9b0dd22e4a896c5cf23152c0e3798b02a1e743cc8968e61082643b2896c4190816398a5e4c1171d1502d605a92548d9b18d43664a1b943644b45e4415baa6e056a50dd0ed1cc2104487741d783ae1ba450d512d882e10247315119b10e0ea4c3743cf879e5e3a55ac6e90de22ad2885d5a909151b3626786cd00fa639a86ed309230659e27b6cf6d0b1a3c42840c1530b8e138422e85a69f3b0334ad04d5389ba572a1b2c23906c9333eb428d4896e3333c7ce8d5296ab307462e834117b11b3626786d70d9a02fc5b84b4996922d52824cd0b0dda2e0a809c33b156d3ea622e83a287d70e641f58f2e9f3b1ba43778cd69f2f613c1354f758daa2f82681cd031a113d2635388ee9ae71e146b98adb180e02145a84f458dee4ba4c7486dc9d571e643be4da99b523ec2534c73d0e7e29a2276d51109da29b26c5c1dd1b1538f619e833915d52a7e3498a9e816b5d2cc378557154a65a4c4198872e9638f4c3786f10b7a02d26c5c73d15ce362a667c6eb0dd2333a38bc63b15cd02d605a87169d172514b144e3db10e56bcba54a5d94ba1bac3778a929c4b04ac11c4dd58e6a1cdca4e82fc8c03180451c4a238e7a3aaa04cc3b901324b321b2d53906ca288a676d32524ba0cb25e4ce65081a43d258acb15181e2e046578ced179202140a28e8a9b6f11749af4c178f061e1460b4d75970e0cf4cc34d59ad861714a1280309a3348fc69a4c7f849a62c2638c13b1fc9311e3988737035e3d125d9d0491d012dc631998e723061c2a4a9c45725d12416cd48aa2919b33f4a248d308bcf116c2f3485f99ae354c6ac8c471a11193ebe98cd08bdf2cf4c0e8cdb067a4202243c14b070d0df63cc837d0309120672e8fe5026a3d921fbc78518450f761ee86ed0dd61ba45b843dd87ba2e443798ccc87bb1bbc3788b72870f0d34a8d437183ae28721b7c6ed0de2354a170cd4b1a76175c694426595722e745ca999316a1075e37686f1152506062eb8cba81a314bc217853480b7588c3b04039a89e00e202ad3090a6100e6c05805b007203449be80550f46060489b91853185060698a80548073016c068803904ca0b8408a810b0dfa523c71b914d230a0b645d083910e625c649db818103ad0b86132805b06de1e84170436f80b6034408a848685c361ac25e426584ca016c17087a129b212f2170c25700b603441328ba11b6e095c02d80d1174200e48a681150d9200b43aa972a84cb034416c82c905961cc439b825700b6034401c82e104ca0dbcb8c84bd07ba0fe40614265858e099402d80d10d961e84c7183810396))) (q (ReplayFast.packedGroup 6 0xc7427683d68a3f147caf78ada89db00e42d595452bc2372c3d183a52b62536ca2c8cbe87af0f5c3c2922b0e361d1c51181f716890f5e5d38b510e8e07dcbe2431d87ba2d34a878c232f722f8217ed5b107ad02d61ee90d905fa5784a87961d2c3e55143a38761118a20f445c881d117622445529127074a191405a960b042a5f0217ecaa505fa1e141ee922b0e361d1c5df8baf158e2f8478f8b4485fb0f745528c2317f22e9c56d8c0716a21abc78f87470e4248aa132c6912a3d056e050815b04ca00e417e87850a3e5514c7294e92c460c74276451f866a0cdc55c44eda4563ec43518ce0863b6394373862731f631fc5be8d1d2ed63c642ab8a1285fb55146088ba715b6301c5a88747067a1bcc51b85570e550996a8f97cb31f60c548cf951f31f610f428f415b8142134c0ad8039021e0f142b7811713ce0bf20add51f1a1e5f2cc7d83d1077a0f141aa83152ece043c8998e112576091c615910924aa479c8d98e24816b2fe451b8adb2b7a2d42050c15b01420b2c05a812f013e0c720adc0b502b60992174d52516ed056e05080b502b600e41748737059258a4cab8a2685d32cc4bba41f3a06a467447c415b816a0ba455280b532ae028416493bf03e61eac3d740b581421cc4c7d951f1a1e562a050c0b502b613b400c80a101f209ec18e48cd9a0e233468044ed82b6099413dd8fb1ada547c8cf86bd0eb5056e08780b5816a056c46f809f025e046418e963f04f613b246fc15b016a0464b6280392c7e0992395d1bf1f6222ec432867284cb0f74cab954524321cec8df88bb10ca099444586738f0a1c8c2758c1085d30c5455283dd06aa655caa2921905d236a20f9caa507ba1caa0adc09f025e02d40f98a6f0ce6056c18e44ed86aa0c5415a88de863b2cf466d8b9f22aa13b4557415b816a07cc53786730e8204bcb628039063a1e1451380390b8613543d18abd3006056cbd34a2787ba57849018a27145246fa55ed5070072045c3d18e8b0bc62b7c1028946863b28dc6168b512cb60c72339c6732a3d237e67f974b212119ce35e867304f6513c18a851f856a44220f9c12f02c2147c0f988de955f021474748df985e2cf469d915509da051478541f3816a04bc0b0851f2d8a045c6bb81f2863b308c51b8ba7182a2d4460e811f0a9607dc2bc8f3683e7655c01c811711be2abc1ee99570e562b043d78acd160a0b043538761117622e4413881d063a0b9411881fb03e62f24af048dfb2ae237c557cad728a228a645d82658f2654f413248df87ba655c3958ac1155e1ebc5668b050d4e554c3b088bb1182401c40a880b03ee0a94b15822906364a7a395d9572eea48ac7d886af15c9147e05a96c52fc600e2276cd5703ee2e7a174d88730c661bc512958107561e1460340b58eb602d45378afb2d2a237c01c82d931ca04bc08c95e5041e0104276823518761b142b28a29252a314c17485371c1e2dd4395837717ed13b6cab98e5041e0b6401c86c50aca0f7494a85370ebe22ec44888651c1e0a6c1bb836b131251746aa84ed169e2c8c28f8abc91bf1d6c05a8a6f15f60d5408c98e5062a010410788df2e9630aa46fc20f062a0d5446f8c2baf0640ba57dc75b016a35b4537c1172299237ec43986f11be0eacabc48dfb10e593cc44986330de5514920485fa10a406410a904c816b058404f8c2b14de02d401c98e5025e217a05aca6f1856237c1aa80b50b0614e4bb24a6fad8a00e408b8c2b0eb61b14267887d2f76135cb64949e91bf027c0b08c2b2d8a00e409795a931ca217e08c95e5041e0104024917710bd2336a928b8290bf2bec3ad86c50aca4a5429b87390c3e2334537885e919b159436283dd15f6655c3af88df1c1e22ec14d889110ca19044c488ccab535b14615875b022e50dc01c8bc9005e15e408b86c5252a13e443e4c2b8eb630acb6280392b4f0f14c7d55a5843e4152ad0c0b72cc9563e046958ea8b702f4a2d4c2b8dea189c615545b816602fc060945b22d6383aacbc6f90a4d52ee33394baab17191cc6f5585858a515431a9132aaa31bec31298df0ca1553e05c96cca9a701f403c80b3017e65baa52c6f9099e01f47cb549f80ca4a52a1bd007289d353e37d8d4f0c9950ae9eb92d4a7d344bcac2852ea4772c8c28fd49f0a3e629c734451f842e147a716c95729a638b2675c15d306202dc6754cffb37a319ccde8cfe9c43114c0674d4faaaa1b226a0c6ed1a5534ce1639790980b265460283bb1be1309616496c4983f2a2480a8b86945f15745174b4f969e307ca1b8c249a63153ca154d2190ca663268ecd1d195a1bcc5bf4d1d8dda1bac5b54d119116207c48740adaf3a1b240564a318aae28c267fc2a516c13166bbf86c918b11ec66a687b1183d2c66118844925592c2e58c8b0b09a22c3267ec6bd23c522a639d88a8999b63941264c1783ee288a609c2ab31f92f1e18a9738977b48ec1074b939a8233fa5c8c40700712cce39986dc963313342658b18946b6654c7d42e9972233fc5998d4f1a3a2f7c54a81ff05823e245c98863103a0ba2514cc13181e28d429f8a28957f0d04bd149658756259255ecc170f0a2afc4728bbd199a2af255fc785157e2f1c666c3371d85305e37786e917792f964bc86c897a307fcbde4b9197222f443a48be497231d2c3a68d2096630b249df48df87ba2d3460b8c791d86) (q (ReplayFast.packedGroup 6 0x191205ac2650eba159417480b504ca1d741ee803904ae0454050825f02f203140fb96ab202a351c54e8b370aba0aba062ca2115722e3c5a28b77173206ecad680c5074a372c5c44179abc20f746a18b95152e2cd499a855d03760cf40bc425f813e0f741638ced0e761e642e184fb184234cc1188afb113607dcb55901519aa097c59b489b94422ae45c78b451732558c0ff85d52e2a226c1ef852c95f7350c5f08d51152e4cd42ae8ed485d302d43ae8039022a095c0878bc90142045c16484cf04966444ca3934a816b09942b5826507ba0ba43ae80b5183e2a1a532cb9519a228a6b298d5485d3095c01c962304ca0f7405a853724324dc467082e9307212ec25985df0bca28a490d8f6103ee0a6c4c48b9c85d3095c01c82650eba0284c72820f097612cc36291f71c1e450c4f040b584ca0f74b1180b51aaa59445ca40b58ebe22ec44880b505d23352514ca65135628a2572c73b15ca222a4f7c07b00fe169235ec62530a60ef44f786bd198d27bea2384d513dd28965128b768a9754d4c48861c89e313c49fb454795f6152c2a38a5895f7487c53f4ae58f062e2a4d2c9a50062644412582032dda4b2256fc0cd23a92b5e4ab8e2d1c312b36103830a958353046674abd8ca210f43264a6f89a60ef49ca83d1077a30f2514d75b26da28a2532c1d50b9a5112167c2cf327128a60ea85cd2a7e5d62513c2033161289637986eb1739284e0258c9f2dee326a48ec5b7273d17a669c94e51a15179e2f4955f0b8e179c6fa89db047a09aa488c1ff1a0d233622c94af0b8a62d479784ad0196244235ec2411f024ab4383845e87c3618c5d483e1311119ce817905d042a42422cbc7192a5909ee22c94af09423cba132c27b1c6e02b44e1862b3176099421a8038863b153cb56426584f638dc056862b3176270c08a8265058a0444263831d0d7a1d5c982431d8eba09ec0568e370c5662ec08589c30d920c744bc44f1a83a080c79444c7a38a1fcc14392d4863b09046cb426584f638dc056862b31761d740858115184a25e45bc875d015a09ec71b862b2d8a270c08598bb184a25e43648c051b2e08c439b975f06aa5f2c1d281150dfa09943b288bb104e2194b899449063a525c3d298d1098e504499382d709e255fc61544c7811a024c5f78c76815b02b4c7d4395a65a48e49d740ad84f602b401c83c11d3e09ec05680392efe0f04c058cfd2c460e54212d5450872155c5318a0d146e10945504439aa8a30446588b171a1610963c283372dc90e56056803904f65dfcc058cfd2c460f041d282650ebe22ec43295450ce613c46088cb11a0e2c5c2638d0a863b231441e88bb104e2f5460c94ff18ad02b6313875d04f6012437e8e37236e02b435e831d16562e5c47f431d978e467c3ab9550815b09ec8db875d009238dc3648c59087210945e398e5023203e476692190eba09ec62c8bc71c6e012408c80ad236e1b2437e8d4f1f2e099421298e5087203e476696f50ec2231441e88bb10ca50741d28c09053655142788b17189e24e4538427bb1f61d7413d831d0b2e0e52337d7812c2a155c63e459793ba18ac163951f0d7a00e4b62875711ae030c1039910872b09ec18e810b230a277431582c70eba0e5446f951f32222f921cac27b063a2774315810b058e5d7c01c89792a3e5f2cc88431d84f6045413285970c4a0e54162980b25f61d5c088810b063a58e432886bd0dce1e6c37d8b79289e0ad43ae8765117621943378b0f0b7631cc5bb8a63188633646268061054e490c2c28e488cdf342cb358c4e863b0e9413d8395058a165c3ab81151f26547c46b86bd0186081c5bc827b072a0b142cb951f0d7a513c3ab81111f26042c43e84c930160ad43ae8625022a09943b29111118a20f418e866e872b0e54c7d48a38dea425a2cbd8fb0eba0e54162827b0222042cc0582b51146353c08a859724321d64289967c9147191ca2d89e68b2f0e54c05875d2a3e23343644395872a00e4289c4352a3d0e5613d875d062a0e5213dc27b11461d5c2cb8d6c863b23ac28996f9067e0c72337c6f52a3e161493b88eb0cde22fa46fd41d2c89228ec7d827b0b2e237c45183c9058a3e4c313921931ca3a0246fc8a304f6602c466c6272a3e1bd421c843d056a23aca0e93bd0406506a451c75d0d92547a3efc557246d1eae0ee982b319d1d6e15a8e0e8b2f09ec16293590eba63eca8f83c50d9113b662181b914c509ee7c984ed2ebe1d743ad98fb058e33b4c728039230a0f241e089790c4e547c37a890704f6559421c8425065a14b41b38597255e4dfa3adc4ed230a0b1c7c9875d2d36043c08b803913ce0f14bf188a30ca21e5c3cd891d0eb65eec99194072f22091414787ab069a0dac4a39203315223aa3d5cceb2a351cae152871489db3e4c3ae80a109da00e4351c3c131f513b6132875d1f26028459598fb074a0f0435184ed175e2b1c5a28bcb176a154c3b288bb118a219441e94e5246a2f540de938d17b113b6132875d1f26028459598fb07820e943a3876111762314432883d0e5613b43d5855316d230e4843962489db65a427647ab9656605439547038e061f7a395d86f06391a8ecab876111762314432883d0eba2894532831d302a13b655c962515d90c765c19625189d056e5e5867d145502d6472875f227a2332050c0a102b602d486c851f07ba) (ReplayFast.packedGroup 6 0xeac27743a7874e4fbc05a85471d3e310c5848a6309da1c7c5bb45478a8e0a841d393ef016a1cec5848c071886263453184ed0e3e2ddc08b86f91f2e090461386388e3f422c91a871b245d18e69df8cc28b2f1cec41a88370b2e222a2a3c3a727de0a842a386391d3e55145e34639816a310c6588c070f0a1f7c5314547874e2c2220ec83d29950e9e2a395e10dde26d49f78b03074e151c05a841d3056097c0ee863913ba3a7c08781171056027c2678d6b2bea0214af4920316d22e3cc3d957b0442358231cc6ef136a4fbc2a3841d058a18e438f977524565d243a192030ada34dc6a38c29111a2a7238fc6ef136a4fbc58183a50a8e02d43ae841d3056097c0ee944709aa36dc9d191332b0a14dc2c38b2d26a65d24b7a883d1ac2666c5a74639965e283456d855d32e5151e4da841d058a1bbc05a85470b7e16c438f8e9f2c3a283431c8b268e3f16c42df89b5058a1bbc05a961d124e283459386390df2045ca9c463990562ae490d908b17e22cda2a3c41d136a0b1437793ef016a097c58183a5074e449c31c89dd1d3e043c08b84cf10561c7c69989a50496257c5e48547142520ae0fb8ab88c73449c39d86390e3e5dd491587950e8a20f453f8c55234a24e238fc4d52746261429b804b2af630e231ccadb163e1e14790441da7de02d420e8e9f2a8a1bbc12f8b030c720eac58b8c4f1e3e2e0a20ec6ef27de02d420e8b0116060eac6088b17189e33e43c2962d2af510764da80b517ee10742df85b10b762c3220ec0b5136a2fdcbba85f70dde4fbc132873b04be2c0c6008795116a18e41d5871f0e86107441587ad18222c5c6278d07028a3c7c1908b831a1608c49b54bf7aa8a1bbc9f78b0307560abc6088b17189e1e14abd922b0a6e1d143a18ce71a0e0fd48d74bf18c3e1d5c9914b318dde0eac58149b5936a02d43ae8b312d362f9619d833315b52cc605a875d2d3626d4569c0b525c926d635780b50eba26d45988bbf0e8e1d8445d88c5104e20f4b4d8ad2978f11ac5bb4ad3931a2efc3ae80a115a6301a5bac58b0a652cc64da80b5188526d64da85bf16621abc05a875d158e1d1c3b088bb118a209c41e89272d36028456d8ad38df253fa4dacb310dde1abc05a875d04be2c0c0fb83a507560e9c4da87470daa1e140258b750df23a7c56d8c112eea4e8c51b85370af22b4c6714b75ad362d424dacb4517962ed474f8ba70f0a26d49154b31816a2cc42df8aec96631bbc5988747169f1abc05a825f245607dc3c28b631d3e2fe2598c0b5175d2c0e39d96b70e361c64a1c4a5b994a296c5004ab396062aca57dc699325d2bbe31a9910927b0f2c49e49a19f262682514c2c517e1055600c8154859f18c416742818e660a024a9c63312a5066e26b819a93df46849d54687adb61a1a446c5b91119274e4ee913092ff14fc84a48798b6621e20cac1952d25055605e81548a1b1e1428648f193de23c23afc0e315dd179e26995288bbb005ca2d446b83ee097a156c2a522710a8637786e919b1056e37c903f3192557c03c8093065226ac2348735099e053c9c0411db16a11a422f40b584ca4364514980b016a056c08a971f023a493c1508bbf131a32c43a397c30ec632ec2f38cc285430454377867d19f2342c5e591490aba23049f387ad053664ec380875e823b11ac514815b022a5c7cc05826517c233444e989d71aaa350c6808a97150e308c3a399811ce60b0446093e723461eb415082ad023a64ec24c80b110fe63b43b185dc88d7056ca6180b482b728a401c980b04ca1cecaf0815b136a1d8445d8afb08d633645848c0733026032235cafb04ca28a40ad980b007226d43b088c3111225fc46087ad1176043caf080b50e761bbc582811710ba1be4a528f9700fa09049df843932761c54380829b0dba11acc4f4b05965e603460e4afb9d3e02d24bfd5e1166a350c4bf8a96945302d413290d92dd602d4174815a936b588cad89956887334e459d99d71859056e05a89b53016099474f815b087210963a38bca82b755140ad8bbf19b2298c5848c070e8e66042ab98cc82b75514377815b0756363c3a38424936b02d4c0582650e762f8459a950f0e8e3554cc094511176603474f8c22925334049b894bf2891239677585f28ebf1be4c4f8dfb0126042c26793a10db90ca61218329065e5edc2538fba88d70204224846a8bcf1be42f342e98df24ed212fd6ab26e648aa05ad80b016a1abc05a8265125105e61fa8c750ad902d605a826504be0ba401c810f022a56c4097995702f20f74901875f117626d45148afb2bc22c1456388e514192c1619e81f7283d2bee39d8b1f03ee5aacc264a2997b22a3c68d88e5823e23924dacb8f168a2ae451096b5171123960fb8f3b31de3cda0bcc26502f10ba612f826507ba5c7c4da82e9249e07dc4728cf92cb6342a472c55711ca332c5df9149290a22ec392951291cb23bc472874717b126d6132889b972a33445438a2885d32e3c5bb88ef1705097e3d180b50eba097c13283dd11360ba40fb8afb117622444e386410e362c144da8d0a960b0eac5318cd90aae594257dcafb0eca155c5e58e731a152bee5158e731541226e5ca93712ca23552174ca21168a2ddc5c1855726890abe1d583a71901097e01c811504ae043c2bc80a1058e461408b8bc91aee092cc888d3328d6081484440c58756)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122a3d8c4592da51e2e37b93d50dba092471047878dee17c48f498488ccb174c22c94af20b6054c93886648a875a4468b447d945e28c460543a7874e272a21cd32502560b5419643d7886a10fc280427b97b2552c2ac8543176a4ae45e941798de2305a0b4c63721b21d740b4969b0eba05a4050843904f61e94ca7817907ad10e60b486390e7a5dd421c847d0e8e1d8445d88c5104e20f43c386e9124e222a3c3cc2d2982258223ec1690c725dd421c873d17d62b1c5ea86e9055616cc9cf443982d22ebc3a387b084f705a413d862d014252bc9fa938d0e0208c4cab87611176230441387ad08fa1e1c96e843918591e1e413863918d22bb45fc926b33260c844d981431f3511f65f58baf08731ba4b2143d782d21d8446087ad1176209c050827b0c5a4fd411894af0e0218e43c3933f2e2610e423e92dd15b616f41eb447d98d235045b1443997d62ebcb208b4484f71d7405081690dee588c3c587a504f60b1c3ce82b908fa5acc415427b8f1605a4b1187611172207445d80a10c7210e413d97752aa61ec491586e9119909ee0b4875d0f161e94050994f04f51e2e0b4875d2d3602840b496230ec2231441e88b9103a22ec31c827b08721e2cbba87b1119a1ba49158927a2b2488a466cd5b121e30b23d8cc6915da315c37485b31d851e2e37b88cd0e66456c9bd44398e7a2fac5638ba70dd2664cceb96cb267e2f5213dc1690c72588c3b088c5107a22ec44880a10e7a1e2c3c387b104f65dd421c922d2f42583213dc7611176209c37b827b25ba187cae78b508f632f9ca928b4488fb4d34121851f1f3a2204370828b08fa5b8a3c5cc652a4a2d8a33bd3a90af219da3afc243207e63244a98079012a266c4ef8f9d0ebd147e12195ba874f092c4ef41698c6e43640b441558c5a1bdc1a4888d08b25b0ccbd93f5048200c40aa89a282d3028401c81690e3a1d1ccab92b92d962f2c25a954b2cb105a63b088c3111222e443788bb131a147c05085cf00720efc1d386ff2f36045c08792b9240621ec39e8677099e554c48f9775158255f43749515160a1e2ccc9816918311e2e5638a0d2c8e2c9a28fc3a701421ec44d280a1074e263428f87910f261d8445d87b10f1600e439e84390e7a1d8445d8b05124e603460c8c110ec628da493c8b910de23043d680a1158e2b6c4938b17141a2c9c16093152c8e188458f8b3725d61d541fa94f51f0253b44d495968a3f1d844618889117626341d380a10a3e26d43d89775134b0b1ca4847b186925a0228fc865104e00e405086370f1e1ba4a778d0b19ea2fac28f94491a71147e4f586ff0692223422c87b1185a1b8c160823104820c8457e814330450e9e4c683a702f31c6c38c8747168a2f6456381790de216e460b43a7931a00e405083a7134a147c05086771a66092c04c49a58cee20ae3c387611176554c2358ae4874f02843ae898d0ec222ec4328ab30f260e9c3c88d751b1e0e9428f8179117221bc31b8a131a660a3c4d2833d165e20ac59d8a0d164e44fc90d8d2b2c8e187c59b87012d8e2c7a509ca1300712ace4c6803901421d8445d88910f0e26d439087892d5618fc1d28a1303ee2b92509d43f096e4b624dad22b267a2c5c8088cf88f0f1e1c3c7922c934b2e1ca248b8a931b00e425a80a0926b27741638039095e12dc4d598792bb5247e16387de911b02541e1943e8fbf090c9a78469278e26aa33bc45909aa4ae49b1982303525c9a1a4c243269a19dc1a447b18e66242a38fc2432fca1c24add463997ca4b922cbcc6506762cda233cc5d06762cba1d3cb17067a2e0a0bccac7067a2d12050c265074e33440bc80a0872b0a8c5ca4179816a09941d39112814309941d3950f27de02d413283a702f2028468f874524560fdc74f809f172a4cd415a8d55054a35c217ec2d315dd05e637583a704ca3552050c639074e02d4132817901420b141ca94550b2e119c17e4597858a5154319891f2b090e561d3826516224fbc05a82fd1d3e2fd41fb93712e910bf69f78cbd0b2e2cd45ca82a312722a5a050c0b50eba5a6c05082fd04ca0e9ca8740a1816a1d741aa8265074e621c05089352ee24aaa17ec0b504ca0e9c74f86f917ea621c1fb8dbb0536627c135932f051e3dd43488e0e82f30e9c1ca84d302f25d1c17e8467822e043ca5242fd8de6119a0bcc3950eba099417e86910ad605e40e242fd84ca0e9c31c86eb016a0e543ae969b05fa621c3c8888d0e3d0bf65ee82fd0f610e5637387910c720e9c05a8265072a26349f78759058a1f7c5738a8731ca517c3b2833f118a20f41b4829b313e09ac022823d0232149c10694048fbf1bcc3ef498d872a1bcc3c88639074e02d413287df1d3e621c1aa898d134a20dc45e8be1150e44aa4d2c3630536627c1118227265e385a4c6c265016a0e9c31c8791072a1bcc3ef8e9f166a621c446cbe132c2350a3efc3a708cf09945ca43958de618e41d3826508ce1f7c1ca8b951d3e340469a8a9726e25eac6114395858a1d6437393b128a618d431683dd1d3e4fdc1ca47df874e099459a44678eba0e9c05a8265062a4614c438355257e2df4022846721791c7e1d382651586564c462883d1176209c3738ac315663a7ca7f8ad4823b007408e4639816a099463083a78e3e0e9c5f286390e3f0e9c05a8e9f2d6518e656983a68a8f449c9b4945489db) (ReplayFast.packedGroup 6 0x3c8c4ba8e64916740ec733821720dd18f629d88ea82db18f48a54147828e30040b68039062a22cc16b811525660f4c3b4910482db051c600816c83f35dbc064924683bf0874724416d80720c543638115289e05b40fc982d03bd1d6e06698c083f3292c2c098ca83bf05b4602944f022a1b1c01c831505ae6084aac876f0b023f8430c81df051e651c10797b121e64954c379887075207e20efd44f0eb505b6a27816d022a1b1c01c8315305a292c2c094c318150736147933304d105b652c8039056a0454363982116d2383c1478211328e083c05c80c92f622ea40b681df1e461604846416d80720ad4363831516d2383c107828f328e5ec410880c9017207b4c0f82d72e1605b43b781cd2ffa1bdc37294c92895073615a86c702f607340bf93a517520d544a18e0f051e09544e6c9cd044a40620b6c039062a1e7cc108a59056a1b1c3bc872f183e383c147816d041e5ec46058ba91e45307e01c8b6930420b5c52c82b50d8e05ec0e6817f274a302c749828f1c1d051e6008c1f028d30ee3cf9136937300644dc4c1f80720c54c6c919b09fe5fac61d8c3d183e213c25e92d5090609c260fc6c72ece1e7c6608c1e987b1b1cbb398d909fe0ad461e884f162930f615a86c72ece4e442418c8a987707747e3915d090649e222fd46708bd3096195828b2b75301635b86a50d6235320a3cc01028e30942c08039062a1dd4a2798e5041e1844a4c875b8d8e00e43ad471786aa17ac0ee985b1752301481d90f10e2e43fa612c039062a051c2bd876f0eea3004363944f09ea13ecbfe879d097a60047074c178b96462a605c0392ab230820a3cc010d8e00e418a944f028e302caf28401082a305c3cf8c24982f513c36395e50802105401c8c17184b292c610875f1d3d30861aa8ba921fa40e41128e64982f1b1c3bc872d007244dc60b8c210f36663cbcc4c21a26e513c36395b7183f0f94cb24c178072038496b86f925aa09c2605cc01028e513c16b86c700720c549d18c0b0f321e7c3b494070bd63f84bc9841506aa2ea4c2d903b21fe08947334c0b828e1b1c01c83150ef233043979616828f513cc1082d70d8e00e418a8c172746302c3978fe1234e10540ee985b0bd62da46028ae714b207dc0a34c17856a513c36398e52eed302e9d99116980b3ef4705822520053006c7d8039062a300460287750ede536431594e6981351ccac14c0598020454c7d8039062a042c60489c3131e5d9c29d8c049813012416b876d0ee653649824c018072189cc7d83152a3e1db4600949d079659f2602c2b52c6a083c4754c0180921db4323931e97ef0d5450d988333b249525fac6fb22692fc6c678061026e051c7ab81c884b33244c67813b026e051c0e482591b612f967169024970b0aac5c24bc789421c2a168c72f05a12df6830849520cd2a6e35d877a87d70fac54d4b65837a3dfa5a7c23f059d129625285f0860f0c1c1c14b478dfa576258dc7a123a12c36118913a960b189cc584afb8e022bea580c23520260b34313945295f7189ca574aeb8dda508cb2b4ae58946386a56dc7831a692b560dc8b1a95a75dac8af431f8c660c7a4d9c10f15d50c7e18f949084f71be422e88ab04f51f2e0e286cb20550c4639e8b46860f1f2c1c043038ea60c0c3cf952a8607511c16280c1017a1d4c181857123a2134c2f8877f0f321ce469692f72c050c0e01383030ea626ca182c78516a10c0e16287530f420c4401c89930d7e0c0cba883072ea50c0e18283032ae664d2561d10b09792b066a585b51a190b46399873705a1225e39e85bb12c918fe310873d0c7e5f3c44b87232ae12ace66d83ab1a190abe157968a946307c47cb4a2f9a9616dc66d4a13971e16d45c149eb97de4f524efc24104f526d603e807904d926ce1628025017a4a649aa49a5a53219a49f849278e6e3a02337c25702d2131c33787b1822a05a2337c257056a249c3d8875d0c6e0c5425a86cb16ca1abcb97866e924f1d7412b83150f62249c25a875d0c6e1b2c35790e2924f1ec437b94c502d123c612087f29163053c19848aba6ce1b723d8c2570dee05a43ae910288af115c01846658f621ccc332447d8dee174cbcd8c9908ae2e8212bc6af04ae02d213dc5c72eda23c212bc1690eba174c12b8097022a3b9c8c588ab08fa14e413d48ab80f60df46fd4787887e58ca13dcee7022a09ea2a1c457076618ccb2e447d8072042c0888927099e535c5d0431d863a58ba13dc6ff0ba600e4203858304f6110c3ce847d26060deca16828f1cd911f604b824f02ca249cc108e591de208e4455427b924e438a12bc039096a05a408a875d04ae2e1c458875d02d214e429b827b117600e43168ce507ea1d54ab2873909b6150c23e848702561e1c29648b18eba2e1c13d88bb11225494544425784f622ec4488257007205a445889b3090e1e2c4da89a4936709ec45d89b51a1635244d98c2c936b1bc4b2848b184f6230c44488c1113a22ec12b8169007228845c78b45170622c424389b517321e2e31684b70f1526d637b85d315f61c048c2811129ea0d9c1d348b18e7a2d4445887252d3d22c616087850b6a1d1c45893150992242c5c549b38b6a345a4d2cb9d2a4a356a4b0d3250a5d0fae1f783ea84f71d943b0874704f50ca619496e2924f1bfc2e992fd238923363cb83848f172fbc3c5482ba8c6)) (q (ReplayFast.packedGroup 6 0x51842fa461586260b5c02f990930421ddc00b84b5085612ec30a8e9f0cc628843a4c8eb14fe0a040b64663802e608418982d732121ddc25d860304b2185615a92c5057608ec9a54603853e5de2140c2a505462912133c55126a105b65f285091e62676c6e6405f80be608416b87770ee61db400b831308860d54140925504ce0d0c550866302d90d0e15a986b2855099e92a83550d821afc348970b0cc60d0c25a843504ce180c0b6ca7f02da1852301ca6d2a22297c5498a99148a28cc6d58333112d099e15a82672876050c5248a37153a264451543438c060d0a331d30931390d0e92a83550686288492a835514fe2a841528615a13e3d421a1c17f039a23ac97683428c0760b415a43439166667c53f428186aa1b0435f86910c060a0430a86173112621cc31986f16aa18843a4853f277209644e08f8d10d207ec1088221113a03240668dd70686198a30bcf231edd18560bf94732cf25ffcc3597070c2d0a0635f86030b9a185430e8259051e2b2410797fd03da0a04372461582fe185421592ed0c2f0d5430b88eb051e3b2cc4199d11711185e1aa86170a7e61bc3add99f21ed185e1aa814730c63d4409c8e408c2b05fcc4f4603856a1984c35982d28290f96c808a1884eb280c53a4259b3c223aa02fd82105ae1ddc3b9876d002e1b0435f8313088610d4a20805f06aa6394107869104ea10ac12c427583ba65a492a986330de2d540dd853f12ea382212cc1dd04b209d48c59417285622cc47598cf333e17e453a427587ca1e6c2d581830b8a09d21f2c5eb2dfa22ca13ac9f91b160774a158a5d04e2633c6b98a2132ba0a94301425983ba300202fd5e50d2262741aa98e5041e12d412c879d0dce017cc44996924aa621cc31986f0c4214fc7c499a110c620748ec405f896a56dc25998e529322a946b9805f14d2296c3018615049b0a941558b6280bf0ad460092d726424bb4385824d11d6217c1f288b304ea04e402f89571ed21ea4788461594d229b452f8a9312ca2a62301d39f2296291212cc4b52b6e0d54c72820f2bca101c3cd85c10c2a180c8e4917703621ce44a3861f04e6166415a86173106096492a4617856a3c2460086171dea0f9445998cf12ae667c06c8495000d166611e826e87cb39046e88e631cce142c0a3435386a640f485382211cd10d4e3ad8e41044a40820b6c2ab1491051e5c28b5918a1005e01c8315002e0b5c0a3816d0eee513c08881150e9e0d4c2cc8739265667042c085372c720f9401c990906aa47d48799255310e61bcc1683a92d1e620a1f2c74f289e0d4c147970b022200e4c848355175214ecc1686f716d24e6c1f2475b8446089c70b45998e66359405f946e8a770a2496a435380720d4c6b294351c1d0d4e39c932b2c0105b60a38115289e0b5c01c8315002e1d3c0b687790f2e1e643cf94bd2c22292c9598d650e724cacb00990922e230820b6c039062a005c0a3982105ae1aec3b9816d06a614ec56486750cd21664c7f84bc8b331d3c39c944f022a4acc14780392e161664c358489051e64245fb453b822a513c40785cd23161d3c3ad4353822a513c01c8353051e2b24334853b149664245d48355214640e41108e648a771d3c39c81152e161664c358b69091214ec76545998b9a1b942cc9392901f292c475475ba3ea1734b8581110e9e00e4c16939b0c5a1ce434787070da21c24c9592792b76166ca1d4353a89e23ac08a853a82db051c01c83150ee60ad4330986b13a9051ea279821002e00e418a8147004e02cc05e80bf13ba0764105816d0eee654c707416d804e02fc10580bd06a602cca6982bb1c1e23ac35d816d17e2238447188fd201e23720b6c07911ce0964496414785ae00e418a80170e9e05b43bb8bb1028d1c5e7f784131c05051eaf298e50e9e4a944a081468c7b0ad496a80f10eb50f9612a8943139905b6a2782d700720c5400b874f02da1de43cb87990f3e52f41f2862f280e1ce4991802f09f25804147979122e21c5a1f2c01700720c543a787790f2e52f43cf944f05ae5794959917114960774a27982114b263844e099b704463e320b6c039062a1dcc0b683e5225a12f21f2c039062a005c16b877302da1d3c08781171aee44b439c84f7264600e40f1416d80720c543b98017289e608416b98e502da0f9452599b711d60a3c9e9934a87cb00e418a801705ae60843b983e48c2f296c58589ff140e498450043e582da1d3c60b944f007204cc9d280fb1e9a203c976932907ca1ce4334863c82db1aec3a792b32bca513c01c861703ba292c0b692a518160d5450d925532d206ec5aa4661819a496a0b6ca4b03ba012c5d48acb18f619841aa8fe9207225fc8778e6515ce08840b646178d761d3c30b8c17126124f6cec988292634accaf298e5289e00e41aa893103c6203c2f083fd14364bb4260925530c6621cc3783e5017215241d4820b1f1a41d410d8e709263579449e4617982e00e4565897f18f62ea402595e50c2e307c3ce86e711a2452c43582ab162631bc4988a5492ff012c51c8c35186e30c456e8c330dd225fa60fc74f127b17048bb81478c5a1ce200bc039028e50d42ee814700720c5400b80c101661dcc36394d90981005e01c8315028e005c3bb99530bb9005e0a38039004e005ca2080bf018202cc15d85dd0d8e24f42604c0b9fe23fdc2068e089803) (q (ReplayFast.packedGroup 6 0x1edc42180c681371e5c2e7846109ce003c04d8407077e4ae482f979b2a6a3cfc0f78441087e10a4714906920c200dc0638841108e12549e29067044e41ac4e7904e83df4ae400793a922e6076eb7e90668137173c007809b09fa11c4832906322ca13e42d0906730623e442c68a81149e15642a08a8314e62c6c604409b8f2e560c24d8a8d2325003e0078fc303b638a404d90cf03274bec402409b83b6026c21f987520d1026e0078fc30c323bb40078fc30c32026c76881db1c5200cc06980eb02ca064c26284bd091a127424d846120c2418c044838f0f7e20fc1f441938866417c2149061071610fc8348407001e3f0c30c81db1c525034827819302f63e420c9c2b320c2026c76881db1c52034c038800f1f8607e496981cb20ba2bd40c9906b0cae0a148fe41db801e05ae90a8fc28137003c7e1817f001e3f0c075920b1c5205ac0ed8619219e038425a809a82d7482c714804d2fd6417c0078fc3030e06740d181a11f22419c82e807323b60384827846108ee036c13b9063071a12443e693de813700e4a7c400f81d6003c043d1f71c51003e16c82c5001e3b4402e81b3027641944479067031e642c07c80d90f664974992982107f202f40648f910a0641845be816700c23e44833808720be01244d4838907260f8c83188490b1a21542284087a0ba00cc038804d01d64adc42491fb0f8247fc0438277049e0adc827400f8e6a1cc402e81b3027641944479067031e642c07c80d9009a03ac0228acd035606947c882c530420fe4007809b263e0b1c9c284fd0ade34b4914816a801f2df4830850300e6417406580c9008a01e439a873701d6059400781ef00620e2411983e323f647fc13b8285209e41aca05826325be221c9be86d90a8616241d1870a8467101c91484850265003e83080732096657c8f598930fa6004400791fb102608cc1f1824f008e48a2566c2c50f652aee08f8aba958303d479f451b82ce162c0ae8f908a2310bc28d851120f1231e217839907fa144446340eb81e203ac8278e2904424032533c0493381284e0b281671f2203eca704a01aa6e3e42465d4ab1f21229e0248030911f4934c8547b3a41e642a3c6d7852c751e2653381bd1401199639e86e9119516d6b8f8cb90b6a1994b4845b5ad2216d4cb3878d2e3e1e2450987932aae0a9c1a087b325b91e365898cb90f125c7c37b9865220516d660e85b518211e26b8f980b0f12095c3c695fd132a00e23c6c78d0f121d742b286c52d22284c3c795fd063a07dc12b9485061a0b1430f945328311e36cb3969115f61e2450986b512ca229c45e876533122a223c4cac1159a2f9401c87890d825f623c4c313007240246558a5b19725a44509824f02164d8409687890f1a2bc4c3286212a4a2eec5de888f05821d2c0ff87a7170a2bbc2dd84cb19652bbe5c28aef2fae33725c2c5b50b6e60ecbeb8ca296af0a940fb9026961746c4a924acdad2232e456688872c9a2c2a566ccb9199219945c24a139426602c5ab4a1396ae32e4b8f8a13159a2fc4afe825715812fc6b8f8b5717cb221c65c4bb18626402401c48d582a6090c46a4b85981e16d460d4b5796ae284a5bfc15109c6608a5abcb572e3d2d66b3a922296af131c65c4b13979616d45ec4b0b96164d0c6014b0b8b6a2ffa577d83b14cd277e37c827124ce024c4ef4ae9835a5c9a56ec74f0ef12386470995c8fe72b7457b807b0fe52b760108acd8fe601fc05980c1124232641e084c48fe7025c37e94110fe618ac3288287078200e496a4aa5aed609aa54dc6ed27d6598c89d48d591aa54c253ad51920361b82536cd9d2941297e9058e0e94bb147c9a782992311296ec7b803894ab11c4af64a45a18a42fc28290c2946714ac29684df2515289e7658b9e943b0b1cadd4a1b858e30920b6c16d11d51d6e3ad99d0940f16745c649ff871a118c9ef96a1011127e624f91f2927b24f430b45ff837617fa4e6c9e72fcd27062c585ea84034adc10090d50cbe417a0e8c1d1019d2646186918492ff06bc4ad49758e9e581a4b2c6ed2cad255e3a78a9a92870d5482e4941861e005a496c6b51a810e561ca892c92631cdc3978acc925b317c1528b5c920b1d843a18c9a91fb0c7448248e78cc642ba471c03906291d263ac981680d71d242bb806d00d602dc00c812a91c32ba40dd973718b522ce3cb82b524a2212c13743f98a3a04ba1d1c3b907460fe4b10489d9cb616346f34869a7de097a42fcd191a3d1c5e09b81391c19102e38b840b08323812407ccfd00711eae31389950df612bc79744658e7e5722130c73d0de6224440a888b138e119413043d18df655521dec4d3077a0f4471a47a9819602dc06492d5087e60ba3afd41d144e4ef224ac7d7108e142c24a987729991d260978131003202dc8b546158cc642d2140c2810c2a283a331d0b11eb214147aa416d82da198c3a482151c5a14246e447499c3214246e3466392ae088410d911480bf005c221805e8c2b0aac1518a1c8beb17d415582a516ad17d65bf82a318950f9682190b5042a41f21a1c5450a7e33e202fc05f30420b5c3bb87730eda005c35f8313321217d430a810b02220d0c33188eb29860f9457790dd0e91198e1a1977b0cc51856c8486150f55198ec8482588c2b0ad43af942a8beb017c16b87770ee60c4c00b86150b9a5dec30e84b31dd6) (ReplayFast.packedGroup 6 0x33a008c045002207840c1d063000e417c0348407001e03ac79f8183087e10ac221906520c238a4284803703260b44bfa8ed1109a1fb4b66918d0f7a1184480989b24ca3e447e1858b033a40720c1c1ef20ca060c020903483df4c6481a41839e7e01a400881ef0a06141c284906720c2127c21681830a6e579429c916f0809060e714853720c6001c82f8011001e05949788ed1030605f429c91972c7a1dfa0f7cf3f20c6001c82f8069080e003c81a842d20c25fd4424884d0f8246344808f9103de05940bd817d1f863b4401d80d5296907be0078069080e10b483097f5109a46344808f910022241a0c9c00720be00dc0348407001e05949788ed102fe05f47e18f91206e626a003c069080e003c2198437084241947149061000e3cfc284819320c60b44bfa8ed1109a5fac8c6817d0711064e714906120ca3cfc2848451071d001e075800708e207ba003c06903263f0c2109061086e38a42199065080e003c8318007034a098c0b2817d04663b4483382d1093e52b2131c1a5001e5fac76882d10a061414b939066800f004407c8049023203ac034843520d20acc0c98fc31f220624210906120c6123c21b8e2901b210cc8328407001e05941199067093e06b40678273295a001a119c50507f25fca06dc5030465026e0638e2880d3098c008809b09f63f0c2c0850300d2417c075806d1c5200dc528906101b61ed442392b722ca2df206dc00f01b5098e075806d04c513ee075806d04c6003c27d80390c0227f227dc09b01d64c6471480d90a623e4427d85590f6a20fc8b184bd098a4e84833849d20c6418423097948ab301a482f809b263238a401b800f04c6018a27dc06920be026c98c8e29006e059400784fa8a6301a482f809b263238a401b8165001e05f427dced109f602243e187b904c660f227dc0eb08c2118cb3892d11782418a131c06901d6098a220c6cb038a41a204dd065002258c404d80eb22c5026e3ae80eb013650a43cb87990f420e8c281906720ca01a482f800f01d600dc20b83d51f862b0cb4187d087ab17e49f1989a813741940088a4a80d3026c00880691496419204dc0110b0201a603491e1097a01a4281809b07aa4184008800f1c52121423884831da2418c168841320d216240248771296d01a628183d520c241940348e2908a21102246c1e11e7d1146007848508e23b441f4906288830f5483084110022003c07597570726418c1f497f51da22134070933b0ffe3f0c0b297f32e62419a034c04901d601a21fcd1ef2fe9026e1ea801101fe03e404d83f920ca14c43a8963087f3026c00889b90b1203ac3a8806d2e12191c81a409b802203e479f83d520c2012404d858120c9026e0758509190e104404d43d580220f541d7d44100920eba1eac01100920e441ea911f0ba661741c88ba0875f0e44ba043a380da38a2119c5050a12419ca1e8f3e83b7076cbe68a9483b71a5454f40c781d647da008c00f01d60044063905f0746418c1c681db25465cc4119931924522962119d06720c2139c007906508121414c208c870bce3f0a0edc0c70746418c1d782332746076a1d7c40720be0e34273800f0a06372c0c18ed10076118c1d78841108a211c3de97f5307a41841d6c42d1c5108ce1d184f509f615bc0ed823326c50e8e008838f81d607ba0edc00f0bd6076a180d89120cd031e00880eb018e07be24d84c2818f031c21b8e29080e0044075994b20c213f483284e720c607bc833849f098508ce93a972683df0e3c007850530820fa47e180e11da1031e00884bc813701a471440118136031c0f79061306a12740cd85cf01d6417c41193a30e5e1ccc39b84d30efa47d48a78405313a38a44ca90690d0e0acc00891952526419c556823280231cbc3be84d31e7e547418080111f850c068b9906704670b84337885e83df031c0cd906508c2139c00781ef1f860e8c82f8823274610241c584d3308208cc83384af0bda061c0d781a9035a0c047c88f3f01ea142409087d90fc2210c43b83ad0cde159a1d1c1ef1f86031c83284e7001e12142388ed120c60e3c1d191531c5210441f498410a062ba483343e988220b421d1c47120c607bc7e180c720ca118427380eb1e7e0e8c20790690822458471443a38a120e3c00798412fea4994833884d0b16127c2f8918d03520e264808f9083df031c04d983503dd0b46934983c83df4194007905f10464e8c2699173306254d48338f911e7e141c8c797f6818f1184273800f263213f4714905f006e07bc16890612452031c42287bd01b760f40318ed101b6476c82742d188521274ac141efa0be4c6471480eb03de3f0a119d2a520c2102464385090a0a3cfc83381ad2d2d026e3cb846109ce03ac04d8fc3046641941689153077e11c47149063071229448304389801e03ac208838f3082458c83342d1a0ca173c007905f2f36208c9d1872f0e661cdc26980ff05a204bc79f8389002238a40208443085a2734834877f20c21a2c2848a7914ee29f2008c40720ca1184273803731361ed43db87d710860ebc00888a10a0e17ac8334389a0ca003ca2791f520c23d04526423389ce03ac98c84fd1c52417c0f7c0d903de08cc131ca51245108ce06c81ef006e003c03187b50f6e1f5c42180c7075e41841c48011093a0ff4281851d11423cfa0f7c037001e101c214806320c2)))) (q (q (ReplayFast.packedGroup 6 0x454c71480db07d100d60199061002641948a98e290822454c714839308e20044bf58ed100664184024800f307a1eec3ff8875006a139cbab851307b500d600990650022001c2fb800f308e158c79f85030a0a03e4a9a90672a6e3e444aa8fc28067004c0088007308a108447483af09f200cc8d584408067108424e80eb0981004e00880130066417c27e83ae806700ec075800723ee38a401a8ed10066034c038804d002617dc00786190c0a12747e19067031e00f48318491071a118c0298f9100f6022c0e380af10ae21643dc87c900d21f52057c35f20c60044226858b02ba069c82e836123ce413a045c0d30066014c7c8807b08c6063c026800f01d61ff43fd87f90f721f04a078069a4a6022c139829d20d2033c3d4904e80a7059c4ff403d800e18148338013093a00f401d80eb23ee38a400783990072014c835849900d2106483488c7058e0b1492a894280d3001c30290670c323f0c0c7803d007603ac8fb8e29006a3b4401980d300e201340078063142228e43da82a310a6413c13982b680a74e3cc699632807b10a4009403b81d6001c009849d08526304a5c403581d6001c00892d931325b32009c013006a417c00897eb1da213f402480070c0a419c30c8fc30c22003c7088907023211c47c88de320c6059c2c68a04806b03ac8fb8e2900264184007840d14b1004e83080eb000e47dc714800f0afe18642198605087e3f0c82f8b7d20d2036484192e303b5004601a905f00223b440bf8fc302fa3e440c4800702ca17dc00780eb002638a401b80d903861ff43dc8063080e105c9149065093a130424494b880270044768804501d64b6c0088ed1008a001c0759061261600d482f838b2632419402980111da205fc7e1817d1f220624039804502ca001c075803b24e650248ad900d2096419c01e81e52fee2124009926d158100ee2fb800f01d6413c06e81c30ffa47ecbfb9067093e130422188f8806b0044768817f1f8605f47c88189008a059400380eb090a052401a91531c5100d683085f7001e03640e187fd0f72403401a82210822413c8329273297100460578f9100d23f0c01d8e290022417c00380d520ca13f421994b909060f4c324903481ab01ec06981650bee003c07580d502924184208983d0f6e1eec3e087ff03865fcc0c6906720ba127c6ec894b2096236c827414988424fe206ac03301a61184241808922b61f1483387ff2fe502be0348081000e1734acd4069807638a4008905f02ca001c0bd8f9100d23cfca9a85032762034c02685f7001e183430c915120ce419483183e9032a1634830827311e612744ac4069801e0644306861920ce419419287d90fd238e42c5858d22a2418a01dc01122a6417a008c01101a603540b58e288023001c0089065015e3cfc98c803b074a05942fb800f01d638a430c8fc300d263aa057c01120ca00ec1d2800702ca17dc00780eb01f220bc833926d1c5218647e1818f038601a63fe87fb0f721f04c1e9253011248a4834846100bb1274912401182ca03ac0088f3f00ba01a4052cf910a6e00ec00385f7001e105c0c992f1307a118483187bb09361ffc4aa8fc30c1a2014a9a875920824ec4299852a80bb004479f80f9074a059400385f7001e03ac0d2817b1f8601748308409014a118c8318bc124da38a4c6e983d20ce1ed43dd915b0b3a211c3ff83570386092436780af2bc608042818130814b00ec00780eb032601a69368e2880bb05ec7e180111e7e00ec0b280070bee003c02e846101121f143ff81c3031e0634833905d0a524a3a02ec17b1f8600ec0b280070bee003c02e80890f7e1f1441f87ff038602bc0c7906728ca1f74831405d88c601a483140118076059400385f7001e004428185090a0e4184833805d02f63f0cc7587fb0f820224230846328ca418a02ec4a90076059400385f7001e3e440c880f500ba1184052405d9f2203d40c884a9000e00ec0b285f7001e0174052c0890f7e1f143f387ff029263ac2c592811f850176040846320c6183430585332876525a008c0070a6e374c01d8165001e017442687c500220224830846108c6418c299858b00d23e440c887ea80d312740b280eb28ca05ec8338fc331ba0eb4260405d82ca001c2fb800f231a1ffc48098eb1f2205ec7e140118716102401d85f7001e5fdc1f197f520ce02bc24b90630c1a41ac7e192b5049e634c82782530db2412a003c00f01d601a4203800720be004402e81650306118423b8ed10076064c7149319085a49b483290611e7e142405280890f861efc3ed84951202232c83340a580d2003c203805d02ca060c230801108ee3b44003905f0076064c714842d20c24c6483280eb24da3cfc28480a501aa51f47e1884d02f646341c44193b07a034c9774183871e004202ec01101d6017423b96cc80bb03ac0438ed10022126c003905f00d2101c02e842b20c20e2c069800f01d6403426184610c8607dc1d8405d80ba40d2008c06901d6060c936801120ca10fc81a401181d6060c936903501d6060c9368e29000e417c831838d00d2101c007842b20c2123c0088ed1307a118c16887b50a06141441f9067089a127c0d694e28023418c034842b20c2123c003905f01d6060c9368e29006e013403b840700f200440b2817f02fa3f0c7c880d9313663740c487b520ce214c24f81ad04e6) (q (ReplayFast.packedGroup 6 0x63141d596a2875b0c3cb5f8399af52005a1c9c6eb123907be20386a500c24e247194189a5d6666207fc393207e03fa04cc115013103fe0c48265031203fc1c986cb230a513c16388e31c1e0be417888df040e51fc31698a5324202820c4d44f072600e467f8189143e2d9c5cd80610d6e38fc72681ef0d95062601c8cff072606248c281ef8c4e03fc471951f31f61b240248757314a078e12582ce8313513c36581c51c9a1f2c0fb8c9300c22a5207fc2c7230a0e64471875703121b2c0f183ad279203fc312803913ba0ebc46b94310c9259f4061910303de0ec409489a6876324c41a889a6875f23ec0c443ad8c4a184a0f1d18503121b2c1cc88e3058e4f2401c811532665cec27c84f509ee12f4ace879703c50e8e37f91c5284a09c20c4d18511c60e643ab8393058e18b4a8f903f0e7207140c484c90eae513c16389dd0072383c17b82f1040e0cb4adf983125660e8c2fa8281072a155c8888b2303ee0ea45a982ab193d0e8e8158e4d1eb63f6c856813503ae0e8c20b93e71e1d0e8e52981f7142106268c2951f038a238c1cc8757058e18b439c8393207e513c4ee803919fe393470782f705e2081c0c4832d2b7e60c49598fdb215a04d452b4399a30a238ca278393058e1b2446f8e0e8727461401c88e30cc2494407892d51096578a1c7c66113a90e365de816687171aec8f143899c7e1ddc726434d8ea60b1495943259ff63fcc2068e0c8603045405042efb016095a01ac6c100690b4635d8adc856f5dac979429d85de04ba136c6290ca1098e1328ca084a7094c20d841121f1094ea468e68848b178c2d24233869a0e12100d82b200107be12295e283cb195c87541e1931e0f620efd0b320f6086c73e41db842e40c20e3c9ab0655070e6358d4b037a2cf20cdcbef2fc9065608b8bc9005e5d020c9c18531b600ce0728032831b167c89741899e7608847ad416b88924d720b3c1ff000d057619f934d310d020637486ed172a1bac3748cd10dd23404040816b0f1e057445d886528921ba40b3418391e2030a0b3c0971a6a64c4a1f40818dd202040b3816b02ba22ec43296ee82d71ba49b841678dd23402040c6e902ce020468041678dd22a5a040c78f0aae057445d886509d61c74040415da1b21d92040c557237e22ec432878f326213242ab91bf0dd2230c44488bb0fe21e3c373879126f6608ca1f890b22b6050c040817716510526049826c81fb172c9c840eb8c66030a06dd7c71cbd03565de8006818f39a48de8fec815f3c4c6fc40a5a64a60ccb3485a28137148c082408b9bbe3e1c10d8f8a80d33ccc70a81351f69013602680691d1208848234069844e088c711404da176393c112902c804b009401591c2808724445e540358aee1d4401a804301f2603a021d2890f2e0134329864d0792010c05989e6809b00d42bb97a925121e5c026844707920f0424f84c30166279c326404d806a15dc94487972b0e193201ece2f03be3a0a01dc55124a900d694487970842194a019c48931824e6a009d89b24224a42008c04d082e03648ee803a801f162c8a84007806a41840198013000e003c00885c9224e1404397873709ae453cc4e9034802300f479f803320be004c83280112a1238a420b803b00d23f0a007c03520c2127401e8f3f0066417c00990650022001c2fb800f0f7621d4045809b07fa140c89395091c52105c2b48011000e00d483083fd11d202b4220409b806a418401980130022001c1cd93b32bc9022e01a9061085610b481a403d806a418401e802d01fa03fc0639035010f127421588c8807b00cc82f801320ca03ac01e8407082e0e8a01ec03d1f22021c04d8fc30066417c00990650022001c2fb800f01d600ec3dd87ff12aa3b4403c80452d9a04640cd949505b1021e00380870c1a419a043c03d1f22004c832800f01d60c948c687bb010e01a60088007001e03acc1e8ed10c364b6489b96cc807b00f4029d185264100f601e906700264194283803520c200cc82f8011000e17dc00780eb1f86485c714803700760f543dd88750ac6139c8c281612d02028201ec011230a541201dc037313500d6019905f0026419400880070bee003c204803509ce172428080ff00763cfc284984710e2211c3eb84952fea24048338a0120c500ee00380350b9200cc009850101fe449c273905f07164194204800f2a6a3f0cc208300806b004401d8ed1008a123401a800700264194019905f0812142401e84b5190d00f6009811b006a03ac008803b1da24b6437f83df000e456c296403b806a004c832803320be10241ef8011000e17dc00784b500763cfc2848c870a5a177c2f2860d02ba3f0c01e8f90807700d400380330102172c01d86f7091500d600990650066417c2048011001e03acb668ed1006a418c23180531e7e542471492f1307a0fa43da85030a0a20fca9a906729523f0c0d6851a80a700d483180eb00225b34768803320be004c8328409001e14241688086806b03ac00896cd1da20f7c0099065000e17dc007803b1e7e142401a8b7d0c1a3f0c01e95031f2100f6cbb89548077004c832803320be10240088007001e5424714983d0f6a211cbfb90670c1a06b4bf88fc31426029201ac01100264194019905f0812001c2fb800f0a124adc4268875014215a2019c01320ca0044007803320c25fac768803520c6) (ReplayFast.packedGroup 6 0x4ec16801282033b5c783865f1df5004e36a83a100260454b85879f020263fc1e941018f3e1924bd489412795004e08a970b0dce0e84a278013020205f423a8489056a11fa244c0710dea0a042fa839500c20ea46de447f80ee01c403a8ee90da63b6223ac07100ea012c4b3892b12e625c419c82a313921192080d70b00e601c403a8841002604449cd40138742513cb85879f00e601dcc0080130aea2504080847508fe3e8a23ac5cd0c320612080c17b02fa0404b6e807700e23af46df8ee91d2a04d41404013b00217dc0b2807700e212242ce817b08ea3bf40098ef7082e36fa2cec07300e23abc7548db31d46105c36743a1896a1e7c2bf85cd2842101c088810b2e1617dc0b2939b108605ec30e9857002606a4503859d07425a7492f82c73249210e039807100ea210675086d31d59004e00080a700ee01c477e8ebd002636fa36ac6d513e11ed60b389508dab1e841898bb130ca1ed44f1816712b905be0fb816e8a630cccbd044e98daa21043d884e917b22f2c7a48bea89d316d4377825702d2097c31b874721b21d8445d84e9066614c44218b8289d318dc12b90d902d21d1c2da86ef04be13a49158b830d2e4eb2274c5b50dde0eac58186a719ea13a2421c697182121060b481150daa095c62e8c4f0d5e23ba36ac2570cde310c0b481150cde097c36a8b76907f0b1cc8446d58cde0a8441f875d04ae1e942da86f902d219bc12b8697292e1abcbba86d5177d20fe12b866f02d20ccc6038697858e297212fc83f108219bc12f86970de2093c16281f724362cdc3ab980b15da5acc43495532646187c8458a0c9083028441fc11504bd11ae26a90812ad2044c4cd425f85de097c127846b06722d04b598c55189e3174ca285d50bae245462b425f84be602c127846b2d661d7412f846b067228fc3d282c527de1bc40fb94850c3e514c62b8c4f2cee63fc621446ba7de11aa12fc25704be19bc41f833918ba095c62186a711de313a41fc6a708d716d4378846a84bf095c2da86f1049e1abc0fb866f04be0ce48948c5b11de30fa34bc1f702ca05a49f7833d0de2097c2dc980b0d2e22ec462883d02de317234bc7610e3631748458a8e82df05bc91a449189225a3434b482f872257aa409c0f1097a1bfc5614805998204aca4d94f2888335140ff8bd68257045409583b50ade10ec26984212fd628a416c810f2b625b5c0e68751062a245cccb91328257372c3cc856f2746449c21d84d3102620bc2208993021e49440958804888310ec6e5879b105e3b1c18a856f022e110416c482f90264ae421d95b1224e15bcc8282b118b21b148fb9475088d204e6e5879b2f49201618a87512c911b7e01786f90c6a090436f47ff8062266c97a40dd81b2037472647fd8c624c0222bc07f08ad1b7e36f99830dc510ee2699747022e1be408783d4884f109c21d980e8f9b2b9c35588e08e2f638438b87cc83b7076c06d47fb8c421a640bc47f98eaa2f323f5c7eb0d321a7c54947eb95221aac54c47e79d32142477d45059e72141479a47d18fa24aa20b6c21102d91f8610880cd2ff11f767eb98330c391f6e36093988fb359a414e87388fa70a3c999826a8fa312a497c86bf22f11f366ed813b1e551f2ec62872509291f26992993d0a591f16890952332251f0e26d912e8f83136cce18b8d0a59040e94581032ac908ce8a182328f7f128464147bba41609c23dcc16717c110062008403005e45f23dbc3ab2c9612523dad94726660e023d9cce70b7632ea3d4c1150b691e465978b1f0bae2c9a3c6cd032e3a3412305c9fb13ee282c3058a088117022c6f282151bc10e66187980907311e2631083de8e57280c0dd8aba8d9f327c152965e8d9b2ec435d921c8d7b297ca0846958ae215f44a046878d56566233cc7850666236232bc33b24b224e2057c0af1e39194e7f88e0302723c92321d8cf02da09d2314c3332235182e155999086e30dc430546138c2618a47e082231f9118a610c82151fb5184e7d98faf043a3efa305c9f5141e06f450c437186e22d6c55346018f1228ea2f7c627154a2c122f6c545290d13d63a882d7061e4acc27a8e970d8d10662038419128215d47099023082e40a220cc79f080e23a420c877d0e9e243485494d4883317b484d8e3f0832424a2f6c5372acd05be19c86f1102a05bca0f45e7a1c6140c2f38f7905ee2e022f3c0791e0a01f4847807b1f5a438c16d946d0fb248145c082f121fa5ca413e93cd2089178ea8d8a3722825ca22cfc74f2395166639e92308ac717242acd5d12b85152e37785bb0a630eacbd7452ba7de1d82291c2ab083d146e34c82a303ee2c2a289c3331a2113ee31393fd1aa619e227ac72f09a625043be440b8222279a192c40b0649071e37d97ac804b33dc0e3401980320092276cac90f19125e37c8598892b16ec27643f98b7e0fe21f4c33907d112462ad9724891f0b6c337429d82060a72122c5c1048912363188c6c8323064471c409b835a026a242c707315d0dfe51785ee86cb0dfc1b244778b7a2142237c3c514dd118e3c28abe88c3155ca1743cb87961af2228c0f90a951136020943680ab137402a4441858a4f42216c6eb0e55107e375871487f31bcc23742ed85da237a1f4c6ed26b50f8e354841e87bf16ec93043d58c5a1b321e4c40714290f064ee945687630eb43bd43af8aa2))) (q (ReplayFast.packedGroup 6 0xaec0488e9e80e316bc54d406f8d560eacbd788a50a45008e903894e80271c5cba681df14b2094c2088ffd2a9900060098075000201bc45d80230a561c6c9f780713346275a03ac93b000201bc45d80750a561d149f78765135a10ec054407593d2000403788bb1ce62572039c557146d01be03980a3048601d4011835f00021d74037934d058e4e0408b96ed2d36530c8c2810f05ea672443e407380ea258c3f8802306662424011807300e2045449281b902e101de37b845309421b7203ac99d00ea028c4c5807700e621ec9a089bb06925a04011835f098d028e00989d7102a008c0389413127501d6000807510ba028c4ce40a9933a155c48440a380ee01c4377846c804725b401180a2814f090c2f740a38002095c03ac26513ad008ec05896c80270994000c6d512da0004009893a8003000419d807300e201d415180a3004609743c781750fea20ec91a40a381460002011c819107248d2000c0011249004e00980010daa01cc03b8071137624944b6833b0046267426680a6804727c401189c50f3e000449286d512da0cec00989bb00e601dc03885c9100a26b426880a790f2028e0dc89088047000449286d500460cec4b640238b72004c4f886d500e601dc03889bb12da4d1c0de87ef10f246d424484c9099a13442c982c7133a26b42ea8751087615c491f852e8027008c00989c4804727c43cf85c12931004e36a896d0002249419d9347037a1fd441d911b13d1003639e954880130b140a9938b0222042c11f8afd0ffe5b4ca3498bc800327c436a801330ca0024000814b058e48fcc84800d12da5dec80e807100ea271448481c11d6e3ad474683271d760b7c4ae400180120b1c91f9909001a25b4000806f00e601dc038951b2ef20cc49d28f9d2a2e5b3c125810b0222030c91380231212028c7c28e9b08ae0272051c74f13c601cc0e08f8f0ede1ed2011c06f00e601dc43e946709ba3c546f78f85221a3eaa006c00930ca002e1638ce8801300040388075168225b449d8009106a20541f489e880132714151963712110006084817d02023ab4038807700ea3b7c01180011de64a846ec400180ee0404038817d00163c0c0a6800100463ab48ef8e95001a3bfc6bc8d7b001202ac05380a902a2140c4b68963131657dc2448341066604944398702801705340848001004605f40808ead23be003403b807124023bcc0d48751001614b429a857709be028a005c50300ee01c475691df1d2a01d476f800b1905028eb3883568017028c055807700e21954340800b1da506a60be807100ee04040118ead021200048ef8e95001a3bfc4d6850b0a0e3be477e84231dee09ec0d4885f0dfa52c213dc07100ee01d46418ede835301c403b866d1e0218ec764414d82fa01dc0388101004627a43f98d7b000204544b689631376275c2da833308fe1992084c001004605f40808ead001a01bc06680cb06ae1be408487f31346326408a89b8821301c403b80751dbe3ab4065835702124f3c8ef8e951dfe053425586d71df21ce428587511359053675691df00ee01c477f937f26721b740a889d713c645d42bb89c512da262c4bd8491121104060068023000205f4038814d019a032c25384a306b209ec0d493cf2992114c36d873908ea1d4c3a7810113c505360a6827b80e205f403a800d1dc65cfc6b78023000205444e2896d12c626ec23a83330b5a11fc3f989d70cca27a20a6c00d000205f403886d9029a1d443a9874f13c628f4080d12102a204020a6c023000205349b781a9279e5324cb141a9804605f403980711d4e25b44b1834112ba0c3c752414d8db201bc7c0814d29ea030a0a6c00d004600040be80712eaa14cca38845f029a477c23a89ad02a21f9c4e289830912220c2fd414d801a008c000817d00e601c47588c491d5205340a8c9ad138a175c4dd414d80e601c408a8c472e1e55b4753911917510036000817d22f6003405b80cb0352068c0d68ead15ee06142f599790aee11ca006c001004605f4252917b1d5a0d5c9e7859b00561ce42f8807100ee033425684a90c5a00344f14023800205f40a6802304f612940a8427b80e601c403a80b70196052c7508af712d6546a0a8c17d00e601c403a815104863a820a8c14d31fe05f40b280a3001201c403a8151064e50b47718edb2ede53dc3ba8eb71d2248cc770415182a202e406683c082a305f40a6806f1346008c2e9847110264712011c06f004505360008594801b4cc41068ed28003235426385c702fa00040c28ead08b65ffa000c077001a05f4038814d00ea3b7c9b78ef300024c8475e400192da0d840d9815102fa0034000859c801b52ac369400189b6171c03b80710b423ba44128dbf00ee01c475e806f00ea3b7c12086f90002030c00e86332d5209ea000c503001a002400080ab00de01dc038804907aa00c445583910caa3be41f3884d0fda46343de88a11d2a146477e841131351b4e2ce817d0df209bc120973508ba01bc0a88111006116762ce993f01e2277a2cec17d0df209c424b82ba82fb025c0be859593d201cc03b89c51376262c9a4811510b655844ce417d82fa025c2e393a12b4249f2244c9bb08ff48248da807300ee01d42ca896312da1ca4b864475a3be14cc3a890cb0a6a117c06594c887430234049809711aa052c0a78243207e066c36f83d515a5) (q (ReplayFast.packedGroup 6 0x78601380bb0196128c4d08e1b0dee4a720d8c10f13710496015801b03c258d200fd86501fd007600f839d073600740168029005e0b147408bb9121900ce09283fe803f0b149529301003e04940d8803304125be4292862d2e8d06c6162851d310a19ecb7c4125858a461c33a85252df100ce129849d098a06c4952912725f64c04129849d289e007c0198125061e1acc16287970f3608bc06781290bca5be488391750c3a1a0400a89592a3633349f2422fa24e01f403c82b3045e179a0d8d2fb254a094c24e830f0362033c15985e713e6154c2af88f7224e23b20d8d2fb254a4c0400f82c5017a04a4b7c82070cf61a0cb8d945312361484187803902224c1c0d880ff02c1049624e82c5318226d406781292df2081c33d891b008a0492019c0390c7a00cc7639770806700e415a8039003e4c049528253058a00ccba385252df2082415d4033807218f498092a5093a0b14318867b2df2049c0948031109624dc1c7401f8072094c96192fb04a6007c24e803925320d3c980803301860b3c9b797870ba61734b38403380724a6497d803305e24c04a2792a50d660b144d9931f0cce383a019d2fb04a600e417982f1289e0c3c0889245006609640564125b18209c2056caa31c1e02b4365403385e20b140929872803f00e494c82f12602513c95282c504ba007c0228dc0803f1274980830f0036007c01994b284bb4c043368e0e84a7094ca279301254a4bec187803901fe03c416292a12df214940438e0e84a703c407780e5016e02e4059944f26024a9497d830f0d660b1410386750cf61a0434182f105ee246c74e9453310a49bc08893e92a36627c666822f1d962e7c9f787170bc508be64283c883d7084c89081eb29f907be63094fb189d077e7ce931682cf255c3cb9762828307fc155905281fb050469d986517aa094c62b80fd1a6e077c16381ee81fb03f45c58a8517aa094c62b81411a76059c64489bd2d7e1afc3a7825d1a5e34d41178cef0afa04ac3bf862f1a2634e43ec811f0a8a1aac7bc41df81fa2e2c0ef8327b03e3e0410741df97aa34dc1298c5703be07be60c83410666243c4108837244634e20efc0fd17162f5469b81ff01aa2a141298c57028234ec0b38c89137a48fc0ef8d35045e33bc34a812b1a26047c7a185451a5e158c08a979283bf03f45c58bd51a6e07fc54281411a76059c64486c1006a1af46898825023e37247a382251e5903f65ea8253028203f469d414183de05045c5825f03bd05060a093ef32aa1c740f78d2f02ce32240958cef0b6a4d920a0c1ef1a5e0c9c1328d350d5e13a43b0980b1186231462b87e3107a08bc5428cef0aba070408a81412a822c9a193c1ef1a5e26f41328d3504be1abc2748b8b0ec20b1445d88911a721ba49f9913f1a6e187c39287570e7209ecadf8cef0b6a34c213dc207048252020f7c2651a6a07bc1778c5683df099469a8d3932a208bc155945119de231408a883d03dd059e0b384070072315c69d86b906921d9446187e3150a018413d8b270372050213dc27b1a6a101c01c8c57045e5a1a13dc16704ca34ea0b3c4070072059c13d825d8716097213dc349080e34d439e8d390dd22e4462b822f19de09ec4a08695022a0c9c593955303ba60ac697833b1b1a4f6213dca8500c234d45c88c571a721ac41178cef05560d24203944f1cb20d642bd99b682cf1f3c69b86a502ce101cc328bd503fe34d431083491a720f8c661803918ae0aac28d822d1716202c263883903df09ec593416783de2a140308d370692101cc328bd503fe334c0b38777289e38ba1acc3891c9107be54280611a6e1a9420381ef17aa1bd49c4830f1cb907be5428d370dea07fc16d950b03dd0d2629b8407137a2a14aef855f0ab615246778d3b1a5e344cc82879f0ea25ea48938c57064e34d416886471a7234dc1de82ab18320ccccc8846f17a90c9e47497a9224e1e7c31b84f4845f34e41178d3b0dd22a14189c5572cd508be117835f06260d2459380fd064d0d26bba82c706be059407e949117150c9e2638b8a862708bc27386f706262c9cb8585b5064e0ccc19c8c192de22e2a193c6f72e1634bc69c82ab0b3220d4b1b8a84862734e415586e90676200441a827b92722a1212ec0fd171508be69c8cc32bae1ba403741a98dda06f4c26810081fb315c12782b51a7203f469786ed06720a8c54281c12c6e20d40d4822f2aa607746c38d892b8d08be19c82a301fa34bcb1b883b111220d40e086ed022a33bc2da873f0aa2222cb918da319861dd4c7f41a99b3636647e6888b0f52077207ec2a301fa06a48b4909b0d6e322207ec2a3049e0c3c5ea822f1a6e1a7c5ab81ff1a6a1bd4669970b01fa2c9c04f8ecf198508be54286ed2d7e0eb464486910d76018469a81f7045e2024448944f0c8a0e9420c41a991d206a469b86bb1a6a07dc80f41a9a5f6344c5428bd5023e059c0d48f4e84a70b6c1298d3b176207540ff8d3684a70b6c12b81df84ca34d20eac313176203520d4c1310192200a0bec42108e2547c417417582ea086c113907e82eb569485b4171b04215dc18a415183fe28aa0a6c1c119f1049624e85110ce1042649081d50f4600e424384bb096626ac4f08384820320d4a6540ab8e7e4ac2054c33515d5028e19c87fa81230cf43fd4075858e4d3c1219267298663248c2836b0516) (ReplayFast.packedGroup 6 0xce49cb41a58a561d0c9f78ce10ec9064ec05852b0e321c6c9f78765003a00cc1fa88a90e024c440bc9370825b4fbcb708764825358c45448b871146097cb5d80e59a86037612f8b8e81634fbc18e876480e724cc12f89be802301cc608400180020042056c0010fa9022e000924a809b042c0184033849a66fa00ec01325f60c3c00e82630d95009e01c8c38803f1ba439e82ab0cad007600f801d289e6194009804b007203fc64f94d3192e009c5658033009a383cc14951f192a328448280a1117653d42cc91332d02224a026c4f132fe083437f954e8067007c162801d007200ca013c01f003a00e416280270067665c37c84f0804f007408581110072534c267801d058a044408a8013003e619464b803929a63a042c296d90df21d7c5c0401f858a0074a27986525f6004c52c803923c6534c0e2801f022a04440858d65177209ec74085852db22e048228e8305ee08241108717248e42da00fc01d0072004cc3282c51942028437f895f29a61d5c31697090e7209ec899998f07450076c32801300720ad43678ca127de09948158c9503ee2da2009d2fb061e009c056801f007200cca5c863d0c321814a2785f70026007436483251d0e1be404580dd05b6383c02682f705e209fc05890f28117128404540b18002063c24c8285016220b443f83470bb60d84b9640ad8066009ca5c86f725f60c3c00988fb02661d5c00e92fb061e00cc01394b901fe18b4b8482c52f761614a298357007218f43088619002658e434281c5094213040c986f90da2039405080ac824b07dc6ab40ad84aa2e7a045c2b50e160a5c7074033a89e4bec009830f003a105401980ad296600e43cb879b0c7a022c72140ad8026007420a92fb061e00e4a5987970f3618f4854808b8d960994a4d8cfe8067004c00e92fb061e022c20a8039006652cc365838f0dfa099467f90a91c89022e009801d082a4bec187840d081200cc01c94b30d960e3c37e826519fe3922013c01325f60c3c83b801d00264bec1878027289e1b2c20a4027a5f60c3c009801d0072161c2c4811508760774a278027064a12f4019cdf10d95009e0e18265004d004e009801d058a00e401987570116189497d830f05ee522434786492792235c132967d09f2637c88189f301860b3c36c8293090a12e40678129034a0914b64408b80661d5c00982c50072022c056804901f24acc27c8739134a2ee2056c08b061e1b2a045c033011600743ab976700260b140e288d7015a0bdc316978881171d5c162830f069a45bc18184f30c5e1ce2019d86501161b1cbb38c0500260074162803305fe0bdc46b80ada1b639746dc812c806703fc04586c72ece004c01c803303560bcc91e96328067004c07c808b0d8e3014bb3801d058a02b486d8e5d061210440948033300902b6009808b0d8e5d9c162803905f6235c95995eb022a120c96697eb0f4a12c425c88b31c1d022e0d8951e80274bec18780130d92004c97d830f058a1d5c04580ad2df2081c3348049058a00e436594d311fe2c1cb848cf3286102b6187803900921d5c162929905e21b2c31299970796235c061931e811700e415a801d25f6004c05682c5022a1d5c32a830f2ece00e416d88d725664f241328aa301fe33fc4f980c3040e57cc167893105321b64900978d00c22b5c6e68e471c9622dc04540ad80921d5c01c80ad31b204643129708815b01243ab82c5021e13e4056830b25322ee2056c757058a19a439c402783860dc412f8ae68027007416280130eae123401388d7015a5d9c01c80493382045427e913300fa01e405980bd2ee2076412a871711b902b646b91e3256657ac89986ff1d8d009e009875725f60c3c0e294bd0c4a1beca734013802613f400992fb061e00741628d7f0b0a1d64056830b041a02fc01340ad9afe00e494c8027861e16143ac8589058a01246be85350c0e4acc5fa971080274bec187801d058a004c17a82f1004e547c9594027815a23d401340ad822a00e494c8733072e0124087913303e2279c1cb97eb00725d9c34e95eb090609bc98380ff0e2e4f740564027a6465b2439c4013803a4bec18782030e92004cbb380272db2547c34e977c804f00e408a8027286a1772013d767007223fc361869d01422a8c38b8fc7259e383a009c027005e049408a951f2fd65d9c01c869d2bd6120c98392cd0026198407888b284074bec16282f904060834013802f03da049427c87388407507497d82f90092007418782c5017e0a241018ecd11ae030c89997eb097e5b64cbf8265144d07864bb820c83636194364412d8822438a019c4fd0b09007e9f786a51ab9007609681e1003a0e4401c81b1003e4a64453401f803a0e4401c82c50d66007c0f0812d04a608bc1ff830b006619ec74e839114ce0ffa129c1b107221acc1628049310106c61c892a5003e0e4435982c5007206c4117c0cd15be0fecc3841b187225c6c1ff8625036104b600e83910d660b14117973d025a1494ba3422f803a08bc07c812c845f00740f08127045e4bdc1c883ff0c4a0b1439986832ece00e425f843b22665dc4707422f872201248c141e1803a0e443fe81e0825b62ac065812c83c300ac013801b003e0e4435982c5007221f40f083ff07fa081c2b6827b310a14941ec812512625d9c35d92bb04ca0a44b8293dd154633fc0e4c1c91bf9))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc3f29647027a34a408d8243269a1f7caca93c7004a29d439983f10a690e2607e8d4b167a00e404c8d0d154646e48c28c2e86c34344866858d1f410d361558b58869337ac2c68e6e831b0d440c64347ad7e348a192c01d055d0c7639e9072814b0c7405284b51a95029605284b5151d02960528099096a004445d886519f2346c7c48b2e863b6194052c31d01fa171405284b516aa07741aa8099151e185cc728de30082356218ec31d06aa12d40ee8b5506990c762c584b530420d540ee8b550691026604c857d320a0d1c25a831d077e4ae4c1081153282474c26b89ef06c21bdc192438583ba2b9c1ca8fd886c303f41b083850f22217cc0985d730561cf43748c2718290e161aa81dd070a4954cb49863037615147ff438583ba0d321b0c35503ba2d541a4834db0563faa1a4d6fd2426185a1a3c09932824ae425a85ea85c31d34c8b4099863a12d404c84e9022a19dc95c99571656345459083472346350a04cc4b5022a026433b80fd063a4ae45928aa32b4e0b846a58d290a8a34a426885fb0bda22145f48bdf158a664c5d2434785c213a442f43418492009204cc1150dee0b1c1df8325005e0c7c04c43258b9e5e6c1299132826b3dc47f581351ccd0c76c3284b530161e9489643099f7a3df42c68fb886071ccc49342ff884a1d82157c265055d0be615182ab16e50bde66594dd16ed0abe3ae802700720b4c35686cb0cde0bdc1e982af062a434a157c2af004d0bde3d882d285e71d1c5d742e7ac4a2e5216ec15d17c10b4e3ae8039004e0c5454b81c527fd06a637a84ed03510b3e3a7879f0761064eb5f819285770234c6442978ab6009a11fc1f704c1005e00e8016802718ac08586fd058e46140098cfd2f1608fcb0982ed0fa50a4e166834f06564b041964013804e00e400996c4850b072cac8427f8752009a131c3ab089e125212ec1f72ec1091600e80170d2a091489342538c6a00ac12582d3045e4fd4759415d85b605a463090d90e8e0b6c0b48761118a20f446087ad04a6444c1b1815d172a44946aa425385b605a41558d54849b569c00e424592821dcc27a41a9851e57120a0ccc51725029e543825f16f5024e1ee888a80db171c37f809708aa0ecc245404b9546009c00e944f00c25d2c1aa8e50804f050457c8039187209140498c9f014e3254013879f00da1e742d58a590096007a0a0c02700da5c2c1224027803a00e461c824d0282325439e8027176a0d7c64f82ab0dd206a4a51869717f909363d480268353050464a8c9f05561cf4013835f00962da415a833903ee093408a85b51535050604980a780da5d8c1224027991a0d7c049824500962be40de8027192a0e2c3668c9f16d21b3c0d481dd1b0d009e0de80270b72012c64f80a3a23620f400640938126326a013c33b004d024e00e80391872029c64a873d0146024c0258bb500ea2ff428986e9193d029e01c806d0caa028c0538bfd193e30e4155833304a5028e12e80a30c4e091464f802716d20a9c376833906be024c32a804b056a1a7c00e82c7230a2ed466984fb128207fc6c981410ea248fc57593eb0e723cf432e84c905b9097664f802716d20a9c19c8bfd04a7664400e8bb48147024c64a80270096028c5b440938b5601b412293910b6a323408a94c680db327c1299185048a024c12e803904a6007416389410eee48fca5d806c84bb0914049874f007230e4129801d058e64243cb86e700960974131877b192a1a541d68c8114b216d400f806f15f263fc6394093807230e4155801d176a094c1639909193607fc04986f90dea0ad4363905884c71de43c08751128101b6122874f04a60b1c39c8039003a642437c86f7056a1b3c8c289410eee5a9452c923f0f82098ca8d806d0da24d2a036c4db13ba0b1c37295a30492092c1fd891b00da02dc088912e80db00540364263803a5b3c9d3806d80da072212ec79705a21d3c4ab8625291262144a04253993e00e412982ab1871094e12986fd007200745d48c950e7a1bfc373802718e62ff4a5085bb235a5342129cb690dea325401c86cf056a07dc126c01d17520d5481040938d3e327a046c08d01265efc166834f270211a40a784ce848b3284131801d05cd01f603e807f25d108be16999ca841b1d74571878d0d36153c69f42078f0616cc4454203aab617f20ecc8d71f51070e4d58157065906c6a3991ec835702f406085f280b7004402d41a58f064b820c9c6bb0f3e5ea44a0895682eb0c5484d412da1fe17e47f6403d82ea00f200cca250de60062094c01111761cec445878301f900469f7876500224864008852b0e861d14691862d135e1d0438d801d058a5f8c39c8d1f301656cc0588b89211629fa058c27b2b7d0046008801d022a4ae405040198dda3362008c1a5003a14ac9f7876504ca0044058871d0e3612d42ab937107be298a008c2650162064c00884b5189900469f7980b1a163404538899f189e0fd409487650a6e14ac38c82c50032007c58b812d066600440888d77169e246a096c2ab0dd24fbc29587190e764e7a094d3ef0eca14ac3a1875d0252602c295871b27de1d9409681a5032603f462685af189e2e0c5bc8a71132a422c9b84193a7de1d9457f8b78825b4fbc3b2812d0aae06c2096c1a5025a06ac0c98d0a8363069409681ab1542064e37681928357602c9f78765025a) (q (ReplayFast.packedGroup 6 0x11ec8b387a5040608044ac89b6840714f4b6f91d684035dd407e8325013219bc00888bb10ca53945678b6d2afa17a20c1c00b0dfe265c19280990cde004445d886511224fbc36e87330c3e548453d81831b8617a20c6c6370d8a063464c84b50132077429c85830401069637f86e1031b12d43d296dc82f31bfc31b86c502de0264c1498950f7605e4a16927b2ff612d42c14179847a2f1a0b7d4f50f7e254a093c099250a0c34a0c409580160c9404c866f0a86044cc05809482271bfc4cb818331c9025600580750cde002c37f8997064a150c05280950062049c1818759058a4fdc18583a9035e5c3c214987c814b002c33780a53016025604a989f092e4b52052c00b0cde0b1437f89970eae18b439c827b1b82602c178866f058a1d5c316873900161bfc3ae9103014a4d34c5a818d2701029600586ff0eba440c192866f058a265c3ab862d0e7209ec06e85eb013216d407e878327de14e42c180a50c7260acabe9813040503764468b0681131e9415c40738b4203f2005c2ef00150146a8380fc8017002c12f82f10016097c2fb80508017002c15f875d0e760c9418280890bee13a400888bb118623141888889107a2d8c5bb80990b6a222c03986e722062ad2044c3250d5e2e7401986e900a20264b7093e680e717dc3ae82f701322e0c5c38b6480a301440398115002223043d688bb0d5e0224627854b18850226357808919b2152c6854089811244945bb408980160afc2a593ad170600cc11f40738d5e045415f807311761d943b096e10e361c64044817880e701cc3ae8315057e1cec15a8089111600cc6cd408980160314ac440738de24832028c0dd064a0be41928169022601445538073096a2b82028c1130c6e057415f8ab902d20044462883d1182202c45d881511224fbc37881f7138e5894a92923505460974a0996ab0c82098412d8229006e0364044862304fa201c028411382d20044462883d11764fbc089816f02d206942de8b82834b002c1828325002222ec15f86370e76222c25a83dc8227313c2de8b6300e7004445d800b1a2e2fe2005c00b09d2097c16d85b505ca01cc55885bf06022dba039c637001613a412f82db05ca01cc2da878f002222f415f873b022603f418081a482270b3408942e58b6a0b342db85ad0b7203f4a2382e5022711ac08681130eb24e1a172c30115550b6e005863701ca002c12f8a21001613a400888c31112097c5b1855d2441002e35782db05ea002c9ba83c905ca4b1c25c84b105250b9617a800b26ea0b6c1e482cd0f1e004445d88910a8e03f42d785b105c90f2608a866f17861d1c1e542db85ea002c9ba80fd0f060afc16d86a70dd21664abe8b03245622ec1d287470022449c515855717950b6e17a800b26ea1abc08a82db2daa0f2a16dc00b05ea18dc08a937501fa1e0c15f801105b622ecc5b8b9c80171abc17a82bf2a76002c00888bb07aa03f43c183c90b3257745ce43c985ea0f24a9d800b07aa03f419285af0b6212d4172cb6b05ca32b216dd31d05b6313a1eac153210208bc061400b85ea0f24cab800b079718dc33783dd057e03f43c18c4d24550f2608a82f486c70f74094430181320c9217cc09901410bd605082f1896a0c92172c01111821eb49f79125189d06960d291e516dd0b6e2c585af02510afe5a096b313ba0b6c162811102160b94178803105f20b6c17283c905ea042c15f811113ba004445d88650f261d7418084cf161e0d8a1e4c10b13ba044415f82db05ca0bc4018801111762194162875d2d6203f417c830128920d8e627833917050c065238a1685f318cc74042f1879a0bc417e42e5a5f60b6e3ae8315230a031459f42bf822a5aca074c32501320c02062c6af0c6e0b6c3a3848f04ae05a4074876111762314448883d018a04541ee8645057e0b941d58b4903de0be41b142e5969617d41b18c4e857f0b6cc3783ab2add03163ae86af0e8e123c16d825702d21d8445d8891104e231441e80e90df2045416d8355018a0c5481740c585b661bc15f86ef018903a63a386af05b6095c3ae81690ec2231441e88b9103a22ec413848f03ee04541e486f901d261bc15f867d24a90afe60394ff188503a6a6986f90eba0b6cb628735057e1d1c3b088b9103a0d5417281fb042a550c8488c2b0cc24944bb580e887930b6cb6282bf06aa0ad4c4182e503f60c5433943bd8dd21d1c1de82ab13110efe33e8a36877b1ad458e43b195b6002c1fb42af85b6002c1de82db055e0efc5e282db055e1d1c1e483b1224608c4bf68701125a2ddc2dd8b828763209c41a83b08793365c1d882312a4d0efe2da874716fe253496e938d105222f43b091bf0d22263c63c42af982216ec603866f08b2308c3d582ae877b1d1c3538761118a20f416d866f00160ec63c983b10b765e8460343b1af4230421d6c42b0a590ea691e936f24cd08362da8fb1041a48aa045c7e901150e8e2b98dd2873b0b6c1c68d5c8713026407f434f86720dbcb3742a9a5ce46ea11dcf890a7e5702004c5c702a64e2c48c89d3055208ec00485e112b25bec1a7434b807201b45d04285a7ea03f2012c2c713e600e401285d3012e0a141c4834b13450e262e98097050a4ddc1954025a50a24d40128388872f229438a4025858e352c07e86ff13e600e41868099154623f45f68d0d30365124431886d236a) (ReplayFast.packedGroup 6 0x2488793b5125203f2036c32501420264004806d002a039459a856b02dd01b64c68154802b00540508265001201d4169806d01620b2c398873700fa0fd42b996d68163005403a875d016a5b1203ec265001201d45e7811518f201f408a8265002a00245e2406d84ca002403a82d3028256c4543826500da00540584141802a01b4132817881bb246407e407d802a028405a806d00ea0994004875d07ba5b141d882c719e23ec200ac06d04ca002403a82d30eba026400a80dd028261fc45d88c110f61eb40c498ad0e0201f20c4c5b50892116407e885f26bd0376132800900ea12d4169401584ca002403a82d3096a01b4132800900ea0b4c04c80a7002a1bdc036875504ca002403a82d307ea22fc380987f11821eb403ed0d901b90056132800900ea0b4c00a862d00fa1e2a00ac265001201d416980990eba1bdc0d2928d058e0624242862d00fa01b405b83872a02070c0a1801504960a3c543823330fe1e6445d887b04063704b6383c3008a1b64245420381fa16d442f859130c2337a0d2c0752ebd0626316807d0172032412489ea80db01d4316986d00da5f9438481890486247c50e418980da090c316818882af0ac44ed89ab02ae0cba0c4c0b5001501b6132800900ea0b4c03681a501324a142da818904022f846a18d011ce6153c45d88c3111217ec43285d531f2663407e420184ca00246aa418984ca002403a82d300da069404c92850eba0504c3f88c3111206242da85fb1a850626132800900ea0b4c03681a501324a143ae814130fe23043d6885f1aaa1ad40408188834b02d4036c1a500da099400480750dbe08241019887040200245e786f90c5a1b7429986890d221d84462883d001235546118c610a622f82104c62d051e082c3848608840709940048075310e18b43ae82012d8d069603a826500120b4c3ae815530d612d43d2415580120b72036d86d04ca002403a82d30c5a06949fa888d00da05520d2c26500ea0024c4381a504031c040048d551846318486c998106660db20d2c07504ca002416e862d0df21b7422e8f8130da030a03ac2c500e905e60048d1501630024532405780120f7400888c5107a22ec39d836311160fdc02b8b9480eb602c13280b102f201d43168757034a27740c641a580120f7400888bb0e760fdc678888b034a04545e241a5801206949918b10834b002465e87af06c5063600888bb10ca0024050811507aa31e407e8ca9145a0d8a0bcc325096a099400480b1002223043d693ef0c5a06340bc94ae831b0c9404c85b50dee02c403a862d0eae1ce42648011117621ec13280090eba03f427285eb10be163c2c8844902863d1465382b522060e120bcc70101bb2e544b28d5481630374178986d00ea18b43ab873904ca00240bc818d016231e20bcc26530da18b43ab8739001202c40bc8ca8831b61b431687570e72004445d886504ca002405892fb161e3402094c73908d262d40d2975481bb01d40088265001203740948cc502f206320d2d8b5048639fa0bcc62d0eae1ce4271986d04f605e44be418d91862224004885f0c9e350a094d86d0c5a1d5c058873881bb01d4132986d0df218b43ab87390022230c44480090eba0c9413d80b130160374662885f2206350c630979f166901d631687570e7209940048e9d28a604a403e818d064a09ec74084b530160444543807515ce60920c6c62d1d3a514c07e826500122b6c094818d0dee4fbc13280091a8634045ca85af251a31849b88d5506720204ba4418d81fa004445d886504ca0024cc68d00825318b474e8265001204a444d862d28a60632094c62d28a604a40c6d86d0dbe3a040bcc111014104a63168e9d28a600241328ca9064a0f74094817913220c341d18b4c82f309943168e9d28a600241928ca907ba04a465e8cf12a7605e425d829282f30fd40bc80cb128d05e631687090412568a078c0f1109505be6808a9702d3153c3b280c5918622242ff40958b8e1bfc04b834b25fa09c202bc00928fe60fc19f962518c1002e37c826b056e09ba004c095014204543578057012a336400481690016095c34b8057012a002412b816f018a2eaa0b7c057001205a40058257012a2efc3a38761118a20f434b8531180d015e00481690016095c34b800904ae05bc02b85bb0d5e2cc419982f30ec2152c45d405782de1abc0048257189e0ccc3c286ef02d21cec17f88bb117a222c02b80fd17960abc685416f8012095c31b816f189e2e8c1de8c0c82df1abc1df40098016025400888bb02de063417780a102f22194a698a630aae512407e8009180d0636c05878502de004445d80950e760a840c68333111616ec65b831314c506360b793ef012a310c33e8a4882f3004445d886511224fbc3e5416f812a32c40b781790016060e96382ba82f305e4c0596af189d05e60b7800b002222ec9d6831119f25bac39d88bd00ae03f41628111064a1be4a6981790caa56b41d2810b09e2133cccb83eb018505e60b7800b002222ec9d6831119f25bac39d88bd00ae03f4683800b0222534c085897d04f631120b7c0950141049e41287ba8227052c9bb942c80db01b41208b7f0061029657f80fc809b579c0264095864a0264005866f002222ec44893ef0dfe18dc3ae8997014a1b1404a812702de044c0bc81a5047a090c0c683a50786060c229845908f2))) (q (ReplayFast.packedGroup 6 0x49fc2698047275d008e0248691000a0dbc3a791a70566008c1c898450ae2134ca6f91572d062cb490740238d2200141b7874f234e008c46985cf09064edc0ee4023812a00e4348800506de1d3c8d38022812b0014696809522a60144007815902fa0ec47fa858d1f0505f66ee858d1c0d0256348800506de1d3c8d39683012a057607d81b482b3382c1d88ff8812b1a44002836f0e9e469cb4199c914aa5c9c039404782b22662011cae7069e2382002c005078a00e400e83d90d220c540be400b85d25744120800a800b0abc35583d906de0acc34881c5086e1084023812b03060454bf5802304460894ae88195091a0c54c108293012a047c6d88dcd000a0ddc6e2402386de10dc2198421008e0454095818305661a44ae8848d30420a4c04a8df7023e008c2828f36808f02640b48437055e0e94023814103ee0f7408a815c87bb0fe4042886110363afc1138db487b303941ea86ab055d01ce17c807287970314049808500f905f627e817c87935b3c7ce84c486df0dbc1ea83cb07910f561e2984287970d5c1e283ca86df0dbc1e283c907971aac34f8d508793355434c8d5a87471a442b298090ea60e8c5f186ab17b50e8e34f869917b90dbe348836f2f5225048cc439d8c1a03bc14f805086df0e7413e417da2a60f241599199052605f472c83b121ae12741c89845252e464478b84d3079608e407c95f082fb454c1e482b323320a4c2e4836f0746395424e8391308a4a5c8c88f1709a60f2c11c852929be05f459680731cae4c9444e43cb89a63c5c306861b223a2cb4a6f43c9a3320a4c8a98e5d09fa438c1dd8c7121b6183430d9845003a44721e1c49b0bb10efe05385d701610ef602498fa80231d640084063880e018a0d2c40703490636203818c8313101c0c44027881a009a1ddc411004d0ec620980268753105c01343a3881e009a030c061004d0e763528026870f1ac401343858aaa009a1bfc409004d0dbe20d802686db150401343638a9a009a1abc6b7004d0d3e35480268697162c2f8415f8b16057a1a0c58b06ad05862c5816081fb168c07e432b8b4a03f2194c5a701f90c962d480fc8627116407e431188b603f2186c45d01f90c2e2f080fc860b177c07e415982b203f20a9c15301f90c0e27080fc8603138c07e42ff8b8e03f217cc5c301f90bde2e080fc852b136c07e405f861e017a089c07b0225098e3778262836355740d841eb852a07aa17ac6ef0f6d0236199999080272774009407980f20232011c60d0045066ec36819a80db02e403641a98352334a179c49d25fd0bc6355847685df1ba480b42e78d3e2d5a172d61b06510b7600e820882af443c07e411d8df2090c81f846902b6055c08e8f96842f085c6e742db85ca0b7416d933f07120b6a172c0930b7e031216ec0fd0b66024a16dc0930b7a028216ad0fd0a123dca169d0a11f32163485242cba072428c10a906c857f3f6cbf78fc10cb6348a15dc2d511610ae600f8292856f24e4149400980120e72158c009069d0abe0048d56804b002401242a18012606a025c00900950496004812485270024551427d8012357211bc009046d09ee0048ab284db0024580426b80122b62132c0091c790986004837e84bf00245b8425d80122a2a12dc00906dd095e0049154846b002411a423f801233fa11ec00932e10836004999c84130024ba5420380122742100c00913e5070e00489ec834b00242b0418d8012159a0c4c0090ad1060e0048d2482f300246334175801232ba0b7c009188105a60048cd682bb002459c415580122ada0a0c009173503ae0048b6081d3002463540e58012357a062c00919b502d60048c2e8163002469440a78012352a050c0091a1902560048be88127002459e408980123422040c00917d901f60048b9e80b71bec1dd826c80af5db407e401589aa03f2008c2cd0e71002613280570bee016c008801500121d744ec8d51331222ec0748d0100fa348407e8095011101f6004805701d234042a785f70b6a00546a89989117621944ec805b00221be43ae811102164ee427584cf1a3e1324ba387d30f7202d418a405780b60454004805b0022350cb758c611aaa02049b8966a802308040498011001209941fb8057002a588c02d9451117622e440e86ed022a35445f08c23121e0cd4630820d1dce01f2049c26500122e5203ec0090e762f140494057b016099403e80e90022016c0048cf1178a015a03ec75d00b61bdc192980b00eb12d4881401184ca01d400882b500b602d4c7f83792309004603e80150eba1b142b280750022016c16380b505b2045477387c5014e61cc5c0407d801200543ae85650d8a01d4008839502e901d602d815b00221a5c02d401180b62644963807d00b6004496382cd13220c94050824b018618cc25a96550319004602d92c70306028412580112102030a008c05b0222002400a805b002222ec43d81830162028412582cd13222ecc03a833f065a050c08a82028163016c0c180a104964b1c07540a193220b34195833f00e901f6121808d2bc64b54b7140758022231441e800905ce318202dc0a10012099402d8015064a026437b801111764fbc6808d55166a354454b80810e861d8c0b4846101fa350c887911280db03341a0405b84ca0054b11800900da1be45f08b350ad6057454b80751a86016c2ae80c480eb) (q (ReplayFast.packedGroup 6 0xb43a8959f07f6134c924810f022e00a427f95f100f601fc05e94270a5e49fc8d3824511d100a601f89ef0ea215c401684d3022e043cacf96050e720b246ea802928ed015e065920f2f2d00fec5f89ef0ea215c44ba82d10d7618943cb94e70c9500be7638a31006100b6126986530160abc21d801d022a61941328099041a027c01685f703ba098403e402d8876619404a801d0eb2619408782c5005a0be46e588d7014e080402b402d803a0454269843b022e619416d8099041a043c3c197470c3e288c1598c45046d004600886f50059004601680110d4600e4017401181ca00fc00880c4807f00b431386910c990046016803f114a21943138115014259cc008403f885a00fa03cc3570e2900beb4d82cd00f20cb419f8ca70022045405085af0e7e1e0c017803e80f300b40478079003a0edc328409d8b5e1cfc3c180b3163244ea047c14f132e102c0164079805a01e41e8801c80f3053c008899702220272038c2a7107a206c05b402d822200b2017c0e527d603a2016c0cf011e01c416389dd005a00440178527022a160c29c80be805b277416380cf005a004c038879b00f208fc15a81152d8a078c6e089c1077e160c29c90b481a30ce4074402f805600bc31a809c819f00b40098071058e27748c281152d8a042c17684cf05fa2ecc2c18539017e1e6c03c85650d8a08fc15a89c1077e42e205fc071007e0abc00889c1077e07dc821408f805a01c43d298fe805b0454016406d80fe0ca2016c02d00e22644163806d0b0614e4047822f2a36082c8c2836b017e0bfc03c40bf93820efc1f2408f80e200b429c8991090e04c42c1815313820efc12b8f76805b01c404785d30dee00b44cb814b058e00e403689a2811f264401f82af010203940fb86ab05ce0a9413e803905de56c413d407780ee1872038c10900e21bdc062808f0b621e0c01f8125055e1cf400982b101d101c605f80c501ca00fcb7480e9054e0ce40088783055e1cf41c4812500e2028205fc0110b62039401f96e901d20a9c19c8783055e1cf40928a9a816f4f0444f40b38b5e451204ec0310496639c37184a70bb1023e2e6807982a601e411782c719ee030a03bd857261d015e78b8e30807f004c03e401182a60042016cca70026015c1178011132e00fc05d849b013a0614c6d9445090a084c163832d06ce02dc016872d00ed00b6149925d1afa121413e80cb01661ce4016900b017e023c0f2882b084e51e205fc3f1260102de4cb89c1077e02cc08685830a724382059c4cf00ed02763ce849b0196329c1af8057045e00440b2831706ea4c0c1bd832d08721cdc398873502fa1b7438384ad042614d41df8f63213243147d298d501ea09dc1a2403f80ae265c0a48185274200fa047d927000e036c32f94931ebd00fe008803f090e0d2a01fc057132e0524c6d8185194e08bc008803f016e023c07180df2a360d9c04e8d7d020a0efc7bd8292813b015ca19832331b608bc0088997013a03e41498f7b097a0efc293827d11023cbc0f599270e5a001c06886590901027643e84cf1e5e1b74335867f2c6500fe4cb8057090e033a008c2ff002201fc05980bd017e0304a9d81592dd22792008c2ff0f3a0044b74815b045e01e401f873706020cb4198803105222b4201fc2ff020e01e4117801301fa0ca4303860f06260614c6d803f013a272c01896cf01f2387c11c8292820f1ccc39a81070651056e185831102b1004617f879d00ae00441888159065212b4599405784920cc419787353095004617f8079045e00440c298db1396266c018833100ae0c0407c897f327e06bc194829301be1b6cb848517316608e2008c2ff002205640d1927e8023052417f8079045e056c05b81111396266c01896cf2596015c18086db002223920adc0cf1b0a0684bef80fc8293072c0e8407986060c34194401380265bac03c86f92a760e84c644079aa3601e4166938080f3004cb75807903a60524a9d93a51f3a1cd41918af30c1101e60a480132dd617340c280792fd105261a882c700265bacb624013a7060134009814b02a6090c31686f9033611a437196e70bb20e7caba86968027004c157816f018a1bbc37c827d0c420804072856502922294448952104f64c340ad87a48293090c15d86f90e22107c380829b029224ba0b7c2430df2025c2e998ff285a1e941b982e482d305a4155816e82b3054c17f832a809b277416386ff0ba6025cc3581110216045402681d902b212bc25b83c1032a033c4ad828b285906560a596ed12d62bda0acc01d007266dc41f83c90f4a1d443b38769025e292ca278c0906c9011e0ac80470307547c21a98fa82fb032c05d80c115c90566364951f008f3b9c0234095824a01f2023c0c5008e0ba41578565008e1e8c04a82f72931025613e86210142012626683de808f0abc023827d0aca0abc12f93bb11322034072807d054a08a40ff980b0101011e0fb807c80471e8c0e78232801f01f437680e4800b1a441b780050e9e469c1ea811500921a44002836f0e9e469c1598023013210cc210859f27ae1e5c0238733002a2514342868b001e123414784a12579011e011800506de01243a783b5056618b43504023800a011c2b88023093e1a441b7874f234e5a0c2f940478046127c0248691000a0dbc3a791a705661de4b4184bd14aa1e642f9834b0772) (ReplayFast.packedGroup 6 0x25405940238046009403e800f0012026415780e901ca0d3cb3f402580120264012802d801e0b72012c3890011008e01182af001202641c340238046002404c86ca8047003c0098009013200a400e820906aa005c8634011802a01ca007d80b001200e404c800f004a008c0238e9f0021003e0048039013218b4011986d023a0094007803900230a4c00480992b4e0abc39e825f046a0042012c1150011008e00481150126002401c8099013e008c01495a7021e04bc157873d04ae031403e809501ca35a415640238126002401c809900fa0214062401185b6002401480b101260a8405380b50a8a601a007c00900521e8c01c85790b921f7412b82e900120454049803901320314ad3809f00fa025455740098012039401c800f0d3e1aac13e88a3055d003e050873f004a01f401f80e5001e0a4c01180b112ca22944328f890126004402d4023801e028439f802500fa00fc07285030046023c025400f805a01c4040802500fa0394157800f05ce09f2007c02500fa003c0088093067a0254157870101ca0a94316808327aa01d406287211291020e012807d0022024c19e80230162025405080e5046258ac40b829310ce3e22007c025012a028439f80e500fa0a9401f800f046a02d419a862d161a01d60128095055e1c0401f800f27aa09ec8c04071b016002202dc235009702a405a40458192470201fc0090b6a3b9c05085bb01890096004980b01020394004803f101e0abc355802501420314022804b327623f4175404b814203142dd8009101e0abc13d81c301ca1aac01c824f001e5bacbd7804b0126207c03882f5092a0f7c0fa886310da1c9c8da92090fee298437c80b502ae0cdc0fe91c7028a4d042c881770642112c0c78083102101160508009101e0abc01280390e02011402d8071899a132c05280b080b75bac04980c50b7612541ef88630c3e46d453086f90dba02d40b5815680971c6c38e83de808b00940628009101e0abc32a80e5014e02842dd81c3001e0a4c47e95d3110a2294b9198270e2a06fc0db8279015a20c4382403f804a0024072827d008e1a7c01682af0c42028406288fd334100b6004818300710096012873f014100960048025016a00b404982db0072003c25a80a7301a221414988fd0bfd00b637f8009007261ac04b85d3005a00fc5d083b308f900fe03d837d136900b61b3837b06f20112004c0e50142002404980e90e7e002416d800f0676012c009802d047e00fcbd192230e4620d402d88650c4e1bd4abb403f867e546c0a1800905b602c401f829280b701f416382af012a1aac54d80710e4257ea025c00f046a248c41a82ab056d0026072807501d2003c00480a1018a012c03e82a701a216ec39f8201002208d405a93eb01561194468881b112a21ac044889f06360a4c088810b04c6510c26782af0162027402d408980ea03a4072800f00120284062804b00fa03440088235015620f4a6581b30e7e16ec468886b054e080400e82c5012a18ac97d8111056a0a4c044951f31f61bd43af810b254e0e944bc88cf09de4aec0e4824709920bec6f9404b81d2004c05a8235066616ec39f804b2a8d0226451801c80eb002400e86f700e9002600480110169002600480e880971a4435589c3055d002604080b7017a0b0419983170b6a08241498315009605d40b485af0011012e14985b50b7616c404482ab0013012c00482a9014a097205ec31706aa082400783151b4e08f4a5040b7862e0d54104800f016e131c11f82b514d902de18b8355041216d405b87f3062a12d436581c5218d02de11f80a10b5e0234481827d046218b4142408f846a008c058405b852a5d1a016c0130059003e07286eb018a1b9c10186e9055e003c04786272f6a071c51a805b07a25d0448d8016811f189c5a38241011d02ce6c8913880af4de46914045919a09c2009d8c900ae004c16693810486578c37c899701f60c7c0228031099e094cc5887570251015e81f8243143500fe0b98f88804700440148023005a0394163980b04fa01f4040800905ce0abc01f83bd06d6241c196403f877a1bd43138293058e602cc8a803919da241cc7d951f157a5d744678258805b0394011823f056a00fc39f8057001e00b202bc27d0d3e3694362826d107e5f24040403f80520282016c23f05b60994445883501260adc0744023858e008c312991b2aca0a5401f82c70dea0ef412585268047096c01496b9055e0b1c3aa89dd0c5a559439c82950f06015c01f8231049200b4011807d0142039404988fd05e1008e0118946805b0b6c132823f005a02cc0aa82b901d502ce16d826503ee44ea01fc2c7007d015e3aa82c70e720a543c1825b00525ae415782db003a071401c883f04ca08fcb6388b50e021eb4389802d828259840bc40298052015c01680392d360d541048293062a513c0308e508123483cc33408f84de11ec371407f833a06d202bc56f005a134c92480290256026413e95a7055e1b142b28115013e015c16d807d0122024a02bc3cb1b0100feb7681b5066100a62b8802d0ea2567c01f80990052045c8f896030f3210acc96403f807e15c401687512b3e134c03f839100ae4a5a03fc571005a1d44acf84d32c061e648e8992d05ae4c24043403f8ae200b43a8959f09a649243fc83fb007e580c3cc91d1325a0b5c464403f8ae2)))) (q (q (ReplayFast.packedGroup 6 0x1b40f294a71a365f5421f8009000e641402c85f906b606847ef865f1fcd02160038059294e141ccdc404580120114a00808500ae641414598e301121e1a042c0730089015e01c800f06a9011606680b900da131400480c9007601b4022874f17621afcaae877b218e02443cb804f000e0a248488281044e1eec728404fa18e08648174045801200ec0368087008a431406481311eba0664027805704e6033405c80850f420e0c1838089070205941e08e51051a432424c817f26423bbc7cf80d301160642042c06d019255740488084810f002404996890d7e02163b580d480af0024064806d010a025404b8057176255740489717151d015e04b8085010e01b41c68056812f02540428093012d027652482ab1541025e004803b00da296caae8fdd14922a3c55085f90556430c8488577336d02560368087010a500400380730012296c5d8808f83fe015a042c0c9019a01b41a5803b218a0a2ca009099000e023c004803b218a0a2c0424087810e28ac049c00914b601b4aae80c900e6024601d92130121021e06480cd00da0d2c038803b218a5004003828b213201b4043808faaba022410d8e5a81130024c8294832fb1021e004803b218a0216c718073a30a0d52038d58d17b100ee004803b00a700e4c82843f2fb100ee01d8041b0ca002201dc00900760104a27979d0d820ad40298bbd11f1014e00489570f2e425a020c009230a495401d804100c25e7436082b52c66059c5de40418076014ca47979d05b238dc1e7804080a7461415a988300e238fa020c06d097900ee02081150076461492a8061289e01b45aa996903ba06ec6ff404180da46145aa803b0082618c1b6944f24aa16040308e588083461401d804100124614c43803b005261bc13f806d16aa0d8ca2783871cba3964729877107a6466cc3580728083018492a403ba30a01b45aa80530082618c014986f007600248c286bf311203540ff893f177a15dc0368085305201641f68ba1191d021600486bf177a15dc81940418012461402986bf311201b45aa92550a8a03545de8085088a01048ce9032810b002435f9721221210bcc1481da81073dac616405380124614b44986300da2d5419f8083010a045492a982130de14fc9dc886310da20743f28089010e2ebc0e08fe5174e014c7d34087a30a021cc434089823e3d2c7b2813d027e070410f8bf906320b82042c009230a5a240368b5532d2023c04980890109024e8c29863310e01b435592553042077447096a6811f4614cb4988700da2d540448085010f1aac5f5408580da07747f24083a30a01b45aa833f051e001c0419969010e58cc90a9287011e56e4042408fa30a01b45aa821d1f9a02260dd9254810f209481a4085851e58cc90a8fe5037a2eba041c28f022207ca040d6c12a49009e04080271cc60ea487a402786fe009c7324081a1de39841dd90ec80fb0b1c301407580121e7c419857f003901b6004879f00da15fcc814073856a4614c43988303ee407c038c2a524ad01b600491850f3e00e400e944f00da1d3c4ab877d0af601c4c379255310e018413f8e151ca607dc1e99137310501c600e918500720d54a278c2b0a7600fa036c009289e007401c918511d201b41f0925500c2395420084030cc24422036c039289e00748c2835532b5015615a875b028e0b4a01fce51205e0884848400fa30a005c004800f2f5200fc025c039336d00fea27801d0072003c41f8e0e8047313c0a68600801f0024163800f0eee0b62007c2c70072007491f80090072007441f82c713ba461400b876d00aa003c363974f007e5c2401483bd0231003e00482c7230a005c3b68055003a00e43b994bb001e20fc025806d0046462c099406d8f864e92025c9dd007f0bf4061402380121e6c1639185002e1db402a877300720074011803f0b960f24b41951b0f921f0c043403f897a04cc8ad93a50f8614ba011c0092e16451c25e4013801215dc35f952e801b00242d58799320a00a42e785c90ba20be43c180230ef21cbc3a789c103ba00fc00993d7178e59b4c15806d009601c42eb96b318ba350c5c7841d001901c68018fd90e1a4012025c009320a07746a4804b154101b63c18c551a46349ca998d1f171232ec68d873d0d260a9c1c94047856a00cc815402380121e64c8180230886011a02dc009320a00ca025c5450bae3ffa023c009320a17442e481dd00461e642cf85cf005213dc01f82b5008e56849eb993501e60964025404780121db43cc80230b3e00a4023829d326a032cb3c40478012173c17c8b750ba2008c27b803f013e641415a876d0b9207743cc859f0052619416b810f022e2704b3c90dd01963e740f881b5065a24f492a828105a5008e004879900461df4014875330421d3cc8285d10b9207742e7944f2de6243411c942b008d012e0049905056a011e004990503ba190a01fc4ff001214043cd93b3104651ecc8295b7285609c2016c1dd3056415a009c00913de12f2007c00932060b5c3b68738801300240148013001e38dcad38bf3293a005c16c400f8012004cad3824d001e08fc15a80ff062a00b4c83402580f601b2011c029002d004e0048115004a008c01f800f0026024c007826b04be0abc39e82db046a1e5441e8293001e06e411e8368807f003c0744025804601f400782af0e7a08fc15a8093018a) (q (ReplayFast.packedGroup 6 0xec0fc406b80d600220d0c03b0cc1067661d8008833700ec928419980765de20cac03b04e9017e02f8008832700ec41f41918076286a0c7c03b08cd063601d8596830f00ecbb741858076147a0bec03b0e3d008601d802082f300ec7ce417780762d520bac03b30c505ce01d8b4082df00ec573416b80760a7a0b4c03b11c1059e01d996882cb00ec96b415b8076621a0acc03b3111055e01d925482ab00ecc414153807661ba0a7d763001105368d38008829760b40044149807660aa0a3c03b14050516c04800882875ea4004414180765b3a09fc03b28e504ceb858008825f5afc004412b80764e92094cf950011049601d92d4823b4a240044119a39a0022086c57f001104262bb8008820f1de400441058ee6002207fc79f001103e63b7800881eb1db400440f38ed20022076c753001103ae3a8800881d31d3c00440e58afa0022071c03b1885037e01d8bf881b700ec62a40d78076313a06ac03b06a9034e01d81dc81a300ec52040cf80762922066c03b1485031601d8c62817f1aec00440bd8d7e002205dc03b175902e601d82b4816f1ddc00440b580762d72059c03b16c502c601d8a0e815b00ec5af40ab80762eba054c03b18d1029e01d8c60814b00ec63240a18076317204bc775001102562bd80088127473c0f04033807600ca048c03b0f99023e00497a9068d014e01d8052811700ec9a782b4811300ec07681b0810f00ec98d40858076010441f407d807601041aa96cf00f9018e03193e1031900e61c2829719f1002e08a800b0109009606580bb019a127c01c400b85f2005403c8501010610dc17c8015011601e4280808301323c3401291f10015009601d8088801700ec00482f9002a01e42808083004a021cc1584352352002a043c00901060be400a80790a0200a4043879f08a210d4002871720023fec795850914fd021e01d82f9002a01e42808083076a02640129133010e5fec82b942b03d209a2043c00905f200043b99498810b002401480870109022e0048029010f27bc03a40858076045400a82f9005201e428080830082021421e844d242a47dc4129227305664fc30980fd107e4eba042c03b008201e4014982105f200542808099273a00cc15a8085010e0724044c39d03b9021e51081f7152d02168148ec51e62384cae681391419020e014807480f30024014857d00eb005c0004073807601d4b14883f05f901c6038896f19763dac60340718106349a00ec03b00123524000801d289e003c02b894116aa2a3c1ab8061005239a467c877700db0e1473240438dd601e2011c03b001201045e58c4f008633e40de80230a0607745388343023e3dac6088001107e244c78e8f2704323c6a021c03b001201045e580230a06313c19d8001002e29c4b5f81b9023e010c03682e3104220dc9118d0a80db00ec0048001002e5afc021899f067e61bca8d883f12263c7496b819d128d01a600486fd0f3e000400b857f0fb5014e96b92468047008c2da85b300b2339a011c0531a0200246738035003a002401d8ce7006a313c19d944f001e015cc378d0b05560d5c91188390f5a008c0c981a90dea189ccc787152cfe414472086eb00d207fc0308a6a804700ec01181dd336e3f3a029c03b189e342c0298cf919ce29c402c8783003d01a6004806d061e1e7c5a19137176d0166004803b0aea1d443cf82f7052a0c14cbe40539a1600ec3748c4f06761aac609404f84fe56d2022cba7023e305201fce7b1cee16346f6403b80a6002201ccbc10021001e004821128de1cccab54001a5f600240038039000201148c2835506ba641452d8bb103aa5f64c1081a11a4611145f38a9d023e085c0344007808a00fc1088009000e00ec3398c2b009e53acc82950c807f002401c803b0d7e01149fd804f000d00e601c804525aa015ca27803b007d00060008057289e011432a8211007630aa000c0090002296c03980090caa00040449689008a0844003803b08565f52000c0090caa011401d8059010e6414000870b1f3a12b42558a4480030024043990500b2011432a8211000e00ec0368085147a01c40ef84a90be65c1c86490c321824a6c0c38fdd0506196424990bd0002431c2188e5080e3002432a8059010e021451e9905008a00ec03893c329e23e7c86090c50b1a0c94195872f1d5501c602c8087010a011432a8211000e00ec045865900e2430c7ae8507218901c600480450422001c1418a3d320a01b47ce835b080a4a6c0c381a703420e6c192836100e2438487390df1fc610c42498001113901c6047807081173d9c874850721c902160049905008a19541088007007601b4bea94f103be0212043c0450caa084404580870121022e02c80450caa00ec045870b019612b425581312fb64312045c0450caa1c2c06580d71f39016632a8059011301145e34059808a1954108803b00da0164c9f81ab0112022c4fc90c88117001c32c808b012310fc0f2408b807601b428a842f218d022600480450caa0844003803b00da64140ef90c92faa196421590c680b3011432a8211000e01b402c80871a3602240458659012210ac87340918bf210ac871408ba1ca17e4874408980126414022803b011643240448fe681170024c8280450caa084400386590856011401d90c71fca02260d0835a810f19541794059808a195410880070076) (ReplayFast.packedGroup 6 0x76cad0801509ae13642eb83c305a6349c15580da8017005c001802902ea175c00540178106000c06a80293042005c0ab808301aa000c01480e53042005c0ba8545006e3ffa00bc017004e04d201bcf77038204540db401781ca17dc01484e721f63fac0138e6701b2001421a90f1304200dc0238062800b00340158107002e1cbc0028500804f0394006802b088610dcb688106802f04b487e4003805201d40018177002e02540158029004e041c3979821130a001421b871702ad009e001802902ea00ac08c81770b92005c04a81e900b60f5c2218015013601dc064819b02d9005e0018177012a172401481750056001c0f280170a021cbc26b8107089a04540b28053313a05b2001c02900ea03940068029004e00ac08c8d23013203542738003086a10ac22183d71a36005426b982109760f0c032861702d61834070811500aa059402981cd178e440416581a510e2211c7b68139069238ac01f988f1cd50196013802914fd000e072800d005600a427381070e5e1404c108017000a10dc06390fd1ee639a47f681a501b2062c43880630fae000a013c0d50052009c0419821008f02640728029008e10aca0b875a808f0394006802b020e1cbc2808421000a0b5487c402781aa00a42e48095008e07a402d8027000a019421a807480cb025401490f930420b52013c0950b92035402381e900b600ac01493b330421cbc00a810700ee03240928065004e110c0b64065812a00ac08c8027a89e009a02dc095005600a4c2281c509ae4eca023c095000e18340f280470eb500be4e0800a8057020c0828097005600bc223811700c900be01480ff01060264a0b80dd078e0ed401780d1021e13e439c86311aee460cc2f402f808200bc0878083078e037427c8097020a04541da80170052608401580ff012602e402d80b5028e027a017c0b101060ed41e38115013203743cb810f09f200ba058c02b010604143cb8097024e111a04fc2bf1fa500ae04b802b008f12740ee402b8106026407f83f330be020c1f983ef000e0264ad38041020a03fc06e8029032602e431781a900560b2439c80151382176427c8115013e011c147808502c205bc18480b104463f447ea8eb9130e3f2a058c9c120063b04058416f8172024412a81b0808f02e40038613012205bc02381b08353020c3cc80970ab1064e04183ef01321e5c08a913300362e5a0c0d8a91c2505ce838933306a505c603083851cd202dc73240f3828203ca077c0ef01f2522cbd989c323c2083c016406d80c201b20b1d03f2f6e4d5c12181af0e6a5bb2033c15702a615440bb4017a42a019a000c0170001053e0b18000828b05c400041038fc2000207cc1bd000103d6a73800080bf017c00040f3a74e0002077c0f90001039e07a800081bb03cc00040d185ae000205bc0b70001025e04b800080cf020c04c800d086a019c00080f301da03bc003811502ca1e749898b1480cf05140d340578082015a02ecedd1441001e00380bd010600040778007017a459405b80e900ce01740208a3300e9019e00380bd01a21274ac1819d0002001ca0180bd00ce02fc05b803301ba0104007805703c2428c1d48e4081bb00cc0008007017a019ca0180d10cce02fc05b80e9008201d400780570206058c7218f532156427409c815681a3000400380bd22ca02dc07480d1008228ca068c007017a01d205ac8e70c2a198c8bf40078002001c30c81cb012e63fc0d340b18302332a01ec2ff2931001e074810701fe034c0038021034d001e00380e9020e03fc0ef40199b42368caff4007800e035c074810701fe053c0f781c727da010400c80a901d2041c07f81e3027e034c15280b101a2154401e815b214502c615280ad83ee1aac8154019838e4fb40f1813f01a602c405a80ad0aa21aac01e815521f9001e074810701fe053c2da81b3000e2e0c19c9235106a3404685904903ee1aaca0f400781d2041c00380ff01a607bc0e393ed0082078c2da81b300320ce406e403d832600f41e040dd83c604fc06981731442064c1e08551007b039c01e401981d2041c0a7801903521cfc01980dd2bfd06a60eb8551173a1ba438781a9216d006639f82a306d220d406e888b2bba1bb400c414f8f2e053a00cc019132a355206ec7831b46367c2a880dd02ad07be074810701fe01040f180d30b6a06cc67c873f03de07c45ec8b8f0546352437695ff0cf21e0c06e8c1c83e30ce45c741ef81d2041c07f80a0832b03a422381ef01d2041c63a88d70f2e053c147820b003618c41ed84710dc5001e02080e9020e03fcac1884f09421274003868882031bb40dc89230201051e06d8195028e2b520f7c6890e0e1f1a0f5c19b035d07a607f861c83cb00a47eb41e38282021a011c023162d07660ec8bbe820b0414000401781d6005a0f0c15304fe056a0efc11501a507760068029080a4a6c26b8500813b07042a880d6808f07dc023403b8076027202ac03b00a9011e01d8046805b00ec01641db807650aa0ecc03b2add0026167800883ab0e2c00441d386b200220e8c03b03dd073e01d9434839700ec9414171807605c20e3c03b2ab907163e8800883871b3400441bf8b3e00220dec399001106ee01d860a836f00ec39541b580760e3a0d8c03b06e106be01d93da806b00d400441ab80761a5a0d4c03b0729069e01d96668347))) (q (ReplayFast.packedGroup 6 0x4ccc9318009038609bc2da8a690dce52840674007801a010401381eb000e055c014d34b050e0492003c027005201040f581cf0336003441298f10fd603a4003800920ae0244088810b15ea5132014c0b9236e270c412872d01f200b2013d2131c1d008e020925c802f000c06b82ab1a15005600180228027000c06b853f01b5003600b8029001a00540098041001e0b1c0428ced004e050c08680691a3e35445f0869f0061009e00a8085002e00340138d43006a029a013c6fd1386052401340358026003400a8029002e021401a869f0082070415581ab010a034c7ed8825005900d60528d471aa2070437e89c3004f034c0939056802f000c01480150026003437480270bee16d4020800f058e021401a80a51a0e005c03781a30332034c0898cd4806b005404280270bee004c00680350222013401f8017034645b4707403f8006035c13380e2806b01042fb86ab0292034c7e48017005707fc055402780261aac0148015001a010404280270286351c5ec80a103fe0aac82c98a302c5009e02082c719da021400786ab005604340ce803501b60aac0138243032100d600186ab00622f9c5e58bbf0a7e4d42018c003023e3de47a3853f122100ae6a38bd917a2346a014c00d002a0104163817c802f0704343882520ad0056009800d0082005c000944f002a075400180d500c20d5c734814f03c239d200ac003002e000407c85b5002a513c02080d5002600341ab80611d0639a40a98159009e03bc0ad40178082004c006801702860024034819d0052000c0a180d5005600c439f853f01b6023c0ba8cb51b5a2f4c60a87b30a2500c6001814b004500ae00186ab0d3e011c29f8cfa8053005c006819d028601a4086800900820354009802921fa60841d1990f008d00a6001815302b2056c9a881d8802f000c02080d50026003400b80d70e7e02842a880ab01be1e141608035005200c4074802b01b6132c9dc811f0e9a218c40e886f0f4e0b84ad5850e80630034020832700060034020801701ae02842a880ab0026035401a802902b207fc0188e0f20fe068c0a2923a8063482c0e6907f00d604240188f46806b01040558035014a1a7c0ff907102e6482c0e640358082001c0ea80a70d5600ac9099821018d00ae0018041021204741fa8797024e1a34bbe8205032900a602086ab0d3e056c8f18158802f01040098017183a05dc199802917b2346c1558bfa805300d4010c00319f21cfc2da804117b253bca674017800616d400981c1002e4eb401080351822340419980a2804301040018ce718223dac5e54017838201040098551002e00849dc886d107a1f9431480450279005e01a8109023a1e6400185510e7e07042da804101aa004c006802918461aac6d790fd2002007c00b816680530aac06a8785066657fc051870f02b643f2010c0030aa21cfc0e085b50082004c5e98c150556528c3c283330dd201c43518d1e802f4c8409f80212b1e130a00ac0030a6e00e407f81068027004c02080852426383c0d0819b01e20642009c04101aa004400a88250336004c054800d002e00960c380198296014a00bc0410022035400c8017028604340988616803338047f682251f6d005e0e08d488027010400880d50002513c07c804b06a5003601980b9001a0104012800f002604340a180268027006405c800d004a277404280d10082004c7ed81690222042c00b80e91aca0bf443e868b0736030a012c0410032009200bc019017200340208029010a651c00b40298006004c7ed90591c1e1104a2781c1013a00fc05d4013800e071c90a8b14801b0064a8f8d550032003402080b9070e1a6401282c7010a33b4014802b0176031408f801301b500ae00185b5017235240e08b9d1ab60c740038d88801b050c00c951f00ea00241d1805100190066a8f802b008202e400c8143021a04bc01980270746011c028c11f021a02e402098211e62014422681c880a348541128dcc808f1a7c0474027a16e60847ad813702723f6c90a8e4c8033547c00c8026807f42dc08481452cf6036a013c0b90166029c01980ac803302e4015951f0066000c00c8d010e7a00fa00cc0030b6a010439f803f1a862e545f0855103821bb419c80270032042468f403f800616d402086e90d56369400f80d1205607dc5a28b8f1572528c0e08b510d0e00de0bd81988063047c06d402b800601d40a18039005500be15281548057513c05c8033001500a679e8f5b04323cc2013c11f099614fc4d88da3028a360a012c0d5002f004405c8015a4260d4a008d6ff015100360a18d26801701841ab81d2800b03ac4b080fc80070014006814d000200340058005029a000c0948072801b00a403a800b01ca003428083b50056001408380ed1e1a004400180150182032c0bc83a702ba0014072802b020e03b40bc951b0005005600a80e500560014083873101da026400195a10255005600580e5001a14041da802b000a041c0768f0d0132000c03d80fb002e00c2008c00b000a000c01582f9002a0144008808301ca0264083898101da009400bc4c302820f3200ac025000600a416388e4801700ac002872f00f2041a002c005086a020a002c0b7001a000c04289dd05fa570a001c041000617dc0ef8003000a00a42fb802e800b020c072800d0132000c2fb80d50052005c005800507ae) (q (ReplayFast.packedGroup 6 0x17dc020800f003202140018e41004600ea00cc001001e14dc03d8025153a00940188019004a009c00d8041007628ac16f8e26804b007400d80090bee01040078095319e034c011800302f6546a011c01d003200aa00ec001003600242fb8041001e14dc03d99470282021c00e8095319d0076000800f0a6e01ec0209947067e00e200dc04103d6003c02080090bee006c014800280370004007853700f601049998019001217dc0d18f230071006600485f70082003c99280232a36509c0018019011238042fc8e67035a483a00cc0090bee01040078023264a546c0018e410002006401180090bee010400793252a36000c29b807b000e039c69e8031019a0aac54c4019804600242fb8041001e4c94a8d8003284e154404a8e010112005c720400980020104007853700f6006c0758019003a4c94011951b02ee34f471584410012390415580a080130104004401d801e00645478041003a07ac0d18f2301a200ca00ec01d001e14dc00c8a8f0082009406a800f0a6e00645478041003a00940bb802a804b021403480d304b1007600c81a70082003c00c8a8f003a00b4068802503d63c8c019c08b02ed0096000800f0a6e01ec00d8019151e007401680410066096409b8085328e05dc700401dab420066000801b00aa1a44020800f0a6e01ec00e8019004a00f425a8033264a008c016951b0192032c2f2870b03d24cdc21a842b05ee01447008e411bd239847338aa91cc500ce0008041001e14dc02a869101d601ec12c8085328e5ff46e884c90066018a01ec01b003a009400c803d0002003c29b807d00f637446e6804303cd00f60cf802d8082483a012c001033601040f580b900320154348800f0a6e01ec25a8025005a00f4028920f1ba101460208063099a00ca01ec19b008207ac0ae951a8067002c020815902b61e240ec402d829602e2012c03500b10066000800b01d601040078537023604dc012833f005a02e400c84b501a201dc9a780328033006405c402d801e009401e833f005a546c07d817b00fe0162016c00b00020154020815b00a200b40aa81f7030101460ce82bc8087002c02081fb010a083c0ac815b00ca08ac0bf989f02a900f6000800b026e046c07580410a6e12d4c6780d1010a01dc019c06302b607641d58652804b000400781370236010429b807b004a00acca3807d319d00ae000802500560104007853700f6185c70b82151c56083c032817f313e00ca012c041001e14dc05c81eb0336009430b402b8082003c29b8e4101e6072200ec0010036140c020800f0a6e01ec0c488710fae007404282c719da009c0158039953a00c602081511c5607ac01d8e2680570004005807300aa1a44281800f0a6e01ec54b8197153a04840918621058603dc0ff874b1ac622bc405803b0459009e0008041001e14dc03d876b1b91007600080eb0082003c29b807b01aa055c00e8dd11a7a1dac715401d800201040ab80d500aa140c0078537023624046f483ad0bca0c140af810b0681006e02f8006801f003c05b8006801f000403d800f3146009a007c001003a38bc00d8e79001e01ec742865f0149009e475801d8002003c020807b283a4ccc107981f1c76392470e81ed04a21824059401b8002002c007804100f600740429333041e040cca38e4900360154732805b005a39c404186ff0fa50076000800f00f60294717800f008200aa007c00100f6003c7328041328e07ac475400f867e003c02082c7010a33b47178dd705be004415580291c9100460208bea801f0104000800b000e1a446b3807b0022056c0ac80630556392405c93331c5e07fc5d3833300ea225c2d581d90146174c04781488017060c000c041289e003c0338007003a018c0ab8385000202fc01c82ab001602e4c5180268003000401840398082003c00e815700c2018c1c28007016e513c05f81592f9600ac7174001a89e001c020800f003a055c031838500c21a4400080bf0122024c01e401d8072033c0078039146e019c1558333244620e43d6804314c6019c00380570d8e003c01c8a370666014439f8785008201c40dd85bd27d601b400e819d144101b602885bd00ce003c01c8a370666488c41d888906c625a202bc06700a2001c34880bf00ae1ba404b4057801e00e451b833300ce001c348834c80a3014401cc057289e019c00380b700c201b4732805300720aac72080b9033a06d204bc057001e513c020815b02e22a5a033c04500ae003ca278041000e004405b806d154100f673a80b71ce100d601a803c8007000c03340958006027201cc0030071024e001814e8123000c0f0408f806a305a041c00303a101ee01a81be80f3000c2da405f8006017a03bc0032d2901d601a949880e7000c5344071806a5362037c0032b1101ae001990080d300d4c7f406580066392031c00302a5017601a986a80b7000c8fc4055806a0472029c00301ad01460018a70809f000c5c1404d8006341a025c0031795011e0018d00808b000c685403f8006304201ac105000d00c63638006805f06e411d402d805e0042013c1052936039c31398fb26fe11e407a400d858e058c9a68299030900260cd920e800f00340208007010a0a3c0ab80d50012009c905826900b9009e0208007001a02140ab80d506a600260018041010a00340ab8a37051e0a6c0d0819b0172) (ReplayFast.packedGroup 5 0x12130002000c05e800680070024001800b000a2cd454b804117c2029c0038d55016e0aac0468c23058e06ac67680b9006e0722002c00b00822f840ff8a97008e029c6aa82ab011a308c042800d172a02e46ca81008007000c05480031542000c0048005008201941078beb001e1a6431081ff1676000400a81b90476349c00885511a9212d400c80588023001c05b801533423f1466c819d01a5003e0088ee51739000e00280090082000c3748007016e003c15580130172005c00d8ac7193a2d1200dc017002a1cf40208ee5011a2ae400e8b510b7a195c09c82c719da360a00bc04114563b9451040138012001400782ab0dd2005439e804100ca083c0098a2b141a07fc04685bd067628dc9a6833f03d636548a5401385561ba400a873d0082004c00d9351000212d400a8017161200bc5df401b800e02dc02080790292034c7e28d8d03fe007c563401380160aac00380b70dd2005439e8041000604ec2a8853f0026005c0698bd9004230740ff82c719da02ba00bc001096a2c2465d833b1272016410388348027005434c86210b760eac1ef863f099a0cec0c78059163d003e00080150d32188402080cf00ca083c00785510026028425a80590092038a007c04101560b9c05981ff000e02dc00a935101c606740a480d31f89001600480410006003c00b80050036014c05582e7016601749a880e28037001c05b86990556006c05c8081003b01045a281ff011a41540428b508037005c34c86210082017400e804b00de2efc1d5850d0035007602e82ab002e1a64310808d003701040d5814b006a00fc60383af1839005e02080cf145600ec772808d144206ac51b4005808204ec00b85510a7e00145e98d1b00263b942e680751711005e0208053002e012caea808d009e06ac01f4005801601042a8800501420084aea8c1d03562e3a002c007016e1a6431080410b9a04cc00283df0036038c05586ff05ce02ca00dd5d500d2052c5bb40058082132426683050009003e0048041001e02a40228beb15423b942a88b9d0296352200cc04919b1003e55080a900121a64310800f000201146a499a1096a3362007c6990c420704aea8045173a0174cd08cd88013000c6ad800b014a354437482ab0d56003c1cb800b1aa21aac004804d2ba601a466a400f8016354400480a5153a010409d800f06720ccc5cc81ab1851003e35582ab0dd222b2004c00b0002013439f80a51aa22a740208be7031a2cdc2de81b90476348c02a86911ab61ba400f911b08c61e0c391883518520164432941f001a351c27581f700d5000e00e801b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39418 : (runProg 6 (evenMask 217) (s39418,get4 s39418 0) p39418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [30, 33] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h82 h84 h90 h94 h104 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z7484,(R u1 Z4 1)⟩,⟨Z943,(R Z4741 u76 76),Z943,Z943⟩,⟨Z1815,Z5534,Z1815,Z1815⟩,⟨Z2481,Z6784,Z2481,Z2481⟩⟩,⟨⟨Z247,Z3756,Z7630,Z247⟩,⟨(R u7 Z1146 7),(R Z4876 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1961 104),(R (R Z5671 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2658,Z6878,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4037 u76 76) u120 120),Z7795,(R u65 Z424 65)⟩,⟨Z1388,Z5005,Z1388,Z1388⟩,⟨(R Z2183 u122 122),(R (R Z5778 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2825,Z7025,Z2825,Z2825⟩⟩,⟨⟨(R u74 Z691 74),Z4518,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R Z1654 u94 94),Z5275,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2290 u76 76),Z6095,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3123 u122 122),Z7298,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7513 u82 82),(R u65 Z25 65)⟩,⟨(R u20 Z982 20),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 Z1845 104),Z5575,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2509 57),(R Z6804 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z298,Z3824,Z7699,Z298⟩,⟨(R u20 Z1189 20),(R (R (R (R Z4902 u63 63) u76 76) u120 120) u127 127),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5707 u63 63) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2674,Z6920,Z2674,Z2674⟩⟩,⟨⟨Z515,(R Z4112 u120 120),Z515,Z515⟩,⟨Z1472,Z5030,Z1472,Z1472⟩,⟨Z2226,Z5809,Z2226,Z2226⟩,⟨(R u57 Z2942 57),(R Z7192 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4594,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),Z5418,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2342 u125 125),Z6517,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3303 126),(R Z7354 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3632,(R Z7550 u82 82),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u117 Z1056 117),(R Z4832 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z1862 104),Z5606,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2582,Z6830,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z326 71),Z3862,(R Z7735 u28 28),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z4958,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z5729 u120 120),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z2706,Z6944,Z2706,Z2706⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4326,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1554,Z5209,Z1554,Z1554⟩,⟨Z2247,Z5841,Z2247,Z2247⟩,⟨Z3018,Z7220,Z3018,Z3018⟩⟩,⟨⟨Z777,Z4654,Z777,Z777⟩,⟨Z1750,Z5464,Z1750,Z1750⟩,⟨(R u126 Z2377 126),Z6727,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3679,(R Z7590 u28 28),(R u20 Z161 20)⟩,⟨Z1102,(R Z4857 u76 76),Z1102,Z1102⟩,⟨Z1924,(R (R Z5642 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2635,Z6848,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z362 71),(R Z3992 u76 76),(R Z7763 u28 28),(R u71 Z362 71)⟩,⟨Z1360,Z4981,Z1360,Z1360⟩,⟨(R u121 Z2126 121),Z5756,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6978,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z650,(R (R Z4418 u63 63) u127 127),Z650,Z650⟩,⟨Z1614,Z5245,Z1614,Z1614⟩,⟨Z2263,Z5971,Z2263,Z2263⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7253 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4706 u63 63) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1773,(R (R Z5498 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2429,Z6766,Z2429,Z2429⟩,⟨Z3430,(R Z7449 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3509,(R Z7489 u82 82),(R u1 Z12 1)⟩,⟨Z961,(R Z4746 u76 76),Z961,Z961⟩,⟨Z1820,Z5543,Z1820,Z1820⟩,⟨Z2487,Z6789,Z2487,Z2487⟩⟩,⟨⟨Z269,Z3762,Z7641,Z269⟩,⟨(R u71 Z1161 71),(R Z4884 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z1966 104),(R (R Z5686 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2662,Z6883,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4047 u63 63) u76 76) u127 127),Z7812,(R u65 Z431 65)⟩,⟨Z1392,(R (R Z5011 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2198,(R Z5786 u120 120),Z2198,Z2198⟩,⟨(R u117 Z2864 117),Z7173,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z707 7),Z4532,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z5284 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2294 u76 76),Z6307,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 Z3182 62),(R Z7308 u82 82),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R Z7518 u82 82),(R u65 Z30 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4811 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u104 Z1849 104),(R (R Z5580 u63 63) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2541 121),(R Z6808 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3829,Z7705,(R u7 Z309 7)⟩,⟨(R u20 Z1199 20),Z4925,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2021 71),Z5711,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2678,Z6924,Z2678,Z2678⟩⟩,⟨⟨Z538,Z4206,Z538,Z538⟩,⟨Z1490,Z5036,Z1490,Z1490⟩,⟨Z2233,(R (R Z5816 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z7199,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4614,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5431,Z1726,Z1726⟩,⟨(R Z2347 u125 125),(R Z6535 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3328,Z7366,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3644,Z7567,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u117 Z1064 117),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨Z2598,Z6835,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z330 71),Z3868,(R Z7740 u28 28),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4966,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6953 u82 82),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z621,Z4334,Z621,Z621⟩,⟨Z1580,Z5224,Z1580,Z1580⟩,⟨Z2251,(R (R (R Z5851 u63 63) u120 120) u127 127),Z2251,Z2251⟩,⟨(R u57 Z3032 57),Z7227,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z784,Z4676,Z784,Z784⟩,⟨Z1754,Z5471,Z1754,Z1754⟩,⟨(R u126 Z2386 126),Z6751,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,Z7421,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3712,(R Z7595 u28 28),(R Z190 u84 84)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z4862 u76 76),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z1945 u40 40),(R (R (R Z5651 u63 63) u120 120) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2643,Z6854,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z366 71),(R Z4008 u76 76),(R Z7767 u28 28),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R Z4988 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2157,Z5762,Z2157,Z2157⟩,⟨(R u62 Z2783 62),Z6986,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z655,Z4434,Z655,Z655⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5257 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2267,Z6035,Z2267,Z2267⟩,⟨Z3104,Z7257,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4727 u63 63) u120 120) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z5506 u120 120),Z1791,Z1791⟩,⟨Z2440,Z6770,Z2440,Z2440⟩,⟨Z3443,Z7457,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R Z7494 u82 82),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R Z4772 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1827,(R (R Z5550 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u104 Z2491 104),(R Z6794 u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z289,Z3776,(R Z7688 u28 28),Z289⟩,⟨(R u71 Z1169 71),(R Z4889 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R Z5695 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2666,Z6905,Z2666,Z2666⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4062,Z7828,(R u90 (R u74 Z483 74) 90)⟩,⟨Z1427,Z5015,Z1427,Z1427⟩,⟨Z2217,Z5794,Z2217,Z2217⟩,⟨(R (R Z2899 u40 40) u64 64),Z7179,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4556,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z5300 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2318,(R Z6359 u82 82),Z2318,Z2318⟩,⟨(R u62 Z3192 62),(R Z7322 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R Z7524 u28 28) u82 82),(R u65 Z34 65)⟩,⟨Z1023,(R Z4819 u76 76),Z1023,Z1023⟩,⟨Z1854,Z5588,Z1854,Z1854⟩,⟨(R u121 Z2548 121),Z6815,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3835,Z7715,(R u7 Z317 7)⟩,⟨Z1222,Z4930,Z1222,Z1222⟩,⟨(R u104 Z2058 104),(R (R Z5716 u63 63) u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u20 Z2682 20),Z6929,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R Z544 u76 76),Z4218,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5044 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2239,(R Z5825 u120 120),Z2239,Z2239⟩,⟨(R u121 Z2957 121),(R Z7204 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z754,Z4624,Z754,Z754⟩,⟨Z1735,Z5448,Z1735,Z1735⟩,⟨(R u62 Z2356 62),Z6714,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3339,(R Z7399 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3658,Z7579,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z4842 u76 76),Z1077,Z1077⟩,⟨(R Z1897 u53 53),(R Z5622 u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6839 u28 28),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩⟩,⟨⟨Z334,Z3876,(R Z7745 u28 28),Z334⟩,⟨(R u121 Z1277 121),Z4971,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R (R Z5742 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2749 117),(R Z6961 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z632,Z4343,Z632,Z632⟩,⟨Z1591,(R (R Z5234 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2255,(R (R Z5856 u63 63) u127 127),Z2255,Z2255⟩,⟨(R u121 Z3047 121),Z7239,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z798,Z4688,Z798,Z798⟩,⟨Z1758,Z5479,Z1758,Z1758⟩,⟨(R u126 Z2393 126),Z6755,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,Z7436,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3725,Z7603,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u104 Z1951 104),Z5661,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2647,Z6859,Z2647,Z2647⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4018 u76 76),Z7773,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1372,Z4992,Z1372,Z1372⟩,⟨(R Z2162 u10 10),Z5768,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 Z2790 62),(R Z6997 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z673 u10 10),Z4471,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1640,Z5262,Z1640,Z1640⟩,⟨Z2271,Z6059,Z2271,Z2271⟩,⟨Z3114,Z7262,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4731 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1796,Z5510,Z1796,Z1796⟩,⟨(R Z2451 u127 127),Z6775,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3452,Z7464,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R Z7503 u82 82),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),(R Z4777 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1834,(R (R Z5565 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u104 Z2498 104),(R Z6799 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z294,Z3783,(R Z7694 u28 28),Z294⟩,⟨(R u71 Z1175 71),(R (R Z4895 u76 76) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z5700,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u20 Z2670 20),Z6914,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4086,Z7851,(R (R u74 Z488 74) u76 76)⟩,⟨Z1458,Z5021,Z1458,Z1458⟩,⟨Z2222,Z5800,Z2222,Z2222⟩,⟨(R u57 Z2938 57),Z7186,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4582,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R (R Z5306 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2332,(R Z6493 u28 28),Z2332,Z2332⟩,⟨(R u126 Z3202 126),Z7344,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7535 u82 82),(R u1 Z41 1)⟩,⟨(R Z1048 u53 53),(R Z4826 u76 76),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1858,(R (R Z5597 u63 63) u127 127),Z1858,Z1858⟩,⟨Z2570,Z6822,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z321 71),Z3858,Z7730,(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),(R (R Z4936 u63 63) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u104 Z2071 104),Z5723,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u20 Z2686 20),Z6935,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z555,Z4246,Z555,Z555⟩,⟨(R u62 Z1515 62),(R Z5054 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2243,(R (R (R Z5836 u63 63) u120 120) u127 127),Z2243,Z2243⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7212 u82 82),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z770,(R (R Z4646 u63 63) u127 127),Z770,Z770⟩,⟨Z1743,Z5456,Z1743,Z1743⟩,⟨(R u62 Z2364 62),Z6719,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3353,(R Z7405 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,Z7586,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R (R Z4848 u63 63) u76 76) u127 127),Z1088,Z1088⟩,⟨(R u117 Z1905 117),Z5632,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2620,(R Z6844 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z339 7),Z3881,(R Z7751 u28 28),(R u7 Z339 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z4977,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),(R (R (R Z5751 u63 63) u120 120) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2761 117),Z6971,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z644,Z4362,Z644,Z644⟩,⟨(R Z1603 u127 127),Z5238,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2259,(R Z5866 u120 120),Z2259,Z2259⟩,⟨(R u121 Z3060 121),Z7245,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4692 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1762,(R (R Z5493 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2423,Z6761,Z2423,Z2423⟩,⟨Z3424,Z7441,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,Z7615,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4871 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,Z5665,Z1955,Z1955⟩,⟨Z2652,Z6865,Z2652,Z2652⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4025 u76 76),Z7780,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1376,(R (R Z5001 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u74 Z2171 74),(R (R Z5773 u63 63) u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7016,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z4510 u63 63) u127 127),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1650,Z5268,Z1650,Z1650⟩,⟨Z2279,Z6077,Z2279,Z2279⟩,⟨(R Z3118 u122 122),Z7288,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z889 u26 26),(R Z4737 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1805,(R (R Z5520 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2461,Z6780,Z2461,Z2461⟩,⟨Z3469,Z7471,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,Z7486,(R u1 Z5 1)⟩,⟨Z954,(R Z4742 u76 76),Z954,Z954⟩,⟨Z1816,Z5535,Z1816,Z1816⟩,⟨(R u104 Z2482 104),Z6785,(R u104 Z2482 104),(R u104 Z2482 104)⟩⟩,⟨⟨Z262,Z3758,Z7631,Z262⟩,⟨(R u7 Z1148 7),(R Z4881 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1962 104),Z5673,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2659,Z6879,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4038 u76 76) u120 120),Z7799,(R u65 Z427 65)⟩,⟨Z1389,Z5006,Z1389,Z1389⟩,⟨Z2189,(R Z5780 u120 120),Z2189,Z2189⟩,⟨(R (R Z2849 u53 53) u63 63),Z7026,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u74 Z696 74),Z4523,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R Z1655 u94 94),(R (R Z5276 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2291 u76 76),Z6191,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7300,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7514 u82 82),(R u65 Z27 65)⟩,⟨(R u20 Z983 20),(R Z4800 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1846,(R (R Z5576 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u57 Z2516 57),(R Z6805 u82 82),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3825,Z7701,(R u7 Z302 7)⟩,⟨(R u20 Z1193 20),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2016 71),Z5708,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u20 Z2675 20),Z6921,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z518,(R (R Z4118 u63 63) u127 127),Z518,Z518⟩,⟨Z1484,(R Z5033 u120 120),Z1484,Z1484⟩,⟨Z2228,(R (R Z5810 u63 63) u127 127),Z2228,Z2228⟩,⟨(R u57 Z2943 57),Z7193,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4598,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,Z5421,Z1706,Z1706⟩,⟨(R Z2344 u125 125),Z6519,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3306 126),(R Z7356 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7561 u82 82),(R u65 Z65 65)⟩,⟨(R u117 Z1058 117),(R Z4833 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z1863 104),(R (R Z5607 u63 63) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2585,Z6831,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z327 71),Z3863,(R Z7737 u28 28),(R u71 Z327 71)⟩,⟨(R u57 Z1251 57),Z4960,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z5731 u63 63) u127 127),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R Z2713 u120 120),(R Z6947 u82 82),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z599,Z4328,Z599,Z599⟩,⟨Z1564,Z5212,Z1564,Z1564⟩,⟨Z2248,(R (R Z5842 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u57 Z3020 57),Z7223,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z780,(R (R Z4670 u63 63) u127 127),Z780,Z780⟩,⟨Z1751,Z5465,Z1751,Z1751⟩,⟨(R u126 Z2380 126),Z6748,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z163,Z3707,(R Z7591 u28 28),Z163⟩,⟨Z1105,(R (R (R Z4858 u63 63) u76 76) u127 127),Z1105,Z1105⟩,⟨Z1931,(R Z5644 u120 120),Z1931,Z1931⟩,⟨Z2637,Z6849,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z363 71),(R Z3996 u76 76),(R Z7764 u28 28),(R u71 Z363 71)⟩,⟨(R Z1362 u28 28),Z4982,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5758 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6979,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z651,(R (R Z4419 u63 63) u127 127),Z651,Z651⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5246 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2264,Z5979,Z2264,Z2264⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7254 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z811,(R (R Z4707 u63 63) u127 127),Z811,Z811⟩,⟨Z1787,(R Z5500 u120 120),Z1787,Z1787⟩,⟨Z2431,Z6767,Z2431,Z2431⟩,⟨Z3437,(R Z7450 u28 28),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3512,(R Z7490 u82 82),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R (R Z4748 u76 76) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1821,Z5544,Z1821,Z1821⟩,⟨(R u104 Z2488 104),Z6790,(R u104 Z2488 104),(R u104 Z2488 104)⟩⟩,⟨⟨Z270,Z3763,(R Z7650 u28 28),Z270⟩,⟨(R u71 Z1163 71),(R (R Z4886 u76 76) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1975,Z5691,Z1975,Z1975⟩,⟨Z2663,Z6901,Z2663,Z2663⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R (R Z4048 u63 63) u76 76) u127 127),Z7813,(R u90 (R u74 Z472 74) 90)⟩,⟨Z1393,Z5012,Z1393,Z1393⟩,⟨Z2207,(R (R (R Z5787 u63 63) u120 120) u127 127),Z2207,Z2207⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7174 u82 82),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4551 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R Z5291 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2295,Z6313,Z2295,Z2295⟩,⟨(R u62 Z3183 62),(R Z7309 u82 82),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7520 u82 82),(R u65 Z31 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z4812 u63 63) u76 76) u127 127),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u104 Z1850 104),(R Z5584 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2542 121),Z6809,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3830,Z7708,(R u7 Z310 7)⟩,⟨(R u20 Z1200 20),Z4926,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2022 71),Z5712,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u20 Z2679 20),Z6925,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R Z540 u76 76),Z4207,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5039 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2236,Z5817,Z2236,Z2236⟩,⟨(R u57 Z2948 57),Z7200,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4618 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5432,Z1729,Z1729⟩,⟨Z2348,Z6571,Z2348,Z2348⟩,⟨Z3333,Z7385,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R Z7568 u28 28),Z88⟩,⟨(R u117 Z1067 117),(R Z4839 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1873,(R Z5614 u120 120),Z1873,Z1873⟩,⟨(R Z2607 u122 122),Z6836,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3873,(R Z7741 u28 28),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4967,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2086 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6955 u82 82),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z628,Z4338,Z628,Z628⟩,⟨Z1581,Z5225,Z1581,Z1581⟩,⟨Z2252,(R (R Z5852 u63 63) u127 127),Z2252,Z2252⟩,⟨(R u57 Z3033 57),(R Z7228 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z787,(R Z4682 u120 120),Z787,Z787⟩,⟨Z1755,(R (R Z5472 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u126 Z2388 126),Z6752,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z7423,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3713,(R Z7596 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z4863 u76 76),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z1948 u40 40),(R (R Z5652 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2644,Z6855,Z2644,Z2644⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4010 u76 76),(R Z7768 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1366 u28 28),Z4989,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2159 u10 10),(R Z5765 u120 120),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u62 Z2786 62),Z6988,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z656,(R (R Z4466 u63 63) u127 127),Z656,Z656⟩,⟨Z1637,Z5258,Z1637,Z1637⟩,⟨Z2268,Z6041,Z2268,Z2268⟩,⟨Z3105,Z7258,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4728 u63 63) u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1792,(R (R (R Z5507 u63 63) u120 120) u127 127),Z1792,Z1792⟩,⟨(R Z2448 u127 127),Z6771,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3445,Z7458,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R Z7497 u82 82),(R u1 Z18 1)⟩,⟨Z969,(R Z4773 u76 76),Z969,Z969⟩,⟨Z1828,Z5557,Z1828,Z1828⟩,⟨Z2493,(R Z6795 u82 82),Z2493,Z2493⟩⟩,⟨⟨Z290,Z3778,(R Z7689 u28 28),Z290⟩,⟨(R u71 Z1171 71),(R (R Z4891 u76 76) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z5696,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2667,Z6906,Z2667,Z2667⟩⟩,⟨⟨(R u74 Z484 74),Z4064,Z7830,(R u74 Z484 74)⟩,⟨(R u90 Z1433 90),(R Z5018 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2219,(R (R Z5795 u63 63) u127 127),Z2219,Z2219⟩,⟨(R Z2900 u64 64),Z7181,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4560,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5301,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2319,Z6405,Z2319,Z2319⟩,⟨(R u62 Z3193 62),Z7332,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R (R Z7527 u28 28) u82 82),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z4823 u76 76) u120 120),Z1044,Z1044⟩,⟨(R u104 Z1855 104),Z5589,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6816,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3839,Z7716,(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z4931,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 Z2061 104),Z5718,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2683,Z6931,Z2683,Z2683⟩⟩,⟨⟨Z545,Z4228,Z545,Z545⟩,⟨(R u62 Z1504 62),Z5045,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2240,Z5826,Z2240,Z2240⟩,⟨(R u121 Z2961 121),(R (R Z7205 u28 28) u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z758,Z4628,Z758,Z758⟩,⟨Z1739,Z5452,Z1739,Z1739⟩,⟨(R u62 Z2358 62),Z6715,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3341,(R Z7400 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,Z7581,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z4843 u76 76),Z1079,Z1079⟩,⟨(R u117 Z1900 117),Z5623,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z6840 u28 28),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3877,(R Z7746 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),Z4972,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z5745,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2755 117),Z6965,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z635,Z4344,Z635,Z635⟩,⟨Z1600,Z5235,Z1600,Z1600⟩,⟨Z2256,(R Z5860 u120 120),Z2256,Z2256⟩,⟨(R u121 Z3048 121),Z7240,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z799,(R (R Z4689 u63 63) u127 127),Z799,Z799⟩,⟨Z1759,(R (R Z5480 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u126 Z2394 126),Z6757,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z7437,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3727,Z7605,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z4868 u76 76),Z1129,Z1129⟩,⟨(R u104 Z1952 104),(R (R Z5662 u63 63) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2648,Z6860,Z2648,Z2648⟩⟩,⟨⟨Z387,(R Z4020 u76 76),Z7774,Z387⟩,⟨Z1373,Z4994,Z1373,Z1373⟩,⟨Z2164,Z5769,Z2164,Z2164⟩,⟨(R u62 Z2792 62),Z7003,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z675 u10 10),Z4475,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1641,(R Z5265 u120 120),Z1641,Z1641⟩,⟨Z2273,Z6067,Z2273,Z2273⟩,⟨Z3115,Z7263,Z3115,Z3115⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4732 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1797,Z5511,Z1797,Z1797⟩,⟨(R Z2452 u127 127),Z6777,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3454,Z7466,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R Z7508 u82 82),(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R Z4778 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1838,Z5570,Z1838,Z1838⟩,⟨(R u104 Z2500 104),(R Z6800 u82 82),(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨Z295,Z3784,(R Z7695 u28 28),Z295⟩,⟨Z1182,(R Z4896 u76 76),Z1182,Z1182⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5701 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2671,Z6917,Z2671,Z2671⟩⟩,⟨⟨Z493,Z4090,Z7852,Z493⟩,⟨Z1461,Z5022,Z1461,Z1461⟩,⟨Z2223,(R (R Z5801 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u57 Z2939 57),(R Z7188 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4586 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5310 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2334,(R Z6495 u28 28),Z2334,Z2334⟩,⟨(R u126 Z3207 126),Z7346,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R Z7536 u82 82),(R u1 Z42 1)⟩,⟨Z1051,(R Z4828 u76 76),Z1051,Z1051⟩,⟨Z1859,Z5598,Z1859,Z1859⟩,⟨Z2576,Z6825,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z322 71),Z3859,Z7732,(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4953,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u104 Z2074 104),(R (R Z5724 u63 63) u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2694,Z6937,Z2694,Z2694⟩⟩,⟨⟨Z564,(R (R Z4251 u63 63) u127 127),Z564,Z564⟩,⟨(R u62 Z1516 62),(R (R (R Z5055 u63 63) u120 120) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2244,(R (R Z5837 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7213 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z771,(R (R Z4647 u63 63) u127 127),Z771,Z771⟩,⟨Z1744,Z5457,Z1744,Z1744⟩,⟨(R u62 Z2365 62),Z6720,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3355,(R Z7407 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3671,Z7587,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1098,(R Z4849 u76 76),Z1098,Z1098⟩,⟨(R u117 Z1911 117),(R Z5635 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2623,(R Z6845 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z340 7),(R Z3976 u76 76),(R Z7752 u28 28),(R u7 Z340 7)⟩,⟨Z1341,(R (R Z4978 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u121 Z2121 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2764 117),(R Z6972 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z646,(R (R Z4366 u63 63) u127 127),Z646,Z646⟩,⟨(R Z1604 u127 127),Z5240,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2260,(R (R (R Z5867 u63 63) u120 120) u127 127),Z2260,Z2260⟩,⟨(R Z3069 u127 127),Z7246,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4698 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1763,Z5494,Z1763,Z1763⟩,⟨(R Z2426 u63 63),Z6762,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3425,Z7442,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,Z7616,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4873 u76 76) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,Z5666,Z1957,Z1957⟩,⟨Z2655,Z6866,Z2655,Z2655⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4026 u76 76),Z7791,(R u74 (R u65 Z418 65) 74)⟩,⟨Z1377,Z5002,Z1377,Z1377⟩,⟨(R u74 Z2175 74),Z5774,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u126 Z2815 126),Z7019,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4511 u63 63) u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1651,Z5270,Z1651,Z1651⟩,⟨Z2280,Z6079,Z2280,Z2280⟩,⟨(R Z3119 u122 122),Z7290,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z917,(R Z4738 u76 76),Z917,Z917⟩,⟨Z1808,Z5526,Z1808,Z1808⟩,⟨(R (R Z2475 u40 40) u64 64),Z6781,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3470,Z7472,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3503,Z7487,(R u1 Z6 1)⟩,⟨Z956,(R Z4743 u76 76),Z956,Z956⟩,⟨Z1817,Z5540,Z1817,Z1817⟩,⟨(R u104 Z2485 104),Z6786,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨Z267,Z3759,Z7634,Z267⟩,⟨(R u7 Z1149 7),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1963 104),Z5678,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2660,Z6880,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z428 65),(R Z4042 u76 76),Z7800,(R u65 Z428 65)⟩,⟨Z1390,(R Z5009 u120 120),Z1390,Z1390⟩,⟨Z2194,Z5781,Z2194,Z2194⟩,⟨(R (R Z2851 u53 53) u63 63),Z7032,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R Z702 u94 94),Z4524,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1656 u94 94),(R Z5282 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2292 u76 76),Z6245,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7301,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7515 u82 82),(R u65 Z28 65)⟩,⟨(R u20 Z986 20),(R Z4803 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1847,(R Z5578 u120 120),Z1847,Z1847⟩,⟨(R u121 Z2535 121),Z6806,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3827,Z7702,(R u7 Z306 7)⟩,⟨(R u20 Z1195 20),Z4923,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u71 Z2018 71),Z5709,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u20 Z2676 20),(R Z6922 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z519,(R (R Z4119 u63 63) u127 127),Z519,Z519⟩,⟨Z1485,Z5034,Z1485,Z1485⟩,⟨Z2230,(R Z5814 u120 120),Z2230,Z2230⟩,⟨(R u57 Z2945 57),Z7194,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4602,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z5429,Z1712,Z1712⟩,⟨(R Z2345 u125 125),Z6527,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7359 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3641,(R Z7562 u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1060,(R (R Z4835 u76 76) u120 120),Z1060,Z1060⟩,⟨Z1864,Z5608,Z1864,Z1864⟩,⟨Z2586,Z6832,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z328 71),Z3864,(R Z7738 u28 28),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4964,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R u104 Z2081 104) u120 120),Z5732,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6948 u82 82),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z609,Z4330,Z609,Z609⟩,⟨Z1574,(R (R Z5221 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2249,(R Z5844 u120 120),Z2249,Z2249⟩,⟨(R u57 Z3021 57),Z7224,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z782,(R (R Z4671 u63 63) u127 127),Z782,Z782⟩,⟨Z1752,Z5466,Z1752,Z1752⟩,⟨(R u126 Z2382 126),Z6749,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3376,Z7419,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3708,(R Z7593 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1106,(R Z4859 u76 76),Z1106,Z1106⟩,⟨Z1942,(R (R Z5646 u63 63) u127 127),Z1942,Z1942⟩,⟨Z2640,Z6852,Z2640,Z2640⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4002 u76 76),(R Z7765 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1363 u28 28),Z4983,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2131,Z5759,Z2131,Z2131⟩,⟨(R (R u117 Z2771 117) u125 125),Z6980,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z652,(R (R Z4420 u63 63) u127 127),Z652,Z652⟩,⟨(R (R Z1629 u28 28) u64 64),Z5248,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2265,Z5983,Z2265,Z2265⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7255 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4722 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨Z2434,Z6768,Z2434,Z2434⟩,⟨Z3439,(R Z7451 u28 28),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3515,(R (R Z7491 u28 28) u82 82),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,(R Z5548 u120 120),Z1822,Z1822⟩,⟨(R u104 Z2489 104),Z6791,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨Z287,Z3764,Z7656,Z287⟩,⟨(R u71 Z1165 71),(R Z4887 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,(R (R Z5692 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2664,Z6902,Z2664,Z2664⟩⟩,⟨⟨(R u74 Z473 74),Z4054,Z7815,(R u74 Z473 74)⟩,⟨(R u90 Z1421 90),Z5013,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2212,(R (R Z5788 u63 63) u127 127),Z2212,Z2212⟩,⟨Z2885,Z7177,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4552 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2310,Z6335,Z2310,Z2310⟩,⟨(R u62 Z3189 62),(R Z7313 u82 82),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R Z7521 u82 82),(R u65 Z32 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4813 u76 76),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u104 Z1851 104),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6811,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3832,Z7710,(R u7 Z314 7)⟩,⟨(R u20 Z1201 20),Z4928,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u71 Z2023 71),(R Z5714 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2680,Z6926,Z2680,Z2680⟩⟩,⟨⟨(R Z541 u76 76),Z4208,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5040,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2237,Z5821,Z2237,Z2237⟩,⟨(R u121 Z2955 121),(R Z7202 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4619 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1733,(R Z5440 u120 120),Z1733,Z1733⟩,⟨(R u62 Z2351 62),Z6595,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3335,Z7393,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3647,Z7569,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z4840 u76 76),Z1070,Z1070⟩,⟨Z1893,Z5615,Z1893,Z1893⟩,⟨(R (R Z2608 u82 82) u122 122),Z6837,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3874,(R Z7742 u28 28),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z4968,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),(R Z5740 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2746 117),(R Z6957 u82 82),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z629,Z4340,Z629,Z629⟩,⟨Z1582,Z5229,Z1582,Z1582⟩,⟨Z2253,(R Z5854 u120 120),Z2253,Z2253⟩,⟨(R u57 Z3034 57),Z7234,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z788,(R Z4684 u120 120),Z788,Z788⟩,⟨Z1756,Z5474,Z1756,Z1756⟩,⟨(R u126 Z2390 126),Z6753,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,(R Z7434 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3715,Z7601,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R (R Z4865 u76 76) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1949,Z5653,Z1949,Z1949⟩,⟨Z2645,Z6856,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z368 71),(R Z4012 u76 76),Z7769,(R u71 Z368 71)⟩,⟨Z1369,(R (R Z4990 u63 63) u127 127),Z1369,Z1369⟩,⟨(R Z2160 u10 10),Z5766,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u62 Z2787 62),Z6990,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z666,(R (R Z4467 u63 63) u127 127),Z666,Z666⟩,⟨Z1638,Z5260,Z1638,Z1638⟩,⟨Z2269,Z6043,Z2269,Z2269⟩,⟨Z3106,Z7259,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4729 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1793,(R (R Z5508 u63 63) u127 127),Z1793,Z1793⟩,⟨Z2449,Z6772,Z2449,Z2449⟩,⟨Z3447,Z7459,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R Z7499 u82 82),(R u65 Z19 65)⟩,⟨(R u20 Z971 20),(R Z4774 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1832,(R (R Z5558 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u104 Z2495 104),(R (R Z6796 u28 28) u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z292,Z3780,(R Z7690 u28 28),Z292⟩,⟨(R u71 Z1172 71),(R Z4892 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2668,Z6911,Z2668,Z2668⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4074,Z7831,(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5019,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2220,Z5796,Z2220,Z2220⟩,⟨(R (R Z2904 u40 40) u64 64),Z7182,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4564,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R (R Z5302 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2320,Z6407,Z2320,Z2320⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7333 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R (R Z7529 u28 28) u82 82),(R u1 Z38 1)⟩,⟨(R Z1046 u53 53),(R Z4824 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 Z1856 104),Z5592,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6818,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3840,Z7727,(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4934 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u104 Z2067 104),Z5719,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u20 Z2684 20),Z6933,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z551,Z4232,Z551,Z551⟩,⟨(R u62 Z1509 62),(R (R Z5046 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2241,(R (R Z5827 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u121 Z2962 121),(R Z7208 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z759,(R Z4640 u120 120),Z759,Z759⟩,⟨Z1740,(R (R Z5453 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u62 Z2360 62),(R Z6717 u82 82),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,(R (R Z7401 u28 28) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,Z7584,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z4846 u76 76) u120 120),Z1082,Z1082⟩,⟨Z1902,(R (R Z5624 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2613,(R Z6841 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3878,(R Z7747 u28 28),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z4973,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2757 117),Z6967,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z638,Z4348,Z638,Z638⟩,⟨(R Z1601 u127 127),Z5236,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2257,(R (R (R Z5861 u63 63) u120 120) u127 127),Z2257,Z2257⟩,⟨(R u121 Z3058 121),Z7241,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z800,(R (R Z4690 u63 63) u127 127),Z800,Z800⟩,⟨Z1760,(R (R Z5487 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2401,Z6758,Z2401,Z2401⟩,⟨Z3390,Z7438,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3729,Z7608,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4869 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1953 104),Z5663,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2649,Z6861,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z398 1),(R Z4022 u76 76),Z7778,(R u1 Z398 1)⟩,⟨Z1374,Z4995,Z1374,Z1374⟩,⟨(R u74 Z2166 74),(R Z5771 u120 120),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7005,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z676,Z4478,Z676,Z676⟩,⟨Z1642,Z5266,Z1642,Z1642⟩,⟨Z2274,Z6071,Z2274,Z2274⟩,⟨Z3116,Z7270,Z3116,Z3116⟩⟩,⟨⟨(R u20 Z868 20),(R Z4734 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1799,Z5515,Z1799,Z1799⟩,⟨(R Z2453 u127 127),Z6778,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3456,Z7468,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7510 u82 82),(R u65 Z23 65)⟩,⟨(R u20 Z977 20),(R (R Z4781 u76 76) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1842,(R (R Z5571 u63 63) u127 127),Z1842,Z1842⟩,⟨Z2503,(R Z6802 u82 82),Z2503,Z2503⟩⟩,⟨⟨Z296,Z3789,Z7697,Z296⟩,⟨(R u20 Z1183 20),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5705 u120 120),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2672,(R Z6918 u82 82),Z2672,Z2672⟩⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,⟨Z1469,(R Z5026 u120 120),Z1469,Z1469⟩,⟨Z2224,Z5805,Z2224,Z2224⟩,⟨(R u57 Z2940 57),Z7189,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4587 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5311 u63 63) u120 120) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2336,Z6497,Z2336,Z2336⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7349,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7537 u82 82),(R u1 Z45 1)⟩,⟨(R u117 Z1053 117),(R Z4829 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1860,Z5600,Z1860,Z1860⟩,⟨Z2579,Z6827,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z324 71),Z3860,(R Z7733 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z4955,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u104 Z2077 104) u120 120),Z5726,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z2695,Z6940,Z2695,Z2695⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4252 u63 63) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u62 Z1520 62),(R (R Z5056 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2245,Z5838,Z2245,Z2245⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7216,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z774,(R (R Z4648 u63 63) u127 127),Z774,Z774⟩,⟨Z1746,(R Z5461 u120 120),Z1746,Z1746⟩,⟨(R u62 Z2367 62),Z6723,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,(R Z7408 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R Z7588 u28 28),Z141⟩,⟨Z1100,(R Z4853 u76 76),Z1100,Z1100⟩,⟨(R u117 Z1914 117),(R (R Z5637 u63 63) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2625,(R Z6846 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z342 7),(R Z3984 u76 76),(R Z7753 u28 28),(R u7 Z342 7)⟩,⟨Z1353,Z4979,Z1353,Z1353⟩,⟨(R u121 Z2123 121),Z5754,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6973,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z647,(R (R Z4367 u63 63) u127 127),Z647,Z647⟩,⟨(R Z1605 u127 127),Z5241,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2261,(R (R Z5868 u63 63) u127 127),Z2261,Z2261⟩,⟨Z3071,(R Z7248 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z807 u76 76),(R Z4700 u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1764,(R Z5496 u120 120),Z1764,Z1764⟩,⟨(R Z2427 u63 63),Z6764,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3427,(R Z7444 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3753,Z7627,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4874 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1959,(R Z5669 u120 120),Z1959,Z1959⟩,⟨Z2656,Z6867,Z2656,Z2656⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4028 u76 76),Z7792,(R u74 (R u65 Z421 65) 74)⟩,⟨Z1378,Z5003,Z1378,Z1378⟩,⟨(R u74 Z2177 74),(R Z5776 u120 120),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u126 Z2816 126),Z7023,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4512 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1652,Z5271,Z1652,Z1652⟩,⟨Z2282,Z6087,Z2282,Z2282⟩,⟨(R Z3120 u122 122),(R Z7293 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u20 Z922 20),(R Z4739 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1813,(R (R Z5531 u63 63) u127 127),Z1813,Z1813⟩,⟨(R Z2477 u64 64),Z6782,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,Z7477,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,Z7488,(R u1 Z7 1)⟩,⟨Z958,(R Z4745 u76 76),Z958,Z958⟩,⟨Z1818,(R (R Z5541 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2486,Z6787,Z2486,Z2486⟩⟩,⟨⟨Z268,Z3760,Z7639,Z268⟩,⟨(R u71 Z1158 71),(R Z4883 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1965 104),(R (R Z5679 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2661,Z6881,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4046 u63 63) u76 76) u127 127),Z7801,(R u65 Z430 65)⟩,⟨Z1391,Z5010,Z1391,Z1391⟩,⟨Z2196,(R (R Z5782 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u117 Z2863 117),Z7035,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z705,Z4528,Z705,Z705⟩,⟨(R Z1658 u94 94),Z5283,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2293 u76 76),Z6305,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u62 Z3181 62),(R Z7307 u82 82),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7516 u82 82),(R u65 Z29 65)⟩,⟨(R u20 Z989 20),(R Z4804 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1848,Z5579,Z1848,Z1848⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6807,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3828,Z7703,(R u7 Z308 7)⟩,⟨Z1197,Z4924,Z1197,Z1197⟩,⟨(R u71 Z2019 71),Z5710,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2677,Z6923,Z2677,Z2677⟩⟩,⟨⟨Z535,(R (R Z4120 u63 63) u127 127),Z535,Z535⟩,⟨Z1487,(R (R Z5035 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2232,(R (R (R Z5815 u63 63) u120 120) u127 127),Z2232,Z2232⟩,⟨(R u57 Z2946 57),Z7198,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4610 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R (R Z5430 u63 63) u127 127),Z1724,Z1724⟩,⟨(R Z2346 u125 125),(R Z6533 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3319,(R Z7360 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R Z7566 u82 82),(R u65 Z68 65)⟩,⟨(R u117 Z1062 117),(R Z4836 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1868,Z5610,Z1868,Z1868⟩,⟨Z2589,Z6833,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z329 71),Z3866,(R Z7739 u28 28),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4965 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5733,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6950 u82 82),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z620,Z4332,Z620,Z620⟩,⟨(R Z1578 u63 63),Z5222,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2250,(R (R Z5846 u63 63) u127 127),Z2250,Z2250⟩,⟨(R u57 Z3022 57),Z7225,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z783,(R (R Z4672 u63 63) u127 127),Z783,Z783⟩,⟨Z1753,(R Z5470 u120 120),Z1753,Z1753⟩,⟨(R u126 Z2384 126),(R Z6750 u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,Z7420,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3710,(R Z7594 u28 28),(R Z189 u76 76)⟩,⟨Z1118,(R Z4861 u76 76),Z1118,Z1118⟩,⟨Z1943,(R Z5650 u120 120),Z1943,Z1943⟩,⟨Z2642,Z6853,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z365 71),(R Z4004 u76 76),(R Z7766 u28 28),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),Z4985,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2136,(R (R Z5760 u63 63) u127 127),Z2136,Z2136⟩,⟨Z2772,Z6983,Z2772,Z2772⟩⟩,⟨⟨Z654,Z4423,Z654,Z654⟩,⟨(R (R Z1631 u28 28) u64 64),Z5256,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2266,Z6015,Z2266,Z2266⟩,⟨Z3103,(R Z7256 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4726 u63 63) u120 120) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R (R Z5502 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2438,(R Z6769 u28 28),Z2438,Z2438⟩,⟨Z3441,(R Z7452 u28 28),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R Z7492 u82 82),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z4771 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1826,Z5549,Z1826,Z1826⟩,⟨Z2490,(R Z6793 u82 82),Z2490,Z2490⟩⟩,⟨⟨Z288,Z3775,Z7683,Z288⟩,⟨(R u71 Z1167 71),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z5693,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2665,(R Z6903 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4056,Z7827,(R u90 (R u74 Z476 74) 90)⟩,⟨(R u90 Z1424 90),Z5014,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2213,(R Z5793 u120 120),Z2213,Z2213⟩,⟨Z2891,(R Z7178 u28 28),Z2891,Z2891⟩⟩,⟨⟨(R u7 Z714 7),Z4554,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R (R Z5297 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2316,Z6343,Z2316,Z2316⟩,⟨(R u62 Z3191 62),(R Z7316 u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R (R Z7522 u28 28) u82 82),(R u65 Z33 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4816 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1852,(R (R Z5586 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u121 Z2547 121),Z6814,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3833,Z7714,(R u7 Z315 7)⟩,⟨Z1210,Z4929,Z1210,Z1210⟩,⟨(R u104 Z2057 104),Z5715,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u20 Z2681 20),Z6928,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R Z543 u76 76),Z4214,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5041 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2238,(R (R Z5822 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u121 Z2956 121),(R Z7203 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4620 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R (R Z5442 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u62 Z2354 62),Z6695,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,(R Z7398 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R Z7578 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z4841 u76 76),Z1076,Z1076⟩,⟨(R Z1894 u53 53),(R (R Z5616 u63 63) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2610 u82 82) u122 122),Z6838,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R Z7744 u28 28),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z4969,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2091 57),Z5741,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2748 117),Z6960,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z631,Z4342,Z631,Z631⟩,⟨Z1590,(R Z5232 u120 120),Z1590,Z1590⟩,⟨Z2254,Z5855,Z2254,Z2254⟩,⟨(R u121 Z3046 121),(R Z7238 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z794,Z4686,Z794,Z794⟩,⟨Z1757,Z5475,Z1757,Z1757⟩,⟨(R u126 Z2391 126),(R Z6754 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,Z7435,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z194,Z3716,Z7602,Z194⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4866 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z1950 u40 40),(R Z5660 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2646,Z6857,Z2646,Z2646⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4014 u76 76),Z7772,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1370,Z4991,Z1370,Z1370⟩,⟨(R Z2161 u10 10),(R (R Z5767 u63 63) u127 127),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u62 Z2789 62),(R Z6992 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z667,(R (R Z4468 u63 63) u127 127),Z667,Z667⟩,⟨Z1639,Z5261,Z1639,Z1639⟩,⟨Z2270,Z6055,Z2270,Z2270⟩,⟨Z3107,Z7261,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4730 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z5509,Z1794,Z1794⟩,⟨(R Z2450 u127 127),Z6773,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3451,Z7461,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R Z7501 u82 82),(R u65 Z20 65)⟩,⟨(R u20 Z973 20),(R Z4775 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1833,Z5560,Z1833,Z1833⟩,⟨(R u104 Z2497 104),(R Z6797 u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨Z293,Z3782,(R Z7693 u28 28),Z293⟩,⟨(R u71 Z1174 71),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),(R Z5699 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2669,Z6913,Z2669,Z2669⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4080,Z7849,(R u90 (R u74 Z486 74) 90)⟩,⟨Z1447,(R (R Z5020 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2221,(R Z5799 u120 120),Z2221,Z2221⟩,⟨(R u57 Z2933 57),Z7184,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4568,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5305,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2323,Z6463,Z2323,Z2323⟩,⟨(R u126 Z3201 126),(R Z7343 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R (R Z7530 u28 28) u82 82),(R u1 Z39 1)⟩,⟨(R Z1047 u53 53),(R (R (R Z4825 u63 63) u76 76) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u104 Z1857 104),(R Z5595 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2560,Z6820,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z320 71),Z3854,Z7728,(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4935,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u104 Z2069 104),(R Z5722 u120 120),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u20 Z2685 20),Z6934,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z553,(R Z4242 u120 120),Z553,Z553⟩,⟨(R u62 Z1510 62),(R (R Z5050 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2242,(R (R Z5831 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u121 Z2963 121),(R Z7211 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z765,Z4642,Z765,Z765⟩,⟨Z1741,Z5454,Z1741,Z1741⟩,⟨(R u62 Z2362 62),Z6718,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,(R Z7402 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,Z7585,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1086,(R Z4847 u76 76),Z1086,Z1086⟩,⟨(R u117 Z1903 117),(R (R Z5631 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2619,(R Z6842 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),Z3879,(R Z7750 u28 28),(R u7 Z337 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z4976 u120 120),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 Z2117 121),(R Z5750 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2758 117),Z6968,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z641,Z4350,Z641,Z641⟩,⟨(R Z1602 u127 127),Z5237,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2258,(R (R Z5862 u63 63) u127 127),Z2258,Z2258⟩,⟨(R u121 Z3059 121),Z7244,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z804,(R (R Z4691 u63 63) u127 127),Z804,Z804⟩,⟨Z1761,(R Z5491 u120 120),Z1761,Z1761⟩,⟨Z2402,Z6760,Z2402,Z2402⟩,⟨Z3422,Z7440,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3732,Z7614,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4870 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1954 104),Z5664,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2651,Z6863,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z402 1),(R Z4024 u76 76),Z7779,(R u1 Z402 1)⟩,⟨Z1375,Z4996,Z1375,Z1375⟩,⟨(R u74 Z2169 74),Z5772,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7010,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z677 u10 10),Z4488,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1649,(R (R Z5267 u63 63) u127 127),Z1649,Z1649⟩,⟨Z2276,Z6075,Z2276,Z2276⟩,⟨Z3117,Z7287,Z3117,Z3117⟩⟩,⟨⟨(R u20 Z877 20),(R Z4736 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1802,Z5519,Z1802,Z1802⟩,⟨Z2454,(R Z6779 u82 82),Z2454,Z2454⟩,⟨Z3458,Z7470,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R (R Z7512 u28 28) u82 82),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R Z4782 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1844 u40 40),(R Z5574 u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2507,(R Z6803 u82 82),Z2507,Z2507⟩⟩,⟨⟨Z297,Z3823,Z7698,Z297⟩,⟨(R u20 Z1187 20),(R (R Z4901 u76 76) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R (R Z5706 u63 63) u120 120) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u20 Z2673 20),Z6919,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,⟨Z1470,(R (R Z5028 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2225,(R (R Z5806 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u57 Z2941 57),Z7191,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4588 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R (R Z5312 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2339,Z6499,Z2339,Z2339⟩,⟨(R u126 Z3302 126),(R Z7353 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7548 u82 82),(R u65 Z62 65)⟩,⟨Z1054,(R Z4831 u76 76),Z1054,Z1054⟩,⟨(R u104 Z1861 104),(R Z5605 u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2581,(R Z6829 u28 28),Z2581,Z2581⟩⟩,⟨⟨(R u71 Z325 71),Z3861,(R Z7734 u28 28),(R u71 Z325 71)⟩,⟨Z1235,Z4956,Z1235,Z1235⟩,⟨(R u104 Z2078 104),Z5727,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2700,Z6942,Z2700,Z2700⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4316,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1553,Z5208,Z1553,Z1553⟩,⟨Z2246,(R Z5840 u120 120),Z2246,Z2246⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z776,Z4652,Z776,Z776⟩,⟨Z1749,(R (R Z5463 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u62 Z2368 62),Z6725,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,(R Z7409 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3674,(R Z7589 u28 28),(R u20 Z158 20)⟩,⟨Z1101,(R (R Z4856 u76 76) u120 120),Z1101,Z1101⟩,⟨Z1919,(R Z5640 u120 120),Z1919,Z1919⟩,⟨Z2632,(R Z6847 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),(R Z3990 u76 76),(R Z7756 u28 28),(R u71 Z361 71)⟩,⟨Z1358,Z4980,Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z5755,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6976,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z649,(R (R Z4368 u63 63) u127 127),Z649,Z649⟩,⟨Z1606,(R Z5244 u120 120),Z1606,Z1606⟩,⟨Z2262,(R (R (R Z5872 u63 63) u120 120) u127 127),Z2262,Z2262⟩,⟨(R Z3092 u64 64),(R Z7250 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z809 u76 76),Z4702,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨Z2428,(R Z6765 u82 82),Z2428,Z2428⟩,⟨Z3428,(R Z7446 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3754,Z7628,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1960,Z5670,Z1960,Z1960⟩,⟨Z2657,Z6870,Z2657,Z2657⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4030 u76 76),Z7794,(R u74 (R u65 Z422 65) 74)⟩,⟨Z1387,Z5004,Z1387,Z1387⟩,⟨(R u74 Z2180 74),Z5777,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u126 Z2818 126),Z7024,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u74 Z689 74),Z4516,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1653 u94 94),(R Z5274 u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2285,Z6091,Z2285,Z2285⟩,⟨(R Z3121 u122 122),(R Z7297 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u20 Z926 20),(R Z4740 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1814,Z5532,Z1814,Z1814⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6783 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3472,Z7483,Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39418 ok39418)
