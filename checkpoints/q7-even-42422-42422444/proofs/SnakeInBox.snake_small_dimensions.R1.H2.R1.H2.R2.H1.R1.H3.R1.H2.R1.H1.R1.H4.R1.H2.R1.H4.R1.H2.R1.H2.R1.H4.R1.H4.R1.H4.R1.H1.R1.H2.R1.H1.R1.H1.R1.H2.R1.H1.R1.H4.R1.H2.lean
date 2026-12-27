import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s41838 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227927) (lf 5534689831825006821388) (lf 90117)) (node (lf 4228128799) (lf 1008923973335646294) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1008900881242652716) (lf 13624729795) (lf 13624729795)) (node (lf 14832853149) (lf 1144046255204073544) (lf 14832853149) (lf 14832853149))) (node (node (lf 352267) (lf 3178833) (lf 8191048005539336503318) (lf 352267)) (node (lf 810742502000967812) (lf 810731503863889944) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175256455500754599946) (lf 8265105214304626065460) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859747) (lf 1144037459110953056) (lf 1859747) (lf 1859747))) (node (node (lf 12013707411) (lf 3506559) (lf 8560199065293870940192) (lf 12013707411)) (node (lf 16174817455) (lf 1143997876692516888) (lf 16174817455) (lf 16174817455)) (node (lf 132506252353741) (lf 8265105215404137693238) (lf 132506252353741) (lf 132506252353741)) (node (lf 15973564586) (lf 1103503965234642976) (lf 15973564586) (lf 15973564586))) (node (node (lf 48929945346057) (lf 1035926877187244043) (lf 8560226109981379395658) (lf 48929945346057)) (node (lf 8120705077) (lf 8486313016404165951532) (lf 8120705077) (lf 8120705077)) (node (lf 135804653068487) (lf 7896161332227578953792) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 8559955857719852957704) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335431) (lf 3244321) (lf 7969669056758351577100) (lf 1335431)) (node (lf 53330676293657) (lf 1144037459715145824) (lf 53330676293657) (lf 53330676293657)) (node (lf 954875284410613892) (lf 7896026217641687826484) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69825364418639) (lf 9372026965513663807564) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 112711552966797) (lf 3391835) (lf 7969741119849947774998) (lf 112711552966797)) (node (lf 1368229) (lf 864774696171208728) (lf 1368229) (lf 1368229)) (node (lf 44535388872717) (lf 9371954894725486215220) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808136231) (lf 1103466580228128776) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 83418980732527781374738436) (lf 83571944226840) (lf 7305766428382346068006) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 8486313007608072929308) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 1035927977907241014) (lf 14295916739) (lf 14295916739)) (node (lf 16175194343) (lf 1103503965637296166) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520954912905) (lf 1035927978913873974) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276699) (lf 8855274919476792344620) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 8855446067257749012544) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032793) (lf 8191047997842755108872) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 9463472261) (lf 3227961) (lf 8560181039900245147660) (lf 9463472261)) (node (lf 1008894837687255184) (lf 6346382606463792283672) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 963883583311200390) (lf 8043645206227906461748) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1008928926708973774) (lf 1080980466855444564) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1187975) (lf 3457381) (lf 7969885235038023893014) (lf 1187975)) (node (lf 12550791339) (lf 83570937364504) (lf 12550791339) (lf 12550791339)) (node (lf 6376005711) (lf 837769594302578742) (lf 6376005711) (lf 6376005711)) (node (lf 135805726941383) (lf 1103469879031496716) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117110136283269) (lf 1035913683047514123) (lf 8191246174918057443370) (lf 117110136283269)) (node (lf 134152566751396) (lf 918820090991411228) (lf 134152566751396) (lf 134152566751396)) (node (lf 1531272257522401300) (lf 918836586618650682) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9372026984762097385646) (lf 1103509465208782916) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 102814874558611) (lf 963875882433953856) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251527134608588390430) (lf 963864884029227052) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 103972048137830297584074776) (lf 1035940071326974024) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140204243140798) (lf 7674593206973476683784) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1122439) (lf 3547567) (lf 7305631310497920057364) (lf 1122439)) (node (lf 12013854883) (lf 7895981166252251250712) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 1144013269854912564) (lf 57729796874309) (lf 57729796874309)) (node (lf 123710025113761) (lf 1080981566367072342) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187981) (lf 3539315) (lf 8560145018799807512602) (lf 1187981)) (node (lf 7449600047) (lf 963853891194765336) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1008906378532159542) (lf 16040714439) (lf 16040714439)) (node (lf 66527500755017) (lf 1103486372377247766) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 118207768879251) (lf 94566053412875) (lf 8560181070686570725444) (lf 118207768879251)) (node (lf 135802505322663) (lf 1080949679992897564) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 918839882200711232) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023669) (lf 5534653800828964536328) (lf 2023669) (lf 2023669))) (node (node (lf 1279039888305635340) (lf 126450682888203) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019321196298414) (lf 8265096202707324796972) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1558295504352788506) (lf 119853479051336) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 8560172030501967134728) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3162395) (lf 6124985642184786214924) (lf 155659)) (node (lf 6375596059) (lf 1080981567373705302) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1080958476085919788) (lf 15235375299) (lf 15235375299)) (node (lf 14832804045) (lf 8486457149184428113996) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957888517) (lf 3375445) (lf 7305631311597431685142) (lf 24740957888517)) (node (lf 10847144907794593103878) (lf 819738699897421848) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980291) (lf 963869284357554228) (lf 13758980291) (lf 13758980291)) (node (lf 55531981545509) (lf 1080990361923141732) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14161207443) (lf 126452897726475) (lf 8560262115688654241824) (lf 14161207443)) (node (lf 12953428113) (lf 7895981168451274506268) (lf 12953428113) (lf 12953428113)) (node (lf 1080987069898670284) (lf 9371909859828724056118) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 925773) (lf 1103489671851704356) (lf 925773) (lf 925773))) (node (node (lf 1677893641) (lf 1144013270459334708) (lf 8560289163674697580624) (lf 1677893641)) (node (lf 1405189058061565976) (lf 6863008545114027376684) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 9076798002144061571270) (lf 8855392024062220468288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 6124994647185017716744) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597603) (lf 3309861) (lf 7231817308207136849932) (lf 1597603)) (node (lf 87046201075363972919787536) (lf 9060679780) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 116561924366468) (lf 8486322028001467220020) (lf 116561924366468) (lf 116561924366468)) (node (lf 105785658228184424395685918) (lf 963886876543598676) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 918828892453732493) (lf 3162463) (lf 7231979443291280621590) (lf 918828892453732493)) (node (lf 15637733513) (lf 864774698050256920) (lf 15637733513) (lf 15637733513)) (node (lf 114912724082829) (lf 1144013269855141940) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563847118569510) (lf 1103475376321282056) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 99516339626131) (lf 83571944390680) (lf 8191210143922015158310) (lf 99516339626131)) (node (lf 12550856883) (lf 819740898920677404) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 864793387868880954) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 1103490771766001706) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 720660063086346376) (lf 100063611633675) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466155389082) (lf 7527136367765052981292) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426882073) (lf 105561170149440) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 7305631303900850290696) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 8191327223218675843084) (lf 10000375941)) (node (lf 1335331) (lf 702645109585575960) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 8855301945472603127860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1144036915530088654) (lf 981902374564741206) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1695879) (lf 3309929) (lf 8560226081394077073430) (lf 1695879)) (node (lf 24741897609229) (lf 918817893578801176) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 7896071254737473241142) (lf 7449731147) (lf 7449731147)) (node (lf 9076870068535266394310) (lf 1103496267310956556) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7822230218758660702340) (lf 810742499986800684) (lf 7674728344649111994430) (lf 7822230218758660702340)) (node (lf 1499191) (lf 918820092602056732) (lf 1499191) (lf 1499191)) (node (lf 121510599237781) (lf 963872581550260282) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792662138960) (lf 1103509465343000646) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 102265051635858) (lf 105559827677195) (lf 102265051635858) (lf 102265051635858)) (node (lf 140200686117051) (lf 1035922479140896812) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709622493337) (lf 1008922871206674504) (lf 123709622493337) (lf 123709622493337)) (node (lf 3187075) (lf 7453250292487068925960) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3211591) (lf 7305793440084505690132) (lf 1122313)) (node (lf 8338730055520019054755) (lf 8855211858086892765208) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 918833286741590068) (lf 57729259970569) (lf 57729259970569)) (node (lf 123709622460577) (lf 8855446081551400173658) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14026940553) (lf 3424633) (lf 8191327230915257237530) (lf 14026940553)) (node (lf 1958063) (lf 9371927857734559154200) (lf 1958063) (lf 1958063)) (node (lf 53331750412361) (lf 1144014369366540342) (lf 53331750412361) (lf 53331750412361)) (node (lf 66528037642313) (lf 1103509462121775126) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 963853893275631750) (lf 819754091852234763) (lf 8560262135479863541828) (lf 963853893275631750)) (node (lf 1107989974220161190) (lf 1080949680529866780) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511405016791359471638) (lf 1008911876090298432) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 7231754255613330292744) (lf 2023651) (lf 2023651))) (node (node (lf 86322065875085) (lf 1035940071326973963) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575585) (lf 954857687056285740) (lf 12953575585) (lf 12953575585)) (node (lf 121510733373595) (lf 1144034160575987784) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 8191246156226359771144) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3326235) (lf 7305577262904345001996) (lf 548883)) (node (lf 1318945) (lf 1035947767908483083) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 1035922480349102124) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 981896875664425036) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 8560009908611962896406) (lf 81000834017446539126980612)) (node (lf 12282290339) (lf 819738701776470040) (lf 12282290339) (lf 12282290339)) (node (lf 14698504387) (lf 8486484157588052852788) (lf 14698504387) (lf 14698504387)) (node (lf 13134550210374361710628) (lf 1144046255204073572) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1220629) (lf 819738704125280280) (lf 8560145024297365651492) (lf 1220629)) (node (lf 1974465) (lf 8855211860285916020764) (lf 1974465) (lf 1974465)) (node (lf 1080987069898653840) (lf 8855446061760190873654) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 630829) (lf 1103503965503078436) (lf 630829) (lf 630829))) (node (node (lf 5972959257) (lf 100064618414134) (lf 5972959257) (lf 5972959257)) (node (lf 34638576115739) (lf 8264961094718503436332) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061472918) (lf 963875880085143616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7453160220494521352200) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 7231844329804901122060) (lf 1409359877)) (node (lf 123705863938201) (lf 126452897874022) (lf 123705863938201) (lf 123705863938201)) (node (lf 98530627489893313900199942) (lf 7084387492795500675124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202833862875) (lf 8855446078252865290324) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 385041) (lf 3375457) (lf 7969849206241004863510) (lf 385041)) (node (lf 1908873) (lf 9371810764144247308312) (lf 1908873) (lf 1908873)) (node (lf 990906280989769924) (lf 1080962874669400116) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 135805726957799) (lf 1103492968507588616) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 99516339658901) (lf 810733703893778460) (lf 7674737338654227218470) (lf 99516339658901)) (node (lf 12550824083) (lf 819740902141902876) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 864793391090106426) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 1103490773108179006) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 972865490711117960) (lf 963872583899070522) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823350956091) (lf 8265006130714777223212) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426865737) (lf 1080969471739166784) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563509310) (lf 6125057697579801018376) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221666949) (lf 3162431) (lf 7969669061156398088212) (lf 13221666949)) (node (lf 3422871587) (lf 8855139800492854706200) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 954862082686779444) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332287299617) (lf 1008923972329013334) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1140957193) (lf 3309935) (lf 8781650060673777647638) (lf 1140957193)) (node (lf 11611185293) (lf 8265096191712208519192) (lf 11611185293) (lf 11611185293)) (node (lf 14027448523) (lf 8486367065097252634678) (lf 14027448523) (lf 14027448523)) (node (lf 9076870068535266164902) (lf 1103490770289606676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47830836387863) (lf 963864887317676076) (lf 7969885257028256448574) (lf 47830836387863)) (node (lf 4228309015) (lf 8265105201110486532124) (lf 4228309015) (lf 4228309015)) (node (lf 9003002018649834406036) (lf 1008908579166224442) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145169) (lf 1103509466014089296) (lf 16175145169) (lf 16175145169))) (node (node (lf 119859250946194) (lf 105562176946240) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015911309487) (lf 7822338316140471222316) (lf 105015911309487) (lf 105015911309487)) (node (lf 119311374647448) (lf 1144030862041055304) (lf 119311374647448) (lf 119311374647448)) (node (lf 3318163) (lf 7674701293364533772296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143286557491204) (lf 3342663) (lf 7674755343157132083220) (lf 9740205143286557491204)) (node (lf 10773132750418740527108) (lf 7084360455804573614104) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745161) (lf 7896161325630509187124) (lf 57730333745161) (lf 57730333745161)) (node (lf 1013431976446263456) (lf 119854821310554) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1204243) (lf 3539321) (lf 8560145022098342395936) (lf 1204243)) (node (lf 12819226791) (lf 9371954879332323426328) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 8855355989767643299894) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145191) (lf 1103509462390210586) (lf 16175145191) (lf 16175145191))) (node (node (lf 1253401) (lf 98965106786356) (lf 8560199086184591867974) (lf 1253401)) (node (lf 9076653868811560468630) (lf 7084360466799689891884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 105561169920064) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 8559919828922833928200) (lf 1859763) (lf 1859763))) (node (node (lf 121506572181645) (lf 1008922873824018516) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 963864884968865836) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 1144037459110920264) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 8560199052099731406856) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 8191020978444014092300) (lf 1204357)) (node (lf 53328528777241) (lf 123154362826848) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 7084369478396991160372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825498701911) (lf 1080976068271964236) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 112711552868493) (lf 3424599) (lf 7010510428015306260502) (lf 112711552868493)) (node (lf 15503646887) (lf 7084387477402337886232) (lf 15503646887) (lf 15503646887)) (node (lf 5436448843) (lf 1008905279289163828) (lf 5436448843) (lf 5436448843)) (node (lf 61029942616103) (lf 1144046255204139120) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 46731190509573) (lf 954846692946640920) (lf 8560181053094384680996) (lf 46731190509573)) (node (lf 1466419) (lf 7527082315773431414812) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1080963973644058678) (lf 6107619411) (lf 6107619411)) (node (lf 69826438291503) (lf 1103489671985922086) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 119307280507029) (lf 981884783385329718) (lf 119307280507029) (lf 119307280507029)) (node (lf 1414164371814563866) (lf 9371765739143089799212) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 48934106603593) (lf 9371909865326282195008) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 8559964864919107715080) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 7674728317161321299980) (lf 2483134469)) (node (lf 123705863905425) (lf 131950456012912) (lf 123705863905425) (lf 123705863905425)) (node (lf 118211393151171) (lf 864790089333997620) (lf 118211393151171) (lf 118211393151171)) (node (lf 122610245099727) (lf 1080980466318475348) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 385055) (lf 3514795) (lf 7305793441184017317910) (lf 385055)) (node (lf 10994520702000933650442) (lf 1008889885857742872) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989720716) (lf 7822257256844736544822) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 128108608413863) (lf 1103509461182251016) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136316053) (lf 954848891969896476) (lf 8560226090190170095654) (lf 117110136316053)) (node (lf 3557187605) (lf 7896071240443822080028) (lf 3557187605) (lf 3557187605)) (node (lf 1531272257522516036) (lf 102262635036730) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114718415) (lf 1103492972534120516) (lf 17114718415) (lf 17114718415))) (node (node (lf 50031738707987) (lf 105562176553024) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705583) (lf 864785694508711980) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287234073) (lf 963882476215304264) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310257855) (lf 8560027915313891016712) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 73735) (lf 3350935) (lf 7231817312605183361044) (lf 73735)) (node (lf 11476967587) (lf 6862963498122637312024) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 98962757976116) (lf 57730333745223) (lf 57730333745223)) (node (lf 1585320401054597152) (lf 1144031961552814166) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 5435957257) (lf 3359091) (lf 8191075029336124031002) (lf 5435957257)) (node (lf 4228243499) (lf 8043744270026546003992) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 918834384642572342) (lf 13893198023) (lf 13893198023)) (node (lf 66527500755045) (lf 1103509461987557396) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517546404981246148614) (lf 1080958476085460999) (lf 8560262132181328658494) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 1008892085149630492) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 1144016568390025274) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 1103512765085892696) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 117656804573256) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327662) (lf 8855355984270085161004) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 52232909840411) (lf 1080981565829988424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7453367386077380771848) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10268844169) (lf 3244363) (lf 8781695095570539806740) (lf 10268844169)) (node (lf 12148056227) (lf 7896017195049270280216) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 8855392017465150701620) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 1144034160576233562) (lf 1892579) (lf 1892579))) (node (node (lf 5570224147) (lf 3359103) (lf 7674737335355692335136) (lf 5570224147)) (node (lf 12953444525) (lf 1143997876692353048) (lf 12953444525) (lf 12953444525)) (node (lf 101553901350691461298454544) (lf 954863183272247350) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040681643) (lf 1103489671583268896) (lf 16040681643) (lf 16040681643))) (node (node (lf 18143619768329) (lf 981883683873701940) (lf 8560262136579375169606) (lf 18143619768329)) (node (lf 4362526745) (lf 7896017206044386557996) (lf 4362526745) (lf 4362526745)) (node (lf 119311441649815) (lf 918839883811356736) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 5903624711100845686792) (lf 2007221) (lf 2007221))) (node (node (lf 990878240020267148) (lf 1080980467862077524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 9371909854331165917228) (lf 13356277955) (lf 13356277955)) (node (lf 999919527894007962) (lf 139646433263688) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178773) (lf 8191327221019652587528) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 5682263784414951669772) (lf 155653)) (node (lf 6375612447) (lf 117656804687958) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 8855446056262632734764) (lf 14161600707) (lf 14161600707)) (node (lf 15101305045) (lf 139646433427528) (lf 15101305045) (lf 15101305045))) (node (node (lf 614411) (lf 3211601) (lf 8559982887014198624278) (lf 614411)) (node (lf 1368103) (lf 9371756720948718764056) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 963869283015376948) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047258211) (lf 1080987063925211232) (lf 7047258211) (lf 7047258211))) (node (node (lf 14161191059) (lf 3539327) (lf 7969930276531855818784) (lf 14161191059)) (node (lf 1581229) (lf 6641602571436743295004) (lf 1581229) (lf 1581229)) (node (lf 123709085556881) (lf 963870382527004726) (lf 123709085556881) (lf 123709085556881)) (node (lf 15168258218) (lf 1103509462792863776) (lf 15168258218) (lf 15168258218))) (node (node (lf 5972893719) (lf 1080962875676033076) (lf 8191327257303536304202) (lf 5972893719)) (node (lf 8120606745) (lf 8855247897879028072492) (lf 8120606745) (lf 8120606745)) (node (lf 122609976533143) (lf 8265096213702441074752) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 5682272789415183171592) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597575) (lf 3277089) (lf 8559964867118130970636) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 126452897726564) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 112163408068740) (lf 8043600170231632674868) (lf 112163408068740) (lf 112163408068740)) (node (lf 69825364418591) (lf 8265105231896812109908) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 774704907479523460) (lf 3440987) (lf 8191102048734865047574) (lf 774704907479523460)) (node (lf 15637733541) (lf 7527136356769936703512) (lf 15637733541) (lf 15637733541)) (node (lf 5167947789) (lf 1035926877187637300) (lf 5167947789) (lf 5167947789)) (node (lf 65427854647335) (lf 1103469878763061256) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 86321931657363) (lf 1035911486239457304) (lf 7453340380972290916390) (lf 86321931657363)) (node (lf 12550840499) (lf 8855247889082935050268) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 1080963974181027894) (lf 14295916691) (lf 14295916691)) (node (lf 17114734831) (lf 1103509463195516966) (lf 17114734831) (lf 17114734831))) (node (node (lf 119307817394325) (lf 1035927976698888203) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911211163) (lf 837764096744439852) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348761) (lf 1008911877701107776) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693419988264484952) (lf 8559982879317617229832) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 7969903243938975268876) (lf 10000343173)) (node (lf 1008911880453062808) (lf 6641530511643681980440) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1035941177349128326) (lf 8265006135112823734324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144037465621479638) (lf 9372026969911710318676) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1433745) (lf 3506533) (lf 8191246163922941165590) (lf 1433745)) (node (lf 12550758563) (lf 1143997876692123672) (lf 12550758563) (lf 12550758563)) (node (lf 7449747535) (lf 864791188845625398) (lf 7449747535) (lf 7449747535)) (node (lf 135805726941351) (lf 1103489670241091596) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 6641530511650192507012) (lf 1080949681536499740) (lf 8560181056392919564330) (lf 6641530511650192507012)) (node (lf 134152566751380) (lf 85768618442780) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311307530437) (lf 954865382295502906) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 1103512763743715396) (lf 1974385) (lf 1974385))) (node (node (lf 120407060603027) (lf 981890280943468608) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 981879282807144492) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709622509781) (lf 1080976068271767624) (lf 123709622509781) (lf 123709622509781)) (node (lf 140203706269886) (lf 8191102041038283653128) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1237127) (lf 3195205) (lf 8560009907512451268628) (lf 1237127)) (node (lf 15235080355) (lf 8043555118842196099096) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 7822338320538517733428) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709890961617) (lf 9372026971011221946454) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 14026940557) (lf 3252619) (lf 8560172040397571784730) (lf 14026940557)) (node (lf 1433771) (lf 9371909843336049639448) (lf 1433771) (lf 1433771)) (node (lf 16040845519) (lf 100062269603894) (lf 16040845519) (lf 16040845519)) (node (lf 66528037642341) (lf 1103489670912180246) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 118209782161559) (lf 1144008872412823596) (lf 8781541999571487998020) (lf 118209782161559)) (node (lf 135802505322647) (lf 85769960849436) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 954868679756546112) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 5682227753418909384712) (lf 2007267) (lf 2007267))) (node (node (lf 1279038238836817932) (lf 131950455947336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 954857685714108460) (lf 1581121) (lf 1581121)) (node (lf 12765570287405265141786) (lf 1035947767908483144) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 7453376393276635529224) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286731) (lf 3195163) (lf 6272559594774731063308) (lf 286731)) (node (lf 4228112407) (lf 117656804851798) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 94566053871660) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832803997) (lf 954875279242330188) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3391829) (lf 7674566193072293806102) (lf 42334217805837)) (node (lf 10847144912192639614982) (lf 7822239225953552613400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698520779) (lf 9371909858729212428340) (lf 14698520779) (lf 14698520779)) (node (lf 7047258181) (lf 126451891093604) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013756563) (lf 702645113813434392) (lf 7305658340891777351716) (lf 12013756563)) (node (lf 16174817453) (lf 8264916049926136627228) (lf 16174817453) (lf 16174817453)) (node (lf 1008921229322190992) (lf 981884781036519478) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 925741) (lf 1103490771363348516) (lf 925741) (lf 925741))) (node (node (lf 5972893717) (lf 837769595309211702) (lf 8560289168072744091736) (lf 5972893717)) (node (lf 1405189058732671000) (lf 7084369473998944649260) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 8191327264458147414166) (lf 954868682172563520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 7010438362724686807048) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 873787397950718084) (lf 3162407) (lf 7305604284502109274124) (lf 873787397950718084)) (node (lf 87046201075363972785569808) (lf 8053882891) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1630279) (lf 8855256909476329340980) (lf 1630279) (lf 1630279)) (node (lf 105785658223678075989245982) (lf 981901273710936148) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 918828892453707908) (lf 3277151) (lf 7305766419586253045782) (lf 918828892453707908)) (node (lf 1351817) (lf 8486367048604578218008) (lf 1351817) (lf 1351817)) (node (lf 121509793849541) (lf 8855473082258443518004) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407277777123) (lf 1103486371437723656) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 117108525670547) (lf 1143997877296545816) (lf 8560145025396877279270) (lf 117108525670547)) (node (lf 12282388643) (lf 7896026204447548293148) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 7822284280641524072506) (lf 14698569923) (lf 14698569923)) (node (lf 132507192058063) (lf 1103500667370799146) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 972865490711134356) (lf 1144014369970962486) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 102816283967642) (lf 7822284272944942678060) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287332425) (lf 1144019866924908608) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 7674566185375712411656) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 8560262104693537964044) (lf 11074117765)) (node (lf 2617548835) (lf 7822122132363240767512) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 864790092555223092) (lf 44535120453701) (lf 44535120453701)) (node (lf 1843297) (lf 9371927891819419615318) (lf 1843297) (lf 1843297))) (node (node (lf 1695919) (lf 3342697) (lf 8781587010278994346006) (lf 1695919)) (node (lf 3020201997) (lf 8855355973274968883224) (lf 3020201997) (lf 3020201997)) (node (lf 6375989319) (lf 8043645207327418089526) (lf 6375989319) (lf 6375989319)) (node (lf 9076870068535266394278) (lf 1103500665357533196) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7822230220957683957892) (lf 819749699241558060) (lf 7969876249829001691198) (lf 7822230220957683957892)) (node (lf 3691405351) (lf 918820093944234012) (lf 3691405351) (lf 3691405351)) (node (lf 119311307415701) (lf 963872582892437562) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 1103512763877933126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119857237680274) (lf 1035933476472012864) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115691372719) (lf 1080958476085690412) (lf 106115691372719) (lf 106115691372719)) (node (lf 123159866687700) (lf 116554944118856) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195139) (lf 8560054936911655288840) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9739988966106397196292) (lf 3227975) (lf 8560172037099036901396) (lf 9739988966106397196292)) (node (lf 1351717) (lf 774702706844860440) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 8855355988668131672116) (lf 57730333810761) (lf 57730333810761)) (node (lf 1013431976714764496) (lf 1008926171352268890) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1319057) (lf 3449251) (lf 8560027928508030550048) (lf 1319057)) (node (lf 11745452199) (lf 1008889886126374936) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 7822338321638029361206) (lf 53331750395977) (lf 53331750395977)) (node (lf 13282160193960349040712) (lf 1103469879971020826) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7896026202252887867526) (lf 837768495797583924) (lf 8560289157077627813956) (lf 7896026202252887867526)) (node (lf 1107989974220161174) (lf 1144000075715772444) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038939215052822) (lf 105559827742784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023635) (lf 7453115184498247565320) (lf 2023635) (lf 2023635))) (node (node (lf 121506572230805) (lf 112159246712908) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953567392) (lf 9371900847131911159852) (lf 12953567392) (lf 12953567392)) (node (lf 122610245066955) (lf 123152013983816) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 8560181037701221892104) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3375389) (lf 7453151215494289850380) (lf 548899)) (node (lf 53328528793629) (lf 119855828107354) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042054213) (lf 1080958476622889004) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690034775) (lf 981896877006602316) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112709673787525) (lf 3539285) (lf 8781370837496880168982) (lf 112709673787525)) (node (lf 15503515811) (lf 8855256894083166552088) (lf 15503515811) (lf 15503515811)) (node (lf 981897982156300482) (lf 8855419039062914973748) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1892455) (lf 139646433427556) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 837753102634795032) (lf 7305793448880598712356) (lf 29139004497941)) (node (lf 1974417) (lf 6715425576528734748700) (lf 1974417) (lf 1974417)) (node (lf 1728595) (lf 1008906380142968886) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1103509463061299236) (lf 1957999) (lf 1957999))) (node (node (lf 5972893705) (lf 918834388602028086) (lf 5972893705) (lf 5972893705)) (node (lf 34638576050203) (lf 819749696892747820) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 8486466149786613104704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 7674521149379438624776) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 7305631306099873546252) (lf 2483101701)) (node (lf 123705863938193) (lf 126451891093515) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 837768491569725492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025162959) (lf 1008922872817385556) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 647185) (lf 3408225) (lf 8191210135125922136086) (lf 647185)) (node (lf 127554490237064) (lf 918817891968155672) (lf 127554490237064) (lf 127554490237064)) (node (lf 936861435992506508) (lf 9372026952319524274228) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407277777095) (lf 1103496267042521096) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117108525703317) (lf 819740903148535836) (lf 7969885243834116915238) (lf 117108525703317)) (node (lf 6863008549520194945170) (lf 837755300651417628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369429) (lf 918836583665827898) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718439) (lf 1103500668712976446) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 1035930175722176523) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 864785693166534700) (lf 69823350956087) (lf 69823350956087)) (node (lf 48933972287513) (lf 9372026958916594040896) (lf 48933972287513) (lf 48933972287513)) (node (lf 1720444884026638398) (lf 7231862342004387381256) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 13221798021) (lf 3244351) (lf 8191029990041315360788) (lf 13221798021)) (node (lf 6644097059) (lf 702645112806801432) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852103) (lf 963869282075738164) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401457315920) (lf 1035945568885309526) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 2214731789) (lf 3342703) (lf 7010483408616565243930) (lf 2214731789)) (node (lf 95119165653132) (lf 954846690597830680) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448519) (lf 8855301946572114755638) (lf 14027448519) (lf 14027448519)) (node (lf 9076870067985174806694) (lf 1103492969312894996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 47832447000599) (lf 1008900883591462956) (lf 7969930293024530235454) (lf 47832447000599)) (node (lf 3691307031) (lf 963856088875843612) (lf 3691307031) (lf 3691307031)) (node (lf 9002984002601856041108) (lf 1035930175722520634) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124957392) (lf 1103512764549021776) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1286173) (lf 105561169854475) (lf 1286173) (lf 1286173)) (node (lf 140200551866551) (lf 8043699245025388494892) (lf 140200551866551) (lf 140200551866551)) (node (lf 123159866687640) (lf 981902372551442504) (lf 123159866687640) (lf 123159866687640)) (node (lf 3350935) (lf 7969849198544423469064) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277830) (lf 3457353) (lf 8560226080294565445652) (lf 9740205143287027277830)) (node (lf 10773348923200854310916) (lf 810731500642664472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485877828) (lf 8265096207105371308084) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1013430876934635680) (lf 9371981937213971415130) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1543675923) (lf 3187075) (lf 7305793446681575456800) (lf 1543675923)) (node (lf 16040452263) (lf 1035911484024848408) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 918834387595395126) (lf 53331750363153) (lf 53331750363153)) (node (lf 16108036326) (lf 1103472079396962336) (lf 16108036326) (lf 16108036326))) (node (node (lf 18143619768341) (lf 918833289090400308) (lf 7969930297422576746566) (lf 18143619768341)) (node (lf 4362526773) (lf 810742495758942252) (lf 4362526773) (lf 4362526773)) (node (lf 135804653084887) (lf 1144019866924679232) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 8781280757807751200776) (lf 1728691) (lf 1728691))) (node (node (lf 720662262378037388) (lf 116557293060180) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644342851) (lf 8486466138791496826924) (lf 6644342851) (lf 6644342851)) (node (lf 999920078253867162) (lf 126450683117640) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 7969930263337716285448) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 8559955859918876213260) (lf 1335429)) (node (lf 53328528777233) (lf 1035951066443415563) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 819754093060210740) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701903) (lf 112158239916108) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 95118293049477) (lf 3490135) (lf 7305658333195195957270) (lf 95118293049477)) (node (lf 127005875298467) (lf 837753098406936600) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 8486511179185817124916) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273252903) (lf 1103458883646619656) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46732801187861) (lf 963853892201398296) (lf 8560226089090658467876) (lf 46732801187861)) (node (lf 3691421747) (lf 7896017197248293535772) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 100063612010550) (lf 5839151123) (lf 5839151123)) (node (lf 13503521126143398363182) (lf 1103490771497566246) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 88520954929289) (lf 1008906381149601846) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414162721943142426) (lf 7084387488397454164012) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882133) (lf 981890278594658368) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 8781325793804024987656) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 8560172032700990390284) (lf 2483200005)) (node (lf 123708011454617) (lf 131949449314315) (lf 123708011454617) (lf 123708011454617)) (node (lf 127007486173379) (lf 7527136372163099492404) (lf 127007486173379) (lf 127007486173379)) (node (lf 140202699612375) (lf 116556286427220) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 647199) (lf 3539297) (lf 7674728322658879438870) (lf 647199)) (node (lf 11745468587) (lf 83569595187224) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 7896044233139708969014) (lf 1695823) (lf 1695823)) (node (lf 131407143526599) (lf 1103512759717183496) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516339626117) (lf 963856091224653852) (lf 8781587019075087368230) (lf 99516339626117)) (node (lf 3557072917) (lf 864776897073512476) (lf 3557072917) (lf 3557072917)) (node (lf 1531272257522515988) (lf 1144016568389795898) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114718383) (lf 1103496271069052996) (lf 17114718383) (lf 17114718383))) (node (node (lf 85231410240267290920763402) (lf 918839882200645639) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705567) (lf 9371810775139363586092) (lf 69823216705567) (lf 69823216705567)) (node (lf 66526963769369) (lf 981896874993221704) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203773386943) (lf 7010510420318724866056) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 188423) (lf 3440961) (lf 7305604288900155785236) (lf 188423)) (node (lf 12013838499) (lf 7084324427007554584600) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1035926877187407924) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025212113) (lf 8855473100950141190230) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 5436088337) (lf 3391859) (lf 8560009910810986151962) (lf 5436088337)) (node (lf 7449468971) (lf 8265105198911463276568) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 954863182198407222) (lf 14966972619) (lf 14966972619)) (node (lf 57731273498697) (lf 1103469879702585366) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84023517546408279848181766) (lf 1080958477629521964) (lf 8560289153779092930622) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 8855446047466539712540) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775721031) (lf 1035930176930496570) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 1103509466953613406) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 123154362794056) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287689398) (lf 918828890037256236) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1558297154224275530) (lf 117655797940296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 7674728314962298044424) (lf 3211529) (lf 3211529)))) (node (node (node (lf 684626317392527492) (lf 3260747) (lf 5903651740395191353366) (lf 684626317392527492)) (node (lf 12148121765) (lf 8264952076524132401176) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 954862085102796852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007363) (lf 1035951066443448416) (lf 15504007363) (lf 15504007363))) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 7969885240535582031904) (lf 82814444134824463330082835)) (node (lf 16174669997) (lf 8855473066865280729112) (lf 16174669997) (lf 16174669997)) (node (lf 123709085573325) (lf 8855392018564662329398) (lf 123709085573325) (lf 123709085573325)) (node (lf 15235375275) (lf 1103490771094913056) (lf 15235375275) (lf 15235375275))) (node (node (lf 2214797335) (lf 98965107015732) (lf 8781623065464292442182) (lf 2214797335)) (node (lf 8120705079) (lf 8043591158634331406380) (lf 8120705079) (lf 8120705079)) (node (lf 122609976631495) (lf 8855355995265201438784) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543))) (node (node (lf 990879889489035404) (lf 116557293224020) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624713411) (lf 981879283478380588) (lf 13624713411) (lf 13624713411)) (node (lf 15101305051) (lf 1080990361923141704) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 8560262102494514708488) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3293463) (lf 5903624713299868942348) (lf 286725)) (node (lf 2080595991) (lf 1035945571099918422) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 1008900882584829996) (lf 15235342531) (lf 15235342531)) (node (lf 15101305037) (lf 7896161338824648720460) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3244369) (lf 7010483406417541988374) (lf 1155085)) (node (lf 56628540203047) (lf 6863008534118911098904) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 8486466143189543338036) (lf 13893214411) (lf 13893214411)) (node (lf 6778806341) (lf 9372026976508780085344) (lf 6778806341) (lf 6778806341))) (node (node (lf 10403111059) (lf 98965106622475) (lf 8560226086891635212320) (lf 10403111059)) (node (lf 1417361) (lf 6862963500321660567580) (lf 1417361) (lf 1417361)) (node (lf 132505178579089) (lf 8855401025763917086774) (lf 132505178579089) (lf 132505178579089)) (node (lf 130857051963562) (lf 1103473179177041956) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 18143619751945) (lf 98965107179572) (lf 8191327260602071187536) (lf 18143619751945)) (node (lf 8120705049) (lf 810742498980167724) (lf 8120705049) (lf 8120705049)) (node (lf 135804653068439) (lf 954868680830386240) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 5903633718300100444168) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335443) (lf 3195173) (lf 6272586616372495335436) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 126450683117579) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 116561454579844) (lf 8264961099116549947444) (lf 116561454579844) (lf 116561454579844)) (node (lf 105784551419033653416149022) (lf 963886875201421396) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 918820095555379332) (lf 3490139) (lf 8560036930209727168534) (lf 918820095555379332)) (node (lf 1368201) (lf 7822284261949826400280) (lf 1368201) (lf 1368201)) (node (lf 114912724082885) (lf 1080962874132430900) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563847118798918) (lf 1103472077786349576) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 99516071190675) (lf 1035911484024225803) (lf 7674701309857208188966) (lf 99516071190675)) (node (lf 12148170915) (lf 810733702887145500) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 9372026953419035902006) (lf 14698602707) (lf 14698602707)) (node (lf 16175194319) (lf 1103512761730449446) (lf 16175194319) (lf 16175194319))) (node (node (lf 119307280490633) (lf 1080963975187660854) (lf 119307280490633) (lf 119307280490633)) (node (lf 104466155454634) (lf 9371783753541599313964) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526426882121) (lf 1035933474257403968) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007261) (lf 7010483398720960593928) (lf 2007261) (lf 2007261)))) (node (node (node (lf 11074084997) (lf 3309881) (lf 8191264172823892541452) (lf 11074084997)) (node (lf 1008911880453062800) (lf 6715317487938654404632) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035945575395639430) (lf 864790091213045812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1144037465621479630) (lf 981902373222563926) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1695889) (lf 3424615) (lf 8560181045397803286550) (lf 1695889)) (node (lf 837765199746654370) (lf 7822338305145354944536) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 7527136373262611120182) (lf 5302214727) (lf 5302214727)) (node (lf 131407143297191) (lf 1103490769752735756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7822122132367603810436) (lf 85770967646236) (lf 8191327239711350259754) (lf 7822122132367603810436)) (node (lf 1098977826827436180) (lf 1080949679992668188) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510330785989) (lf 954865383637680186) (lf 121510330785989) (lf 121510330785989)) (node (lf 62129856913489) (lf 1103496271203270726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120409073885339) (lf 105559827677191) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405495) (lf 1008900880974020652) (lf 106115691405495) (lf 106115691405495)) (node (lf 119311441764505) (lf 112158239719496) (lf 119311441764505) (lf 119311441764505)) (node (lf 1148553160883421374) (lf 8560036922513145774088) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1368199) (lf 3227973) (lf 7674701299961603538964) (lf 1368199)) (node (lf 12013887651) (lf 8264916047727113371672) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 7896125296833490157620) (lf 57730333745221) (lf 57730333745221)) (node (lf 123709890961569) (lf 1144031961552978006) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10805715081) (lf 3375481) (lf 8191246166121964421146) (lf 10805715081)) (node (lf 1433767) (lf 8265123213309972791320) (lf 1433767) (lf 1433767)) (node (lf 8781650092566125297862) (lf 1080963973643829302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454227529) (lf 1103490770423824406) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 118209782145171) (lf 819754091852234759) (lf 7969930296323065118788) (lf 118209782145171)) (node (lf 135801968320663) (lf 1144000075715608604) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 963875879145504832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007251) (lf 5903588682303826657288) (lf 2007251) (lf 2007251))) (node (node (lf 1279039888305586188) (lf 9060679752) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4362592289) (lf 8486457131592242069548) (lf 4362592289) (lf 4362592289)) (node (lf 122610379350219) (lf 1080983764853276744) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 7674737322161552801800) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3244315) (lf 7010429357724455305228) (lf 548875)) (node (lf 6375596055) (lf 1144031962157006934) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1144008871808630828) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 8043744298613848326220) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 7969714098252183502870) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 7896026202248525037592) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893198019) (lf 8265123228703135580212) (lf 13893198019) (lf 13893198019)) (node (lf 57731139018789) (lf 1144040757645852772) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161240211) (lf 774702707851493400) (lf 7674593222366639472676) (lf 14161240211)) (node (lf 16174653585) (lf 774704904525938716) (lf 16174653585) (lf 16174653585)) (node (lf 1080978823360118928) (lf 981884782378696758) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 827469) (lf 1103496268921569316) (lf 827469) (lf 827469))) (node (node (lf 2214797321) (lf 864791193073483830) (lf 2214797321) (lf 2214797321)) (node (lf 1405189058732654616) (lf 819749695013699628) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 9076798002144061571222) (lf 9371900858127027437632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 7231799291609604079624) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1089541) (lf 3211559) (lf 6272613637970259607564) (lf 1089541)) (node (lf 88521223381137) (lf 1080990363466727526) (lf 88521223381137) (lf 88521223381137)) (node (lf 47833655337027) (lf 819754096281436212) (lf 47833655337027) (lf 47833655337027)) (node (lf 123710025195735) (lf 981901275053113428) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 139275) (lf 3318163) (lf 7453340372176197894166) (lf 139275)) (node (lf 1908901) (lf 8855301930079440338968) (lf 1908901) (lf 1908901)) (node (lf 112713566560397) (lf 1035926878395613236) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608643271) (lf 1103489669972656136) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117110136283283) (lf 774704900767711239) (lf 7305793449980110340134) (lf 117110136283283)) (node (lf 12282388627) (lf 819740900799725596) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 7896071256936496496698) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058031) (lf 1103509463463952426) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972861642219094152) (lf 864793392096739386) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 7896071249239915102252) (lf 1564735) (lf 1564735)) (node (lf 66526963769429) (lf 1035933475465379904) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640414) (lf 7969714090555602108424) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 5903633724897170210836) (lf 13221601413)) (node (lf 2885984291) (lf 7895909108658213191704) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 9371810779537410097204) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332690018385) (lf 1008923970986836054) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 113261375783046) (lf 3260783) (lf 8191327228716233981974) (lf 113261375783046)) (node (lf 11611234469) (lf 918817894920978456) (lf 11611234469) (lf 11611234469)) (node (lf 7449731143) (lf 8265006136212335362102) (lf 7449731143) (lf 7449731143)) (node (lf 8781695141208057757862) (lf 1103509461450686476) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7822230220957885309060) (lf 864785695515344940) (lf 8560172060188781084734) (lf 7822230220957885309060)) (node (lf 3691405335) (lf 954848889621086236) (lf 3691405335) (lf 3691405335)) (node (lf 121510330671253) (lf 9371909862027747311674) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194345) (lf 1103509465611436106) (lf 16175194345) (lf 16175194345))) (node (node (lf 119859250954395) (lf 1035933474257109003) (lf 119859250954395) (lf 119859250954395)) (node (lf 140200686117047) (lf 94566053642284) (lf 140200686117047) (lf 140200686117047)) (node (lf 1008925627905638552) (lf 1080980466318344264) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3252619) (lf 7231979435594699227144) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760533807327459983364) (lf 3260743) (lf 8191246162823429537812) (lf 79791760533807327459983364)) (node (lf 55528357404707) (lf 9371720692151699734552) (lf 55528357404707) (lf 55528357404707)) (node (lf 48933703852041) (lf 918833288083767348) (lf 48933703852041) (lf 48933703852041)) (node (lf 1013431976714764448) (lf 1035947767908565082) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 14027071633) (lf 3473785) (lf 8560036935707285307424) (lf 14027071633)) (node (lf 12819226795) (lf 8855446045267516456984) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 8265060179407863906358) (lf 62127843418185) (lf 62127843418185)) (node (lf 13282196222757368004680) (lf 1103472078994309146) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 963870386017198214) (lf 864790093561856052) (lf 7674755370644922777670) (lf 963870386017198214)) (node (lf 1107986125593821334) (lf 6715425585324827770924) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610110882003) (lf 1035933474257174592) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 7674476113383164837896) (lf 2023603) (lf 2023603))) (node (node (lf 88521223348365) (lf 963886877550231636) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 8043744281021662281772) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 1080987063388209224) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 8781541966586139164680) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 7674512144379207122956) (lf 77978150488493595035746308)) (node (lf 18143888220177) (lf 1144034160575987719) (lf 18143888220177) (lf 18143888220177)) (node (lf 46734143692805) (lf 9372026947921477763116) (lf 46734143692805) (lf 46734143692805)) (node (lf 53332690034767) (lf 1008918474770874444) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 95118293082253) (lf 3359063) (lf 7305649325995941199894) (lf 95118293082253)) (node (lf 12282355879) (lf 819738703118647320) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 981883682867068980) (lf 1679437) (lf 1679437)) (node (lf 57731273482311) (lf 1080990362460094566) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 46731190542357) (lf 864774700399067160) (lf 7674728330355460833316) (lf 46731190542357)) (node (lf 16174817425) (lf 7084360458003596869660) (lf 16174817425) (lf 16174817425)) (node (lf 5839167571) (lf 9371954895824997842998) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 1103475378334548006) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520954929301) (lf 954863185621057590) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629418) (lf 8855256905078282829868) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777753) (lf 8855401031261475225664) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 7969669054559328321544) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 7969849200743446724620) (lf 4630585349)) (node (lf 123708011454621) (lf 1144040758250029158) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 8264979113515059462196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140202833862871) (lf 9371954912317672259668) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 385035) (lf 3440993) (lf 8560145016600784257046) (lf 385035)) (node (lf 1400875) (lf 954846689523990552) (lf 1400875) (lf 1400875)) (node (lf 990906280989769868) (lf 1144013269855305780) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407277777063) (lf 1103500665089097736) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 99516071190661) (lf 85770967253020) (lf 8191246172719034187814) (lf 99516071190661)) (node (lf 1482805) (lf 864776895194464284) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 102261292859450) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911055) (lf 1103509464806129726) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738724379) (lf 102263642062906) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956063) (lf 8486367059599694495788) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526426865689) (lf 1144019866925072448) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310388959) (lf 7305649318299359805448) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 7231862348606289805445) (lf 3277119) (lf 8559964871516177481748) (lf 7231862348606289805445)) (node (lf 6644129827) (lf 6641602569237720039448) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874311) (lf 981883680853655604) (lf 57729796874311) (lf 57729796874311)) (node (lf 1585320401457315872) (lf 1080981565830103126) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 5435957261) (lf 3457393) (lf 7231844337501482516506) (lf 5435957261)) (node (lf 1433647) (lf 8855392002071987912728) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 864791192066850870) (lf 14966989007) (lf 14966989007)) (node (lf 1908841) (lf 1103496267847827476) (lf 1908841) (lf 1908841))) (node (node (lf 84022336846697872777953286) (lf 94567060504620) (lf 8560226103384309628990) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 963856090218020892) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 1080966172667314234) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974947) (lf 1103503968992739416) (lf 974947) (lf 974947))) (node (node (lf 18143888236565) (lf 1144019867529101376) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866543) (lf 8265060173910305767468) (lf 140200551866543) (lf 140200551866543)) (node (lf 123159866671256) (lf 1008923970718318664) (lf 123159866671256) (lf 123159866671256)) (node (lf 3482023) (lf 8560145008904202862600) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9731907717) (lf 3162443) (lf 8191327227616722354196) (lf 9731907717)) (node (lf 10773348927598900822020) (lf 7527082313574408159256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527523827993837576) (lf 954862083760619572) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1859683) (lf 1080983765390327898) (lf 1859683) (lf 1859683))) (node (node (lf 1812111379) (lf 3219847) (lf 7674728328156437577760) (lf 1812111379)) (node (lf 16040583343) (lf 1080947480969642008) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 7896161326730020814902) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040878283) (lf 1103473178908606496) (lf 16040878283) (lf 16040878283))) (node (node (lf 13745439023113) (lf 954862086109429812) (lf 8560226107782356140102) (lf 13745439023113)) (node (lf 3691421721) (lf 7527082324569524437036) (lf 3691421721) (lf 3691421721)) (node (lf 122610110881943) (lf 7896125303430559924288) (lf 122610110881943) (lf 122610110881943)) (node (lf 1108019663920054450) (lf 5534689829625983565832) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 990879889489084564) (lf 1035944471588290644) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033746499) (lf 8855401020266358947884) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253801626) (lf 131948912345160) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 8560226073697495678984) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 8781316788803793485836) (lf 1597573)) (node (lf 53330676293661) (lf 1080987064931844192) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 7527091336166825705524) (lf 117111747289221) (lf 117111747289221)) (node (lf 69825498701855) (lf 1144026463994675276) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 112710479093893) (lf 3277145) (lf 7453232285785140805654) (lf 112710479093893)) (node (lf 127005875364007) (lf 837753100285984792) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 8855446060660679245876) (lf 42336231399437) (lf 42336231399437)) (node (lf 61029808365607) (lf 1103463281693196296) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 46732801122309) (lf 981868290710913048) (lf 8560262117887677497380) (lf 46732801122309)) (node (lf 3959857203) (lf 8264952078723155656732) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 1144014369366769718) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332299202606) (lf 1103496269055787046) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 119307817394327) (lf 100064618643510) (lf 119307817394327) (lf 119307817394327)) (node (lf 11584834533905444192282) (lf 837764093523214380) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 48934106603545) (lf 981890279936835648) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144050110474928310) (lf 5903651732698609958920) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 7674737324360576057356) (lf 4630683653)) (node (lf 123708011454609) (lf 1144046255808168048) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023044291) (lf 7822284277342989189172) (lf 127008023044291) (lf 127008023044291)) (node (lf 140202699612367) (lf 1144030862041186388) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 647215) (lf 3375461) (lf 8560172038198548529174) (lf 647215)) (node (lf 11611234467) (lf 1035911484024619032) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 8264979114614571089974) (lf 5436465227) (lf 5436465227)) (node (lf 131407143526567) (lf 1103463281961631756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108525670533) (lf 85770967482396) (lf 8191327237512327004198) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 8855301932278463594524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12544182333624451366932) (lf 918836585276473402) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203773452495) (lf 1103500669115629636) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 85232590831888008332066826) (lf 918839882200645643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 918828887084433452) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526426767385) (lf 1008918473160097864) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204243271902) (lf 7231871349203642138632) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 319495) (lf 3506497) (lf 7010483405318030360596) (lf 319495)) (node (lf 15235063971) (lf 774702703623634968) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 1080962874132201524) (lf 57729259986953) (lf 57729259986953)) (node (lf 123710025179345) (lf 1035945570093285462) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9731940489) (lf 3424627) (lf 7969849208440028119066) (lf 9731940489)) (node (lf 4228243495) (lf 963853889852588056) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 963870381587365942) (lf 16040714443) (lf 16040714443)) (node (lf 66528037642343) (lf 1103472078725873686) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84023517546408279781031942) (lf 1080958476085461003) (lf 7674737355146901635140) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 1008892086491807772) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 1080966173204283450) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 1103512766159634536) (lf 679987) (lf 679987))) (node (node (lf 10477894764999764770828) (lf 9060515912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1144019871287689390) (lf 9371864818334892130348) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1558297154224275482) (lf 1144031961552699464) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 7969876220142187741192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106507) (lf 3293515) (lf 7010456384819777716246) (lf 106507)) (node (lf 11611185285) (lf 810731502521712664) (lf 11611185285) (lf 11611185285)) (node (lf 12175202411205714526218) (lf 9371900851529957670964) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15504007331) (lf 1080987063388242016) (lf 15504007331) (lf 15504007331))) (node (node (lf 10134659219) (lf 3408255) (lf 8191246169420499304480) (lf 10134659219)) (node (lf 1581231) (lf 1035911485232824344) (lf 1581231) (lf 1581231)) (node (lf 132505178595533) (lf 954863184614424630) (lf 132505178595533) (lf 132505178595533)) (node (lf 15973761226) (lf 1103496268653133856) (lf 15973761226) (lf 15973761226))) (node (node (lf 48930482233367) (lf 98962757812235) (lf 8560289158177139441734) (lf 48930482233367)) (node (lf 8120623129) (lf 8264952087519248678956) (lf 8120623129) (lf 8120623129)) (node (lf 122609976631447) (lf 918839885153534016) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 7305577260705321746440) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846491) (lf 1144030862645379156) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 8855419034664868462636) (lf 14161584323) (lf 14161584323)) (node (lf 14832853205) (lf 126451891093576) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 8560289124092278980616) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 548869) (lf 3326231) (lf 6051198665889813790732) (lf 548869)) (node (lf 4228112411) (lf 1035945568885194763) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1035922479141126188) (lf 14161633475) (lf 14161633475)) (node (lf 15101304989) (lf 954875277900152908) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957921293) (lf 3342673) (lf 7231844335302459260950) (lf 24740957921293)) (node (lf 10846928735012479320070) (lf 7084369463003828371480) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 8855401024664405458996) (lf 120410282221763) (lf 120410282221763)) (node (lf 6778806309) (lf 1144037459111116896) (lf 6778806309) (lf 6778806309))) (node (node (lf 12013723795) (lf 116557292929035) (lf 8191327234213792120864) (lf 12013723795)) (node (lf 1974445) (lf 774704902646890524) (lf 1974445) (lf 1974445)) (node (lf 132506252353681) (lf 963870383869182006) (lf 132506252353681) (lf 132506252353681)) (node (lf 925797) (lf 1103486373316771876) (lf 925797) (lf 925797))) (node (node (lf 2214797333) (lf 98964099989515) (lf 8560262142076933308496) (lf 2214797333)) (node (lf 1405158271735988248) (lf 9371756731943835041836) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 135804116066455) (lf 8486457142587358347328) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 6051207670890045292552) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597587) (lf 3227941) (lf 7010456379322219577356) (lf 1597587)) (node (lf 87046201075363972919820312) (lf 131950455947364) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 954875284410613892) (lf 819754094939258932) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 105785658228184424664121374) (lf 8855401042256591503444) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 918828891648401540) (lf 3539291) (lf 8781397859094644441110) (lf 918828891648401540)) (node (lf 1908903) (lf 7896071238244798824472) (lf 1908903) (lf 1908903)) (node (lf 121510062301387) (lf 98964100382772) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214755541699262988326) (lf 1103473177297993736) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117108257235091) (lf 1080947482513244184) (lf 7969849215037097885734) (lf 117108257235091)) (node (lf 12148170899) (lf 7084369465202851627036) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1144014369366933558) (lf 14430134467) (lf 14430134467)) (node (lf 16175194287) (lf 1103489672254357546) (lf 16175194287) (lf 16175194287))) (node (node (lf 119307817394313) (lf 100064618807350) (lf 119307817394313) (lf 119307817394313)) (node (lf 104466155454618) (lf 864785691287486508) (lf 104466155454618) (lf 104466155454618)) (node (lf 48934106505241) (lf 1080969471202197568) (lf 48934106505241) (lf 48934106505241)) (node (lf 1999068) (lf 7231844327605877866504) (lf 1999068) (lf 1999068)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 8560226075896518934540) (lf 13221568645)) (node (lf 1008911880453030032) (lf 7084252369413516525592) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1035945575865442438) (lf 8486367063997741006900) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1144037465621446862) (lf 8855419057754612645974) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 1433735) (lf 3457383) (lf 8560199059796312801302) (lf 1433735)) (node (lf 1417261) (lf 8265060162915189489688) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 7822284278442500816950) (lf 6375989323) (lf 6375989323)) (node (lf 135805189808295) (lf 1103492968776024076) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7822230220957885309074) (lf 1144000076319801372) (lf 7305793463174249873470) (lf 7822230220957885309074)) (node (lf 134152566636692) (lf 85769960620060) (lf 134152566636692) (lf 134152566636692)) (node (lf 121510599237829) (lf 9371900854828492554298) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584161873) (lf 1103500669249847366) (lf 7584161873) (lf 7584161873))) (node (node (lf 120409073868947) (lf 105562176782400) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 94564711465004) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709622509721) (lf 963886874261880904) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 7305676339897124077576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3162439) (lf 8560145015501272629268) (lf 1630343)) (node (lf 15235113123) (lf 774702705502683160) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 8265060178308352278580) (lf 48933166948361) (lf 48933166948361)) (node (lf 123709890896033) (lf 1008926170010091610) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187977) (lf 3408249) (lf 8560181047596826542106) (lf 1187977)) (node (lf 1564847) (lf 8486484142194890063896) (lf 1564847) (lf 1564847)) (node (lf 1712209) (lf 100063611781174) (lf 1712209) (lf 1712209)) (node (lf 66527500738633) (lf 1103496267982045206) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 819738705199775878) (lf 819754097288069172) (lf 8560226106682844512324) (lf 819738705199775878)) (node (lf 855784546461073558) (lf 1035913684256079900) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038939215151126) (lf 981890277923422272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007219) (lf 6124949611188743929864) (lf 2007219) (lf 2007219))) (node (node (lf 88521223397525) (lf 139647037456456) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 8855392013067104190508) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610379350171) (lf 119854821228616) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 7969885227341442498568) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3277083) (lf 7231790286609372577804) (lf 286739)) (node (lf 6375858207) (lf 1144031961552699403) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 8855473077860397006892) (lf 46734412161093) (lf 46734412161093)) (node (lf 8265136760400524181660) (lf 963882478497087564) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 81000833945388945089052676) (lf 3473749) (lf 8191075027137100775446) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 8264961083723387158552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 981883681524891700) (lf 14698537163) (lf 14698537163)) (node (lf 6778560549) (lf 131949449314404) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 810731504870522904) (lf 7969849213937586257956) (lf 7748434236364146507923)) (node (lf 1581201) (lf 8486276978811053899804) (lf 1581201) (lf 1581201)) (node (lf 1080987069898670224) (lf 1008906378800791606) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 827437) (lf 1103500666968145956) (lf 827437) (lf 827437))) (node (node (lf 48930482233353) (lf 864791188308672523) (lf 48930482233353) (lf 48930482233353)) (node (lf 1531963) (lf 7527091331768779194412) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 8265105220901695832128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 7305586267904576503816) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 872488965) (lf 3227943) (lf 7010483400919983849484) (lf 872488965)) (node (lf 106113677893785) (lf 1080990361923141643) (lf 106113677893785) (lf 106113677893785)) (node (lf 56630687899719) (lf 9371765743541136310324) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025195727) (lf 1008922871475208276) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 253969) (lf 3342687) (lf 7674701301061115166742) (lf 253969)) (node (lf 15637717129) (lf 864774699392434200) (lf 15637717129) (lf 15637717129)) (node (lf 114912724033677) (lf 9371981916323250487348) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608643239) (lf 1103490769484300296) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 86321931657349) (lf 774704900767711243) (lf 7674728331454972461094) (lf 86321931657349)) (node (lf 12550824099) (lf 8855256896282189807644) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 864793389747929146) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735759) (lf 1103489673596534846) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 972865490711134344) (lf 954865384644313146) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356244535) (lf 8043645201829859950636) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287332377) (lf 9371981922920320254016) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563640382) (lf 8560009900915381501960) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 7305586274501646270484) (lf 11074183301)) (node (lf 2886000675) (lf 702645111464624152) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 918833285130944564) (lf 57729259987013) (lf 57729259987013)) (node (lf 53332689952801) (lf 8855446079352376918102) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187857) (lf 3285391) (lf 8560262110191096102934) (lf 1187857)) (node (lf 11611234445) (lf 7896161310237346398232) (lf 11611234445) (lf 11611234445)) (node (lf 7449862223) (lf 864791190724673590) (lf 7449862223) (lf 7449862223)) (node (lf 9076843046387410583718) (lf 1103489670777962516) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1237015) (lf 954857688062918700) (lf 7674737351848366751806) (lf 1237015)) (node (lf 4228309031) (lf 954848890963263516) (lf 4228309031) (lf 4228309031)) (node (lf 9003002018649834406084) (lf 8855446063959214129210) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194321) (lf 1103500669920936016) (lf 16175194321) (lf 16175194321))) (node (node (lf 981886983818403986) (lf 1080969472745799744) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 140200686117039) (lf 1144008871808401452) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008925627905638552) (lf 116556286296136) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260675) (lf 7305766411889671651336) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205138888510980100) (lf 3293511) (lf 8560181044298291658772) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 6715425574329711493144) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 9371864822732938641460) (lf 57729796874249) (lf 57729796874249)) (node (lf 1013431976714698912) (lf 1080983764853358682) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1712273) (lf 3506553) (lf 7969849211738563002400) (lf 1712273)) (node (lf 16040452267) (lf 1008889887468552216) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 918834386253217846) (lf 62128917192781) (lf 62128917192781)) (node (lf 13282196226605860044872) (lf 1103490770692259866) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 963870385950048390) (lf 864790088797028363) (lf 8191264204709729747014) (lf 963870385950048390)) (node (lf 1107989974220062870) (lf 6862999537914772619308) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748167) (lf 1080969471201968192) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 7969624018563054534664) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682645) (lf 981901276059746388) (lf 121506840682645) (lf 121506840682645)) (node (lf 4765294659) (lf 8265105209906579554348) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 123153356161096) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7674755336560062316552) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 7969660049559096819724) (lf 1106053)) (node (lf 35736342732825) (lf 1144034161180262490) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 1144008871808794668) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825498701915) (lf 1035940071327170636) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 112710479126669) (lf 3408215) (lf 7674584207470803320854) (lf 112710479126669)) (node (lf 15503581351) (lf 9371765728147973521432) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 9371927873127721943092) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029942616135) (lf 1144040757646000230) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 46732801155093) (lf 83571943997464) (lf 7674737337554715590692) (lf 46732801155093)) (node (lf 1080969475363537040) (lf 810733699665920028) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 6107603027) (lf 1035927976699265078) (lf 6107603027) (lf 6107603027)) (node (lf 69826438291535) (lf 1103486373450989606) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 84122774184073) (lf 963870384875814966) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814629402) (lf 819749698234925100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287348821) (lf 963875881427320896) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 8191029983444245594120) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 8560145011103226118156) (lf 1409392645)) (node (lf 106113677861009) (lf 1144040757645852683) (lf 106113677861009) (lf 106113677861009)) (node (lf 98531217821735768159698950) (lf 837768494790950964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202833862863) (lf 1035944469373681748) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 647179) (lf 3490145) (lf 8781505945485701529622) (lf 647179)) (node (lf 10994466657705893576714) (lf 963853888912949272) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990904631520952460) (lf 837769591081353270) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 135805324288199) (lf 1103503963624030216) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 117108257235077) (lf 918820094950866972) (lf 8560181054193896308774) (lf 117108257235077)) (node (lf 3557187621) (lf 7527136358968959959068) (lf 3557187621) (lf 3557187621)) (node (lf 48933972254741) (lf 1080966172667084858) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 1103490773510832196) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738740763) (lf 1144016568994218042) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705591) (lf 8855301941074556616748) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526963769417) (lf 954875276826345544) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388927) (lf 7674584199774221926408) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1105927) (lf 3309887) (lf 7010456383720266088468) (lf 1105927)) (node (lf 11208532131) (lf 6715389545532692463640) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 1008905279020531764) (lf 44535120453641) (lf 44535120453641)) (node (lf 12986944728738332016672) (lf 117655798054998) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 2214731785) (lf 3482023) (lf 7305631313796454940698) (lf 2214731785)) (node (lf 3154468903) (lf 954846691940007960) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 9371810780636921724982) (lf 16040730831) (lf 16040730831)) (node (lf 62129454243941) (lf 1103500665894404116) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84023517438318590189256710) (lf 1035922479140667403) (lf 8191327250706466537534) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 8486484144393913319452) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834291348) (lf 102262635266106) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974931) (lf 1103509466550960216) (lf 974931) (lf 974931))) (node (node (lf 18143888236557) (lf 116557292929096) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 918828888695078956) (lf 140200551833775) (lf 140200551833775)) (node (lf 1794139) (lf 117654455763016) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 7305793433487435923464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10268778629) (lf 3195211) (lf 8560262109091584475156) (lf 10268778629)) (node (lf 11611185315) (lf 7822230218754297856024) (lf 11611185315) (lf 11611185315)) (node (lf 99135754527527676485861384) (lf 8486457135990288580660) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6913040483) (lf 9372026973210245202010) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812127763) (lf 3416479) (lf 8560172043696106668064) (lf 1812127763)) (node (lf 1433773) (lf 83570937593880) (lf 1433773) (lf 1433773)) (node (lf 101553901283135817486237712) (lf 8265096208204882935862) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040878251) (lf 1103475377931894816) (lf 16040878251) (lf 16040878251))) (node (node (lf 1677910037) (lf 963869285364187188) (lf 8191327255104513048646) (lf 1677910037)) (node (lf 8120623157) (lf 7822230229749414133804) (lf 8120623157) (lf 8120623157)) (node (lf 135804250415303) (lf 8265060184905422045248) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007253) (lf 5682263782215928414216) (lf 2007253) (lf 2007253))) (node (node (lf 990879889489084556) (lf 1035944469373550603) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570617411) (lf 963864886311043116) (lf 5570617411) (lf 5570617411)) (node (lf 990912328639266970) (lf 8053882952) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522835) (lf 8781587002582412951560) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 7305586270103599759372) (lf 1204359)) (node (lf 53328528744465) (lf 123154362990688) (lf 53328528744465) (lf 53328528744465)) (node (lf 116561924366530) (lf 7822239241346715402292) (lf 116561924366530) (lf 116561924366530)) (node (lf 69825364451415) (lf 1080976068808933452) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 112711552835717) (lf 3359067) (lf 7674593214670058078230) (lf 112711552835717)) (node (lf 8486322024707295297670) (lf 9371783742546483036184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448837) (lf 1008905280631341108) (lf 5436448837) (lf 5436448837)) (node (lf 56631493189671) (lf 1103464381204840456) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 83417800140907063963435012) (lf 1008889888475185176) (lf 7231979452087373643814) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 810733701544968220) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 8855473083357955145782) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538181550126) (lf 1103500667102363686) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 119307280507017) (lf 100062269456395) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911276715) (lf 837764095402262572) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348809) (lf 1008911876358930496) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147497) (lf 7674539163777948139528) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4630814725) (lf 3178809) (lf 7969885229540465754124) (lf 4630814725)) (node (lf 864779649611399312) (lf 139647037456504) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 127008023109831) (lf 7896071253637961613364) (lf 127008023109831) (lf 127008023109831)) (node (lf 140202699579599) (lf 1035944470581657684) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 81605370723245044590002182) (lf 3391845) (lf 7674737329858134196246) (lf 81605370723245044590002182)) (node (lf 12550774955) (lf 1080947480969412632) (lf 12550774955) (lf 12550774955)) (node (lf 5436465223) (lf 837769592960401462) (lf 5436465223) (lf 5436465223)) (node (lf 127008828350631) (lf 1103466580496564236) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136348821) (lf 1035913685262712860) (lf 8560262118987189125158) (lf 117110136348821)) (node (lf 99517816152213) (lf 864776898415689756) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 8855355991966666555450) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203773452463) (lf 1103503967650562116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85232590957989897410068490) (lf 954868683179196480) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608856891422) (lf 954857684640268332) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 103971162662587912732344344) (lf 112156897542216) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140204243271870) (lf 7305658325498614562824) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 581639) (lf 3522881) (lf 7231844334202947633172) (lf 581639)) (node (lf 11476983971) (lf 7822194189957278826520) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 98964100153396) (lf 48933703852101) (lf 48933703852101)) (node (lf 123710025179297) (lf 9371981935014948159574) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10805715085) (lf 3506547) (lf 8191210137324945391642) (lf 10805715085)) (node (lf 7449468967) (lf 8855401009271242670104) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 981884780365283382) (lf 14966972615) (lf 14966972615)) (node (lf 62129454243913) (lf 1103473178237517846) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 100615582834835) (lf 94567060668460) (lf 7969885260326791331908) (lf 100615582834835)) (node (lf 105015642742935) (lf 1035913683048103964) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 1144016568390189114) (lf 52232641470535) (lf 52232641470535)) (node (lf 1666396739890462770) (lf 5460866824533992112136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1279039888305635348) (lf 126452897726536) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019871287656622) (lf 7896161321232462676012) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1558297154224209946) (lf 1008926169741606984) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 8191237149027105013768) (lf 3260681) (lf 3260681)))) (node (node (node (lf 221195) (lf 3342667) (lf 7305604289999667413014) (lf 221195)) (node (lf 12148056197) (lf 8855247886883911794712) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500821782538) (lf 8043744285419708792884) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1859779) (lf 123153356193888) (lf 1859779) (lf 1859779))) (node (node (lf 10403094675) (lf 3441023) (lf 8560181050895361425440) (lf 10403094675)) (node (lf 1974447) (lf 1080947481506611224) (lf 1974447) (lf 1974447)) (node (lf 132506252353743) (lf 9371900852629469298742) (lf 132506252353743) (lf 132506252353743)) (node (lf 15973761194) (lf 1103500666699710496) (lf 15973761194) (lf 15973761194))) (node (node (lf 1677910025) (lf 1035926879402246196) (lf 8191291228506517274698) (lf 1677910025)) (node (lf 4362510361) (lf 810742497637990444) (lf 4362510361) (lf 4362510361)) (node (lf 118211661586583) (lf 9371864829330008408128) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 7969660047360073564168) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846487) (lf 981902375571374166) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 981879284820557868) (lf 15235326147) (lf 15235326147)) (node (lf 14832853197) (lf 131949449314376) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 8781695088973470040072) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p41838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a969528852a613039c06647fb919e1fea983c059247d4c1632f858ea6070204947530190ce1f623e8c05901061f4496e52ff901621a295dd2bb04514bf61fa8480a5f701640c6806b000a0a1a590cb21017d4be616b9242a5ef03bc9794e739ce610bc6f452f590d221de47a8876a5e70b8c06652f1869e0a3a3f5c059017e1fac47987d900de0014966527b8f5618aa435c0bf24f6055a3f7c0bf0fd61fbc47988e30fb221ac036800708614bbe24c84f6a5d7019497552ed88c613d2975c2e501994ba6039929104514b9e32584f8a5cb0d5c41952e381d60332048c02f01214b8607780cca5bb12f402c83f525b94b7e02c92dd88ae10ca96dc30d01994b5e96b80bea5b3220427b52d78fde1f7403747f58fea02fa96ac7ab07854b4e02c817902ad4b463ee88848f9b01643e652bd82f24af2967c7eb017d4b36924828891b723dc46d875ea5970164019806aa4ff0e4c1de525d8c9e13e2419c05924fe22b44198287001e001492e527f80b21f84402927e96432c8414652c98f560f0242ac8cf10a92036400880ca58f018c2ba816890cb238c432487190b221c23f6c7ed017d4b161748752a5874a4411147e98fba1fa2960c5190c26177295fc8fd109323dc42452bd80b2035c0ff822302aa4aee4008820a5730bc41ee527981c20b4493c52b7847619ca95ac21107d54ace031925e8faf1f5c44852b18a221952957c5dd11fa228647b88a091d323ac47447f38fe602fa956c8f7063a21241cb52ab913622e4480488b91ee222a954c31d072d4a9e14a8368a54b238c4179242a5471e1c30c87b0a5430a841b6529f81fe074294ec2a106d14a6e18f83b7072d235606f88d4a533213c43088a70bb923e647d88f924554a5e26b80cca4cf138c322482b81ba20aa41bc0bf24ce20da94ac24f0d420a3a949c8e3105d4a4641087dd91c61f72947c05b017e49ec0ae484791f6211a942c0ed0cd2091a92bc36d07c11f9e47a87e6917b1d7c92b88bca4f3012c051527591ea20da590d279105d2c3e02e92849057010405147d3961e2c841378b5e8fa321c405f87d30fe91f2641588330f921f443ec886f24e94a363f780be8f9b02fc3f587ef0f921f343ec886b24eb49d4037528b91c621aa944c833115a21ba943c4db0c914a161278288a5070fd42b18436a3d7010c8f5528181ee49da93fc06b0006055293ec4d1019949de93b80be9003238c400527b900249e647187eea4ef1fc48f38154a4eb001c21948d583da2352939c05b067605dc1c38155107e1ff647987fca4e3016c01980d702f248fe03580bf247e1f62407c8cf101d49be433881ca4b34964415526d840a055203dc06100f549ae479882a901723d4405486791e6219a934c0bf1016499e47a87eca4a302fc92887f2a4cb088c931c0bf247e2072930c2e707c1497e07e81669007200c4678830a4bb0554035925b8ffa496647987d8a4af23ec46c52558db248f2929c33b007609c2928c287249f1f44419524d85e20db2925c0db0445492641980bf0fa21fca923c2e707b949161f483dca487093c1435241820a074291fc8f30fd5235602480a28fab1f5446a523d8efa1ebc8ccd1990f4548ee39487bea47316dc27886e923fd098613082630ee91f5e3eb88eea46f1ddc3d3523584221952919c079035d48c60b1836ca45f1dfc37087a2a45b06d40ef522b8efa1ec2906d20d108d20ee47b883aa45304c4911c7792445489e0768244a44b1e2c2178564a4470c841a1521ba4361952910c38116fd487e446853a8f131e243d8521d8ca6486e44588f7116548663bb851d0b8a182c0998550a42f1ddc19181390685485628b853aa427167c217917a91bb23743af5211902e2236475888ca41f222444fc8fb113d483647d88e4a41708d433952098aca222444ac8fb11290c0618a83010199481e3068097046607da902c7632349480e17682c4a40317fc24584b0a3ff1e8c8fec6530a2323a447588b48a1314240628510a3f716648fcc5150a7147de00c8027084147d61e483a6a37b160c2bd810ea20710048de43418ef20d0287dd1f521f6115488151f588d6116487c51f3a3e63fcc22a8fe6a3e747bc7fa84591fc921464798850a3e3031412051ef88d6114c7f551e18c8247842c751ed80ce110c3cb8440a3d7018407281a100f547a643691e7919e200a8f2c4430d5a1adc3ba51e386460d028f0c6410f26191212ec0c90055096e12d825d0ee9162e3cb858b00ce136422151df80ce136422051dd8ea60ba48edc4e301994766081852ea3af181425a51d58ed21dbc2c65053a0ea414c2ae906ca3a7039403081a700f547460d185d4915323cc45451cf832a473607e8144a397181425c51c9818209128e3c661238b135428751c381d60c5a8e0c7910de546fe1748740a37b136424945918b221dac2c546678cce1e9a8ddc65b0f4d46e62c6858b0f2e46da8d6c3fb235946de26991b580ce0fe422151b389a6143a8d8c4d50c8946be03080e900f546b625291ab89a2124a8d4c4d30881469e3b291a58c1a1e9a8d1c25f058922fe47b88bea3431d948cfc6050f4d46763b9876b05320db28cdc6c523214666472919791f623e28cac10d0395464e29085230055464612f82eb053d463e30985190bb546368c685a10b4a35a28c6cd650b6e363a70ac4ed09e23852239c42f08e5) (ReplayFast.packedGroup 6 0x23748f4815ca7e719e437e53f18c0e07ea9f7c03508a210cc9f6d30100d94fae02080a4a15b2fb485646398c724fa629285f0a7cf04140e453e58f261efa9f1c35102a94f8618b874d05650896046938504494f7e085832303914f76105835702a94f6e29285fb0c5a17c29ecc16702de15d40d853d781fe079c0e453d588d61e8437753d38392073408685f0a69f1f64037532b80a24d3a928d26b051545fe03f805d05ba081c928516f8d024caa8b6d16f0982132c8b6516fa2fe12fc8b753d18d761b043ba53cf8ef21e9a9e6c609246d4f2e30587a6a7930b9c18b53c78f2a1ef29e2c6350cd54f0e20284030ee94f060f787a6906f020416c8393106d4efe30284b0a77b496414453bba59e10829dcc4d308854ede46288a30bb54ed639787bca7670f9496153b184964b2c92c8286a75f13842215289a5120a2a9d6c32106814eae26f84488a9b15343d353a98f2618d43e053a78fc6221c27c53a58e721ef29d1c247047e4e8630387a6a73f1c8c380539d8c1a12c29cdc34f25f14e6603180cc8cc3198412253978c121e9a9cac2e726294e4e0a2814d02020d029c8c7410cf21c0a9c7c0e700f54e361f78430856f00dc15b538b8e4a03329c4c0fd02dd4cbe031932ea70f1a4c22153858fce207a15bc2c9056d4e0e9678424a70300bc0eb92c2a6db138c9b6536389be4d8a9bfc3f908814df61a4828ca6f70d8c1ad8774a3b70bd48ed537389be4dca944d28908694de633c86cea6ef0d4c936937590060a329aac51726a907c60f887a6a6e7160c223536387f24d8a9b8d29104494dbe26f8440a6874d0c97c536d8f764d4a9b5c35324d94da618e8394a6cf128404753658c1215429b1c58308814d860ab8015a3ce00529afc4d30a154d761fc857108814d6e1fc8420a6b300a421153578ac6057296cc87525b14d56427875ea6a70bd43a05351825209e4015480d82ae20340de5347a68e0f623fdc7fb00294d3e2a58424a69b096c140534b8fba01ba9a4c4e123694d1e17a87bca68b1e4c3de53439062210c1c3534185ea4c3a99fc7bb05ea0f7a99ec025020e0d0c140533ba5f2200c936533985ea033299bc89b0fed4c9e3ee8072a62f07f40ea803125854bf607184af014d4bee1fc8424a5db4cb405352e9831201aa96fc0450fe14b4e92d806aa59f0ffc1fe8774907301ac92d926c904f1e4c31a87bc856f093419d82b704e2209c41c52cd916e194a94ac0ed0a154a0e022807aa4f705e4936436f82d21e6c1b4436786ce1db41b75271851a4a24219525d80b24ba28f9c01d264d47be02e92cc9643017459051e580ce479247dc04300f523de06b92fa8fa313143e847c980be1f2247ac1ff24e1162e2c5858c905f017441748f381b24bb2475c4c124b9238e04192fc91c3133c93d48df80be4a5246ec4c72505236636a91f291af019c98b48d383fe4b4a468c4bf25bd024603e8090919f11b48f7406f80b201ba035c05900d501c602c807080db0164036407380b201ca0ddc07f03750a1e02e8286856f020415b41bd80fe06f20dfc07f037d10ce02f8432811b01f4046447d810611f2218c05f086110de02f8436886b017c21a428b80ba0a2a147c05d051d0a2602e8288851b0174146415d80b605720abc05b02ad056602d815882b7016c0ad415580b6055223dc08308f511fe041847e811f01f404742b981020ae2240c0830901231647588dc917323ac462489991d6226240ac8f7102921064718840904f238c413487591e64b3a3e3c8f30f8d2186479887481f7218407d485f90c2217a427c861109d20f6430883c9037218440d48b7917222da452c8b91149226e45c889a912322e4448481991722062463c8d7118d21ce46b88729183235c46047cf91f61f3a42cc85911a5232e42c88ca915f2164457488790b2221a456c8ad11a1232645688c8908b22b44224829915a20a2455c8cf11552276467889c9087233c4214823919e208a3e5c8f50f95218e47a8862904b23d4412475f91c21d7a3fbc8df0ebd1f3e46c875e81f71fdc07d40158f9e00523e5c7cb00291f1e3e38014a587035c02c92c2a66b0e4c10382d907794be602e92f8a4db03dc02d926ca353019c8d451b381d246ca8e3c0ed238d0d163bc8344a33701948cd429f80ca0a7a2a8c7770aa1110e033844282cf018c0b3416d80c605b20b7c06302dd05ae031816a82d3018c0b445578eee155a2a9c7770aa5153e3bb854e8aab1ddc2aa43438ef20d0a1a3c779068d11160338444888f019c223444180ce11028f1c77923c5477e20091dea667011c8e9519180ca4642998c04101ba01ea997c2f5252d4cb630681f4a5874b0c035525f80c6065492f52e98ca211b4974532b8cfe00aa994c34f21394c9e0148280a64b007c0138442a64719a428752a58cbe0902224c067089149fe32286470a4a17da921c7230f85215e4568856a13b0b7402e8207254a49fa419c353106520be16e82070726490c1e1882f11c6214a5f6c34f06a2427243fc61917d9202642c887e8fcb1f944798808a64300940e8531f804e0064212527381e649ca98ec0ff00552ebe5bd8bff07022eba98dc029084d4c660af810e906f20dc15c52f180ba4bc23f8c0e500f502fe3f880bea62f03bc26980cca62b03bc989c4d501994c460cf8588a61f1384066530d85fa0332985c2ff0199)) (q (ReplayFast.packedGroup 6 0x2284056808300fa505c50880b7246e27dc3d387791da63b1c4c080a102362502a0bc07f0106505a2f1c61f0bc5507628f8554a8330c8c1a1521f82c6481e3cd8592945f0c844d149cd8f360daa4d9c51d0aa5249628e855091770c841a2439b8c2248aa0eec8bb0f4502b6088807f00fa02b450d81dd142224940f18941073626044d98381139926ce30382350f4e1ddc4fb8a25243e1c34383859513d228bc280867293471e6c0b1836a924b204c03f81dd1422020c44f940513ee1ddc0569422893f16c44f0439b83ba2844088813f026227dc49285b5243d0e6615f83aa83bb02b450d85fb285a02b450d85fb022207742f88a25016f1c3405b41dd8bf618b450381dd13661e9c03f80810ef21ddc4c089f7063a166c28a839b0a76223442541dd873a28dc308877d073223f43d883ad03ba0e9424f82bf12ad127e3878a24873318bc2fd807f00fa205442481e312820e644d981c5093d0e661ce8a3700fe02041cc83ad07622734484c23507d5127e48481dd074e0eac17680cd0466481c0fb89e9012a50c20eec323065250744c040ad82220e7451b877d03ba27dc2d680ad116622d444588e90a821e8c3458a24815b044405681dd13ee16b424f921f1422194c30889a311ce2054424888b0a761d74a0c54358bfe122c2f8541980fe01f404081e3073625044d990258c0250924d1c39d146e07744fb85ad0efa50643d148bb8dce278224fd21f14220e7451b85130a4a14ec503888b0c32213a0eec0ad073a28dc0ee851f0a3a127c5088a071142185c2d0884f9166194a0eec0ad022201fc03e81dd204a250410c8925027226040f1881b1176213c1ce8a370ca60ddc30886191346281ca19c79b02c617142c65425838a17ca0eec0ad022201fc03e81dd103622ec4278658815b02b4427c5b713c102b605689f7073a28dc3be94190f46239c40a884f284907760ee9425a04a2502a0cc9e10dce2892812c13f026626041c18924909f044403f807d03c5177e50886170bbd127e03f80830a26147ca1240ad89ce04442d6921f142202b4459888b0a821034812920113d102b608885ad243e28441ce8a370efa01fc03e80ad0c9e127c4a0884f0a8250643d188e7102a078aa0cc46113c1213e4449197109d487e03f8083280a40b628b8883a43e228a24fc111093e26cc32785ad110623f4427488380fe0204424888b0a761d741cd449f8c02193c2d68111038a213c47e888b0a761504289849f0bed213e108839d146e1df43d883ad07ca0fac4e6449fa04a02de24589e8815b16b4088839d146e01fc03e80810caa184430b86191422281c29280ad11ce2054424888b03c614ec4a0875d0c020e6c42785f2815b16b4088839d146e1df4056800d000202dc03f807d0f46127c0f189410c0217cc0e281e927ae220c51286e3062228ba441c07d010240b44d9839d146e27341d8902f10c70bb41ee449f902e22342a08747093e1a2c23084f70832218c441540d84f64eb2a05c13d0aa9229e2d6853b0a72044420681fb097208442738658909f07144d9484d8a3e17c21cec39d1436502c50885fb0c625064453884f00fe0204426942d24861c8c2f983ad0f7a0e643b489b307461bfaa05c84d0e460e7450d940b0c6a281ca0c88a311d250344f485010ea650cc51952db85f64b6aa19c6d50f021e8c2d289e0a81b502c1ce8a1b0c6e242418089cd281a1efc17380cd061a50c63888956a8175064451839d143650c4302860313d227dc28b87230f7a1e4c5038a330b36502aa18c7230f7a50be3b087a6a85b1d943d354258bc22842a0cd425109a0e7450d94190ec250ae39187bc846708cc0665429827e0d12a13c1330aa150961ce9423943620643d3541d86ee268aa0cc07f0106184431886351422281c28c85e2909b28bc3838a24903301fc04185fb0c0620621cec39d14492066508940513ed0e76426839d00fe020c386870713d228bc2ff860d0c121c8c508894113ee1efca0288a71036213c40c9419139921361ce807f01060204a0e89b3144a1c3438389e9145e1c8c3de87bf0c220eb41cc884d114a177c50887a7091650863b186fca83f211c409541d944a1c1c3878a2f12ae1c8c15f87a70ec61bfaa0dc2bf0dfd506603f8081075a0e641e489b2a82f501491b89f6a82b0afc1d2541386460e92a08c31d0735503e09f8346a81b28cc3ca837b13454ad63dc83a6903301fc03e81e0873b28cc3ca89a3073a0dec4e641e1843a07821cec793140e28cc2d087950ec21db403f839d10322844891c61325822284856c8b317db4ad432a48199346020c40c89b323ea0e943d385e9038e46440b790ad17da0d4c891540b911a14e4812c4171449206618f87a700fe01f4040860112820e6c4268819256a07821cec793140e28cc3ca89a30ec21db403f808300fa02041d683cf079226cc18f839d109a22941be918f06ee2494508898106820d0c3d3804f04f609e409281310bfe02ac16281c92049502626a94078a0e0332a02c5170bc1500e17683a307c1500602e886f2516493c946800b05114ffe04184c910e94e1606f80cca1bf17fc2fb408d84464e1404643c387260f0a840d081040a4ffa840d08120fa083486f50818416081c10790808cc303b433053ff8412081c85953fd87ea11749fdc43327f34c0403753f781da4c4a9fac05b0ac6) (q (ReplayFast.packedGroup 6 0x45d2128c25304a21f3aaa3c44f1fb5551637086e71445550e3b787690b1d4b963bc91a4a1af251410e89d0a06721dc41646d185ba4b92366c6d10ed21b32815d02b21ae0764819502b83b6075481555418ffa0552a9fc77d0f5954de24586fca9a7028425c54798f22534a7bcc20528f13dde3c9952c9ecb3d947bc8f5f03ae3dda7b2d5371eca07647ce553783b607547b1499baa6e266aa9ec33b0d214fee009800527f554ee45b94310caa044410881a8a0d314549124f7d8e0e28627bdc0671ef6115c23190689ef7019c0308f7d08963deaa91c06300c2548aa9cc609279d54de27889a4aa6b008c00b8424aa67019c030953122fa11bc7f4553188ae11547fe552f80ce018c0308fe902fe430aa94c1af035a04c48e453ef87de4fba4edc0c900ce018c32395290c89247e48f89db140216e44ec49db8b46169c4ed491f923e245c2cf891aaa5b019c031851d0b1d54ae033806300c23fe47cb855d1fd154a6292858eaa4f060c7c25523a09a548c0c3952582f63dd2a91c063209a0184a90cf8502ee3de2826c18d031205fc826551f851e200c0ae551d8a921e9aa8dc06700ca018c8618353226954663d892cda59a2402a69c06700ca1ca4368490ba9a6242a1b8c06500c60f4c1948370aa2f17f43d355159246245c217891aaa270194031832106d954464c8899508262672845c06300c2422c7c9817b1f55422e0c6817f2115543e4938707124154364f1950b8e0e277299bc78b266e4892a84c515244a194c44a88b0aa0f019403183cd06cd5416125886910de209492788c904ea0a2c1bb86ecaa071f7c43684570862001c03653678df21bec36448338d7a1dd23f2c17f10651f263e4828881eb0ca41d340d581aa08240ec85d926ce1f9407a55018c0207eaa7fc3ef089a10c2a7ec24b29f70b7c144534ba6962212a7cc01d004600a48c98552a9ef219443c54f584ba110aa79c0c5033a091aa78c4ad29df0fec249526584020f9493240f581ea07640de54ed8f2a1efa2f6c5ed03a153ae23e871b115a21f2a74c5d9037d4b5610782e125a9539e10280f702b9539610580f302ee4f8a204c4090ee906560ca8168a9c717bc88154e185ae0a3aa6fc1090afe05baa6ec20b02b9536e2ff84830c71203610280f703aa05cc40654d9870a2a4a94fc1f7253e4fc2a6bc381190d5356a6a94d7149e045c5a654d78226046c56954d594fa2c7c08a8c749217242c48c811b121d534ea698931022e24e2a69c115022625d2a68c729299f1e443de54cd8efe1e8aa65c51d29931e6c3ba54c78a42108aa62c1630f3652faa61c6070cdd53063ca83cd0f8152fe29285f112ae164aa5ec77d0f4552ee0fb81f50092029aa5cc48b096d52de3cd8588a96b0c9c0968344a967185c2ed453f83ca484429f54b18b920e729ded3bd00dd52be44a8566a95b08ec1f550a7a16e0d3c853523b8f2248eaa55c1110a754e060fe9380a25342cc1a99128a95341ec0c68f82a94f465c3d754a58fee224429c54a391221fdaa50c60d0969527e2118554a93b1c4c3d7549b8c06170c49254998a2a167429d53fd876e4ff2a4bc83d1125525628f85f6a92700bc03554878c221f02355c6ab0ee94ff63088788a0bb13149fe502fa9260e1a813d027290e41740ec902ea04f409c8695493908a1f82a48c2ab068d523e31a866ca91b185c2ee548ba1ba43bc0eb9034a91308bc1f550578fae14ea813d05703b6409aa43c1d503ae40323aac7550eb61592a42c1630a3a153c2c6858f09be46d2132c26504ce1dd2a41d18f0b42184ca40c8a11166195297ad2f5090151fe32f86468f8f017412587c6a8fb13241fa86a1086d51ee3508434a8f303dc435547785ba083c9464271849609c2a3ac135068d51ce3268628a8e30e8c0e4546f8f0a1ebaa36c4e1088d51ae17182cd28d30964162546785ce0fa41ec4dfb8dce1b8c6fd54658dba1b8436c8df491f323e4472546180c65182a12c5252849518e24d8497201d4fb69f684308303405c0c09000a8c3019c2c8545f89c21ef2a2ec0ed01be40529fcc4bf08ae4fe421a46bb8ae210143de86bb0885516e0278148a8b31b1414f545785ce0f62a2ac0d92595514e17680cca8a303cc07b900290d7016c435544f80a600aaa26c67b0f321dd2a25c4cd0d2e10caa24c10502dd511e2b884df088d255e26c8956a88b0e8c17683d8a8870e8c901544181c2029a9e0d3c107d550fe1e28329074950f630680a103f550ee27191bea87308ec3018940a86f4e5433950ad9d8e165c30c9431075a222c85650a186a24282a18c5150b2e14ea763c5151d8d486e28a85970c32486c29d54238b2e186495194178caa3b4e45b89009d8f165c951853b146f223447f4a3382620d0a512c1390685286e30187a69423180c2a74a078a4a17ca0a6c0ff0391051e0a68019028d27de40a88b293d318043d349e185da0f7a4c0c51f0a9d255e2008442928319cc336939507d510a60288422883f107c00e84289033038c05341dd809a02de25683fb084102b651980ad03ba27dc05b85951032154428e89e10b4a281a40cc1dd13ee2894304870d13d1127e30b8654873b17f428f855083bb127c05bca25016e239c1ce8a370efa07722efc48b27b502de4508a25073a28dc03f80830e1a27a405b88190bfe177c50d40b7944a1c3c4ab870d13d2) (ReplayFast.packedGroup 6 0x30be541837d185d5a166d4837f15ed5a0eb089628ac2b585459d45118caa14443d1531d8a9e15441fd931c9c8b1864722540b8c121074a05568186ee3462b3fcd6b2c730dec67155fbabf658e4b3ec9d106ee263294fc235253d213e450884eacf7009c00e8148acf307440fc567787020ddc663561187025842b3ac37b1a31332e1bb8ccaace7149c0155671870236aab37c1b3280959b6088943c988f0dec6234c1f987a0dec60f5625ac4a3112b29d6531885308e1bd8c22914f183447388ef111622dc453566b870a29f245ec8bd0d2159a63c886d2accf1d643d156658f320da2b31c6dd299959862d685b11bd9597e37487a2acbb1c5436e923cacb70dacb2cc1050395361e1c08d86acaf1d7429d565581da143ab29c37b184959461c08da6ac9f0eb40d983a6ac9b1e1438a87aca9671464a59564b859a0acab24cc390766306ab23c5a10b6e371ab22c5390aca112c329564380560cc4467c5290ee9094e12988cea41f52cc9078538ac8314a40b29206ac7f014c212563d913e22c2b1dc5ad0a815726ae481aeac730e04b1bc373134d57e6afc896cac6b0ec46ab5633a97a1e8c3c08c8aac63046ca18562f882647eab16c89111de52f2a51c677294556062cb811b043a5604a18562b8bfe1e9ab14cda906e6346ab13c3811b215886b108daaac4b0dec613562387023a3ab10c3811d25587e335866f04761742b0ec71528dd586e1c08d9eac331a6c8cc56178b5616b46fb561584322aa2b09c21d03bd58461bb8cceac1f087432c89f703bd583610e8db0ac1716ac2d685971bb5582647487a2ac0f0d9c3ce5605989230ac1bd8cb0ac073c0c7ad864f1ea1580608d95ff93f63d561bb89949e033d5432686511e0157f65408a7106f629baafdc96d130a57e61bd8966abef0dec6174f559dfe193c7aa55f58b5616b462f537181ae4dc2a75c4c929d54a7e303929e8d7715dc35d422581a608929a8c27f26a120de1038836a4bb036492e533d81fa4cf29d9c18d2765540e06c9502a8ef0174a3b5473898251ca9fcc0d927f152162e29484a7eb08349fa43c385b20f0aaf4c0e911f51f4606c87d091b3139c46c52e980624ba23e5c05d0f95551e22e9546aab3555caac54e9841253a2a5cc5ff2971532e3bb94ca84e300cc138547b899a51ea6fdc6d91bf54f8e17392e2a62f082c9f145e38a32178a0c2c185262d23ae06d88ea91c7131447148e1841e238246fc2db11bd237602f88dcab371804af4558d897a566aab3c0e12b193ddea4d8f76806f00dcab354d38c1a534aa2cc2f328b157ce1d98788a84b1804a12409181a202428d1c2eb234557c60298422abdf012c14055ed8de2110a8f8c19d23e157ae35087c8abd307142fa55e789c60bbc066535d89be4d72af2c76d0749578e11a94c2abc31db48fa55df86520da2aeec1172931576e1e694ec8fdf1fbc000800d27d957161a995c4abb30d9c4d353fba7f60a2aaebc79906da57563b886ceaba30d4c0bf80f3006257440aa80b9015e574e146925900d55746018880523ce493c3ef828d01624ba2ae7c353132157363b9836cab970c8c1d355c982da4e240d855c781c602a23e4d3fb0f9157161258286ab87138c3dd8644a9c3093ca7055c18c76281aadfc04f029556f608d8a730b622a02525ca4b149216c452955bb8c06154274bc78b0f021e1c74b4f7583163dd2adcc6e50dbe1ba474555b781c20b4418b48d988ae55b2129c25311b156d6ada8c3907062a82adac381070a29ca467c2531fea233c7fd555398b2372c08d8b4284a7554c12955b382363b1aad8c79b0b060db26fec6d70dca1b8c6fe4df39bee51946f955af925648f449445ed821a17b2ad6c80302b556ae22c869b051620c441a91e710e2056c05d8434ab53092c16e8286a7d703749f555a7808603f40cb8144ab4b147c2f955a38eea4b3cad0c67d005546663be91990f59567e1fc91a8ab3b2a5c54183771601566e1f8849708f556661d583e0ab2f0b741a78b20ab2b063406b806aab2700fc230868d08314f1e1ee93c707b1564626d85ef0c89563e33f84890df94e8e07593a2a76708049d9427584960a1c13a882510595636167958b809a028a7bfcf7f02fe4142500c59d0b4616a471949f1940227c42d089ec940316b42cd8a00a9f71a84a7d55898c1a07eaac3c6090aa956163b287610b25560e28b8538ab03222c4598658aaff144c2c9557d905a0a22abdc65d0bae1902abcc5ef039555de33187a6811b034c046480d8bb22032abac977085e25fa7bbc06300ce1644064839d1eee1912ab9c5c9047d55c6106856302ad55be1ce8420aadb55b4231846922e955b68ae846f22c155ae2348f36aad317fc25a556783b6559a3e5c081049e1f2aab3c0d3011d035601e80d4aacb17542e986090a3a1552ab1cfa71f56112c7d4556180ce01943cb86ceaabf112c7c9554788aa551a9b8c17926e201aa3ebc7d70f4555763b9876d0b25556e22c84651fad5566aac915f08e24582aacc46708d245e2aabc45108ba116c8b455559e8a118c79b555388b6115c22e9186aaa3093c8f74b0f85ae2c3aaa7c2df276152163cd9484aa9b3fac2268fe0aa97008c00b87770849552600f80170ef21ddc0a450f59fde12747b640f5838a03d21b8c79506e143ce879845721e9094e129846d08de45e2129d17308e2)))) (q (q (ReplayFast.packedGroup 6 0x23f4a4e87a2afa30b9c1ef4b8f86f62e3abe7c38119655f361c08c78af975e841a057c7882e5f1abe1c3c927515ac6be1898498c75ac463154ab911652aabe4c0c50c915f1e2098dc4af8b0f5439887beaf8758dc4e857c18e1e2e12bdfc2352e655ef6387895eaf77145c28c8e28ae570f54b9583a4af73140c27d80ccadf3182c2a856e5adca5be461356e586ee5b92bdbc377191d5ae6b5c85a11c495846b089624af6b0e144b657b38dca317abd8c7970eea568633d95a0af5f19f414986ceaf5b5bfc015564f8c3e593abd5cc810b4a315abd4c41b0aa94aae9558566af4f16dc2d08bc08ebb1d742ee57a586222e52bd1c5172c9f239c47288a1232e593c2ee549991ce2394477888b112a22dca4c5123a3ea0f240d99122ae5b053c1b354afa95e2392625d72d18955bbeb778bb8af4309e413f802aabef11e42ed4cd7abee0ddc1c08cd6af3f1c4c366579d996a36d41b98d26ad5b5ab46be579b8f3648c2bccc5272899586eb0d8c98af2f0dec5c95795870231d2b5bc1112861332eb5b8c9e9847332c1c08c229997332c62057938e5253449ca8752ad5b5ab46364d9d9b3a3252bc8c37b17295e3e31f87bc8e5f1efc3978640af1b16d42cd8adaaf17225447252af8f0e146430f92af0f615e2604e95888f1f0c6c3c788c4af0f06cc0fa57858c22505ea0b87b09c8f185c30c8e4690ff185c43f4ad98c2e186456c57458c02071481297450bed07e6097809d03f14c3e033930eaed35da4baf54958c160714a4a57838826313abc0d3c308915dfe30891d4aefb165429d577b8b1a163c26f8644aef316e46e75777821205aabbac7910f7d5dce2939696a93352642b381730ca95dc61918a32a94f529c444576f8a4e1dd2b37c4792cdd5dae30b8517064616b444688a311fe523491581b3075a572a446c88d2ed614eabb6c11124455dae0888342a43b103c27585ab243a560abb4c8a3111a560abb3c04d03f127861d589e1074d5d963c087d723f55d8e20791fa8ff71c4c3de411f8ff6047abb0c3731b2d5d7e28b85dc81bf07d40fc80df014d4c6e00d931aa91b145ca46575d80c601941b65759aeb25d42badc5ad0b6216d455c57598b5e16cc6f757579a2616ac67351b9a4be46e2b68d7571b0557d6afa8c5f193e16ac63d55f5aeb257d4b68575998ae16c463957578b6e358abaaccf70b623382ba9d5b518be2b041bf8d70aea32bbcba7cac10b562b5aafed72d2bf95d1626d8646ac8f018403181ae9c47388cb0596472e895d3619783a4ae8f0ddc4884a019c46582cb9c8ad7140238a2711ce232e9a5d1a711ce231c6616946e4574d8b3616c46ea574b88821b32ba4c06300c206b2ba3cdef0b323942ba2ce290b3e373aba1c5a118a5213e9608613109d312e5408c2d06f2312aba0c385187d5c062a797010aa95cfe191813f0685325eb9f8c970c26322ab9fc6190c2e31fab9ed44903515cee19783a6ae7316ec2d085b7156d5cde28e9696ae6b5cd42d485bd1ba95cd655c85a515b50cbe197833100555cc63c1878119915cb6b98972cabc35784b92573387920faab98c3e32dee0dcc1bf8a94ae5b5bdcb968cd4ae5f07d40fc80df048d5cb61ba8aaeae570bbc3df57298f021e0c680572781961902b92c3c90f815c8e1bb89aaae43269cb8fc37512512a3e1bb8a8eab3b0e0cace528180b64a02b8ec4eb0b6e194ab8dc4f324c94b3630c85a1259a54fab71c1332dc55c661e295de999b5adc1bb838119995c5e36786cb2e2b138422057138c3216848cc571186ee3452547c383151d5c3e19483d3074d5c3619483d30749483e28b920eae170f141f5570989ba1ef2b83c5651132228ab82c1e70395178e0d985e29c8b185c72257038eee4f2ab80c1330ba55bfe3cc867d0ee95adeb5b8da2adfb012407080a2ad37187c30b8e509b3b5a6c6ce566bacd63112afbd5f718995bee1bd8c1aadf30e0c54856f787020ddc1c18a86addb0e04b7656f588d6119422c915c9c9b187c72656f38ee20e92b78c37519e510a62fe851f085150e62e49438addf0dcc5cb56ed87062aa2b75c7970ee910a62a7839d07f610a2b74c37d1831593eb27922aa3fb47f4a5e56e78a2a3922b4ad6950f455b961be8a7cadc708bc0fd56e1878a59de14c9676adbf036c93256dd86ee2e32b6dc0df01455b663b087630d915b1630296c4ad63104462848c3ad62230ab6bc6190f595b561c08b308d4b23b446386a4ada70c6c3c687ceada316dc6285645916e226c44887870a2a1864b2256cf86525b363cc836cacaf595c19e56cb8f36058c2c656c98a0219bab63c38117155b16280866aad8714043a956c186264c2ab5fc04b01555af611d866cad770e0459d4409880e1022b5cc59b0b5a3932a4ec6d5293a1d4ab4ec329078a0e9ab3bc7992bbd307e60f8c7b2d3a362a60fd677183d5ade1b98d12ad6b1b64a6656b385321b3a42fc85f07cd5ac64488540ad5f1e046cc56ad86e633cab55cc3b06f63072a5bd207296e058c2ea56a987a61e543e056a787023692b52c3811af15a8e20b91f8ad431e5c364569f86525132b4ec37319f95a6e1b98d0cabcb57943e056998efa1e1474556978f261dd2b4ac8e71142463ab49c21d042e2baab48c7970da55a3e268866aad1b0874883568b86f637dab44d1930a9e15441fd812b00555a1e37186e718b9) (q (ReplayFast.packedGroup 6 0x7c00b837d121e25c491788ef116e3dec0a581a904221954bac861712e658ac4bc4f7b92a625fc4b8922f11ca465c1be890f1312032406380c100c608bc18889830e82143c38a965d2c9a0d4484940f992a616543c987970f360f8c06480c70182018c0308377070626844d589951222264491788e711ca23bc4459197116e3dec0e9822f062206a44d287411336143c08887152c9a424c7fb86590a7603e495e4f7b932a018c030801f002e052c49981a902360844b1d8659081a3deac64c1af143b06b4117814a92a7254c50e58c58f26019c03185253189631e3cd9512b18b18ec2c94953860e254ac61c06500c6575e3b8876906d94d3e18e87ce9433019c03280632bad1f1e01987c7269d254e4a9870f143163061598303050162fe0d481390b9562f61f48366b177145482bd0570f4562e62b188d29efb1e64a894a1d9efa2872c5ad41b057e5bca50fc55913e227ec2cb8a1eaa0712fca8143c3840e0f0a0b9c173316945b6308916cafff0284bff57dd8c025f72c32c5fb30c926062fe8980832b03f40ca55ab8aba56aa93bc05b24ed4f8617493e0ab7b0454ade58b7869e56a2c5ac1ff309562ce231803500d94fb641887df00d6001414448d382f2540c22b91e711a6004400193ec9ef301fc7bc42f986120be4066588b8bf6622ac58c779274162be02893bab15b01448fb8144a423085c90858ab84f60d02c54c7910e7e1efac53c5c7291d62969d48827079e628e26b92e0b1430bfc1ec442180a21082c4fc16f313b0c9c1a1589b81da4a5ac4cc23d3119625e2e495bab12b09ec8f15893890617c2908c517022a14ec908922cb12362343df83eb311f0ba4971588d879e0332b5ec5c92d79622e318866eb113087432a48f991f252f23c4c6170f11621e37f91a30da55cbeaac8fdd2e5e3feac42c1650b1e61042c65883aef260b2c40c15f06d961fe0b196cb0ee62732b50c43f0e565a82c3ec76b0eda043ac3dc79905325c5a06ec0dd014d61e6c1195fab0d361a46c5585f87025beab29c22d30bd333666696528c73180431c4c4babfa312ab9ed73d03e561de3b8876906d561d61488268b0e708c40f981b10352171ca2458718b6a16c455b57db8efa5f6ac37c6c30ee95d5e11a93f0950b0ec454246398c720332baac4d10a155a6e3cc86ce82570cbc0954e6baeaa5d5a095c60b232604ac0154e4980a205226dad69b1c9239aa693cd271b6961b6293840ab0d70ca4bcd576f8f365dba72fce971cbd61a66b885991b2d619e190944cafd35fa42cd85b11ac961963168a06a96304cca5858638e421bfa3acc7590f61233e3cb88ceb0c3468cc2d5321a6420b12c2fc1d103ed2e261d983b1171161761d88396b0b71b34bf391deae975f9cba5585985c60ba437f585785c60b12c2ac3ad2479614e11091069543330c1be8aa09eff3dfc0c481771f2961460828166b09f0fec0155093a196193c849584d82ae002443a584b81e6055a8b6c4c722d961262708592b08f101c24958458ee60d0ac1ec16906d95d56baa85b73079602e3d8878930155f6e74b97dab087140440c49db93b65182c20c4df0885349e6af83af1a4d60fe0e881f4a9930c84a6457bb890e12c21b7c36f06cd5cbe2278fe6adcf5eecb738e2c8257606409581c1021e07d40ce972eb07b336c67085ad19cd60263cc97790ee93356c048cd4b0770b943655839876232dac1bcd510c32352ac1ac3f930495ce69ec81a8ae6b5ce4b9a583386da60c60848774b05f030c1ee5531a2fa54c48c4582d8f36233ac15c7030e4e0b12c14c1290055609e5e285ad177d6096192832700555de61959778b047019406397f6a5fb013497e5821979a30142d58be8b03f5e2c9125779865a00aa93fc4d50a15372693f8ab50b76372293fc5b50b5a2ae26adc4e324fd1ece3d687b30f0a356c1d88dac99ab34c41db8cd4aeb313ac32c4e498c323922ba8d7592ea25de47194a219442285c3098a0cb03b27f42cb8a0cb037146430f9224b033182c8c9802b02561542c0bd5f507025b42c0ac1632d9616442938442a9430284a50581382c60d9ac08c131068d603e2ea921f0b9532ee1d883b319756036afa96d107020dccbabd75719f95b46b688d711b1616ac6d156d1ada216c42d68d68b0171e146904a9f875e2a7a572c16f03592b6656c8ae50c3e2b6a571cae90c262b8a3f7c05f0fdd34ae3ce8774998f34ac1db8cc6b0130ecc1d88cc0b00f04040818774b00b03141235803865a0da2c00c22d01995ffe30684b6affb03fc0fb57fb820e163a41bc24f106d5fe61d8961cafeb13acbfa57f780c60f741b34e5f8efe397abfac40f0b564592bf9d72313110f1e1e380ccafe30e045b957cdaf9a3622bf7c4131bfd5f962d48ad4afc75f94bf185b30b3a376abf6c5b10b7a2b3a5efcbdf0b3616d45304bdf97be16a452f57ebafd616c42cd8bc0afd72f7c2d28bbeafd3358c2d28d80afcf1e5c36557e59c522b5c2d38dceafc72b042cc8ae0a1772fa45fb859d14d542e685d8f8d08ae42e2bf0c1670b1d5abea5e87a307025ababefc77d0f02398ab74c3812dd134963be87831a495bdea2481f499571b643718caaadd31b9c3718d6eabfb5bdcafe83852dd15f760e285f6afb71e1472e57d981860f7abebc3f90889501e27f9406afab5ecc65857d38db63a52a4ec77d11ce) (ReplayFast.packedGroup 6 0x1dec03380650d9a1b544f787a297db019403183669217007c00b814b1216173c83a4937926e1ee44a990a306aa1e443ca80f9208a25ec47788b721662fb249bd0a312a60d5407c904521661d8449b8f5513d23d543c8879512f623bc45b876b00c6018400f8017039217cc2fe8655029608441bb838303522442891c1b525813d563c8879512f6239c7aa83ad0f6e1f3c1bb88a110921da44cb898b231e4da423c82b50e093d563c887951ea941163ca89530b42429a7aac97b13df23bc45b8bec926f1e543c890b306aa428c07c87610eda254c00f95e1126e072c7aa87a70c1627c44f7912313d93d562d6897b11de22dc32a82112e6524deaf087950f2242cc1aa8953214603e43b5942f204a17f42ff85e913e225ec47388ef111622dc3298f55214e005c06080a5286247e408d89370942125c82250b386aa254c85180f921661e443ca9343284a1684309897b11ce222c1bb89991f2e26543b09516a84b1e5485353438f2a42de1bb8383122125ee4bd9424a16703e485980f9144218441aa90a30ed6254c03280630b4218641bb838313565d1c3cc8367146a0eb41e289b722820c7485b85caa41b254c03180610b9e27f4a188111023606a41178946a16f18442fe85f3216e06cc917920d072d45060318061003e005c8a050b3944218441aa90a30ed6254c032806300c2007c00b8377132e0e0c1b39747078a42cc8a0c1ad035e08bc9eb814b21a317f42f950b38ec21dac0339517301d429e1bb89969327269427789929f2f018c03094310222046c0d4822f126525ee917837713211f3e1bb899886ab254c07c876112ee0d5430989790f9e1454a8b89748f9f03e44bb89531f2e1e544b3879112fe428c2d0877b12e21b84917842f11da239446388950ad20d4c353867712f50d567cb879512ce428c4a980f900ce019403183550f9e44d4c6a909a9f8714542b247cf81f23e5c3c8957512e10d563ca89670f2225fc4bb85a10ef6018c7e186a10d361e8c472835506a643443db834f21650d563c8897f0d3e1e544b3877b214e15841aa87cea14f1ee43da879112fe1a843ca896700ca018c8534fc38f2a259c03380632a361ee41a9834f21553e5e851895301f225dc2d080c90c8e262430c8f971f8654bc4874fc382e20194033913500c2018c86183e300420d4c4b3934306ce45041d683c5240623e436a964a9f2f254c07c897713121864064864721461684032806300c23e5c7e198cb11f2634e1d68a1d06ce259ac68c5f312f163260bf890e9f2f1dec03180612c3225fc3cc8967255615847cb98c9319711744b858c992ce287447c56198d425862955ca1d24560d4c95550a3a1462612a9dc6191311428ec6580f9214654ec3ca89a731a6282c50f89fb0ef6254cc6498d0b1ab1ee4890c3512241634e5058a1f13f6018c00f8017125205242e78153022e4142c64c515319250c4444889506a615a2c68d8cb214603e45058a1f00ce01942e59132b193018c03098c8b19f035c111929100d9632e07c8a0b2a761e44518842f13c95776033806500c644f48669177319a2404b2289e4aa77254c8518a3f01f25934064864713f6282c50f806700ca018cc65913d219a45dcc6688fd2a76222caee8928b19b1dec3d887ad06ae1a844d387991461632e85180f90b956326088811b128a08bc0d4553b80c6018447e8901111654eab03c77b00ce019403187b10f5a0eb438986cd2c0d5d6622891669443254c51086190c2e27faba3c92b0c32246a85bc9d90c32279a84cc06700ca018c85b90990d4242aab8fc849072d428e07c90a2ac9b28fc30c8a0aac771864a97861907c6019c03280632a36430c89a89a706ce0e2c1d683c5107e4a8c4da87fd24d623f493692f910925042851c76112a6428c3c887951416279451889a7085e58eca8d86132a2e284ab1dc7610192545c32050a38ec2254c06486472796428a8f0c9970c3226aa851c06700ca018c00f8a3f1416279430c90a3134e1e641b38a31075a0f1421792a3136a0724861952f226a439447e831d267621241ca50a39416167c51f86190ef60d243ce8a1d2a3213c4a9986f114712876032806306a20d3c85140f98ec21dac064806700c61e6c07c8a1d130a269c1ba89290b8a5184a8b91e0943b03e43cb879b143a4ac64a9806300c20ddc1c189a1122217140d794610422184489d8990943b254c031806112fe28742e294610c2206bc1088971227716dc958922e943b259c1be890e81f3254c0318061003e005c07c8a1d130a25d42d6913b121e05247bf513b80c60184849c01f002e632250ec0f9212644ec50e542586ee268250ec79b00c6018450e81af2e8d28763cd806300c2007c00b8a1d2e8d44ee1c1909381f21e6c4d390932e925c7a849c06300c2007c00b814b0292413e11781ae81f31e4c3cb879b0ef6254c06480c7018201942ca857301f228fc51889e5209e0c4451c87410a1e1c54278913aa09f26144d38375125227ec51f80c700ce018c00f801706a60d3c84990c32156185c1f08a13284a25140a5811b209d424e4fd8985134e0c6c51f80c700c6018400f80170d3e1a843d788fd1202222c46d88b70a2e284c84981a90222052c2a0942508a20f847c55093842208bc32c894508963dee08d854081f31e4c3cb879b0ec203e44b3895312fe26242ca806300c2))) (q (ReplayFast.packedGroup 6 0x7ca9581750376284c0ef8929026606bc4a281cb048a58ec128855d227a43a41a981b5134e5c644da425180c627c486641df8b4605fc86641bbaa561e1c4a9806700ca018c00f80170b4245dc89e90cd2c32158495581bb03a6050c0e5817121d249b4402924f26ee0a2c0588005107106ee3c389530b42019489e8063219a019c8bb8561255658640ba80c7003e005c01081df028624cc0e5817121d2081407b926d0ffe2014405924f037653841c79145058a0c0cbfb41df8f0e254c2d08065227a018c866806722ee1584955952b0266077c0bc81ff07024af400192c283bf1e1c4a985a100ca44f403190cd00ce45dc2b092ab2a56441c0f381ed21d2412406881df070624720efc5a10f0e520c32a84c51162465c128917f0f6105d6a95878712a60194031898512f2168428c913d219a4aac4b38175126204ccc64417592f2254c00f81d3039643a40da896b2d3a24da090c9530192191c033806500c6007c00b851f0bfa17cc09081750f0e54ac0ef89850b4245dc89e90cd0ac24aac4b38913028624c44c98937a3925a344b6491380c6433448581e713ee243a0efd52b0a3e17f42f9895300c6077c4898945126e242c0f390cd125227de0bc91069227254c00f801703a6050c48989f18b3e2792489c06500c644f486680c100c601841a981af134e264c12241dfaa561e1c28f85fd0be606cc088806700ca018c030801f002e16848bb913d219a1584955891303a6050c0d7821103be27dc32a491380ca44f403391772c32147c2fe85f300c6007c489890b039224fcb6789329227018c866801f002e050c0f381e9220e41240bc81ff005e0e0496141758a3e25dc50589131276242c0ba49138a3e25dc2fe85f3003e005c0e98913028527be1c089c08243147c06486470bfa17cc4a9801f002e18644bb812103a6050c50589138702244c4e041218a3e186449d890b2e8e0e0cb2640f9824203e44a989ef0b4216b44f8896d138226fc3cd8797256127c64a9812113de16844f8838112ed27c607c89f12392254c09089ef0b7616b42ca801f002e591c0a18f77123127c64a9812113de16ec2d680f90ed627c47aa89bf243224524f8c9530b7616842ca89f11216246a7aac953024227bc2dd85ad0f360dec4ca9219122127be4c280f913a2254c090859500c601844f791c91f2e282c2d181af125127be090876b20ea24de2ca8953143e168c48589288ff31db43b581c5256a4092090c937130a03e44e889ef2146156407c89371eaa42cc2e5926f01f224dc7aa90a30192156432389d112a6019c0318061024243f411090d7044624a2090c53100ca3d5403380c921461564323926f226a018c86180611fd203e449b90b3147e1dac0608247048a068c0b881d320da5ac4c3c803101e604841b390250ff20eb450987fd26d64aba937c0f9126e428cb5889e50f3210bc51850b3819215643238a3f12a627443b580c100ce019403195dd22ee44f486689fb319a240445b9889128a242c494824730a5428e49b90749eab24dc7aa907581f227444c28a0b1f2f1e6cb1b4f5581f224dc4e889530ab22614b2689ef8f2a58da49bc0f913de25b449b89531eaa270430c89d50f2a59f27aac79b2cf927be1c0893712a603e4afc879b0f2a54ec4bb493781f20194031893707020dec4b387990f2a0d9c4bf8989075a23e43708970926f0194031896d06ee26343cc879506ce272c4ea83ad11f21b844dc451b81e6146c2b3435587065ed20bac383123503e67aa817501f224dc85983552146254c7cb907506ee27ba83aca1713ce5c8c28c8799146a607c91749ef8192191c4a9907513de1e72853c8f92a321b54a9950758ef61e645f683ad11f21b5482295332a3141164ef965d0622278a7cbc77b13b248e41888a089eab254c85180f90b4216dc4ec490b8c16509a0bac35512a6428c07c890b02ea16842dd89f11236244e4c990a682eb242c49b8355214605d44898f55070624aa7aac9932e45244e07c893721660d5485189130f3a0ddc4f7c06700ca26444f786cd0e260c448cc86e9134927be37889af933a1c1c4d2491382ea242c0d990b306aa428c3bd806500c6264c1b383ad078a1ec41c188fd255a244a4c9c06300c2007c5f683c503921a561178223826606a20bac90b0366032407c89370c8e42cc1aa895321461dec0318061003e1a54111879902ea2fb41d683c50f62072447e822f109206a4954811113623b1c4d7417580ce01940318061003e005c0a485cf227a43347fc917720ea05d4b0c8922844757fc853879d0d260f8c3bd82230f460ddc1c186d512223e5c51b96068447145447388e511de52644459197112a22dcb22943123f248aca9f85650ca6195408d83ef040213341114695941a27f434a8bed2e45088e06d822324de10ca34ac5150ef60eb4b918799078a28d44db831d2552212c4748899118a1e8c34a85649217032407c89370c8e42cc1aa895321461dec3b6876b00ce01942f985f90bfa18044f8890b074e0eacb4e83ad0df21e7436686d50f4623e44738a0d13fa251c4459630921703e485190b3019224dc323876b0be617f430089f11216007c00b814b0bfe0d544a9806300c2264c1d681a92282084432a88b31162222c8cb922b241a28324c9c95317da1e744f787130e420ddc4cb89ab13264b324f7c9f112a6) (q (ReplayFast.packedGroup 6 0xc3c9cc4fe98c2619527efc4bd09ed2f7e5ef8bda9f436094015812506853e5e33d843d0d9d3d5628a859b2c5a14ea6d6c795064228cc9d69223079a2894027836b239e0faa5efcbd70dce2ef25c7c13f244528865c78ba8943f136c2494a1d8ee61db42c64a1997be42ea50bc77930cd27fe33c86ca93ef1c4c91e49f1892217c24f7c053309d26de031973b020a00aa4d8cd211b5a0dcc6564993a7ee134c2c4497b80b24b5a4a3c0e900c24c4a49bc4c507ea10c2133c2c504ce1bf22b0c20d26ad1526074865d24fd05d609080f9019224dc3bb81750e461e9c3de85fd0c8105d60ba8a390e0e28a20bac12102ea251c49b81df01f2254c03280630b421e041c083770ac226341b8836731860db44d683ad0ee626e42a489cf2cbe239c42488a125524da40d982b50dfe1c0c3dd8479231e43444e14549926e1ddc9e58548909f1c8c37f454992a603e409081df02ea251c49b83770ac20e040328063131a0db43b9884f13720d9c1d68371135a16840b880c100c2007c12281c9035215244c9897b0c22184c2f989c293270194030801700420acc183828092f71e0436a86f10f46271c4e588e711da239421786771092231c44a856b0d4e4aa499d93688ac31e04a838561132225ec91c8311134925ee00f86110c265c944cc81c90bfa56924a3ca0b0d2a0ddca838996926f05d40ef80f912a601940318061003e005c71185cb035e06b41088111029608bcafd836706da0eb418c8695126e27444df8781136250c249bc38113f650c4489c85f11251a564f78a0a8caf1e2ca52417582ea57ec181831112921c2c4c1456180c6018434a422384220fa4a43865482eb25dc4a9812103be26143c085a12a0e0dc44b580f900ca018c1b6876706321dcc1b383ad12e2195c47388ef1092222c45b8397036615844b8895312da05d4275939712e505d60ba89130445195e3d1922f0daa28644bf422380c60184c4486571262084411149138c22184cc68484f80c601840d7890b239115864bb81df12a6018c03085cb12ea5adc0d641df8242077c487856112ce541c1aa89848ac304840ef890f06fa26120efc1df216e5c820efd50703be24541c0892883bf0e0c1bf89d082eb17f4329861312f104862b081df02421654064864701f2254c063806500c6213c49b838106ee05d41c1878112a61654032806300c2251c1b3897b122624aa4bdc3ad12a6165430c92a3120222dc2e9806300c248d40d4494786ee019c032806300c2478485b89ab0352084432a88b5116223a48cb87a312f61eb436a979e926f01940318061131218644c98937128e630c4b3837d2252244c487493780ca018c49b484f8ac2077c09080c90c8e03e44a9806500c6213c4c48619132626dc49bc96d126e0dec1b68966936f26242ca861911f20c444b886e91305264e032806331a5251e30c806700ca4a8c47c88ff0daa23a4367897f245e25c249bc0c700ca25b41bd896706525fda427c0c700ca018c1c08377109e05d64c681752fed213e1c1837702221e044a985950192191c033806500c6018449b892b13565c641b689b70ee60c644d8920d026615244c989e7128e17cc5108a17036a43947d08457109d26c603280611126224441e88ef067a1e8c13586d5056524de1bb87810c3224dc18889a52472264249bc6190b2a019c032806306ce630c1d692a311f223fc36a88e90d9e24dc4d8922f208926c61888a2c926f165437490448ac3077c09080f912ee15844ec491d8cf2506a2b0c06500c601842e585d307020ddc4e0899706ce0db44c983ad0ee61584489c3e9035115862e58a0d0efa254c2ca80c90c8e15242f98a21214d077e0ef8a0a84a313c484541df8242077c0b885d283cf0dd44d341df8242032432380f912a6031c03280631252077c08881e7147e261412889a706ce0db41d6877306524a8c76389b507ba23f44fd8993109204cc2a485f3255225140da8a1284a328fc3c381110b2a0184a8d825113f6152c4f28a1d2a32115c2258fde84a328fc50e8ec683cf59344a941df925204842ca80c90c8e254c032806300c206a41088a3f2c9a1954458919725460eb450e95d882eb0ca41b641218192191c4a9806300c204840d68175141624a42d18f7e82eb018c03081ad02ea246c2dd8f7e82eb018c03081ad00ce01942d08f7f12565d1ca959177227a433482996192ba104860908a0d12a605d42d08a3e82eb05d40908a0d1312032432380f912a6019403181e72a5644f48668a3f03be0d4c1c0892b13562754099836d2e32264c4a38773228226dc87481b5142d079e4a981e72e8e0e0c51f41e7944217f406486470a3e17cc4a980c100ca018c030801f026606bc0e482452e3228fc1bb91e082eb048450689890222032432380f912a601940318061003e005cc0e89fd02960524a18888b116606bc108822f03ce07bc4ea8655144217cc1b9877306da4782090c0c90c8e254c00f80170242052c0a481750c3254ac50f8063219a019489e817100c206bc1a981e703da43a482481bb81a200bc41c4175803e005c0908149029625dc031806114160e0482789c0824303e40908a2102ea25dc50589ff02220194031806107020ddc1c189c1132e246c1b39719026606bc1d689b112760844915922d102a23f20bac1211442032432380f912a60304032806300c2) (ReplayFast.packedGroup 6 0x315215bc59502220adc7568c558a6e63dc0d642b78eee107cc7d8ea5114a3ae4567859502221e943b38779035a06c419d95f5047208c4c7e953b056e01340ee84af25f64f6c75993c51d5e59642298ea113c230cc58b81b518a90adeaa58ea50de63a6cc7f86b30d7210fc75d8ea7019a0b7c17182b71d5163feaa587630ec21d942c48633019a1cdc14b9690b1fb1de4c728c88b1f72294c7cc2ad1d7163de3bb8779183e058cc728e28b1eb12bc20f58f3914a00c401d8eb9055a3a92c78d30100e163be08d8c6cb1c31de4653811b16c5612e105984aac531de4b148ca6b1b70364c594b558ef263825a9c77916a6320a59cd81f16712b3e18898db159e16545aa981f261663b63d2863309fe19aac75c7770ef2373c62f98e982362d1ac73c0dd03612d56c6d85950f4a1de417f98e51912282c5aa82310cda502433958e58eee5fa43bc98e5070216c463858e58eee1de4bf498e38702314a631c7770ef2318c63a58e199122d563bb8e2902362d52c6dcacf0b2a1d843bb87651c46607cc6d858d0b1e137c98558df8c7e4ed2c6ec3771b9d636e3bb8e2302c60c443bb87793019264ec0f87610eca264c0664acf8b2a636c3d28507159d636e18880790b2a04443bb87791c466366a9d980cb1af38ecb0b8e7eb1a716c4c694e5d9bd6585c6e548a5914a3972c6ac753258a607c3b0876523ba03342708588b1a716dc71758d19c0213fcc0f823385fe08ca700d81f0f4a19ac96286730c664b8a452c8a50daa3802c66c7771e763acc7a2804725f5632e3bb92fa9c030c4c70058c98e1a3712700c595303e1d843b28e012fce162426998a589c21d4abf3c4d523b938062ca981f261522964528e012f6b37dcaa9c7071bfd38064528ded314a165408887a50ef216ac7008ca71d1e39fc08d8b63046219b433993f10c66038c28684a9095e5ffc3858c0a9c0337b408887a50ef21b946588e8302362da4118866d0ce64fc431980e30a1a12a425797ff0e1e304a6f6c777319122963bb88a531961b9c3748e38914b62940b8859502221e943bb87790a6616c42d688a51bd6554c6fa97b5046218cc33993f101c6143425484af2ffe4ad2452d81f0daa04443d287630ef25a1c3718dfb02362d146f68231291e19b433993f1148e380430886330c5a038c0d980cd1bca177414b88a52fce2404389953eb14b6294c6685b10b6a2afc3718abab19b1ddcc6585bd0dce2b4ac65c7771b961b8c6e658a58eee623cc5298c99c7639043728dceb14b045c2d9588f95ee2bfc3728ac08b671de454085b318bd2d3e3bb877918f62b5c0898b4eb1072d3c08b8b24b0f316b42da8aecb0cf059c012829eb0c708bc0d8585382363272c0fc7610eca018c033858e9cbb1ddc3bc87a1191238a408b811b15c22d545058e570daa16543d287630ec21ddc7118ddb04621b6c372866d0ce639747309409052e1cb43654b5382362d4ac0ecadd0dc62b7a656c5b515b92bf63bc8afd022e32b2c07c7a53002033407081faafef4b143a9872b30015ed63d287770ef22aec6f59553046219b2567c2390ce529363bb877914f2293408d8ace96731ddc3bc89ed1276046c4bb4ae38eee1de46c08c3f02362ce256ccad915c62bc2bd7c6790dfd5e7ea60963b2bb55c8e2098ab8ae4315c48ef5719b00e00aab5bc3d32ced5ac60a690dead1f1ccc364535980364d62b46c04901555936c41802aac8f0f34a6095db07d658ee271988eac6f122cacd563189c6136c9f9562d8f221ccc36556198a4a611ab03c5ff0be1423e10281fd0412423aaffc05900b6017c7c74f85840a07f47c255f98a3a57ae3cd95dd82c6163aa8bc7772a2d576630b953ea3ff1e0430991feab4b17242ab54f78bf6181c0e5441987e211f4a7b841881bb010406e54338a3a50caabed49b0c06170cabcc0510a9d48268fc8515241154ee0b181acaa670afc1d483a50ee2042cabc8702aa5f19e4c31552b8c1615529dfc501277d549639093f2aa370d3ca77550585de626a523c7a503e929165238a5306f6291271fce5d15fa167471f54ef85ba0a32938c69b05ba49c2a4cc7972f5e3e5c0155487899a57aa86ac20101b61fd283cc4d3088d40c630485569dd719ac076866c9d831a6c35090789d7f3b0477581db1d7d3b060ec81d51d8140a681481d903aa40c2814d02903b6435282dd05b2021520e9bc8740a84f03a4986505ba0c2075c82d50db83b6076486d494180c62502a12c03300d93e560bd818d03223e529e5c26505894e5e1d193d2a0df41cc22b906ea6af136ca7753438c0648da989c5d703954b5e1ff8422a59b09949015291a52201aa83ec20120f94aee077850ca56b1c2c3838bc6a56317240d8526f803249ba537ca83079a29ba956c31f072d4aae0c38211209a54923e5c2d70f9549be0138422a46b07fc0bd92bb02a9483601c808ea2430d4c89051e1820a05a28e7c043029145fe0728246a28b39ec71b85ad1d15450626c8401089144f6190804f068544d634c94fd106a232c37551298d36541421950fda80210cc872c00d002647ba86bc4cf0986194a868c4cf0e3d1f2e3e5957ca187122c86f50bb8bf618c42f950b381fa05aa853c62f2d1e17c260ed0a3198a0e0460e50a386f60ddc61d50758bfa5702836c23b0c6a6294338505382c606ba827c139068d40961b4836d0796))))) (q (q (q (ReplayFast.packedGroup 6 0x259a06ac5c10ef20a9c3b0876701da0ac4156894109ca0da46258303062212ec3bc87610ece13941b48c4b01d61e943b187770eca1754379865f2bc61a4c21f86d30b261374c2881670032009c0518425097214cc19d80d503122b0a06aceb71d663ac47508e9b01aa3ab2272c0eb0ec21d9c3bb877907d20b9c6258247047e0db432f857927325d4c70081891d663abc2258ead083e121427294a127c1380617387610ece1de4625836d273212ec3b187771c021bcc18b86930da61374a50841f15860cec2994e018ef25d4c3bb874d09ca121420f8ac3067614dc78684631e112b0e3bc8a7d0e1a29d24a0c0eb1e9e607c78f8eb51e1e062406c92cb06761f643ed926b104a62dc1388f33058e0fa417393e3062e63b412345c1854e0ab415880eb01da1d843b381712f3617047a7981f1e3e3ad478780d925960cec3ec87db24d62094c5b82711e660b1c1f482e707be4f8cc6f83168b830a9c3b3979b02e20ab4158819d114a0adc2e083e306221bcc3498e0112822b0c78292731dbd2b0e16e8ee0928302e41058ee11dbd1706153819d0ece5e6c45285c701d604443bc95fb0b8225045618245054e0adc0b882ad056203ac088980f25e60b5417f86f30d2638047708ea71e3a3c9476f8f1501b2130c079820b26053b86146883124d6479c3ec94e51d3e3b9ca2a8edc9c033c5c77095d11d550ade15b8f1706a63b82567cc1b02362ca2561c763154b136437e49418b8e1d8415387672f3606743bc95fb0b8203ac3b187650b261b4c379824505fe603c45ec4db0df917063b187610eca1d3437986b30b82164a452c0eb0ec21de43b283e905ce57ec06683df0c7e61243de45338a6e3c347858f09031214ca29bc2b11d4914ce06c93ee856f0d441a78ede846717bc32041dd81e605620c5c24b051503b607682b70316077408b82330b622aec0c580ed056e077408b82330b6214ccc388595303e1ddc6e48aa5158514ce4a0818b114a03b415b85370a66077408b82330b6216543d28777117a1c1cc388f431b922afc33686f131a125060c588a501da0adc0ee811704662504c3885b1022e14cc29b85950eee2b3c55d87071e86372455f86f11c023d04280841e9e8716c455e4acf957622f63be867706760ce445e49419282062c07682b703ba045c11985b1158525060c580ed056e077408b823330e218d4bad42338eee5d3c570859515de16cc4a0892931da08ca4a0caf70f4a19cc280870d159916ce57b870715fd07762d987790b6216d4539418b81da1ddc3bc81dd01da1ddc0c58ad312822b5a552c7a52752209c9e2948f14ef0bd4c4d4a4b846a19b215bc18b01da1ddc3bc82b7149656f453b4a4b81da1ddc15b811b169e1de4a6a89418eee0e0455283110e0e2b5215bc777149507760c58a7681db03b456788a503ba0adc15881110b2a0adc4a0807731960a947a085371e8525063d2823b128206aa7a1c7670eee1de4afa8e2323665e6c7a88e6b08be637215bc59502221ddc3bc9863036208ec11b95f51c4654ec73582b71d720cec1bb8f1331d6119c62acf411673014cc6542b78eee388c03386f3087e4c320eec0ed114a165408887a50eee1de40ee82b703560aac15889411e863c4a0eec1dd01da2b3c2ca81110ec61d843bb876530c606c459c823b1c4616248e382530de61706b1d82a72d210776076859502221ddc3bc81dd30c606c4c75823b2bea388c1bb953b1cd5077645282ab0562077478942b78b2a1d843bb87650476066c2c78e2283bb03b42ca87a50ec21ddc3bc8765067657d4629823b1282163a076c8a50eee03b403b81dd083e632c212849507da0fec2e082b71e923d34262893710d221dc23e45c181da0ac445280ed00ee0774c658777083e2b3c7a484531ea212bc15288a51d9a04443d285c1033663dc78181fb0b62076cc7089938e0e2da22e0cf230b2a1d843b387651dd2163c1b6835331ca341a0eec1dd01da01e40308acf114a1d843b387770ef20adc7a08537089a117cc7b8c1f1e923d441b691b309a6143414a97b8856f0ac407641dd81da22943b3877903ba3d0415782a91e120cecc7e8c5f18725e6cb7d41dd8eee1de429b8dcf18a20e046b140ed856e2b3cc798171114a165408887a50eee1de40d681b100c63154c7b954b03ba1704236899331964d8c02980ed0cd63c347a1c33b2be903b60d681b100c61d8c26980ed30b203324c9cf411e761bcc35c86b309a6471c07686931e323d0c79f84cf31b220c493588ab0fb201ac05793e30c521eac79745c183ba04440b898f3056e16540d698f72a9606c43d287770ef201c43ef889d0b826394a9d8583301a08e4335960b13256366a8d8b0f1e5e514c793560b8ec661620eec111114a05c4c7982b718aa16540d698f72a961ddcc6c87d90fc6582c43388871e823d2420f845b126e12547a681dd094a3b347a880d1097e13d2c6cc77700e201ac236845b01a23d1479b98f51d89582e56786f30d263154088859503620adcc7987d910ce582c79b845b27f210d479d84cb238e3cfab05c7db0fce04442ca81ad159e63cc15b98f703621d843bb8765083e1254b0585b108da116c7a284af238e3b142c480d1011e074c5aa560b8eee1f7c44e86f331ee552c0b885950ef21704c72953b301a08e4c7f554b8b2a1ddc3bc864b31b2582a62ac1110b2a) (q (ReplayFast.packedGroup 6 0x56541508ef10fb23c8c3fe926b25f207747968ee9059a0964c28944306d12bee08b87770ef22caca6a86e70dc62afc188975295572bec1888aaa965700c4034811706ee0cec06a811103a6291c70082a11de62cac9d9985106be3c1a700c0d502221e940fd81d30daa00c4034811707020ddc076877905660b44af780250492096459c80710fb21ff493581dd1c023bd478f8edf25864b1c1018f209c034be41438ef701724b0a08bc0d502221e943bc8e0115022bdc19d811703f64cc47958f171e2a3c32795c1110f4a1de4540811703f62bdc78a8ea49e2f0354700877915020cec78b846315813c5e3bc8a810eee04443d2811703f62bdc3878a6b287a0b4420f8f089e2b0b44770c70f14d5380606a81770312061c76d8ea31c020cec1558ef29c0303b477f87a50eee1de46448b4f8aea1fa633785d4822f2d3c08b811b14a502463f480909a43329c3838cb099571c1c72b4b3988d211bc22e8f3b16723d12631d58318452bf67528afd1db93156308943495c71de45718aa9070229f2571c77907060e146224ac38e0e29fa553c4850df92a5606487610eca476cc2449418da61bca452c7770a67174411d85ca89cb1de464186e3190d035607680d509ca14cc4a08777154e22940b8811706fe17546c58b4f0cbe578a452caa701da0354272853312820cec3bb8779152a0d24452819d0aea2b5c2ea8c4b0236578c52948a58692229415b82a11dba0d447834a95954e03b406a84e50a66250419d87610ece2a540ce81a715862cac150836d134e2b8a595cea51e1a3b7406c8afda5d203cc92d815895c71ddc6738d1b19fa1b6c372811b1a42348cbfb8b3095873d447898ee91d7203cc0ac80d923ce1f7ca8198b318aa3d2254ac33b01d61ddc57b8ad715822a542098ac31ea23c4c7a082ab00a63ae4c658acf88ae3d22561cac10eee2b5c4948af70ec61d84c4786db258a1d4c57e80cd09c25aca553c0d509ca14cc19d838306ee0e0456182ab054a2a9c7894ac38a660ddc1c180ed01aa13944a0877715863d4475c80d925d21f643f187fd110e0774774819d0aea15e42ea8f5b1e92192c260845709f21c1c55d4ac38a660e041bb838301da0354272894106762a9c1508ea51e1a00c406c92e908de1f643fe81dd1dba06742bc8abb1e161b649fc4aa78ece1ddc3bc8aa715865e6c66d8cc3045e2b3a561c7610ece1de4ada8a8907d20da2553c7610ece1b9c3748a8d24620da41f48aa8951b34641888cce92830cec7ab8f4f1e1e0aac75a818901b211bc97487d924d625041bb8f57055603ac1508f1f25f23cac171964b31aa0c5ca3283e92a363cca4a0c11131d62b04117953b1ae21a561b98ce68a67139406a80ed0d2a14cc4a04a4d9956328c36e8ca492833d5c07587791282635462c86e9194914ce34a80d509ca03ac3b187610ece1de4299885d2ac2250462c86e9194a4b143a983110e5631149cc93e306f60dac61349418ec62174ab087670eee1de4373968718a24b143a983110e5656d461c93e330020dec4d18ace90bb1de442e8c590db2316a42ec7790dce1b84651453381aa3d44272853302e206740d38ee91d7203cc06c92e90fb21ff40ac984b0692229479a453381aa3d4427287a50eee1de42ea865f1eb614cc75c933326623d0476684b918c61284bc18c688a671de40c480d925d229cc3ec84570ffa3d242bc85331dd11a5607680d509ca1ddc3bc8ca718f61a54658885d12823d4462f841309e23d0464f93330b8e3ae40c48a8092831de4bd98ca690bb1de465397b31ead1a563bc8ca70b830c1cbe0453381e608340ab44e58ef21394644877718e203b43b087670a6629e40c48115070a0df458d8c3f18420fa411a8369054a173c75a45338ef2139464480d502e217040ce81a70a663d447748eb901e600c406c806b0fb21ff40ac984b06f63cd41f48c3e8a671de46448533190517063bc8c89190603b47ab85338dce314a272c0d5042203b43bb833b0a6638a472b8b55022e2b8427282311b2e39441b98d0712820eb41f3885d116e19642e0870f0e8e2fdc1838e608b831d843b38f571e260674950453381aa03b43bb83830b82293429982350622173cc0e8f568b830e0419d80d501d603b43b087770b8225041d683e905ce1a546c88ae3019a1c1c6ca97e72fee1d4c9da8d930e2649546cc49418ec21d9c1b58369033a0a8478744e595c208bc5aa40d581aa25041f48a8d154e0cec27287610ece1ddc15682a71dba0db478285c106a6341a553c7610ece1de46448c3f06f60a9c1b68c20951b25041f480d509ca05c407580ed0ef206740cd8f4f1d6a03640188a8d191230fc1bd82ad054e01ac7878f1f0fb64ec441282df04e23d6416393e0951b03b4553494181aa13940768941033a2a34553c33b055a3c3a546cf330ec21d9c3bc8a8d18420a9c1b44a8d869e0a9c78f49418ec21d9c3bc836b151a25046104a8d8ece1d841b584e50eee17046838941854e0ada2e0c377070233d4664811b045e2caa272c7610ece1de42e083e909ca0dac4a08a7915c20ddc546494182ee06241588e9e8b831de41568533031214dc19d9741191114ce3bc8a7915c20e0455344e582da05a43b082a73005035607580ed0ec21d9c3bc82b1055a0a9c2e0894109ca0da462582fd01aa4e6415b80cd0eee1de44ca8911022e) (ReplayFast.packedGroup 6 0x80c47c8a558e0e39622e0c1110b8205cc18188bd151a25963858b92917b1c1c38797a48b8304440b98ccf0e0e334c183870f171509b6948822a830f09b400a833b006203543bb81871c52362c3bb81dd1c660c446e78e411bda13962788f51055a3c320c3c26d002a00c406a811b030e22f408882ab035206c415682a10f4a1d8c3b087670eee1de40ee92310af215d436784e503f60b4402595ef005210942e096030fd237ba2e0c5c12c5237dc18895b91d1d17066fe85c11ae20c446ff45c188262ce4aa38fd689cb63845ae8b4716ce1b6cb014187802a0cec0768f0f02360474136803101aa04443d284e503ea2d542e0818689cb13940b988bd9cae365c188883f8e0e3982272c1871a0e512427241879de605c40c384e5033e15d47528f1104064b0a272c1a91dba0a941a98f04830f061c68d426d81aa0444018801504da1704272833b1de60f9478382e701da1e940fd80e102e6282cc078a0b1e1e1e943b187770b9619bc8ed88bc89cb035408887a5006209b42e081fb01c20f8c3b087670eee13941558a0b03620a8415685cb06d219bc17391dd2b6d1706088817316a913960b182b7855606a2136c01506e60f8cb1481878e0e348c183870f172d005600a818683bb1e942e38672830f1de465387070b8232c20b9c7610ece48c40b18117854a06a200ac03101aa04443bc811706f600540d4817302c6309c0c387071855061e3bc837b184e0c1c3878b6c82e7045c1bd87791842320c01880d5022200540d481b10f4a1d843b3877718a6172c373866f02e60da414c82a7288e1fa20b9c6110ef2018c0768111075a0b9c47c8c8b07a618dc318980f2732490458d80e11d7d005607687610ece1de403b82a505560ac400a923106da320c0ee8c52802b0dec1f180ed0eee1de460f8c2712d2259460d86e708263d5c7918f031e263d040cf824b0076109477483ed01e600540b94117806203540768117030e09b415b87a50cde1de46218c45056230e43739602856f039c03087610eca0fac17382b1019a0adc0cf85891eae10fc42e42b78ec61d843b28593152a2a92136c7a50cde1de461f8c8104da0ac4b0141878f4a035408b866f006203b40888777036206a40c385ca84db0c44272418780c61de42bc8163030e0eb4173826d056e20fc62c83112d0d20fe3bc86e70dd20c4465242b78ef220fc62c87e9056e32a4188923d0e26290a41fc7a50cde1de441f8c570622580c52182b70e2648f4630483f8ef21fa415b883f0622290e3b187610de60a9c369483f8e261d3491e870719650ade3b082b70f791fa675c8acf1ea10ade3a686f3061e1cf4066426d85ce1e9433787610ef231146218c3907be1b9c3de96030e0e1d3462441878ec21ddc3bc876507d61f046228c3d1872306462684130dce1c34a5e90a311ce222ca1a8c62822f00c406a80ed0222045c0c381b10aea06a20c3c7670ef2061c1f589a3188a306415282b118720adc0eec6e7033e3d5a0c3c0e700c21d843b382e7030e033431f81dd07bd061e3b08767030e07761529230830f039c030818724c20f1c8ed84db2841061e31f988c822f00c406a80ed02221de461f83eb022e06ac0c381a8822f0b9c3bc897702221e943b1811703ea2c6c75f80e123b622f49cc4117875a184407681110f4a1de4a2483c5079a4f9c64581fb11f2038408b418785ce0eb43bc89770c221ddc07380cd022e23e464586370b95045e3bc89770daa09b2018c0d501da044408b803102ee06240c383832a463bfc76d8ea30562039c78181dd0aea09b68ee84e483bb1e943bb87e8830b1c3c52a40318ef2061453e811701aa03b43b0876703ba00c441f826d055a0a9c521836d18960c445614a43907e1de453c87a514863d3c77f86731e1e3c7caca8a7b0fb23c04327926b0b0662dc7a38f3311f24fe43508a830f763d62521c7a50eee2d3a136c0310ef229e406a80ed0f4a3c0c7ab95950fb21ff40b9826d1dd120fe3bc8a7d0dce1b8c53f831115f507763bc818514fa29e408b80d501da07741f18c4b148620fc3738afa94871e943b087670ef20ac41538ea31d6a3acc1b685750cde3adc3278a7a907f1e943b087670ef23ae47ab82a506da09b62ba866f2c0629ea0eec77914fa29c41888a7f0dc6077415598f883bb1de453e8a71062229fc371830314aa0fac08887a5107e3a8c7528eb904da0a9c75381dd06920d4c74f985103ea3a840ea8a42907f1de453e8a71062229fc37183eb02221e9415282b11e463c0c7898f57049607741a483531dd261442ba81f51de219bcb0181d5163907761d68a71070e29bc41f965d24a1061608b80d506760ddc1c08185152614dc7528f1303ba2aac37386e315f60c4455f4aab854a039c08887a50ec21d9c3bb877915ba5354b728ae303f6291c1b4836d078a0bf406e924129b64e62549c1110f4a1d843b387770ef20aac15682a11d7207745498add29aa5b9457181fb148e0da41b683c5061e409402580a729b64902549c7630ec21d9c37386e30db22aac36586cf09c22bec188902515252bee3bc95b483bb0c1c1818ae30dc62ab20c2c185022e0e041bb833b01aa2bec15681dc830b00c4034811707020ddc19d80d501da3bcc7878f0d030a035caca8eed15fa1f7c8f0857510463c44595c64f040608a20eec0310ec21d9c7818f13030a))) (q (ReplayFast.packedGroup 6 0x6c48439015202e3d7c05981710692423480e84c9099e404c80c8f1727ee0a74804508d8d26541436286b32016402480d94e108e24232843c4c109864064b1d901c91ef3c147af80b3017a12ec0b18171069223dc80a84bf097a130c8089013203a4dfc8a0900f0d261b14c5990090fb249ac14648f79e0a3d7c05980bd0976058c0b88ebd210e404426584c5099a4064809901d0cba23dc323864120121e542f5835d0dea1dd2843c3491d7a4dfc83c8441201e1a4c3cc93c3006a0d74ae990089e0b067c7824f1782c646bc80c8f1711ef01a405d80bd0976139c0b18349210e40348ee900503620f9432e86470f520f0442987dd252623da8eec06328ba3c928d7c4cb1e2d437e16b92f72015421e0b180630976132c2669019203a1eec8ed86470cba44a2782c1631d7a066c86f9015210e40341ad8363235e40442668f0505ea40728d7d3c32351437e0b190dea253058c07581b101d2405486fc4bf097a4044851d1df2025421e84380e90361421e84381b09e4b12ec792508da4b201ca843d00502c6018c25d901707ca41c48088f25899a3c9480e5071a84e46a4acf94f92fd261a282dd2cf289d4136219869b1c7d40ae99981a70cbe40ac808904d202a3c8477a504daaca1522815c5710ba540960ff81fd2002400c0cf857523c13f7e22a8ef49f5b40047acc19f202d3d2e019905c9e8705bc8004f0589963c1480c4f35801e0a1a799c38f07c13cae06c806e9e432c7480b9333201e0fbc78f84bf0556401c54a803f225238fe1529008963b2c7480783ef1e552c7607280611e560fd48098b1d1e42137471f869b20120bcc0664e3f9e3e018425f84350ab658ec80c4b1d9e560fd480985950daa3c7c25f842b203a1a5c3d08f33086a15642ae855b200240640cd8169163a0a9408485510d9a38fa799c7450d2e3cca795cf1f1e56407434b944b0e8a3cce43788c927a93cae0728f1f097e3c8421984310d3615742ad90092002406417984e327313c8679080e500c23c9617480cc9e4321bc927886d11563c7c25f80cb09c640642ad82ab200e0a94804869b316e092c9448289201a0d2405c83e907be1ea4a394f1f88ae114c2258f5f202e4ccc8074f17a3be404278ac05d0fea47bc404801309013c4604095509e1f115ca434f0780c203a48ed4f05897e251c80a4f018002002c9de47eb810612f43f54eff9d7a1e9a779cef302da059c2ba8019202e114c22d9015235e3d7a779c1b31de63d7c77bc19f202e116477ac2b120353bce034845b08a2115c80b900f202a06742ba84d50cba4f643208019004e042421184a521bd3bc63a2901505ce235a776d3050b251aae35886aa812b02540fd4edf8f2a3b761e98edb8e461efa6e4cdc91fba115c8b24dc9889611447f94d59aea23724bad85bd0b6e2b4269ec3412446013c0a24b4995922d247088e071af2484469e4a7594ea35641c1837f1af9356661d838518d92f763878bdc9a8758846544bdd8e1a2f7265fc5b50b7638ba5d2d6351b512e6e6c283b11a852e6668e8dab075e35625c5cb8b199e0edc6974b8b87660ec465f4b898aee15bc3ba4ab195622e2c5cd83b717752ac65c48b99075e2e9254fc57b0b02098254bca85153e2ac2542ca85152d349e6938fad02fe4232693c1932a4d335666a8d269d7f161c3ba4ea38972015430681469d435de44e64e018f361632566c6c528d92a8e0c6817f210d29d65668a7507022a8a24ece0120e2127480a4e018942125c8094d4781b24d2c6a34ded82f2056a6ccc3ef2895365e25f865108a613e26c6c637276935360f68d4c9b17058c2e54d4d8092052a05bc04d0eee02da6a4c0510295351e24b8fde9a13342434c869b1e95342679286971e3533fe02698ca950f1fa422a846f1d5d27fe39089fe950b2a145434cb38ee21bdcacc48838a2e220c2ed4c8b82160722631c70f174d30f61d99838985733fc6a383af1b19306e6a68d09075e3662112c1d704492d9e3868bbc946f28dcac14b55a09a4aaca904b5388ae112c7f04b4f883e10941fd91d72ad2191259cc46122e52c7625585e526ad2c6e00d802908492bf610e922c95f71474b754ae38a2a166c29d4acf8eda1dc43644ac38daa1174ab64aaba056416a552c76d2ba92a56803868d201d2a4e32385fb0bed2a362278fbc9507211c9544a7991ba4bfca744a718f2219e4b474a6f8052009c1994a4784f660423d7c0270a56072486f479f8e0e2cf22e0c2e70199139611781332879061e20d8487096d05ce241862f0be1035615f804b85a6038405240318c764d1200ac1110eee1de406a8031002a0cec0c383770702012c2e0817309ca33ec1888c1e89cb1ddc0b98cf90dc607743bb817319b6139467b45c18eee360471283110e0e389a08ec6d301db477c37e404b802a061c1c08377006203542e0804b1b221c1c6ca83070e1e2eb2025c0d5006200540c3837707021704188804b1a061c1c682404b860600c406a8015030e0ddc1c0811b0b82012c584870f16a5012e06a83eb079a0f14181803106220eb407680150676061c1bb83810236170408e817102221e940fd8a4703661ebc0258ef30f3e3c32025c30f06061d8c3b087670542012ca35836d204a029c92084830e051ebe72a870f17e91e7e1c08a6f0f3e1d143718e591a921ebc95f92a894df3c4c1588ea52586) (q (ReplayFast.packedGroup 6 0x3323a3c0eb27311bae25f803308de3cac3f188870fc2232406c8747203a1d1434b84f70e1a1baa3a3c4bf006611bc79587e3110e036426e90130e8e4bba3f8c0d9031a2caa1dfc745258d078e0f18813232e211ca0883bd077e0b84a9f46ef8012055213ac3512001066e152900903361bbc80b902b20321fc480891d3003a5c542bc900106a609d23f8c6ef202e40ac80c9333201e066c80482b12036018434d844f07de132c219886f249e2c3c80582ef31363c8480a46ef83361bbc80a806105d2626a377c19b0562406c0728061163a404427080cd05d2066a376c2e90955066e80482b12036018475e901d0d321bb49998047202e1fc40b8819b20020d4c377921108d6116441890152022479c8db959f09a60fe43cb974b0ab21dbc3b8815901e2568a377c2b120361bb499990170fe21e84804819b20020d4c0b88047203a1a641559007049653f441a88cb2b561bbc80887430e8a0fe480a84252352526c8d947f1808e1fc2376c2b12036402480e900f0dda2a5480b8465055644d254ad01d0dda403c158901b201203940d38a95226a113c2309011202a134c33495650a152a560d392de8ddb403c158901b20121a643a18745202a0aac8038a9529fa20d443888cb0dda405c8158669203246cc2679011089e0fbc82646ed88ca1e843765135a00e2a5489a527189c212aa71fd37502b509d675e81a704ea40341f493a284eb4ccc15582b120362a54807814f075a38fc808827523a6156400e82a523be46a41b384b3093a33ba71fc2b120364ccc80784cb07de113c9388e3e84eb0aac8038275100a0a9492795a920114d06234885388860fe480742758416539c0ad94dd200605c40bd817f01e2000c8028f5f20564ccc07290192506401c13a8853252656a471f427582fe3d7c0bd900501ca05c403d801d00364a0c803820b029e0eb475e82a5056240241b3901b05ba2a5413a833506fe0f041de87ab071e40740e88333275e5c5429293d0a64f1a6c34c901126824072986c20b00b60d5c984928d251e4a4c007828ea6130024005951ea60b0b5417282e720124034127835726030a3c40194e6a5ef0b9c806529183fe0804361d00106be403235ac0c501861ad42558f5e8d6b1b1480886b52036033c019845d00de1f6407790150d8612fc26190110d8a4072361c0eb200a03bc80a80cf018a1ff443380330d26020475e92912022115c9fc88d11e56156400887df10464bdc05c82d905b6403480e86bd0d864bfc80081790ac6055480c83490f764cfc32383e30c9608a297fc35f02de041cc1852f780b223d443a900103fa0804801900d06be5122948c0eb200a03bc80a80cf018a00cc02c80810d8a1ae480e901b05b611bc47a88751e56400410192910d2609ac3ec87e124d6232412690090d8a1ae480e901b08de1d14375937f1529093612682d705114b9e0779015097a12fc26084c32026404480c901d0802160cb8a4deda4b201ba54fc0e71ebe00cc075900501de405406780c303fe05e497b900925ce12f425f8a9f2026404414f914106921564035925b1bd94b9e06780e71ebe03ac80292f7201205e40ff8033010203140618ebd25ce404497f829f069201ac47a87d905b21ff4806815b06b20d842ac9780a5cf03ac80280e71ebe05e40ff808100b203bc80a80cf018a115c4698563284a156480c87d90fc61f7443a88871e2e0b6c806901d26da1eec3a192e70c8d4bfe01480c508852a7e75e84bd097e1304809901120322a7c8a052f783fe0b5c3f252e982e205e40b39000a59f1a5c963c2a720353d0e2ac85631e854b161788ebd004a042c9628775305a1e5c14f52c5804e009417880650d7a0a7c9d7964123b60c4c9b652ab82fe056a948c58320314a263dd86f924e72a4c32452558746019c26f9453019e039c7af925524cb1f948045255860a468a928c55905be4944908869920360abcae29006a4a320c48f3835302b5484616f835305194776008801302ae200c1444b5190da21bc8f3924f02ae003c1444881910a2204400984c913b115c9fd85bf8d261a6c3a0874d203512ae030930887ef1ea41a4838f07a640341f283be845b0fdc80c822d0ab6405c0ce9005040649ac47b834902e2016406784ab201a0d7c80480730fc6221c2df887500160a1a2dfc0cf018a030486f90150c9e23ac38484f48957080c0b880cf07ca03bc80a864f04524c9c41040b580fe02d40009003077a633c1c781d3039108b680c88f709560fdc11644aba03222a443380c50c9608e480282030c4a175c1fb8431126e0fb41f790130926403c8d684ab0cdd0fde22b853e845b058c47b8867045a40141fb853f81de40521fbc64f1ba908b60b8821128ba08b411c819d08ae405c326855b16a2540ca7f8431113a0fdc29f85bea35f033c0394f2580d203ac0d488f702c605c40779015019e0314894937f20224b7422b8f24a25303bc80a80eb200a033c062900f28c662cc23187d90fc62184443958d09ea175c325864f0c824062846c45d08663c9698080729e0b0d7c80682f311ee057c03181710692137406680cf1e0a405c0ce90051e4a421e37c900a9e4b0f94100808105b202fc932885503a64cd41de9003071e072278bc08105b24a32782c0690b2a03ac0d848f780c623dc8948f051e4a4042782c1630976111c0318f0511ee) (ReplayFast.packedGroup 6 0x406445785292c86161408748af8f764a2429686489023402416b900b05be407437c901305ba403494b83a320060e3c91a801f27c6401486f9015017a02e407880270c9e1764a748811101222bc240862507ea1564b8a9010a52f402416a923509563d7c16e900d003e4f8c80280cd21be405416b900b05be407405e80b1004e009475e92030dee0c241ec8863065a60b43dd92970e664064084902b200262e48085235803e402486f901505ae402c16e900d05be407405882d501e23af4271901926024e6c1f0924507ba0d24196900507c61bdc327983306c648d4800539b85be407426e901309c240441fa84e320320b5c80582dd201a02f4078838f0746400c2ec94e910222024240530185be1ce480e50df85be407426b90de963b2c7416b9008a52f1edc37b8774a50b1ef43b486fca4bb064c80b461d82e205a22a2c69905be0a2441a888710b21872124c713049200a4012801b1d7a1a4c33e925d06920cacb7f8799053615fc365900902d20ac416f828f02e23d7c93587d9235240549ba98b3201e4d6421291df0a8a12d292ec67d0d261c4c0128ebd052605bca6f90150ab210fc2c1879701de235c80c826504b6098436582e7099e402c80390090ea24034287820f0f56192c1268629115e20d2149c67d0d261c4c01480251d7a4dd4149900102de059ca6f843f0f2e05c4132825b04c25d2c805900720120ac47af929704990a4e349925d0526402292ed25d26ea092401082df250a0204041900b20260b8c12c84d9200e12ac0668f5f01d640141448179252f49ac3ec92caa50b0b7c02d84c326ea0924946929306a60a3a92ec021041a07fc1059019200a403426f93e2a3470b7c2b186a1260120ce26184cd202a0fde46b901084c70bcc019937500d20a9c80d846f252e01bc97587d90fbe03ac1898305061e214443387fd1152208c802818d04c640040ff937300224a1454f87412016468c1fb919084c740140c6937500d23af4131900d04020f943f8925d0452406480b864b0aea191c3d487b510660d241fb83c123460b64805483385e64f640128107021220cc14f426385e63af41af933f2fb240643d487b70982080c32786290ab24bfc13186bd053d4dce802814f03fe4c5c0aa81a9201a0d241ec941918954c2e10587dd00b64dd478b900b0fb2219c0048011000603dc43a82dd20120a947af928505424644153900720364a5c1a492eb03c603ac802529789c21bac80841e38fbe210c41187d910a2082c0bc83e527661fc41c581e3070d4a1634986c511a24042931d37500da11bc9634fad8066232a77bc4c305c24a3277ad00b201a1f64935939a8ddf13843764435a012092c80894fb106220d492791e710e210d437790190ab6158c7d646efa012404412594fb1062479c94984cd05be05c402e819b200a152480a93751b2e405c0cf902520024a341a986ee9b2f4dd48049011049653ec41a8887033640146cb87451de910d626682df0d4205c402e819b200a10dc21a800d00223bdc80c8549202a4dd422987f3204a405a77bc1712ae23bdc800507185d24a5a7bcc71308561b34804869303363d7c22d84cd03263c1ca7e82ad200d3c1e41a926b10e21f64219800700e13b060ce92849c7f0ac415286cc910b406c375900691030f8c9ba83e9200a080c93187f08ca31944432c2a7201119461588f5f0d264dd4350901d09c60ba49b6900d019a0b74031900104161f922a4c4d501d2152480b865d0a1e01849854549893a4044158901b08b2018426a80e9019a40440cd900525d64e541749009201a3b0436682fd07ca35b224ecef51102100480983f9201e0fb426f819b200a01842a49015093a4dd425e8651288e409434980e725d612ac979900905aa3c448054651a02a11849ba819b200a405c32884f5110a2194ac993bc8a932204200840307f2009c26f819b200a018475e8549202e38fc80093730b0605bc838944d07ca0d6c8064e3f91020fe4200854901d2007403d819b029e06aa2a4c4df0ae219742a486410bfe12da440c4df03364014c2084410ab215c42c19017200238fc80486c50d72407480d925511023c1c80a488189862202783c0e925d522060ff805b26ea19443a2846b110213e271fce3f1e0e405426f819b200a3de492ac2d509553de6c20869309be11042ac8583200207fc928900d26ea3c447bc900b24aa400a71fc19b200a137c2208583200207fc2ac98410d2602f41a98e3ea4a30d5cad694ee9e0f066c80284df0882160c80081ff0ab26104349806101d2494480e8f07201a0d5c066815b05de201480593d5a49e5382928c19b200a40040ff9250a78b1564220537581b2036c9ba538d88964e329dec2ab200d4ea63a7850ea6eb40140cd8f5ea6c705fc7af535782f640129a5c033200d4d16455886ca667180c2aa52ef82fe4002908c4cd099e132480890192e42404a8e9c563086946ce3ec87fd262d44d61a8900c8e3b60b4220461d85be12ec26f84d309b21c7480c9015202611bc06c87eb0c3a13e2826c69708ba63c421a502b89c2112235ac2db203a1ad454f4f2181620b5407792eb11ae135c2689011203a404c34b82a51ebe0a847a5900696570d7c800817f21192c7616d901d01de135c9754a9588ba1a6c9fd48c9a0360a940d480eb1192232e150900691933d7c17280650dd6)))) (q (q (ReplayFast.packedGroup 6 0x1a4c9e890111526402c41b86f92032404c26585d91e292a4e16c824f07262c3c41688cda4ea0ae241bc6f70df21ccc3ba879715263afa313c01f019a06f4114810520060d948048109020e009c40886271ce6404a313c027037a189c466901104520414801807f05b2081c1b2900900ba041c084801f019a20443fa880907ea017475e84810bae3afc3ba86f7106d3afe3da85850c91189e0de8229020a400c03f82d9040e0d94804805d004e041c084801f019a20443fa88090c4e203c0788ebd20323afc80985d929d20e4c80586f70eea12041fa90110b0e40aa75fd0031ce7017437c8837906e402a408cebd1022406426584c72022404c81586f51d7d204675e88cd202212fc80a8811098a404a408c8110a0e1bd439187750b0a191a466c5832055189e0de8229020a400c10383652012017403f8109020e0b640138ebd017e189c80c88cd097e12f480890130b064f448a048cd804e041c08481bd020a400c103807f05b20d94804805d045202fc00f862720324c5480a48118e821bd43da87748c4f3af4265901127a24eba114c01f019e4dd406684d7202906f60829003040e0d9480482d901e2007c80e8229019e4dd4066901509a6135426890112032404c35087ab0bb220442ad9017037a233486841bda6ea405426a901909a2404c2ec80b3101e22ac0de862703a6192c10d91f120092046a3e934511c108a680e81052006081c1b2900900ba01fc16c822910221fcc05f928d249e22ac9458e730ab2495480886a1086e004c97852558ab204148018207004e160c2bc9019202e1eaca3993b9202939ce082900300fe0b6410383652012017440887f3115a009c739901924aa1a842229010a4ab1eac16c90d09ce70d948048105200601fc1038811004e4eac80886a12b2d20460838105099e133426490192022404c8de9140845340741b2900900ba041401388110f2e1e443cc816d0452130c266901523524042114c693203a400c103807f05b21fcc05f88ad101e208c38f87ab203258c40b8820701e2007c06686490c8e175c3258239037e40141d88228902304240838ebd0f8b19e43ba46bf820e041401384cf0986133480c9015202246f48d4436590220a6435f901110220d7c806816506ca04148018109003e49540679375019a405426884d709aa404c2fc901d20321f142ec87ab1ce6392a92ac6bf2022017c082900310220d7c8068207020e042475e83650eea0d2403f82d924aa407492e9015097e1fcc42b926307ca401415082a51e3e401c7af803312f5498e99a86f720154976082900310220d7c80686bf2022495480e801f3145495602f820700fe0b6400f84cd0fea202450a901525c2405426684d109aa423680990191e970fd4574c5d90901285626682a51ebe115c15387cd0d2e406a35fc105200620441af900d040e041c0848ebd06ca1dd40af8165069201fc16c80270d7e40ac8a08449203a404c25d84d309be405480c85f90f8a4dd42ec87ab142a2ba43f988571cf20e141e048118212041c0128ebd053e20448088b1d8d7e1b1c3ba48119d7a04240838025053e1af480e8693020a400c16c842b163a42347af8f4b1022082480c84db14e2404a7a5c4cd26ea405426884d5054e404c80c901b07ea176422e92f50865204675e86bd211a3d7c80e84cd00be1a4c03f88111e9542362158e3e963b2c747efc2a51ebd2c7600f80cd019e3af40848107004a0a7c35e901d099a017c3498105200601fc16c8811163a3d2e3e6923f08ba00cc80d82a3200d2c7600f81fd25c64012408cebd0d7a4074266869300fe05c40b687970eea1abc80d845d0f9a082480c857524b91c762b0815502ba40642ac855d0c8e405c32f935685b30b6480e881105420a9415390071ebe406c1318f2120290b6616c9011102202f405882d5004a1c4c170900d0e3a404c1fa8a7106be400415282a71ebe406c0bf8697211929c6808829f05421a4c71f82a7200e3d7c7a5901a8e3b0b6c80582e1201a1c4c16c901110220b54012871d053e0a8471f82a7200e3d7c80d8a7126ce3c841ef940330fa405418786eb27311c7616d900b0df60b84806881101623af41a4832d06be0d843ba9001021a400c15082a5200e3d7c019817f10710b664088ebd05b2404c3ff901d05c21c7480647ff804e0094a2c86c50dea0cb458e471d85aa007c16c901309b2033440880270032009475e82db24aa402c37d93e30e3a0a7c3638305061e0b14b21941925fe06a4625471d85b2404c26c82db20161bec0138ebd065a1c7216cc811017202c40788fdf06920cb416c900d06be1ffc8009263203a0b6c805946b200e0a947af817f00664b4c0aa5263804e1b148158529258a043a16cc32d1022009c75e82e105b2407480586c50dee2c76c16902a8fff0e3c7ef8349102202e4078835f20022c747af819b200a05ec0aa87ff1016495427084df203a406416d94e9201648d61d19002963b3f7c408835f065a009c91a9015163a134c80583a3021e14a4220523581723f7c408835f20020d24078817f02aa479c3ef9419004e48d480e86c5275d48d64088019004a0b6c80582bf24c60a049a54fdf88f2204416a8025053e51649f948af88ae3f7c7af46bd8d7a61ba408d00905ae402c16e900d252e0e8c013801f00320cbc91a82df203a009475e86f71022) (q (ReplayFast.packedGroup 6 0x564082822902fb0a9c0be41bda58e40340d981592022041400f86d502fa0bcc0de84bb097e14fc06641bd820a05640d986d502fa0bcc11486932002081403f901100b60b64078801f0fe61fd405f885710e2479c08485612032138c066853f08aa10cc1fa9013037a1ea438e41bd8786421a0bed87d159e1b243b7810e82b305640be8109201905f6082900100b606f475e817d04ea402424e9003040a0b6403f82970fe622b435c901b0d8a40743498ef10e350a5e0be827520120a5c00f80cf26ea0334263c4d320291276085810d163911fe0828353200109d6082900106a605620dec159020a400413a9135037a3d7c25d817d003e11fc066945305ea5eba23fc0e9093a4054260901884eb06f47af819b200a04140bd9000837b0414800817f04ea02cc05d84bb02fa1a4c082900105b203c40138073088215640ab91e727da402436286b9203a406c90881bc84eb009c25d80f10176041480087d90ffa4f140ab4215820a400400f821482fb009c0be8442842b4e54077900d25d60d5c804417d82b20d240829001004a032c14f8353201105660ac84df2032041480084bb041a134c80a937501e20b6426c9013010649dc0b880c5003201ec9b1415982b240540138443003e03bc83892f32f5d056601384430d261104082900105b24dd413a90190ae2405c0be8f5f02b20604236880523ce085492787df201201b4002828e82fb066c24e817d200909d69ba802708861a4c22085290ab2041480082d901e23af410684c1251e01fc98490032012042c58e42159d7a09d417288d71066085480a444980de00141434159820a400407885590ae206040ac43659e022c8213ac105200203c4013827505ca0b9c1719009201a402c22084430ab21a4ca6e82b99006538213ac10520020b640788027003e3af406688d70956033c07590151ebe40140bc81ff02aa49dc8f3807f00021f7c801806d0216043423791e52035085625e901d0ffe404a084c275020b042408282e92039041608482e705c60b94806900b2012041441682150d260d3ca704215820a20b408482e520120b9c80682e320160854808834f11bd085608480cb26490416082900302120b9c80682e320160e4c1729009049e0b6446641bd88e2405a0dbc03510a5042610a81090e8e4012084c1b7203a1afc082900303fa085423f9011004e4e1c1b2900900ba0414801807f05b2007c10a80cd019e1fcc456847f20220ae480981b7203a06f48068109020e009c75e8f1120161bec38d87751de2161c80d86b7089111fe0db901d003e085406680cf037a40341b2900900ba0414801807f05b203c435084cd098e40140fe80bf0fe6189c590940123de203c45690190692004c21b871f0c3e1ea479981be857306dc80e801f042a0334067836520120174082900300fe0b6426482b90f5211fc80886a1098e40140fe87f3115a1c7a263c0cf03365174240cf1f290e3d7a23fc215004e110415c87a9036e4074264801f042a0334067836520120174082900300fe041c16c8559237a406410485d9017e22ac31542b9836e4074264801f042a033406781bd201a0d94804805d020a400c03f810705b203c415c901108fe05948de83e120320e3c104926929d111fe15c9011036e40742648479003e085406680cf037a40341b29009020a400c08482d901e2009c22486930bf249cc80c42b9836e40741b290090d421eda0dbc01f042a033406781bd201a0d94804805d020a400c03f8109020e0b640138ebd098e11fc8098809106e20443ba86f71966402c1a48165049e4be4416929324ea21dc94682b9036e120241bc4c7042a20243a081bd201a007c1b1830107bd202675e8105020e04240de900d08fe404c263869327a21edc808447f8dea1be423f87748f6f007c10a80cd019e06f480683652012041480182d901e213142fc90190c4e07f4802819b28ba3c7c3e48f5e8c4f01fc59090fd06923bca2fcc05d00fe082459080bf0692203c1f0838f29d1131e00f8215019a033c0de900d06ca402402e8105200601fc084810705b2009c75e87a90f6e1eec3ba901904121bd480984c70bb202fc3fa88ab101218ac2ac84818cf2120481583f5202111fe3db83632b31085623f81bd201a0d948048105200604249ba8229202a407426984d509a2404480c85f920261a842ec82151ebe035c80283e91d82405c22d8f791bc508568019375202a134480984d520321764269901d033607cc10a82b10d9908560cd900520124dd480a84d320221a845ab821505562b9c21a900688ff12ec1b29009020a400c16c847f041207f480c900509c6137c26a819b203a404480a8f5f0d423c7c3e4447f89760d94804805d020a400c03f82d900321fcc94687f5249e4a2c4048627203a11fc26c84d1202240543508837002653ea41bc4bb018a10cc46884531ebe3d6403d447f820a400c03f82d909760d94804805d0fea20243139013203a12ec03f82d900ba1fd4404928d25161fcc456847f0bb2406426f84d52022405435083f50e3610cc276847c88ff12ec0138019090211fc1f884950846403a313c4bb09c2138c26e908d202106f61b2900900ba0414801807f05b2081c0de82290c4e12ec27084e309ba1fd48089019202620247a54627837a08a40829003040e0d94804807f0212041c16c8ebd0c4e) (ReplayFast.packedGroup 6 0x6009800d2032000480e83c30212001c082900105b203c402d900503fe09d202dc001203a003480c801f2c750006009800d2032007c98a901502b2404400090090d420424003810520020b640df81ff200a066c2404013800e000480481592022041480082d900b6004c80e86a1261a4bda02dc0cb000e0004804800d203205648088105200203c40579375202a085417482e302ba407480588050d424f52009c00700024024082900105b203c417a82ef201a402c10583572605001e0009009001a40640ac9011020a40042ac855d202e004c9ba8109202a032c32e821505d20b8c320901d20161a84a709033000d004e0ac9011020a40042ae90170ab20004804800d203205f480182d9003e004c0ff820b200a40340cd82291ebe407402d93f7202a3c7ca43405b8cbe030c065947f0c820f3c0e1824480270414800800120120d4c02d900d02b2404408290010aba405c2ac800d20320b640788013203a0f0c114935724ed016e0ac9011020a40042ac80012012016c16c8357002640741e1928d0fba4a4c0a8869b085e406cad48449017e401a0a8c2d900022c8480440bf855e3d7a009c0bf00024024006901902b24044082900100b60b6400f86a102a24a349459293051e004c12593150866401c80a845705563d7a0a8c1592022000480486a10e26003480c817d2006007c0408083015a402c80984db0bde0334be486fb2cd102fe000900902b24044082900100b60b6417482e3203a402c350808124925382000c2e50001001e0be900302b240442eb85ef11c6404a000c001037a003480c810902b240440829001054a3d7c4699005054a3d7c0ac9011003e0a84153888525c500060de800d203204240be900302b24044082900105b215642ae901700020544003901d054a3d7c0bc90050cbe01b480980831429001e0829001000205440a9800d203204240be9003021a042c0ac901100b60b6407880251d7a1af41e184e3053e02fc8f3871d0f761e541b540019fbe056480881052002157480b8559037a003480c810902fa400c16c80f1004a000400381ff04164014806865f00da404c1148233018a0ae432181c724890ae600690190cbe06f40be9003021a042c0ac9011020a009475e87b90eea0ae414f95db048e0a9c46442b982b240441fa800d2032042401286930d5e406c5958a708467007c971422989c61eeca3f406d89b608ca000c1592022115c006901902fa400c01380830002404c03684db0bde124c3f18641092a221c32584f4800f016c93b87f5260e0d244388007053e1a4c46841bd801a4064084817d2006056480881052002016c16c8027003e40549fb84d5200a03340ff80e91ebe05e40de85590aba405c32e86410bae17bc809808307ea1fb49838877006a00cc23d900f200e1254af841bd801a40640be900302b24044082900105b203c443587ef01061144809900f0bde46b2084c01f019e4dd406684d5202900360be9003021a042c0ac9011020a40040128ebd0ac60ae4804810905e200341a4829f0d7a407415082a7054a401c80d8f5f006605fc826400d8572402408482f1020a400410681592022158c0be9003021a042c16c80f1004a3af42b0880710e206f49478081010600348059013086e1a4c14f86fb06c21dd20dec159202208a40de4109857240240ac9011003e403408482eb019e4dd480a907105ca06f680e92cf03790bae8068159202203c4082900102121584403887110020ae4804820d0ac605f4801810b00b60b64012928f1e2e0034805843705d61a4c1e1829f203a0dac4e687950f56283a15cc47f02b240441c9901d0d420ae40829001041a158c16c80f1037a4c2494742b982b24044082900101e20b8c173900b201a0d5c15c856087270414800820d02b240442b1817d20060b6407882e904520f0c435928f072605c41a48357200a40341f480eb07b2070411f43c38102020c80586f920250e4e1748229020a400410681592022158c16c80f104eb05ec43541bfa802439421b417d837e40740be9009020a400410282d905d208a413a84ab0fca3d7a13ac1bf203a0414800820500fe0564808805b05b212ec26e84e309ae1fd48099019202a21c41fa8563115e10c20dfc3c301960564808817d20121a840829001040a03c417182e720164034127930507260d5c8d185590aba237c13a9019202e20b49ba880b202a55ec0df43c382b240440be90090d42041480083c306a606f21e1c105200205f4804835304eb056480884cd020a400410282d900fe05f480486a1164106f60ac9011020a4004078801f019e4dd4066901509aa134480c93f5202505f60ac9011020a4004078801f004a05f40de80cf26ea405417292eb20e24c5414f84d1203a40641a482a72026406c34b93f4837b0b9413a901d00fe0414800820505b2016c0d9817d037a02fc8f38159202203c4012829f06920cb450a928f0ac2043c80a85590aba4064296901709aa0a5e32e864084eb01fc0829001040a0b6402d81b302fa06f405f91e730fa056480880f1004a0bcc14f8349065a158480c84e30e3a1eec1b541bd82b2404400f84cd099612fc80e9019202a0bcc98a417d836606f41788275020a4004102807f02b2404416c817d202a0a8450a82a5200e40741318f5e82fb06cc0ac8105003e03bc838817c84eb))) (q (ReplayFast.packedGroup 6 0xb9c0408b0f201a20c4949926b10aa22ac3ec806f00e605c402d90010302082c1ab921106c901be0568f5f08d211c4807901726ba4844a3b901880270014131901d015a3d7c00092eb097601bc808845d017e405426884d51e42404c80c83f5002621c43f180b30542401c019820900e204340b88166816702b47af83f5002621c43f1886d10aa020c22e8ebd0692098413a87cd00e2035c0868171200a0d7c05993a2817f4dd410488ca80df12ec172800111ae137c26c843b087e405480c901300de00b412e829b052501be04180ad1ebe0b9446b901508de1d149ba80591d7a3cac6a387e30fba403c44388eb09f213dc802864b0c9a125420f90170a86174c58e819d200208344bd8ef705b6403480583e906b20e7c1ec4005815a3d7c037900904520b941509007000a082480888d704924052002c0ad1ebe0434002817130ce0d7c05f900c841302b47af803320ba404c26881b78dd64052037c263203a02b47af82df020a4bcc066900b02122c3c93587d900de404426682b880df02b47af9341015a3d7c0db806e820b0b7c0568f5f019612ec08282b92022235c26f84d9202a4064809874508de1fac2a28209041e093c801900d20160e8ca35824b200d0ae622e87c8820b02b47af8001021a0414002886f02e2493c9be816684c702b47af800d05d24054066937508de12ec27084dd09c64044809901925ba020c437928b10e2493c3f1905d0066401c15090090e72098a13ac0ad1f5a3d7a131c0ad1ebe0004a3b8a9500e640341a492e907be066e1f49004815b0ac480d819b200a018415580e7054a401c80480ad016202bc9ba9015001a407434c94fd1062215413184d311ae0b9c17f850f201a0d3c1f283c10f5640642a4865d04e9098e1559007054a4024158901b00c202b49ba9015001a407434c94fd1062215405780b101ce066c802800104c64bcc255900b05ce40341a783e5213a0ef4801838f03920a26a8081d084c740441559007054a4024158901b00c202b49ba9015001a407434c94fd106a21c400084d109aa404c80c947d11ba1564800843502d102b61559007054a402412580e70562406c0cd900500c2000414484ab097602b405c90df05be0b7416b9015203a403480586ef04c6138c99390112026406422a83f50c9e10cc436886f1156493c14583491e8618a431287a90bb2500c80140ad8562406c14484ab09760a94804819b200a0184056901d001a1bbc27190152022406422a869b040643f2056c2b120360a2425584bb054a402402e82ab200e066c802869929fa4a4c056928d0406406426a902509be40546cb9016815b406c80486990e26020c056901309b21b32144c2a520120ac480d819b200a0b5417482e705c64074806900b0d32080478884c3099e484480a828920310a3e2bc81688513152413ac191202d098e26e86ec84c3083410786c2849308cc80c84c126ea3af41509007006608a427084d9203a404c153901b08de1d140378d470fb21f8c80787fd110e0fe427c864d202e11142ac85790ade15dc8008261041a0a7c1a492aa8467137c114d2eb03c703ac802818d0542401c01980eb200a03bc80a8069019e00040f19191054e098c805806b2036407454f87e308de0efc800888711d608569ec901883c74b1c077901501d6401494883490542401c02c80cf000211bc03987d90fba21440f1900106be40341f280b51dee098c80e41e3819e03bc80a846f0542401c03987d90ffa03ac802834900662a7c936900b2006078c12f900d060a510a0dfc4050df906f635986f282fb406c3a584d71d7a03bc0aec7a702b31434302850e816740341f192c8800b018c06b900500d24dd480a80b30162033c084907111ae4c54082901d202240644378697249e0544826800500660a2480382a12011054600085590ab605a40ce9016821b4dd480a80690212235c808845d016602c480092ef021a158c80c931500ca402434d83531e0e0a32086d2ef20024dd480a80690212235c808845d016602bc058810d20324c5403290090d3647745a88432821b4bbc8009375202a01a408488d720221174059810d020a474c032869b2011043622e886d10e2479c3f19571000601c2084cf5f01ae40149ba90150166033c00080cb05d20b94171901d2012402c34c8b0f106a21c4084901108ba004ca3d8f0707ea0fbc2ac81712026403c0b484a5030219a428541099ebe0b9c80680bf0211016e000816902ce15642c1834920321eac96a88e1105e0e3c2eb805a82134004172900905d2407434c82e320162c3c93587d91062479c173900d26ea4054057817f24a24c5c2ac800300e211a4acf900e817f3d7c06b90050daa02fc1599009069e4dd480a80b3019e018c838901d0d32546c418883524d6210c43887d9020a0bdc17e8ec1202e064c3d0847100e20e24783802d006a0cd4808900f050209248db4105819e4dd480a9071203a235c066901109a2004c1fa9012817f4dd480a80b1019e019417282a525d641c498a88d71ebe134480e90192022404c3d5869707ea004c43788ad21a1016e0e8900280271174a25400d81de41c2003cf5f016602ec05e800705d24c52003c06524c9000675e801f004e0564808817d2006042c08680010976133426584c5097e407480c9013202a17bc24986f50eea1ed4ac882e92f71) (q (ReplayFast.packedGroup 6 0x400c1d1828928e101c6005900106a6001c00280c121be40540568f5f001240140bc80cf26d620e48f380330fbe401c03982ad08de406a004c0eb0009001e00480bb0016400400280cf015a3d7c077901524ca001c80880ad1ebe13042619019203a1b1411940078016400405684bf099a132c80a901d000e4062004c00b200202b47af817f001201c40008ebd0102020c03f900b2026400c1d181d10bd21e9a038c00b20020014075900503fe03bc80a80cf018a02b47af805910ea48fc3ec8003006a01cc435900f08ae15649bf90108013002c8008005019e02b47af900d041603ac802817900121b448044009801640040568f5f000a03ac8028179201a033c1509007006623d40358009236501be12b905a801700140568f5f01d640140c6810900e249ac00280ef202a01bc06780c5018602b47af8ebd016a0d243cd80bf20120c3c97c810520160ca400582df05ba407480686f707a61dd444e857f2021002e05f900900e249ac05a834925f2402c002830f020a01bc3cd810901d6401406780ad1ebe0164143800b10ea577c0fe923482134b9c0024105817e4024038926b016a0d2497c900b11520014075900501de40540378559019e02b47af946b200e4ec4ad492e701720b7c806901d305e1eec3d4901901f7193c31440bf816a00140568f5f0532078a05ac0b5017e402205ac00102ce0014075806f015a02d40388867000a03ac80280ef202a01bc2ac80cf015a3d7c0008457097e51ec49b901d20261be480582d70fde080c10a40bf8002059c0568f5f0542401c0198005015a3d7c0f1869301de4054075806f0ab24fe405ac1b10af24042038c7d9000a03ac80280ef202a01bc06780ad1ebe01c480b85792022115c0c6807280e311b40c7807280df01bc808800102de05a447b81710692001406780ad1ebe03bc80a845700e240341af900900e61f64935822d27f6001406280c30d4240743dd85be80e300140379011000205bc0b488f702e20d2406780ad1ebe01c480482dd2762401c05f869b016902fe00280cf015a3d7c16e80eb200a0804077901508ae0d9205ac2ad203501c600280eb200a08040379011015a3d7c077901508ae00040b7816902e20d24067805903c61a4c1f28f25202646bc78287d90fba407442880b51ded01be000816f02d223dc0b88005018a02b47af937f2252428a02dc5a10b5a3602009c5e703950016037901500b6019c009800520360ab41539007201201c43ec926b049a53f4805901d016713849794071815a3d7c019937500023cac965846d02e205fc086901680df001480d875100b6134c75e815c80b7001480d8ebd00de016c3a8815c80b701bc8088013000a406c0568f5f202a4dd422b8071202603ec80592f325d6402405f80b300b502fe0319001015a3d7c96e88710fc6115c9ba80bf0fa20b7480683e92a4601ca05fc1ff041602fa07dc0712026404480a80052036219400980ad1ebe4b74437924f161d01c6038901480b7004c0568f5f05c64bcc18b8063059a4004803835300b501c603792eb201240440098071203a421c25f80ad1ebe115c9ba82d70f9102ce3a68071203901be8088013000a01ba038c2df015a3d7c9ba8f0e80df032c064901b015a3d7c15682a7200e4024019806f203a53f441a926b10e21f64aca900500e2405498a84d12032404c46e947d02a24002038c4571e5501be0568f5f006600040be84e3202a40649ba93f908ae3d0c1a4805a80273bfc002901b055a401c009900901660bf4037901501f640440389375015a3d7c02c84bb09be136427090192026407404182df11024034a3b9293316d03ee002801320120bf4037901506220f8c0568f5f20360ab4803803308ae194479590190fb21f7c9358823316e1fc405fc19b201902ce0568f5f000a406c15690070066004c8048109019612ec037901526ea056418b82c70166404435086a30d3e115c328901d1e56406426e87d90fb6404c4338861104a020c1fa893704e21f1c2af8563066e1d7c57480fa816740549ba84bb015a3d7c01984df09c2406480e82df0166405c08281810fca4002059c03308da02fc38380b283031364809808309be406425d80ad1ebe016400081050af2187491f4159a6ea12ec0568f5f055a401c019869300b200043a1874d203a0b7c350901112ae137c8099019010602fc80b8105247e1f940b8810d851e4002084c0132012001480d81090e9a0bfc80e80710d424042084c109202a02b47af800520360ab4803803300264024349810d2022019c8da92f3201e0b4c23183171e560b9c77a410d821240540568f5f000a406c15690070066004c80486a108ae194480e8f2b20324f843ec82d310ce4bcc37c8063202640042b189368213001480d875102b10416101820d200a400433294f2817f11b432693a71e5502ce12580331e5609cc41487e080e3019c066406f82fa407435083f680274b1c002c0ad1ebe001434980132012019411482a1200e01bc8088697203a00340db406f85ca02b47af8249098d004e00286990d36407480882e9261d001600280ad1ebe019c808845d13be0014033806500c61b5455296cd0025016e0c580331bd9004e002806700ca02b47af901108ba402403195cf20010016131901d0daa02b47af80050026402436682df020a4bcc066900b0212) (ReplayFast.packedGroup 6 0x219c03e8059041a132cab88563247e00440ad8285086d1bbe1a994e5100656a2376cfa10dd704d491146d18f3e2cea361c0cd0c7a1ce494246bf819a18f49d246bd8e664fca35ac79530791ac624596b10a5a0514028804929711abe38186fd05de1d02352c6a50b4a5fb2352c6a50b5216d46e346a5956a166c55b46a38c12153a34fc66b237219b234cc58f01fa5f8234bc31d06791946178829e849f093c3e5464f836a4ab22aed4c1079a1572326c3cd049118ae2ae87c08c4f0eb4308987e8c4b0f1430ec3291345186e1e4855d2e4917e61db8ba28bdf0c7c46d45e78c76178e2ff94c48bb318ec2ebc525286916fe082876f218515fe1d892a28afb45bc38141dd8afa476c18781dc8afb0bd43dd857f03ee07ec271857d24ce191c0e283e10f4e01943b3979b2a9115f62bf81f703ba07ec2df857d0e9a4db22bec2f50f7615fc0fb81dd03f616fc032806309c61ac42eb87670afa19240e292568baf15fc3d345bf8f76175c2df92668baf15fc3dd84e30b7e19242be87a68b7f019c03280210f760bd42f781c507c2630cb4d936d061660aa2c1c649038a0f820eec2f50f7615fc0fb84e3267e0f7419481c50c921e6cbae81dc8afb607c2e3954883bb0bd43dd857f03ee0f740e295c309c619240fd83a3038215f49b694090f4e5c0c3bc876303ba0524a2d8e49239e1c0cb3d8ea3092515f617a87bb0afe07dc1ee81c52b864cfc271864903f60e8c0e083290cf21c84a6587030b065ee425c8051309e0a6c3cd83290f760bd4271836d30d656c4a41857d02921de435545838f36611ca718493142e59ec2e395dc8aff180430395c282f305e40ff92c28ac319dc3c5875e89d316dc274861b23f9157e3c886370e7a1ef22aec3eb2c761efa2adc78b0eaa1a9a2a4d22b0a8b23f442488a10eba0e5a264c067306901ce26480728a873f6c24d8fd88a7f4f0c22044f9803600940a244f785e20f6227ac0c3047d13960ff9370899f3164627841718a1131e09d81292b41130e0289382893b1c8caed4481a68e1f0223fc3af076e35ca23dc1032ce511de11b923287970a541e59812889318cc33884d30b2110d62d2842f0d4a48ba219c603027215443b985210a465e841a244318642285cbd643f781fe072a052c04901490fc63bc98250ee90f0e3cb82992462604c0b1986b0ee616342c7982f09be17021e0c72327c90efe65d8cc8877b333466543938e221c345fd43658c2e52042ee43618e060b4c26e94f086b336d4743407180e256e41ac86e70dc23a221acd5b906b23a3a1afcd7119ce0dcc62f4359ab725f4a175c029058a0bbcac742d989164e7a16bc6970ac90b563408104859b0afc16942b9a9ee1e9a149cfaf0c9e3ff2147c51d0a4261ea143d5252a5e440c9b342758e422472139c727271509c620e958684c744f49d642618cf610f43644045809e01140d6425786425e6a126d82f27310926190929d275908ce3018672845b009c00e81428453184c73142159cd2391c73b420f8ed61dcc1b54209885e1aa2100cdc908c63f9a0f1c6790de506de96b86fc80df0194037419b81de47120c7cf951a4d062e2e2892483031464b2741598ed21db415f810d2cde0eaa0a8c60b2e0102e63cc80b91a1e05443738ce082a302e43cc876d02b21e5c6808343027e33dc0888f5502a105663cc8797017234043bd876b184a3334547822f062234440ac81810c1604cc67081f52a561ba4b2f9449081a23b40d4887300d211dc2768ced09ca343c3878b9083031e5c2e587990f2e02e4680876b184a2a3c0ac8ccd062234440c081110f321e5c6808cf70a2a1dec68786e320ad0606181818082b316542cd890b19ed02e63cb876b06ee0df40ac8c8114f602e42ca859b121631ca05cc37706fa05640a887970f3202e464c4181845e06acc31944900ee01e40bed2ed03e502e61bb837d14f60dec621822f06223274640877b0ed21db43b586e30f46239c47688491116228443980b9022204ccc5d8c728173320405c8c6702fa5a8c639417d8c1654ac0fa8c57081a512427681a900d211da05ccc8112a61834ac481f5013a06cca24929b035630d40e281c10b96323407182c301710576b7b81a882b31e5c3bd876d068628cc088813f15a25e345758159112223bc3d186e7157105663cb8adb0a2a5e34b91853c82a31e443cc8d150eda05646508a3302a105663c887992e2105461be8af0821b0afc3814109a972106c015868105860416245870281c700ac8c9841b2a55033e25884b7017f038c05140bda642506405dc0ff2e0902e638183ab08f2178a05acf7f0306064c7ba40ad82ea03e44ed4095950a2a5c1d983b715310206174874f062d01ce1f8847c80e337cc6fd8dfd1bfd002e3a084dd0e05002606b98b8800f12149f9400586ee3162000c00b2002020489a80712012002c80080ad1ebe00248028179000e001406780c300020a8480380330d6a01ac80587d904be1ff4039830f28a24dca040c0712012001c0059001000a020480586b511950206040900d00e240240059001015a3d7c004900502f20014067800104be01cc8018fad1071020600280ef202a01c4804800b200202b47af8009200a05e400380bd0172033c1708fad203a01ac3ec930b2a8101ce1d1947128860744300809480e30024003800105ba0b5c806900b00e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d2443285c502e92556512834719ae0c9c78a89552f413c7ebde8a2892ab2554188895a9e2f1e043c1899692b7289c387895a92ab1c1c3858954981330243888e189e2b0d1c66b8a2500461dc43b692171e2a0c3c78b989109b65c2278bc401091a3c5ca358311237e1bfa78bd88705d21c8415082ad29053c5666b8a250ee61dc43b692170eee3c1a788c86b1fea5d648ba4f0f8c321442782c1392e9204e41a38a250ee6154c90b83270eda3c143bb8f0e97df2fbc2d28bc49e1f27bc3b88cd71e0d250615189409e0f1bf438182ef2795236666b8bda90d723644358fea973b1c3c5ce4f05864a2892780c60b0aad3bfe013801f24464d449d64009a2da3fc48c091712202002486341d5a1ee438c0ea906a9def1c1c7204ddd86ee339264bc37719c5323664b8ddd19193bd63bb8e231ead3bce6ce98209de31ef41f04b39889e2ce2775c60f0f4d3b4e8b491790896461a440c8811bb501fe03f92808bd717ac26d98469d8339dc1fb407390ee01ca75fc1b5255d3af63cd858f2a861dcc7514555a3261552751d76f2c9939e64388552821f0734087420d841a1bb273bc7750a5b14b4295802a942f348c6d883af1ab908362038a16829f053c0ff908f041a4362739c0fd02d1398e217859922a1397e08195be9c9b1f043368a770cd5382608684dd2835237e46f8aad0706312246fc38111bd37f657f8db106fe32c26fdc38118b937ce73e8e550c323a426f6c383194936ce6d997cf1d3137a67c28f9d03fe3e0a105c681057a1bfa103c207040a07fc10590d2840f37a40fe8207210937a683e907a9bc719742844c8b8b365f921d0c3a11915377e6e08e090826385a6eecca10c3e32026e9ce4d1d01372630b86131bb9371e1e483a495932b248ea4d9d8b6216b45e24d99840608348484d9786a642d26c0c06100865c626a3c5250b1934ee3b486fe82ef05dc8674d27a832488c1ed4c1398161c1c6094d15972e2e141ba8a6a99db0f6c19789e0999b33340f94289851207ca66bc27b068d3336a809240999703bc28745a38ab25cd46f785a3158132ce3028501096a32660708c5698d75cd45708ddb0b72394262bc4b52b1612c25edcbdb1c361c446054bdb8e1e1c345ed4bdf8e1e1c345ef4c258a7e1b4a60cc59f0a32184c99b4b998e2654da134c2bd0d0209a25c8c611243d2e2e3c286170f612d5e33b8b5388265292525c1b514952d466208b15036a30c2529ca5311cd2cae28e818b0b8a214443883f90a9d2c8661e8d3a961f1844c444afb802e007c0308063239206a40d785c502952bc62d6921495d31bc44074ae7aebe58f4c444adb8762152256bc6170a911d661d881b5245a204c8cb88470eb12b46013801d02952b3e3b8876f02ca043a54cc79b15312b26c209542956f06d428b8a9fa5324ab22a4c1b50a912a662c78a97841e0bc43f04a85aef22a1254ad6d516252a4e13b827d00552a163cd924d1d4129fe068949294a7222c90a411394a6620c08a811318f5294e56b8a5302362a02538cc31253630623acc75930b9292e1d792ac942b5a1cbea4a0f8e0e31aa503d6a518d1276e64c8b1f043a31124e6c3811af51ede3db95f291c34f6c31688e092f7149447085f0924b149431d95c10f264f9c2c6490b870a369247bcac90e0e2b2a47acc1d2d5923c607c952c91d72bb4556821d14a1238e741960d16d123862928a0727ce162a34bc541292e1a5a469c8d3297d237e1c28a7e91bb369cb118ca491a715d49f38a06915b22b4468d6ed2cd523365c58b98919735ac62c83811bed232665296811d1d00c63918030915f0ec495448ad9b522bdc1bf8ca691535a0465248a78c7e517a083c10702dd22760e485f68217042c0e748878a32187c2b248858f02146430987a32f161592440d8e31ac921d66da8e7890e3049c09b802a90df1664b22486d8f0e5b5a435c45516a5219e3bb8afa830f17f40c347af890e1eba432c23b256121862fd90a6901f203c91d405981de016225fc4bf271909863cb826090af069447d408181de020242ac6092f5105ce2fd817290a719e4b1648518b8a57e2426c7971f2d20e63d497da906f17f442648358f26637a419c51d2af91ecea9f87b2905f136c3224829a456602a408c32d3065203ea3c97929017182cb44480980324cf2403c5ff2f75200e3bc94c88fff1df472f46a58d4a5f8a0fcc60d03f11fd683290af2ba244923f9cdd31bd218646ef47f1a3be567c25a40b38dfa02cc38147ef98463672058c17f06a620e405893768fdb009c0b347eb8c0a19ca3f2c80125263cd49ee44ad809a0fec2568422802703fc0f580128fc7113c6cc47e18ed65732100c2011b92116c229844d1fb5080610087e108ce117c7f247e1a2ba11b47eb42018402457a3e8c4f724751f3642f88f08bb7194c2ed84e708f24e723e5c515114d1f2608896128f8f1864a8c47b79da662223dac1b529191eae31e93b48b5f08842d786548f3f181ca1b89088ebf52bc3d1475d8b92242a3aac7952e1e0ca41e9965a8e8b181c90545dd8a2e48542ee81112f0d1cf68ef84b08e3f181c525471d8462530a34fc69f14211bee30196bc8def1814b644201840245ca265ceeb0a1a19aa21bc41f084a01348eb4285ac0a0a1466983811a450a161b983771b6101f666b979c80b3135c9d4401181a200bc03587d90ffa) (q (ReplayFast.packedGroup 6 0x430202bd4190222018c0328367075a1f84c61880300c205c40d79229242e084402b89e5141627ec28a8599122614ea02bcf7d00c601943f098c3100606e402b80870b6216944f6408793b2166c4eb40578222544c3ca8f7d00c601943f098c31006021c02b89e70113277c4eb8f550db22772043d40d12a21c3c50140578422544c3ca806300ca0d9c1d68f7d0642019c030805703ca27f44fa8907281a1b84217894f11aa23e491e8fe7207e022404386230c421c6491f41e58a2a223442d83e68373019c0118017126a24e449f893b0b6210bc212893d0826457a058c34b00c6018408f80b1035d047e08f837b070a244208fc9a706f224a2058c211023e02b41a580c700c6018400f81ad0462044409c80b128c21844316863503960f7cae581b9128a284c51f8759136906e61bd8933133226ac3ac898a816302b41a580b103720decc55899d0e1e252a0dcc0b10222047c056877913ca282c4a289fb0a2a166429d98ab1126257c40d81e50116467c4f540b1822202b41a580c700ce0194031806106464f7c19f83d90372269c4f28a0b13f626d42cc83af21ba443c7318fd3224e42c401980b083730194030837b1e2e26444cb89950b4a0acc57186d50fad047e056806300c2047ca94834b0182018c0308247031e24a41bd8910823f254c06480c100ce019403180610fc2630ca89832110063df43ca89c3123e191c123818f2a2a5d1c8bb40ad8696019c032806313a257ec3f0811f015a06e40ba80f90b1d06e60308063130a0d5448781af042206b41a5806506ce0eb44d689770b4a06e4c1196cf12fe1f3491741b992ee16943c0890f046224c4108811100c601943f083710f2a4f5c4b5836d21760c644bc8561245a1b54b048816815b047c03180652bf60d9c1d687e1069601841bf8381125206b40d78111042202b41b889d5136a4f5c11890bb128a284c91681b51506204a056c061023e018c1a5838106fe24a40d78211035a0194afd8367075a1f84011801f002e608c0568a3f2d9e61ac11888391462052c50881b90f6258743088a392d8a108a0dcc85f1205047e03180652bf60d9c1d698c30fc20d2c4e880210b2a047cc1196cf06520db43bd879b01f206e41bf8381125228fc5188a0b0b9210bc4fd8afb04aa22248cb88950f6251bc44386110e26284c2fd941b0be6510c37f42558a2a5df20dcc595131226144bf897706aa1b84917890f247a23e447385c90e26187c445897512f25d8ca9b8972823f16541a589d100ce0194031806106ce1f84c61834d130a0d54487811f12a605d442894b7318a25d430887bb12f259a44bf922f2276239c108888b137206a208fc90f130a0dc44b5890500ca018c3ca836d06320d9c1d687e10b2a015c4d685c912ee25d43c085150ac21b543d188e71092222c46d8397072a095408f81b3217625e208fc5150a722b8c1f98415036a06e408f456192d6018c0328367075a630c1a4806700c25a6c159897f2aea51ac370922f2286431489b88e726765c7a1a6c06500c61e541b68319318616541a589d100c2008c1bf8381125227544d685c9141627ec28a8aa315f60d34c3d82b3146209ac19e883d0ac228a21a6c9fb15f6018c03283670f761c4c1b889b5075a1b541a68a13242a223c44487d5108e4aa40da89450e3a1d34273874914710d3603280630f2a0db43b3834c95f7018c0308111023606a41188944954717244fd85150f2a630c2ca806700ca018c03096690f7a28c4308865f244a06a4a55889693ab0d2c1c0837f12520194031879506da1d9c3f089d100ce254c0ba8851296e631457d89fb0c22284c90e91a513d527464f2838112e1272e033806500c6272a4e7c353223d272e89090aa938f019403180611f760d4c7c549c1843a508a4dcc111242926b603180650fc2019cc35921f0c6a608a4c6c06300c22a8c7c6896d82f63e9a4a6c0c901824c8a1a5c9c706961c1c4e7491580ca018c1a8834f2149230e03280631b2e44aa1a5c9d1018e019c0318061137225344e586e11e6a2634b3e837d12da245446189ad07b20d2c4ea83b7138242d47c590ab21321d2c22b90ae938327444dc894d13963cd4b3e896d131a0df448a88c3135a0d2c4ea83b7018e0f64033806500c2008c00b912106a610bc7dd89c108b61144893911f137f1714212434b9e6a26344e889b9129a272cb3e896d06fa245446180c707b20d2c76d48c38dc2478ca0c921704d604444df89c70b62104c33b88c30d213cd61a580c700ca018c1b683670fc2630c3b3832907ba213c18392cc929b0d2c03380650de24de21a5c0c900ca008c3b4834b13961bc4390974a86970d2c4a64b4f8ba6063a4e1c0c100c601845198245317e06ba4a6c0f90eda62ac4a6870f138d0d2e3b689b913a20324060806700c6018400b834b13821e4c3cd898d2cfa0df44b689153156171c5199749035e518405181390cc22d3c100434b93722744370876100ca018c2d2834b0f2a0d9c4ea83ad11f2187c4e1834d8bf61e9a1a5c9b9085e27442d2877b00ce0194031898d06fa24541a59133213617241a68f34869727441be8915137210bc2d2806700c60d4c1a590c10b923cd64e389bf0cee104c799c51529493cae03380650cf21cccb344f25aa6e1dbca1a4f218ee614b416183aa9e2b0144bb34a258a3e4652432c95500c2) (ReplayFast.packedGroup 6 0x2c600b801f0042050c0dc80890042015c033806500c602c448790b72a0e1f84c61879b06aa16542c740b1802e007c01081430706008402b806500c6204ca9198bd12cd022602b83030162079c04481df0e160e0c4a441df83ce018c0328057002e007c01080b102860224a9183e906ce0c441f9408983ce005c00f80210162050c0ef805700ca018c12395070fc2630c1aa85952b7602221aac05700ca018c1b383ad0622008403386230f321b4cb4d87130daa56ba123d0b7121d079e00b801f004202c40a181b9930a0084494805700ca018ca9183e906ce079a058c05706220084033806500c602c4911834706860ab45528247125228e450589a71452548c0a981b907d2245485a424780ae02c41a382ad00ca019c1a18aa524460c44010824706e20fa41aa8915135d0dc602b83110042548ca87435580c2230c7ea906703122442058c023003e02c402b806500c60d9c1e281c9275a0ab41f483ad1efa0d5401082470b7a005c06080570606028c188802100c60184311885b06e252a484881d720450dc6030822382fe05ec7d740b1816200840bac05702430c4449383030e16243208fc79101f318c43de40b18162015c1be8311134a0c0c385894a818f051406080ad048102c6010801f002e051441e80ad8c064f3a010c0c70162008402b831106060ab405680f9068e05d207cc0f9027205d2056c021055a015c1818311018e02c401186d5023e02b40ba411f92a616b408f88ef116e239c445853106e204441a3822302410dc6a188560818f008436a802301620dc42ca811f00ae0c0c3a4811107ce031c473888b00ae0c0c1888ae30ac328243858950823f015c2ee94bd0f46541c3c08a0c81631c6408f805701620c4418180f993f21c2c4a740b180ae02c44a980f900ae158427883110606256a2b0c02300421b542d685610f4623bc45b86530c2208ac15683408ac3631c3be87830efe1f3207cc11f12a6008c01086d500ae01940318061003e005c3e7814b035208441f4836701f21d5c3c188470f76259a07cc06300ca0d9c07c89530b5a019c28886110b261f0429297f30c2e15823e7c11f01f2254c01185ad00421b5402b806700ca018c030822f0352044442385130eae164c3d1861111ce222c3e787d711f20eb41b3890506ee240a423c0210daa008c2d680570a76224447794bd0f461e0c1888303108e1c2c02b894b2a0e258a423c057147a541c4d240218042008e02b830312be0c443858a388043019c0308023002e00844788f0506e2254c46a84252e5e211a478c02111e1091e02b83111226241c12389138db21b8c516402180ae032403380610046005c01085c70b8a211c4898311084a332c788484780ae02c6188950c8043165401080b100ae1de401188470e920f9c08883032656244c2ee88e71116031c0338061122e55dc788491795c62762423c5cb0272211a489c9130dd2542a489c0570622278c373890780ae0c4451340b180ae488c9d68355318e3df45f6811102720eb4058904513cd1f5e02b89fd0622279c3eb8a3c920b015c4c883110fae2692481c0f912a6015c4b8896706221e0c3eb89828f9f631402b950715e215863e789788447015c07c895304461582010c05700ca018400b8021318123c61b8805700c60184849811f02e923562db85ad13ad219630293ce90b7250c383893c8b7b216c2de85a51235216e48b85a913b1211e4328056907b0304031806102ea04fc09c8241169e24a2409c37d06ee243a401c9111336422a3fac37d13211f5e2db806700c61ba491c90570fab1844abf47cd93563cac4d047bbac0224ca3acc9172a6a08023a4c05700c6018411d81a88e33171c1b8411f8b8a047c7bb46d7a832068cb9946239252249c495965d1245188609f94290ee615422eecf170f4515860318061003e005c0a581a903bd08ae03380632ab9089e30b85dc815f08ac0578226882b114487c40ad80ae018c030822f01590fce1be89a487cf17241b8c05700c6018411d81ae86ab541c02b40898112246c2cd8918869b0c8c6e3434b8bfa507212ac13f1e01091e36e8a2283731b8c36b8a30823f04e447840c7929e1c3c4f940ad826206a2044c5b50b5227b2043c13f308a54aa02bc34b010e015c1bd899d0e1e1c1c4a583071349015e1a58087023e015c05680c70046005c4d389e501120f644da83af1396271c22e845108ae230c0dc8247085e26fc505424780ca018c030802314621bc499581a9129a1fd20dcc06500c6273c8544089864662ac78f408780ae02b41a580c100ce019403180610fc2630ca8988031efa1e54c119419010e27945058a31085e02242e88929027e08fc4a282171f5205fc8444089815a544c3ca80573046021c51f8f7d1462279403180650fc2630c4018a0b085e5064088877b06ce0eb419085950ef2485c4e181a313f609544449197112a1ec444395770c22284c2fd866e810f506408891e32a261e5403180651efa1f84c6188030b2a021c90b80b113ce02244ec40b1816228d450289f52a8a3d52058d22f11ce22fc44586e104d650340588a0315c627ca058c6770d221c3c209894e810f1de42e88a1b0ba5015e056834b00ca018c05887e13186544c4018f7d0f2a608c02b8087070a5034486870f1241021e033806300c227944948a0b1462169c2178fe702fe))) (q (ReplayFast.packedGroup 6 0x18d42e397c5280e033411c8670924f5aa4b1c4925aee2001208ac11b022a29ca491c67f2ee5105e20b8ab290b7216c6b54853ac721c1c429492186520f4c4d1491facfe37da48cc00512321c1c2ae8d6f1bfe0afcb868852922737fc6e283f3122637ba48cc0051bee37d46b592b5057e0decb868ce28feb14542cd888c899f37ec6b741058e1a36e2002c005020a133c0a4c01702924b6c176c72309160b64a9b82670ed20bb476d44cf899e372c3868db6899f133c08287f506162472469c0e101511fd63fa8dbe8faf24141a144cf800a041426788d30fae246448e4149802e032c0628148923b1c3c5b349198e46246492187bd1a760aec9e34919802e18f496d47d79bee35ac6f58b43120e1f5c0188dd68faf1e041c08c59043a4f3c48b86110bca144436a87d6922f1c8c3de87952c71234e00284cb0209211e3c988d312491a0e91483708beb0dec5c644cf800a180420f81050062132c71185cb108e4f3c2678f3d0f4d133e1f98417099e0e046b044cb8e4618c407c83cd24861dac3ca884f288a42ea17cd3d30be904160829553020a001448b84cb123218f400b870f05f22f2a2f7c7810a2a0c7c2f786830d1652922f7c7810a2a1e8c473888b0bde1a148fc4919923200142ff87a70eca50d2265c9170996041241ec37b1add132e41e8d6e84a317ec318825109961dac43047198e0e1c6248dc70d1ac1246648b87198e32370a48bc707020b001448b85ff020a1e9c24585d90d7a172c03886f31de9041631885ff09160f34a1a85f5020a1dac8d393970f81245e38c8dbe922b1de4190853e922713bc8b24911822222ea487c01725b5243630680972ca524163b68771064a0ad676d9203109d001615a8311000923c63878b8c91ab1c3c5e647cf87060ddc54442b5856a372c46a870f177d0ad600287cf11e2235415a890d120a37843878bc2920b2414631870f160e2f1439181b515ce184430987bd0f262f02482cd6b1bd62d0c0da8ae70c22184c6eb879328550ad615a88d512092436779870f120f585c6f54905920a318c972870f2fe22f32482d2e51195240e9118b2891e3001400b88f10c6e5b02478c72324861ef43ca945691ab0c1c0024847a79e232a409c3711ad51f3e15a80051a6a34e46948b9d0f9e005c1c28a9b0e46082cac786ed108d1f3e1c08c3280cf019c2aec7070e1e2f2a033d2b51be9001646287cf056a0014bda8071102623543718de500ce28546ee87910ab9019e00b87910eb2339431583ad25ca2d1455b861100cd235646a8df48abb005c2ae48d586064ad2409cd350dc634da002c0052aa6005c15a87cf000a204c3838c5d06ee591c672481390261de43838de50eb233948cf87830a2e59843d188e7111619362f786852b0504663ca864c800b005c3e782b51bc234d46fb8119000a591c67141198a2e12543bc875925ca467c6718b431bd61e0c0da85ad20ae1e8c08c88e711162284ac1975f280a185420c48c59b9a1c1c6e548c381420b4a42dc7071add211e1bd8cb68f9f1f3c38388471add214e1bd8ce4908f1c1c6ff883d86f63394383870f17960e04a068c5c90271c1c69b47cf8f9e35aa401c29910a51f3eb458ce31bea37dc95a8381281a31623e6c0171b1a4b6a2f5c2ed04ce17ac96640c9a73e032442742b58e921f3c6db82b50622358215acdbb1a660ad400b94d124761ca43c886792a4a54bcb18910328a60c34c4342b59b8a36fc28b8dc106f633643ca877f0cee1c8c3878bbd29da1ef41d68611056a0c74a068c4e872b1f343a942b5918a4edc4258479072a0ad49cf47f58e220c2c5e347cf8e1a1f3a3ebc0170e461d4c94286fd272a1da476d47cf8e921c441838bc68f9b005c3ca94ed272a1ef23ddc381189d1d6600b96468bd71dacc2385eb27491d5e00b830f31211d2638c8dc30e0e36fa38cc7090e1a37d237ac0172186071ca1a848b074615f438091db0a0a024cab44665857e5bcc0864623802e0714a4a84912e75042600b8109083a52e22eed85901c20c5a2dec4372401168e2b083a32185158624581050e0219e49b64531a86a58dc3b785308a870dec6b945318bfe122c08293970be90fce6e797c71bed0f9e00b852d13e200aa1e6c5fb0c621dbc3b485f10dea03e21b8c38118b10d563ba82b9802e45ba128c0170c62393407c4247b1d2373a115c5c50739079e09281b883bf1ccc48e41b9802e5f2a0bac01704f25e8433f8e768293123c361412180da1bf2064c67f143d031e2d18c6a81835c943b095e1038e0ae2058c3cd29110226459988880cf1ccca67406588361a8a031c017027660a2030c06115820de4673406186f60e1454440578a863da2011c6650f4d0086228912e803f3e640c69090802f0224b81802300ae0c4401080c900ce01940318061002e332c2ea801f031e0fa41b3953504021fd200fc021002e175406480570622332c03380610eb1005e01081750112008c02b82350042018c030801f002e548c0c781490ba2631ca9a898d06fa5442044c05706220084064806300c2007c00b8089016204844948a390182031c4f28145031e170c4a98ccb04a1048601080570242015c0588089318e0c4401080c900c6018400f801701820514063818f0b86332c3fa837d1005031e0448021003e005c05880c7018303040318061068602d4a9192a50455) (q (ReplayFast.packedGroup 6 0x1b2499d6dd16e5240e3a4806d1206316424e8c9692072744036c06d114737dc002870d279a3712036c8a30e9200149a193cd2a2e240c036891c92071d240029517279a4d0c6df8711178e01b60368793020922ee02981589147001445d88a30e9224cc46588a3800a228c45dc9d91ad5228e00288a30272240c0e987490eee271c4eb837b0e1e24745c68609120a0bb43ca88bb04fe09e42aac1590aaa258c0af810e93af04e466b49c7938e0012451c00513ae2aec9e688a29207001448197031669240e00289d713ba04e41bd97031205277600297031491276638693cd1ac1275e0b8975313ae37dc00293cf0c1263224ebc1712ea6275c00293cf0c120e1448d49d7870a35aa2f5c73129d9032676d87bd0bd603224eac30f05fa03324a6c00d2bb509063c8894c817b02f412049d18eb2338c002837d1576255609c8954939f14744b549c7938e26fa4c5c98b0f79272ea06855c938f247c46589c38272488a4dfc9b91bed01860308aa11ae126e61c28aba936b5c9c1ec48478c76211a4d7c2f7135b0c140664749800a4f343a4483d818609121afc83d06bd26ae062823e934f55cc12249a593321efa4d0c63f0199267615c870480af015c87a849709423daa4cdcffb02fe433a4a6c55f0ead2466099860b046217240fd867325fa3c02462cc5f14e616a4629483db0be1c66661837718711b5ea0580e28d87247c3838dff107a3392315d38f056513e61598047271d0d3609f9844851f1dbc1474251852200aa044c76f0ee63092002c0890622231404483110009045627c8344817b030405e4005800a022408a834d04a2388a1a6c0050112094408a85cb000a02241e497330c5625343b68791238247d403891592892433c1a8823799c61c1c67240bb87921b5c05d87930c5502ee1e483230eb20d34ae5834128925ccca0c804504b20b8c11b8125017600ac24886c284835ccc187824084a31e4c30d4115800a0224be1811512321a9208ac089000a246400280890e325efc12897c30ba2051c4cd81151dae467a4cdcb47162e0e0c52447198e32094400280891bee31641c18abb123308ecb9942518ef2467c12840c18c620302128c089000a5f0c1e494ad0ba2094405ec3c92b960d34191973331560bf405e4089923202246e5870f060e2efa044c0891ad624641838c62802f005c7904555802e15524ccc0172bcd265e00b8ebc932b005c7604991802e62424c6c0171ced14b600b852c8c37005c30d498b802e39324c4c0171d45083600b820c930b005c73c4983802e2caa4bfc017152521c600b887092f3005c5424977802e33b2059c01701651b0e00b86c292eb005c53b46ed802e1bb23cfc0170f3d1afe00b86be8c57005c3154973802e5b022bec0170af910ce00b843288f7005c23d4971802e56824b5c0172f61131e00b84c68787005c1e143f1802e0fc2218c017086109ce00b827292cf005c93e4963802e416a4afc01713dd003600b800c92b7005c99c40e3802e038a4a9c0171d41170600b85c092a3005cc04494f802e5f9a4a6c0172f3d252e00b94989293005cba64945802e62324a1c017313124fe00b906c927b005c7d0493b802e600231cc0170c7104ae00b812a9273005cc2743c7802e0f1a49ac017303124c600b98249257005cbdc4929802e5de2493c0172f410cbe00b832e924b005c98e480b802e202a48bc01725e5243e00b92e2920f005ca294881802e4f8a3ddc01728711cbe00b9384861b005c8ed4301802e4e52123c0170601033600b80cc8057005c0154159802e464a044c919011203d62fa8df68113005c07a8005123202243c997c5106a0dc438780cd061a5fc2082c723057e24aa07ac159123203d4483870f060e3bca07ac0f512321de400287a70bfe05648d28247020a17d618388d4820b001448c815901121e4c3bc80f5234a1e9c2ff8247020a1c3c76d83d30be9091e6fb8deb16863784493861115ce06ccb879638820b005c08240f581ea022448e80171232041641a92da81eb24640028df71dbe58e2044c1591232001448781051102388c07a872f1bde2d1c62f8247286224e4445861101111cbe38797f100db1c8ca0d82bf0ee21da49cf83ab00da1ef207ac0f530be0d7a082c90f1232041438783071781041608280050ef21e9c2ff815925ca0c8c4878e230e5e37bc5a38de70c262b9c38781b307322f32397c1591c4600141918919020a1de43d385ff121e1fd445a870f0e5e1eec10e8fe9060e2f0a3ddc30717891cbe9728307160d041648781050e1a1eec6e24105921e05647118919000a1cbc492810506461de43868dc51b7a2d043fa821d116a24747f487a7057e0e646dd85e9273d1cbe3868dc5070a2aca07ac79507a65aa407a872e921f056471189191bee37ac6eb88cb000a0c8c3fa88b5121e2d0cc448611122d243e0028323070a28cc55d4159923200140ac8d6b1ae224a44328c3906ee330c3ca8d8d121e318a0acc919000a0564498893518be24e431b890f11a924e6b548694926b24640ac893112671c3c18397f09263056448c80050ef2467c494492b81921ef2494c91d0e46132c15f941b01921da43de48a38e1a2aca0acc9191bee0e1455d88cb002e37dc00287790646467c6df89291bae1fd445187110f4e2f1c2fd82bf1bc203240ac93b525b524a600b8793106a) (ReplayFast.packedGroup 6 0x28d46eb86191a6a2a845a143b5843e1bb43708a3513964864a198d35290a2d0c30885fd15b6378210fca35043e0b5e37686e11bd5087e51a8a15076a2a4c1da8a3510ba5ae4376821f1506285451a86ed10ba5ae41da821f07762794468832905ad0eee4f286190a2a2344190888d116a23fc2d7857f1539087e3708a15139609343a18aa9139227146c28d910706186428a8c450642503416b8bb31a5e488c4468111116a23fc76386550ca61ecc38883bb0772087c38b43b5876a28d428dc6ed0dc237e21dac9c1146a2174b5c86ed0efe2a141da8e250a3648a4bca451b8c322d3410e9889282e22cc1c083ad102a31d4ae5941903661f221dac6ed0dc228d4341832902e21bb43bf8a35142a0d241c08a390c320b5c58f89db3112508c45988b511620ed44458899232e146a51cc6ed0dc228d46eb42d78a2a18643bf941902221fd4a1888ff111221b444a82d6938328d442e96b90dda1b846fc8a15146a1bb442e8a7707021dfc4e08b9b18ea3894914861914722d324e0c6ed0dc228d44e0922918b12a861d88a3893831bb43708a3515420ec45a189c11bad2a8637686e1146a34d242eca7710ba26e637686e1146a26e2541c38515a529de37686e1146a2a0a42eca7706521bb43708a35142a272cc358d6b05220e0462c885d28321bac0928a9b85722622544caeb0b5a2b4a53bc6ed146a29dc5444a9395f20e146d54a898dc226e4542c6e1150728546b54a778dda1b8451a8a151ad60e0462c8a31945e095c14a83dc8ddb1bb451a89cb14ee354c50a890b242e240a376ca35139629dc6a983291d1a1df473d8a151b4a38dc8a296a71946478ca0c827f04f20444bb58e6d0a5a242c91486ed16be28c472946ed8f361de491486ed145e2d7c9e183ad043a5e1490f4a77946a272c50a8da5070a2bcc53b89c3120529de51a89cb142a36947468e7b070a2bcc1d8877d1c6e4514b538ca3281a48a46038b5f043a2b5ca0b94231cda184472994c50bfe29ce3888e1687370eb41cd4a498702321251fc3e50ca928f61c08cae94730874a0b4a358dce1b644e58a151ada0e0462d832131561c3c5e44a31843a486a516d1e106cd28a600c80a6944f14742c94a239ba6399a50ac3110499099e13387008467172411d82329427147c2fe889d01fe17da506c1590ee9282e06286448fc71ddc28f87748a37146c43645678be21e943ba451b95c614548fc851b0aca159c0aa91e90fc528261eb80cc940b0f44066435d8ee60d742c94a0386da0c840b480fd068524964f9892493cf05044f349fd8c1227f42a8854f083621c24fec6090a420564438841d0aad27ee2ff95690be2024c29649f99bae166c6e549f5abb238aa4f9d5790aa11cae395897293e31b2c366867b26dd27be3cc829913fd272e12682990f321b544ff46d782661b5a126c9ef049a1b9c4e58a14839f03fc0e749ef93de093437383030ab927beb74824c93db530427195da93d7535c6ca498b8c6a262a4f3c12d005516a62d4859b15a527961c28adc88631e6414c89e30ef21bac21849e3865a62024efc90b2452228a4eecded15e92746b288ca4923718bc24785f09007589c64147178e2e4b62126c803049a2744652891b00e127663ca81750ea927461c08da7078a59dc03849c7ad762c7a401c24d0dba200ca06891b136b1c2c603491ba3c609fca06877906521b543cc829906da20240dc897127865a6a401c6e900e25b844654737ace232a2126c6d500e21e6433c880305321b2c39a8737136a1ba448d824d119526d603887990daa19e414c86cb0e6e1cd4401891b1b4e09341c08ca4923719e448d491f902260f2485c90b15e5246e36a879905321b2c17e8735061e0332126c32106da09341b449039b4a228e1c08ca290b75064191834104f209fc3bc867910a711ecb7545ef8bde019a3cfc52712d517d607f81448bdf150c2f78ce506ee625462e45ef8e0e338c2a1837718b20c8cc5580668a93214c42d4545876e1e2430b81b50a89150e23f8df70bea1b0a23fc6c3062226d4002847f06be247c03085430a921e7c1bd85ef0272335c63145ef966a34a46b48ad71ace358cb6885ef1aca14943868d610e1e240c5d3479f8a9200142a18061123e0d7c4da847f196e2ca4661879f0272335c478479f99c22b5c66f821d0efa336c7359423282e337430885d7138d1526002854300c2247c1af89b508fe1b0c4ec837b1a522cd4219891b0b2a228c2a4879f1acd15262a486110e1a5b146b0491b93a24a6c42489dd123510ce2e4843293b326d45948cb7000a150c030891f06be11fc36189d919be17ec9e749dd8a0252724ecc5490c3e1c343088cdd19b2171cb62469f8a3a180ca4d85c30d3d193628b864c93af18b46a349d183662cd46b181b51ace17bcc328d648fd714043f549b58d860c444da891e938f1c3466c49b580c20d7c4da837b148e318a4dac06106be291c478497b89221bf2499c7f30c2e187c6ea490389165ac466b479f8bf6619431693db12f64f9c20085908a87150c67446c38d860c0c033471f846a1e7c38f48a386f65fa23a4c41f0815127639a8737019911fe24e8cc3093a11fc694449d96420ebc61e8ce8824353444da923a80db1c8c1e08edb24861db43b48121074d0016451874900da240c3878005138e2474304849d279e24ca4e3c7490616)))) (q (q (ReplayFast.packedGroup 6 0x1f7c93c8cce804300844994d1d87d25722680ccd3133533d6c4f81ac99db36b4ae44ceba2d23fecb97846320f2461a674c3f904a53386432841e99bf009c00e814499bb4e4c1a34cdb86a6433a66cd4ad04824982669cb8d0642314a668c2fd0542033421d86cd00b2094a29fc53f0d9d333e7fd8a7f209533262698cca997f00348d486d294070c843cc8a028a7f4f0c12e853e996f0c843bc891527860972659cddb1b9e380c8568dee995b3ed47db844b1f6524ce6568fc08fe724cc3f98dc91be132be3868af4995b3ef42258fbe820f0d0c08381a880430084231845722590086010913093bf277c7884c9782fe322c85c496d92da42e2645c46308a242fa029c05100a60d1a642ca7f1907320c231846f2075320e8238469207131d6aac954c98e3395c738861f1d252f26941807b02820d1a570c41b17911a8e35185b90b3e2b82351caef0b4e39420f3c6090a461a8c2a8841b025a079c0dc42298a12080210ac22904292dae3b8840a93931dc433d89c894bb29743878aba96032c04743821916d531ae2758e1e842b393c742861f042908a672382290429318e06583e098b7137c4c84c5386820d0c02791cc98a30144995802702892e6e5cd8346989f1e6c2e3816313ad311eb629287277d31163ca80f8979704cc5e54b6196c206d47374c3d86521ebc4944951a89a25c44a84c338efe1e046c94c29800a31824f8c7950532534439486f113e1128624b84a120851936445864c984b1c3c5b84bed8b8a14743514be197c216c42d28c7097c3314c2cd8c5095cf389c2d28dcc93f32b9c63885a118e526e64dc89f887570fdc1d54bcb8462181c0fd809b287a1d742e494c71e012f260f38342978f10f45e2c5d52fc12f0ea6989392941296e52d838316e12f060028dd096770b9414f4a9d953a29124c5c42f09811aee59d96932c2a367a138c8a70d75079e3b98270817b0c8c0f340bb817602f21aec76d06b9221e3c9898a910b1e1c44344c18b42221207dc4c101f52efe2d091fe942b1db450a4b9d8a02472a310c60b0c41253e0199594914f1e4c453435b818a253a083c35b020d2156290885486c30d8437f44358dc210d2561c3211a7909b606b826c81f7080c07d493f8b8e24fa4d8cac313612d665ce982096772cec527822116b12e76c138d9d0b6e2f825cdc05127252e36859989d02d52db609f834d2df12d9e4858cce96a31df43c18d250e0e3472562c413082233ac56281531c092d3e8b5917d08a23ff250ac773142a42ea5a6c41308222b12506c79114192d1e466870f15612d16677837b1af12d0e2098cea939319f44e447d1a9a21e4439486f10fa227c25a0c63f0ead28364b88a0c939f0c8ca0c812d139d2cd633d977296570c843cc829906da1de40b29799124d2ca64f38927068d2c9e21e8ab684e30c944f3827112612c5e4988b168a471dcc291852103712c869f2863f12892c7e11a86072ffa5d5a0aec15d0c1a2c7a0aec22f02b92c7e117973d061e029a58bc93d004a06e23abc7930ead2c1ec0280cc85a30b44a204afb82d642cc29195ba83cf079ca0c4af38476572256fc27f28e916d66458e270b6a2b7a53ccaf314f233da579c5ad0b4233d2578c11b15c52b9e2d6859b19012b7611d81b095b706c407e81ae95af48545718e4a944739145114ad5a8260b040664a798b36340207bc0f714f12b4e41a824694e32d445384ac395860ddc6234ac399a20e046144a89997e2a2255ec3a1029a0d0a551caad04fe09e45514ab78ee60c9cbf04aad86820d1c09d893095530a843664aa39262018c1a14aa18702332254ec37d070a2c9a08ac32502292a4e0228280950b5b1c5b64a838dc21b9c71b4a77881e377a539cd1706ee328a51cca13073928d651a837b147128563188a1494730df45564a35a9b2334a50ac3a10f812796374821f1151273e3bb89ce93bf2b0caa38fd708c23f920c5c5c50a3a182403288710315272e49889c993ce0d0a4e2c631090127060a38000937f17ec44e49b98b4a16c4712490b86f60df455448538ef20c8c8f1941904f209fc092897110a5228e4b886ca911b046c6c4485d8e72124a3e4d80702891ece04c84b48f4324ec0fd472d8a520eea38bd3af0f7917ae1eb85ea8ddb18d433746838c764fa20a8c75d02a116ee8cb886c8b5f61e471885bb15a9151e0ac85468b5308ec2bfc3eb0cda0c04339454790e2625a0ddc18f15b241247fc90cd037643a214ec7990e5a0a74365405b80b6363c2cd8d8287771e6cc4243b58a8e1e9a1cad7f1174d0dc628284fd019909360628244843f087c51a8a1513960e5448586e1137d087e51a824d043e28544e58433072a228c37088ca85af16a46568e24849b28544e58371072a15fc370824d076a48a44df424d86e215fc37089cb142a0e5410f824d070a232c55d940d0dd62f1c16b83ba8aff272c50a8371072a093410f89df07020e146518af3281a1bac60382d714e5146e5e383bb8e2236fa1dac6e1142a204a1cacda50dc235aa1b8c24d043e28544e586d90dce35b41b8860707024f3c62d437187020e143868c5b157a3704a0686eb05af140465983130912028c21291ca843f087c12686d50e460e5210fca3505ae28d428d8a7713720ed410f8a770dda28d490b86e106e10ed653b86ed0dc228d434187a114ee0ed4376877f0dc2) (q (ReplayFast.packedGroup 6 0x4182406cfa31fe220347cc48bb8fe622ec233845f1fe922ee7f0846d22cd0fc63cb884d12e20fc212ac7f304a9041e96f8d32817702eca4881068177041c05d813102760c3c03d43e1a75a478c1f04107820e02ec3bc93a11266172a363cad9231506567fd818d13360654884410781764b940834621827e2b82083c10701761546360841f26b204fc31088bb0aa109562f781ee820f041c97280ba820f1de408387a683df142448941078176095408386a50622181c28486c703de1fce69787f308c2118c7fd47f39fe611a48c341ef855a0c4405d86070a12041c12a86a50d8e080430093ad06820d1c5c6876d03de063c1878aed18b6517c4c846c78176181c2848601000a1fcc321918509de17bc10f93ad19662bca277cdff1b8a13bc6f746c18c16183420f4107845e04c4083454d957e2acc2778ab88a6719a44ef4523a192118c85e40f79f9e112c7e840bb81ee255405d830f1791079e01483250371078e884816982f6433a05dc31101ee078c181816900a602eca5a93ad0682478c1a38325099224c42a198570a960bf4187841b0a66094a05dc0f702d209e405d811980a60fec4e540bb854209e40b4805303c603dc3bc81191396009c1fc81e70a460c8c05d879d12c5148e07b816904f2014c4e5867f28d61c0a0f3c779154a15341a1411985fa0a8413c816900a603dc4aa92230232280c0f3812d0a4505a60f1830301ee05a49d6834123c60d1c1598773064a150c0a082fd061e272c14f86c123be1234244850d13bd1b0633c877908162c743638acd06464f2c382416984f209fc07b82fd061e05a44e5848d0199148ea358d3c82d30a8413c827f060603dc3bc81690a46272c33f840b0d8232dcc2b8323017634aa360c67f08161de49f987030d820c8cc2b416992aa488c501812d03ce51ac0b4832106da1f843b48cb70816272a0f3d69d078a28b20f1c0f70ef2079c02981e3151a52d41a091e30ee61db4192893906063c1a576c64314222b648c24a8d81ee079c0f180530ef209ec13c89cb0a460fec546941906862b1e3b68f06951b079c02980f704f2272c1fd85230de61de419f86ab27e528465468aed09da2b1a0f3c0f7055a4eb41a091e30ee6150c3798cbf03ce2844284820123be1acc9f94cbf969e0d1a65bd1df1ad1322e390811c95972b6456546a386a642e464586a299671bcc1518a02969f1de4a8e496daac625b40bd86a3aabe3e3a063c6a3018d2bce00280c70fe62b2e321918a951b13ac2788aca926725542e946a3ae6a1a8a39ac609096d03de3bc80f70e6a0d048f183470ee61db43b88327064a010c6c0831101ce0c0c4998f07091a264417e98571a7924ce07b8735068224cc8ef899d85620a94552493386061cd43bc83410ee21db48f187731e0d1d2610a84f106b25ca43d1923d11ce38d44458ad68e6b0aac07b46c589122c5a328c50f09ae563c58b42ef883e10941fd958f004e19fc38182ef058a0514a0c41158e22371207bc0f706220c0c17e8651275a04545cd834123c60d1c3b6877130ae4e4c00e86c50e6a0a7c37982b2846f08dc4a287390c6e3bc239ac5d10d4a150cb978201054e32fa362d1df2e2a1c12328c31101ee334c1f1833524f20a8415685d10d4a19440388d01219e44fc6678353205d194615682a1061e19e424e985b27e514fe2f78ac0887701644b393f286c711a46b94237b0ae318c9a986fe81ef0c4456f80f7275a0d044988325064e1dc48f1830f06060bf4c2b82f106c60acc14f8543046e2bcc6b3820123be1b1438242378b9608dca56436395be03dc1a08771064e0c948f1830330ae0bc49d689310a861bcc1b18af31ace08048ef86b30e090d8e07b91e30de64eb466c85ca85e324e438140f7862203da11bc67f05e21944066849d08761234364958f0ed61d2207bc2ad15be0a8407b836304760fa47118cf5067e065429f8223162e359c11b830f04a63344beb807119d514feb32807112650d8e07b8ced15b60bf4187827b04f22b7c1f595c92e16480c1b188650a664adc33885fb1a7234f439a86488a67143426b896713390d8e07b81b1067e1de40d783eb2b920d8c261827915be2b6c65b811119da0ab4711972f1266087c65940f785fa0a8418782ad04f609e456f81710ef2172c2998865295a041c20f8125067e06646b68b171a8e0ae41f1853f00e203dc4ef91df28da1bf207bc2b924f2143483c8de30cc6135c2468b4f07ce0fdc3828d2528d60e3c6b98a8d1fd63e647f88fff1f461a8407b4d7388a243fc8739381208114fe15c853f0ed635cc4ef91df27a210ec38283c728d535ce28688d709ae1b326b6c2fd05420c3c13d827915be5c2c1b687e12d9a480c3b48b17019a12342058d69a8da1c126b3c50900b2563a43ec84510f9359670a8e1f1c825fd47414d63b0ae34e26a9cabb0e0e2afa360c6c128d9351e2f78dc50e222f32677c00b0dfd2d0e5a18cee94a30bbc1624a4f94a21c1c5274d3d9a7246fc005867f04b934ee4ef80669a730ae437f4d3793be150a69ac703091224c2699d1eb068d34be8b4916508de3f72028c051084934a620f82009a4b43dc871903b27023f82083c10707d51b06b8a86c12785129e2539754951b3f145468fbe99eb488c67a422384460d4c1a790b084474284893401f8446007a499c17107c60cd41a483871086) (ReplayFast.packedGroup 6 0xaac1a08009068e010c498876d0ee602ec07382fd00f606940cb858f087212aa004c011064202ec0048779029f2a8c33f976e80230024c588010822b009c3cb8bc681bf2ae445d4053803a1dc43b6877330da164cac886450c02121c06f401186220454029801100120d0c09d8129146602ec3bc8aa3055a1e7c3618d590baa09542448d672b1e4e749a4825280230454029833f06460c9c00480bb15460bf4187827f002208bc0d48ccd019a0b44a6d860d307d014e00480bb0c1604fc043973f0686014c310842307f60bf4187832705a218e4b3c4115801202ec3bc91e3068e053c08a41578822104c5e8414f95a6091c63193c0822b00241a0834702522ab48f19811281e004405d40f19cfa104c71840118eda1dcc2a18d590baa2f1466484c9087a1bcc3f94009817600443cd800907d20922004c011001202ec3bc8a1b01e2171c82940f18f360c849d68c53254100461888010809f325c4b64011802209ec0278009017603c42e38adc81e302ec0048343061e0bf40088327124e03c41f483a1055a0a84426941924f20f8c08a8865033504562a1949b022a107c30286ed24c1045603885591176277c2b8857912ae2d544068d25149e320c23190db20e503c63b68773295a0fac0668abf08723bb2027c009015a3384008811507d20ab417e8009061e09e402780bb01e2171c49e81af0afe4e6430284391266351a078c009002204541f480ad055a0bf4187804f067e49e415080bb0ab20f8c19a8c53028a03c407f823710ca216c1e380710c66351c13188d70a46007c0a78157100a479c42287df070e32141a98fc484c7007c6928a4f06c63dc47d781d71f4508de00480bb00220454056804f028a009c19f82ad061e09e443285430ef2066c45d8cb7171209c463189130885066e28684d7104e498208ac2ad05fa0024187804f24f20a8405d83e3295a0fac92f80cd0c661a7c0a2802701e203fc21295cb210251ac2a181150a66164208ac55911ae10fc038894b0a4605fc0ab925b19090046181800901760bf40088115127e0f8208ac009002202ec8f18abd30ca0bf41878341064a1dc43b68773068e1de44328a1b0f92007411b824118c6124c783401185fa0d1c1a08009061e1db43b980bb07d6497c77680cd087e2aca004c0110012108405d83210ef2098c9d6827901f7262433f876f162e0ae42ea83ba80230ed4004c311001204546648011068e0d0c93c8327099212cc20089268023045421080090022255c17e83032dfa219c13f92fb11ae12ca008c009017610fc4ea4009862210844b58115033602ec3c98769154a0d041a1804f00e21bcc5c68b1731560cd415092791ace1b141f686f300e212542ac83e32b1e1abc389943b09762bcc1f583ad00ce05c412995310b2a06646cc8009002211f443c887b108222ac1c6923d0c5203ec4c8829283370454210896b154a0d041a1804f00e21bcc5c68b17017609e423d877909862aac93c819b12a92e361a08343009e05142ea8d5918a6009c8bc8ffb13361094aab853e954b0c8c05d83270eda1dcc5e28adf162e219c13d82eb064a1dc418786510a861bcc56f82f113bd25ae05d8421022a2e3413c827f12d60d0c15682a1154925ae3cb8779067e11ec4b581250baa1a625c6c0bb10b61e5c1a383410ee61dc41938325178a04d458b8aab0f5e2d048d883032dfa615c178895490cf1bcc17e886692ab12242594421aa72045608a8421064202ec3cd87792786098c91193ad281a09e41da94f5308204b42948809199e3802210c11501761e6c1908263062214243bc940d076a1bcc2108955277634ea210c11506220ed4379811524460c44a0685091392019a1dad3ad165602ea08ac3110a1202ec17e830f060610841da8b8d156609e413f82ad1966333c4b182550bde04545ac4ccf8ef217545c48405127932ce05d8cb3126132fe2ea9393003a6104959858c971b0ed418782fd01762e3413c827f139632ce21c80cc971b108417e831115671bcc43343b586060c4428483b51566107c4ef8d469567108418886f295572e342c943b588420c4428489550de60ed41a186c31393277c5558252876b108418886f30176255428487790eda0c8c55b8543076a277a4a5cfcb1f8a3e8c9948fd490cf0d041598325053d108618885090176216c4a5843d10ce2724210827904fe107c2a1893d1565108605d885b068e0d042108931026a2acc2a149c981760bf442d879706061de415686ad037a0d043b993cb0dfd219e4e48867064e0c94594494b8176216c1888509129632cc65bc41f1a6d32ce05d8797061e0ab415383410ee21274369494b817627244338327064a2ca400e8cb305420ab44a54cb381762724433879712aa316e65f8ab6802344e47fa9047219245d40089188971b06642c44b1d88a2445a579d25f23a21642576c79712e21b4a264c05309912b869af927f0b212afe92f989d02cd2ae667484249567175445d41eb874e07ac9e74aab8a9662b2546d15308c6452a4c8d10508ae43fa406cffd1f0220347d7496384a64d6c45dc8bb0fe611c4232846b1fb524ceb9795592ab631d207bc93301ee1144231914e926745247e68457228d148e2918f98922719e449942558a120952000caab1eca114481480011226075c82c4255883e0952499c8cf0f3e00aa489d05f08a2))) (q (ReplayFast.packedGroup 6 0x8c06392b3031e00b43028548805b00241ed8023015a4acc0c78095009e337c063864b0ef209c42818019005a01240dc87730ade43bc8588fd309ca0724a4545038a06337c0a280a3020603fc527948b0adf1a94080d1bb0b1612da027c0090a8602b466f80231176080402789ab2bda0402027c0230a86080445d80ad19be031c3bc8671009e137cc2085fb0c0a47b422086ad092615ec7834101801213d48e1404f804619cc0634023818e1de4027802319ae0c1c00480c710ca13641ed8549256604022a4c8f70e1232ba26cc8cd08771c1c3868cf11c420edc69f404f818e013c3bc8022809f013c1a18327068e09e413f802b015a031c00485d102ce10ea253d19f083d10ee1a1876d0ee60d1c1ed8b55012a10ec08585492d7e409c522443b8c5a4f6c2008592809f02b4628804f018e18143bc957708735bf425c404f815a00242a192b30ba2031c3bc82710f4e1adc331804f0ade0d642bb8957080a3c1a0cdc70d0e0e33c2056c0ad018d063604a811482ef1db4593416981d2004206fc0c3053d031e0048243018e62ac13d8cd7064e0c8c084830701be4e4c5cd801d00920b4c15d83050baa4acc0c78d530486063c04a83db0eda1dcc0b481772fc2013c500869f0d6214220bbc445308228720b4c43b1ab204565468fd2820304040c6817b1f150406842817f1f49037e06398ab06461dcc1928cd70282272c29f876d0212002419387710486037c08084d88213039c00841018d32100421c843d0d5d037e0638b4f19ad031e0848115020209fc0bb85490686051408180ff2186009c629800901be27846ac85d5028a03fc1218543018e4cc43e440df8baa09fc2a4827900121de44898977074e150c1ac80df2a8614142a784a70f4d0456004810104fe04240bb85490686051407f89e102123564004810104f209fc0bb85490686314c2ea8145020603fc861824302d2045415580c682d3090c03886f3221205a40cd4549864624c417583e0809f0f6c07b804f01290d6622193af12ae032c1334177820209fc13c8109001217546ac81770a9218841ac893100560d0c07f80611ab21754055824313c21f261ed80df2bd2063c04a879fa916291235bc6f12a5e19e4a92872130c10d6612180270cfe0514a0c8d270a9e1e7c24883588c43040413f81090baa05dc2a48279001215fc498802b068603fc4bb83a70a86037c1898ae081bf0aac15680de8aff009c33f8145068650643b6854f08022ada2a4c77918a620243b9876d0ee20c8c498816b0afe2ada0bbc1091ab21754080827f04f20bbc004817703df15240f741778012090c080810904fe09e417785090c4218a46ac85d50ef205dc33c87c90556037c35b82008c535064693879f012a18a23cfc2ab16a904563bc81151262244a0bbc50900e21bcc8c39109219e05ec50841159ab217540138527028a0454a0c80710de605dc0cd462198a61fb4498410982020aac08444c995ee242c5484109820209fc13c89cb0212545c2644109820209e413f89cb004e056400482430a7e042426cc16b018d1326004802706461bb2084c109020209e413f89cb0cfe009c0ac8009048614fc3f6854f0232123420084c906861db426c44c984f219fc2a78401091200242a1827f02b21de419f831307b6132404a854c8a9f60ac37e454d8cfe102c07b848d0a1506de49c982b036d132633f818f1712152c205804f091a12242854109820209e413f89cb001204242648323004e15342fe83e70c8e138cac782708a9b009c37644c980120aac26486208a7f009c2fe849111391326013816b04861324063c3db018e174c0c78359812a1a7a084c009020209e413f89cb004e1534191835926621bb4084827086b30024080827904fe153419194192566273c0ac89cb0de601c40138243003e5bf46b3853f0dda17f408483590a9e0fe44e446ed839627822a6c9cb0a9a188642a82708a9b272c01382430ef20cfc48980710de6059c0cd82ab003d066e1ed8243012a43c447587070d75040600482430ef20d1c1a091e302021dcc3b68771064a0f6c0cd93931736010c2a68f070a8617546ac86212166477c0c7809522963f4c22891508c432f1465f98572a5d15360cd8b9b068e4e4c021800923c60f6c121862121661734500818f012a452c87790b10d761a7c3588509158a15348a9469f8c862b648ab462183360d1c8f183410eda1dcc08086210d6209c2314c5090a8617546ac8a1122a518860b385d52ef5066e1a0834723c60c944f387710eda1dcc3bc819b1e0e14ce246897289b3059c3228a2683370d041a391e3064a05040cd80c3058a0f84138419b86820d1c8f1832513ce132426c80bb033513661a38341064a279c26c85328aff1004783453397920d1c00482430ef242cca8e818e89b30d1c0a08341064a14cc21e84d88a670d043b68c5a89b31bcc59d862a8993124450944c38f261ce4bc744219c62220c73443e18ee234d21dac2c519dd0e8624889be871b1364382417782ee41da1c3c4890e050d8e511941686b309fc13c877902ea15cc1f342d19c72485473742938e1e3052138c2710e161c243838bd684e33024386870f17b1098e05d8a6884931c2c3878e8e846f36d41ac88750c2639920cdca57148229645328a630a8a29b205dc70b0e1e2bd2008d28300f6010c1a340098012) (q (ReplayFast.packedGroup 6 0xfec04385d5021210ee1148542805b00b460d402380262a8c011834107f6021c2ea83bf001202021dfc54301d3080415782248047004c551802307f613740048061014b0294284850b0e9603a449940a584020ac4112402380262a8c1fd808700461732016c3bf076e32ec69640238eda004c55183fb010e101c0138bc4802700b443280a506461de401180bd00264f0c201843b005a009c00486ed094617fc2c085f089df3974c6998d6894f01e411c81ae802700b4432843b005a029401180bd0012004c251c02706461bb42ff852b0be2191c271958e890f1e8c473888b15ae390c3858bea802702940118adf017a009c191802d0012004c3b4848700f21bb4a6d80cd09430b041c344878012008c56f80a5312a02f40168013283200a423d843b004e0c8c24386ed0bfe17c42c281af2db61984ab444878876029401180bd00122b7c0168013283200a423d8027064615ccb0386ec88bf1e8c47388e5117e222c8cb854108be38bc4fa8e3c88bf1c3c348867717c910ee01680a5004602f401383230012121c3764013a83200a423d83230ef22aac4f080130f4d10462cc8e3a85974aec4b1402d804600b405280bd004e0c8c00487790f4e17ec376422585965bd4112916708a645821d0d21515c60e4c706402d8012008c052802d23c602f41918779074210449e1879d0aee161c15581af06260912208c0a523c60aac20842cb85963b4a208c411014a008c05e802d242e107cc4a8313087624cc1d9443b8cfe107c2e5986d091a142c4ef83b28823029415691e287e3162c386870f17a10ece48e851a8743478c05e86f10e422aa4200952485972ce48b2845522bd089622f844d22e90086351802083df1244205417780e2107c769918722d244fc4ab84a119b62d0a016c02d014902ae20f81ee814b05dc43280ab060e0292103c7070e1a387a052c009004602ac13d904f19ae04442a182cb083e05dc32598ab064a0f6c56f8b170742073c05281110a860b2c20f83db060a08649f98401091a267428680f6814b0b1c0b886f300e20c142a6911121c2453405281a1032e00fc81b90f1040e089210cc305093905de05583070012008c055827b209e335c0888adf02ee150c16598ab162e0c9410c83050ee21db43b983db0d8a0e1cac786510e260ecc97d849d28761bcc0388aab22b64554711874887670b3c25942cb919a33541d9856f0dce104c2a0889111de2d443d14223882213d471d417781560c1c0118adf01562c5c13d904f31561dc400493cf0c1e124438186fd19ae0c9c3b9827b07b6107c2a18509081606f4270919b060a1abcb2583f110ae065c711822302ee23346878d1909e2454a0bbc3db0876443c8a5868d22b102ae0bb8779233e05dc2bd87790f4e008c56f80ab086600241ed841f0a8615fc46682cb04f21de43d38adf015610cc0048bdb0b162c5c2d8867f0a9e100425390352296128c5a244a78cc614fa165c8cd0a8610cc20f83db0ef20d1c1a084ef0ee61db43b88f070802129c5ed858b0b620b2a253c663094d162e5f187111c0d15fe0048bdb0e1e1c34510457b804607561388adf0d8a075458b82790cfe13621d0cb170a5a009c1d0456f99aa16c41d9cc2b198e0ec41d98cb88a9b2cec15945038ed2153a0eac347068204d43b9876d0ee20752277c3470682049409a8325005508663d7893c82ef140c10c827f04f2008c0bb86c509de153a0bbc21902ee140c011827f04f213bc13f82790ef2153c58b84911dd514fe15580f68a070864011827104fe09e436284d909df19fc49e44d98e06294437e44a7834a03da10cc4a706820c943b8876d0ee6008c1a38135024a05dc10c84d909dd13d620784131c3513be09a81d517b5104620884131c151366004854307b6153c0ea893901562d1c1658b590b6e16c43878e2e8597443c81a914b0596128c3478bd6894f008c0bb834706821dcc3b68771064a172c10c8543034a04d4092800907b6153c35b81d512ae24e458b8aab0922282c5a3854c86c73854277421980460d1c09a83410ee61db43b8827103ab1de43628f06831b0ab43a94177804604e41a183270ee2413c13c81150a9e14cc59441678a7e2ca208ad3cd04e1042e38786bb15d60d8c57c40c794da297c5328ec714c102d610c82171b4502b669183791b61025638487071c35008e0848022809f1c1c51a402d864662ac138402380460c8ca0c91e304fe0024056814501fe2782011c00907b6031c3bc80ad004600b4c55827b19ae0c1c3b9876d064e4e4c5cd8cdf0092150c959804f012a02d43528a1d2fc2040626f89ae816b04548a58fd308a213248a88b4d235218140804095831e26ac27a890e809f02540c784d90cce472a016c0ad018e1de42538009005a0d1c2a1834304fe24c413c8023015a0f6c0638779009e467c08580b5012a15fc352914b169a1322085c343064e15fc0b5404f8012150c19383db009e059c05a8095149e042c352914b0a061324151841304462a2a085c76d02ee275c50e80710de6042c8e381d51faa119c2814167864e059a027c54307b622ec10086f3087a05ac35280b5031900b60568cdf00a2031c3bc804f0cce013c00480ad19be008c1ed80c70ef200b43f595c72566063c04a93cf0bf6196c0e7879f0d4a28748ea85910372233c9dc4503a2963f4c2349158805b) (ReplayFast.packedGroup 6 0x5014ac18479081a033a20cc5c7110d0b460048551043e08842c0803d03c353340f089b51d110786383870f181d00f6138849511ce23bc44588a1116e07842b7803d2eda0b4201ec70b17c62fec58685172b0648540da821d3112178401e86590c2a13c420c41e191de22dc47388a11116205411481910e0e1c3c29585cd17ce2ff432c81e1280a560c273808508f21034259458b8aa21e5410f858b0ac2224447794cd0f461e045f9870b1cb5158613885510c5218b43858e390ac23952316c55117c615845f846298e0e1c3c5f38bf50ac32b8c2b089108c431bac190877904ae0734148898905721dbc09293188c1f002451845cd83221c1c38781b517f91586245827909b21bac190877902ea14b40af9877286a4b342b0458b8dd60c843bc8923162d0f363ca83210ef218c462283cd0bf60be44c686f904f261d22c3cd190dba345a2c2c70704521c3c2d68be68b031604383870f174116065cf870b1aa915fe31d8793090115be73e870b18011546004856f0aa208822bdc7230ea6615c01491aa8aef17f442340c98ef2467c02740318e461e4c01880c88ae71c8c064456f84425e5c38596748aa31c1c3879790809f004c027872323c609e413f818d07aa272c33f86fd09a225ca1eac01300da0f5439191e3031a0014a0c87790f4e0dc45748323001215445198aa30baa248c83c82628aa30014391818d0c1e489c01885cb20f2098c15595c884c7107caf487511265013e19180130012013c51982631545132633f87910e664f0cb3482a30d91098eb9f9419146a1de419189230222098c38384c88a37298c90a8a5e83cb1fe40e280170ee9013e0098323009e0eb41d3941901fe06e400487790646248ca0c8111075a0e9c0d981e5242e146c110837b1a2234145978cfb2c261fd440b451b8ef20c8c49182630e0e0dec4b2426380b61c1c13141e5946a1c1c2648b66809f002428d804f00261de419180bd1246485c1bd81e50a7f1c1c3878b9483cb29e41918d0f165a340c67c821d03c914ae0c8821d0451013e02784c9870a132228dc0090441098eb988da71b22361428a90570dd217ba05dc0bb04c50886110870b0e1e369a110cbb70e0e2eca10bc221042e2d721bcc37914d514362928c548a1738743888c0c89eb41bc7c044a387e21c3c386958317a510ee1f8958307270e4c70844298e1a1c3c5d443a187420fc205acaaf016a2cfa20ad56321e6118c20a4417944621fc3868bd4881718443898f2487bf0f7c1d242558a960952204c4d32575101e012889c880b17ec47042498492304a200cd65044645921edd46d20f21d4a1dfc63312e50d1e4ab8359005204c2165cab5082e2aea154c22315061b8453b425599be0142114c70f0e0e300a0ded383037a107a10ac4a5085102ee05d870714cd07ae68d8da906f22bda0dec4250ed201d20c8c7070e1e2c42011c6f30a99004e00998b10045037e0f1818303224242030c38506fa3312008c3250de6153431580df0021008e009877900460c8c8f18aa30cfe01840de86fd081207ac3ce80230646004cb9f8aa314665064959867f00c21bf40df882f080217542c841eb88021bc455441bf838a180429584910bed06f60118323315600240de801300460c8c0f59418837b5f649e440f781960f7a055c2150e0e288a030c0130ef24694011801306461de4004973f23c628cc2ea8d59015603dc392841f037a5f64008850b117601820dec02306262b5207bd1a505560952055c01300460c8c519973f1ab21754a0c91e3154600243bc82af01561c9c1ef81ea81571bcc35986ab234a0ff411480aa8047004c55180f700460c1c0bbc01d004e00a46b140f78046563c009802301ee0d1c0df41078ee62daa07bc0230cfe1bf41fd84070046004c07b8106812b02541038e8e820f021c28486f3196e150c11285d50b9606945198a470eda128a07bc3fb0cfe021c08380f70d91041e28480870a8603dc4a086d330220aa42ea820081ef1db43cb83410b9603da011c01325ca004c551801300460d1c0148405020e0c1c2a741078026041c523877900460d1c2028403158e28ca083c1bd004600a4a2c801d020e09ec3154107837a004c01183f9010e00a4a2c8403003a002427087790a12150c2ea8d590c560b2c06e87ed020e05dc314833f27a106f60de8022868f100455142eb8052009c1ff84d900b22f0a0dbcaa302d319fc03ac2eb070d008e00992e50045014e06180c50e81008e0098053004628cc3b887730ef201d42058aa281ef14242a883be814b03740d381fa80eb1b043d3405380ea0c1c029801302122db420f843a80eb0024009805300ea029407b41318cfe153a07bcb6d00c2107c4998169044902965b6874b083e150c1008011018a029203ac07501ed0456174831681ef0024009805316da1424030841f044901d6004801300a62db4011850900c234a41578011068e0d04061807502521dcc3b8832515460b14178840a80a7004c551805304f6503c2ea405380a6007401380290026175404383ff036d014e08a85d48047004c011981102622a8c1fd84dd00a60efc285929500f206c2029c01315460fec04385cb0012004c0118a330eda04c45238aa307f6101c00e84dd07b6150c5a384a301ee206494a8ccd00a5128e06e81a7033e07ccac885928047008c0098aa3060e))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc0c784450402297206fc04f0002037c0b3c2a10331037e067804f04fe09e400080df00ea04c6096922281bf02fc06780e9009e09fc00b8001043e0c840048779037a1a942e88131244606dc12186b10bea314c32180df04860d2415182af06ce06ecc1780a2826314049008c4681bf037c36340cf81d2013c13f8279017e005c000834900120dac0cc8177171e5afc0679419268604b412181312e6a174c1558166839b28b41d341679ce60fdc0dd40cf809e09e405f827f02ee05640008b8f06d60664074821f06420024911812d2686059cb9a82630e26033c69c41778002013c1b5819901d2087c19086a50ba205dc62981cd0556107c8b48ceb13360b2a0e6c2ad009d05de00080bf009e0dac0cc80e90d4a05dca0c81110ffe087c03787a311ce222c1d0419984fe09e419087790f3626241b6867f02ca249a0bbc0e9002e000410f80bf009e0dac13c827f056a0d14352834700121de40cc93a102520ae449381ef02ee1c4c1314199843e0c84629819906ce0db4c1792030ed2153c37f848f12b506660ea94bd11ce222c1f882970766103c2098b48826317f406483e70e4a191a074c001138603a405f800102621ffc914804f04fe09e41358017043e0c840929419017a219436281110cfe563c25087130e4a0dc4066864700f227ec1fb946d1c46172c1d387a308be0eb4473840d247a222c1008ad71781049613f82792446049403a40e9800202fc09889c301d104c60048a2f04ae073414a8027017a0f72074c04f04fe005c1a2812501d202f4098872512e504c615c85330df903a60048017017e0dac027827904fe0ad41b781310e2600041a28199076602040744199843e16540cc82d686df0d14092804f04fe51ac69c436b8542013a0f7c52d03dd04c6815914102610d16911800085af0754c2a8366856b47dc213895f02610a5e251843a8377190c0dd426383aa4664511870f082d07565ee850a80eb0ae403a802a839b1bac190877904ae0a4454d40ff805612442be40c9857225ec01540bf802e00043bc8edf0f2a17ac39187bd009e0634a348371273e15cc2f287a6809f4eb4000c0170ef2004c39180ff056a063400080c92832013cabb8827268613fc002844704c5000600b8013056a09e43bc82d700024f340ea4001802e002407f82b505ae004c391818d04fe09e41a292e52b1e140414b8505017e090c49384250a860d1c94185d50f2614a434c81cd00022a721a2c2d704f2004c3bc81d485af09e4009872300121de426582ed0f4e030c427939f0ed217943de40c38e460634a349203018649fc92142b5802e004c8f18905068107562b9876930ae213a07fc0170026075407f921702721f5a0eac017002605d641a897281ff03fc00b80130e461de413f818d007a50640278125237613fc2838d39120e1f0a01ec0130e46063413c80090ef200f4519817503ce0a5c2b981d50ed204c442792030af6490c15786612b910a5e391850109fa0a5c42787690c821ef214bd2030c82490a0f3c27903ce124409841e784fe09e449e41758e4606340ba81e70ae607543b48131109e123414b92030f85079e28085ca83ab15cc8d5850282eb132c2e540ff802e03fc8f180130e4600f41a28135024a358a07fc02503cd00f63b687710569005e0ba827f04f2005c2a8803d244616540ac89e700ca09c2067c86306dd00f600b855106421de401e8799053219e440880cf123e5e640dc40cf85320c84bcd89b90e0e2b9c2cd85b11bb102ae3ca83d7254d00f600b85950aa20c843bc80ab23c6506413c827f007a033c4c4847b0cfe0eec15c40cf85ae1c1c2da406f837e2a8a01ec7790aa20c8410f80170156478ca0c827904fe00f491480bd0cfe262413886c52b1e1abc02984d70146475c711403d8f2a0f4cb8795df06d603fc03789b7278600f2055c0ab019e1de42a8801703aa101c190817504f209fc4c4867f0b2a073415c8487159d033e0ba827f0aa2005c0ea84070f3610149118129019d10163bc8551002e0754203832102ea09e413f89890cfe165420285af0e0e2a22243c1030775101e50c870b0b6900f62ca82ab054631d400240178012154400b89c300790b463ca855482eb4eb42a840178aa2005c91480090079033e190877902e902ae0db8270802f002400b803d84420e1405d40178aa2087c19087790dd600f48f19419017a09e40888125019e02ac3cc969f053259dc42989712786265400b83ad0da61c4c91e84870f022954bef40ab8aa21bac01e9419024a033c08891e304f202f410f83210ef20b4433f89890ffe1e8c4729197090e09c4362958f0d5e1c4c02984d70f5a028c8eb80aa85a31544375803d2832049406791e304f214b413882b90d8a50d4a9b81e189c61aba067d1e306421de44ec403d8aa20c8400481e1007a1e6414c96652f3660bc33c849d07ba1b4c0658914807b00240f085510dd6087c16882710442160431087ff0f46239c01e8605019d0b460f08551043e183c3ff87a311ce222c1388561091617fc3b58769080e13620f0c5510dd60c843bc879503c20a6439986790da64f0c58b41e18aa21bac10f858b05a209c42c08605019e239c0f040cf84e2222c45085cd019e1c2c71c8e6f16c214aa067cbe317f62c34ac181b5081a501423c80ce8b9b228444587070e1e17345f38bfd0a57) (q (ReplayFast.packedGroup 6 0x48ea01ec01100121de401e801306421e6414c836907ba032c17a8a03011210c201ec011015a27c401e80ad802202d40008009018e62ac3b88325064e02b407d8adf0e660322063c0c7002102d600880090ef2033c05a801306421e6414c966507ba10c406582f5011102d606780110ef21e4405a832105325b34b3289e30212033c4e180b5801202d40088121019e000456f80df812a1b1435e40cf8022037c067801281bf004406f806f06420a64b6686b51dfe314a06fc01100de0c8414c81310d6901be0008011001207ac33c80ad0e0e01ba05ac0110ef202d419087990532040c06f86eb13c64eb413c852d12a1040e0048011016a1e64190829906d21de406f86eb13c6040c9d683dd124e25c417a93c30da5040e05a80110f320c843bc82992d9a0da408180df13c6042633c873326f659a4201852e820710cc06fc0b50022033e14c8a02816b219405a40c7800200243e88248816b002400880130fa2000404a40ad8f221bc491d872909ee1b2a011c2290add004605693ad02ce004200bc92b23ad00460088779234a02b400b80231dbe004443293ad04fe09e405a80bd2b1e1c94063852d0c8e50d2063c0230022005c05a80bd2b1e1c941f680ad275a09fc362817110ca4f347118edf0692125400083350c8608dc2e58447230645dc262847d10fa0e2205ac0ad0046004400b8865281a4eb491193cd1c4600240008edf04fe0c8c0a28c530486173c2fa81032186190c11b90cd220e1aec0bd8ee0815b005c0118011279a21941ea4087857e0eaa011c017312a021a00bc01125ca005c00980cf0046037c30780130f360a840c74023819e005c009940d002200040048779004602b48cf8e23024a044435882430b9e190c11b9107160202d41f282171072042c06340cf802e004ca0680110642008c096814100ea030e01481b8815b005c06f403da81a021a011c0ad002f008c1838023002e004419080ab275a1c8c1b8818c802f008c00b80090f260bfc0cc40178186005c01e8022802f000400481eb0e1e005a061d3cd0021008e008800100121de4043940d3156335c18c8111233e04240118adf162e1ebc06187071d2a39046918e75019e19dc3c69354818736a46ab8b631ce239fc061941f15f9008e043810931560c9466b827b281a008a07dc0fb00dd04663028418819f2da46ae8a171a46193c73a40c39aae346c5258e70810f00041244017819e2ee2008c001036e005c3bc80870022004c190814e8023021c3bc8011060e00c2008c01704e209ecc558cd7148e04ec0084087800205dc08c80170ef2021c4f48aa300520c1c48280c30681021e08c808703750466c588016810f005c3bc940f027e021c1a6860b04f209ec13f83430232065456340178002005c0dbc32331562f6a0d0c4db12e5063e009832118a60db20bbc013281a2f6a074c22307e5005e00b8013281a03a20a6cba51d25037e9d68012815b488c0094017801202b406f940d0afe005a084ccd7315609ec0a6401781be62ac3b88cd704f6503405687930012005c15d8199029a1bcc06f98ab064a335c13d940d015a153418281092b4e06944d08a1c829b413c0bb40df815a09c43bc8030815b02b40c7813500120534a06827b31561db402582bb01be06661ec8eda81bf037c05681a1031d037e0c7814d315628540e7832504f6503405681390002107c37980df27d615320a6c0ad031e04d40cc814d079a06840f393ac834304e40dd414d815a063c09c803d033202b40c78139000200240db86310bf605342f9876b13890666056818f02720004b468779039e066419087950ae662bc06fc0050446037a0ccc001015a063c09c81cf2d1a001420f822301be00f6482803d0681037e03886f32076066487181d721ee068c0d080df117507363ca81bd9b1a25ca0ddc001036f107c0028e230b961424200419993262d8a0cac76f0cfe527a0bbc141002102b60bb8321031e0cfc1938195028a01240cc830505ee0b4c3b68009015906660bb890504e106560bb818f067e05040ca8307002106560c78177067e05044828011864200420c7c00111b105dec5580e881f71c1c0f540e980022f6a061c573018602fa06fd0791265033e1bc8b96817f1da442740ad87b22694240406f815a2bfa030c6ff0e0219fc249400180020024a0680610026018e39997af0576077c1ec977480c30004a06801304f60184182834119ae1dc40318135162e0f8403782bb0199018e000827b06820c943b8876d19ae0184a06877900c602fc2a680431b020f849c9848908360b3c39a40bf8de60c1c00040638ef20004004919f04f60c1405088c3059a0bdc15e80bf0276018cac7848905d65ffa05fcb072b110186000830700c1008e66e804300450186000827b06821dc466b940d0026018409a8b1700de26ba030c0010012503451a85490e120182037c48d0e721bf2027c0d500920b3200bc04b0e061bfc00e885c8003005c00086f115d227bc0094001819e4f340678865009e09fc13c800106421de407d80bf0012005c06780df10ca5064074804f04fe000410f87ff0b9e28043d188e702ee01bc0ca8e7322fe078a037d4190012063c0378aca831f222c0888243158617d4884810321861aec387851a82ef2194a0c827f04f20c84004877905460abc0e683d106e239cc8d2824319be) (ReplayFast.packedGroup 6 0xd9e3c98b210f790ad628f82b4864b070409181f4856b18f4c49427bab1e1bfc161802a83cb04bcbc441c589165f720cdc64524ce2a9a0a4c60d091654dcb1b81c51ab5051630581c50c4604f478a834a825b050c0a281d081ef000409680f70db21b9c3718285136254bc23f82bf01ee04b4373871906f623c2096c0f70dce0c442f740f781ee0004096837b06ee05240008c24825b03dc000812d02930c1c15a412d81ee00041b34129800201f207bc00901ee066c192837702920da41b7812d0c3604a41bc81e4825b04b43dd827a86df0e1c30d836f0f2627e21c3cc7d0b6230a21b4c19b279a0da21bcc6fb0c6e27521b4c149064a0ddc07b819b06d257d41b7c6050b2a221c5f0436986de31f20a4c19b02920da430d973301d61db43b48dc70112245a0a4c19b279a0c941bb814906060c8a0a4c32506ee0da40cd830b02921e0c38787a316ee2dbc5bd864d11cd0da6192837701ee0c0c3878b8681130224553434d863a528a192c30311790796192812c81ef00041b683690f52308c07b83bd0c2e0de41bb837b162a07941a685b718710d368cc88f90e260eb438798b516e103de1b6819b01ee0de41a6832f183d0d361bb837b0b6230e21a2c3bf2d890cbe3bb919e81ef0da41b68c232bfa1ea40cd94bd11ce21241bc837706f60d343878b7101ee0afc13b827d041a0cbc2a38949068a0e640c08c1f05ea596415797a32836171cbbf437986da1c1c3878285060e2a121b7c5b108fd0db6000836b86220c0c1b6853e86d300041b5836905690dae181800106d20dac1b6c37706450dae29f836983360cfc000831106ce0ddc1bd8c2486cf1c3c5424361a47a102c47c41e5989a30c46218545188103de15f82cd041a027c4a480f703c90d5e33b934e85f70f0417d83d8869b29c46264345857e0f7a1a0cb7702122dea0a4c723029254dc3b7876903e63b6a0bbcb7316ee104c0bb433f8bfe122cb1587632a6e1c9c13983710f650c9e1e4812086471c1c19143258c0a1e9c3b087670792371cb9587bf0df224ac00b956709610c8e3878b828643140418ac48b0b7909e62808605062a315c24182468473324c0848c78833700040cd4109882604220cdc70d183a0c4411c8377033508e63868c1d04f2072a116c4c30ead084e00082630426281c0008213045a0e04190830704710c863848ca485470a44bcd422d84c6084c1168709060e369a116c26304261c445d9421b8e46209a109c2a3045907ae0dc8a7502e207ac1c08b1918de319c632821d0efa3c3a0f5cb37137a26ec6bb8c3b1aea35846bf84e92d5e1e0430c88ed11ca48e447c91990a2247f4463889505c24354109821b251a216438d842f0ab607ac2b5422d86420e04116432184c61c343838429060e35ea177c11b05d7294ca5e42dd885e457a16bc79501121ef4a76863714110a8e9d682a285a75e6c95c89a285971e54399829901790af63ca87cc845b08dc183822c856b1c1c14242af855e0ddc55042af987e0dec61042a384c6000438688f4852f29341bb829682531e4c0944297843e161a13fcb7f0706299a13dcca10b6e3182116c1cb045909e6185823684c70c0c12bc31104e1090e20981de84731c445bf42378e1e1c345ba422d994a1c246344223804e1cb20a8d21902a107ae1ab81ea842f1ddcb9b420d8cfe0e1a032c52100c90816000934c83e71bd42d1853080ff081403f41ef8f0e1f1a0f5c2dd0fc9079e3c0843483cb03842e041cb8e1a283a090c2bf2a66579206ac60712360332027c0d50242013c00c801d069607943b881cb073107960868e090925078e15f941b093a33ba0efc5b12ec9073e0e7921e83af361c63b41d581ba07ca0e7c9a103770f5c14a9812837346341c08128836f26041a588710ba5065628e85c5130904ee30194850275063e3c0877f149230ca0c6ca3d1b5d05ee0b185c7035905de5bb91f916f1059e099822f31ce053e30596e2828b28a494f4143846a181ca5d41418362362c0d4413ba93620cc28e85c3045a0eec0a140a5834a029209ac3c5058626dc1b3406d879201b2098c6490cd904b6ace8c2e82535eac2db97428123024453f4125afd20e045f0411d8a520472090c0d5009a0b3208ec7932ff65a5a085c23904e504262d89582820b382c0458be882070edc0da8a9e81f70af41b040df8f021d7a067c957275e1c02064c5c51365031e0028933277222ec00240c3a32a59642c640bf89ae13543e140bd8cf2047205ac2bf017e0412056cd511a8a165c6a540898e761ce4066406f879e62a201ec70d19e5004e3838d2280230564c4b40018002004401e8323002650343cc82992d9a488c9d680fd04f22cacc1e820d2a4a0922009c013015a0224037803d06461de40088b350f2219e4c0381b8815b004401e83230ef202b405e40898022004c01e83230ef201bc04484c7027607943bc803d0022004c3c8832300de02242638775025204fc297803d064600443bc80ad8992478a044c0ad0002004400980890cf21ccca9b8bda811301bc00880130f2200f419187790112337c8ec87c4815b625401e40898ef2004401e8323002601bc0a0812d01862832037d419007b01bc01e801106421de414c96cd2f3205940dc406f815a01bc00880090026022409a800101bd01be0378012815b335c0098011000200241248089b142))) (q (ReplayFast.packedGroup 6 0x31c02a834b026e057c0ac828104b20b520afc295052206dc1b8880682b318244c0834b034a0acc3a8843882970464078c799053203c209dc0c702324d0c0dc813302e2015410f83490276063c3d188e7117e052c0a8870f174e2ed45d68159176105460dc818f0f4623b446388730e1e1a1c3478ba7176a2eb40a88bb082974d0c0dc818f0f46239c45f81330702052c3878b79072a2df45c081598cee10bc34884c1081a0d2c5d7414b87024d0c0dc818f0f4623bc45b88e5112a23b4463887311ce05c40a5870f0d0e2de41ca8b7d17020546239842f03ce13cc353954f08e9052e1c09343037204cc206868902a20d2c289876b02961c3c1ca414b914205640a585db0e1e184c5bc414b9902052c64d415998fe32440a5d22503ce18443fd8c8c827704cc42a879905321bc4147987b13c619f436b411980aa045e191810f87020882078c6f113fd031e00080ab80aa08dc1c0842880ab000402a409f8c1a3d5c3d3408985065cb202ac30300a9016e4bc83dc808713e4159862b00864cca02ac0550e0e0c1c46f405580aa1e6414c89e3013e016c426897f0111016e1c48055860e016c02a81630b8e129c05586070462629c22480cd052a2a64c0995d712ae4d4c48387048157016c02a8c4f0b8e027c10f813b0446072c08c80ab078a03c408b80c7021e48ba063c5b1018d045e0eb818d0b6252f4087d11d0e0e239c445823881e3104c06340abab7e0aac0bd4055860e072c10f8055024a02ac1d388e711160f1406387072c5e27aa063c7072f9902ae02d8079860a0b5a02ac07904fa015203cc05b0b9201942a389290155016e183805b00f248640b8809f058e087c0e584950142605c8d28f571d9a07140488eb881671d9c8d24099814202cc04c801903a207e2059c60d018a243409187a0813348644d0826929a6259cbff4089af360d541594079860e01e2043c4131e8101e602d8163060a021c03c986b048a045a03cc2f700b6043c182807902c626b4a6d848507ba61dc107819b0166487a043c05b021e0c14044832930d60a5406694db010d022604f805b0132043c0448ad100a20c1403c815902c6087c06381a5056603c4a6d9247134661dc24280b303360d72078cad100a2143c22189df0789031e88e868f22d1022602d8089054261aa044c08900b6043c03c8163056e09f40b1883d049a0f743a0958f12a5022602d80990f3656fc15089e280f3043c04f805b0132058c03c8305018e0224078814b04d2007403b81a9049a2204221820f243d052e0dd80f102c607ac03b80cd114e487cb20852704a21f82078d4470ada073a044c305034a0acc14a89a1019a229c90f876f0111031e0b18223018e06ac41e824d13426052063cad10296352403b80c680f3016c08785e70eaa056404f809902c6087c135827d0e0e00140af818701e201e413482ab03d706a441e824d2caa07aa134d2fb084a0ff490f41eb800a277c4ab872f096501e60b186110c7e511c2b681cf00f206a410896550caa13d4718985316b503c6002826b0f3604440d28ad11cbe58fc07881eb0e2e487a0f5c611288e21ac32940f19c6203c46a786971939061e45988b5067a23a4b33415f843e027c02d8099021e056413e827702c63d5c111899712fe56fc201820d2a765b2c15d80791341056602d8099302d043e18381ca82031824a424099a8660404428405b860e043c04c805b031e087c3d181cb01421c1c1b7410f860e026402d818f043e1e8c47388ef111622dc16081ca81335c0c183821f01324f340f540998132041e19580ab852209dc134409981320c141098055020e182415a8c3d01560332083c099042601540ac87950eaa043c083405580ee0152087c32d02be049c08740998372087c0c787a311ce22fc135827d03960b443048795043e0ad461e87e3015619d40668691013210340c381b685a3182413e87950eaa041c3bb832d024e0b4204fc30706061bcc18c809f00020de41d9c79b0b8e058c8ce858d0c6a0f0a18cc30306310cee1e581630b8a214423b83be86330ecc183809f02c600041dd9817076e087c37982992d9a0c643b383c1234a1e9c2ff83c5079a1c1c3478239112223bc1e4423984720e0419d85411b110f36383833d11ce0f26a5e8db2867b20ec445823907020cf444686d0878b1c1c26743c18532058cc09919d07ae0c140e783bf887e03321ddc3070002027c1db83790c122fb44289433290a106c20e86b9125256c21dbc2ad04250ece183800106f10eae1d582b1014212540b882c70b96469476580911d690eae3069236874f5abcb1943a18abe26ba04fc09f07130a643cc8219843202f21aac0771251027e18386f280ab027c09b841d00a9041e0ac877700560d5420d958f091251b408341eb8e1a07aa1c3c3dd041d0de638388de86df0dbc1c08c9d190e1f2c63c436f9b4236243e58d9482e705cc0664369911620ec45f86912cae0ce429a88da8583016c38382c1190e312464e8b2318f247e410e840d0cb23fa4273920119250b061c08b3d1b2a2bc46c4405b80b60e044fc41cb8e0e1c344e681ca84f719e4a9787212a4a09ec1608485127509ee306827a812f475c37e8703012e26620dfc1bf02d1070e3b782b90386430a0f0c1e10df907160d281a7287905260e2876f02910c96306942d038909ee0f2832504f5) (q (ReplayFast.packedGroup 6 0x49408b86b7031e06440dcc13717b504662808118832323540c8870f17ed064628a8e970e1e58bc608834d17450616378872b2d850496092831100aa04940a5c30304910526284841f0b96052a092c125030a05d40a4415f8e1a31b20a4c125060e04940c2818d032201540a4841311a9052602a88d500aa06dc0dc86db0cee058c3cd800100aa16ac3878bdb170a2ee460b81490f0a23f40df832913460eb45c587b102be2ffa0dfcba3068e0c741d894a50faa1ec20c6c1630f360a6437896cf3026575c365829d0e520f720c2c0ab0002015471181850322104c0028d7118be37bc6ed8e030f0e1a2c3478685031906460558125060e06420c2c125060e06120cdc60d01420eac0bd9178830b02ac0928e2300aa066c0c2879513e200140db86db00021c3c5c28bf70e460524217878b0f7a225c3088fc2830b0154078818503731c3c6024185836e23543878bf7030a305a0dbc70f1821066e055819180aa063e3878be8831b0da445988fd0301049609280ab00aa1c1c0c6417792fe05da0c6d7ef1c81061e28a8656830b16ac3c2842f0c3248220c0c619147e4a8a098c88f11222304098417ba3be1fc425b4177856601dc4b888a32e2e1b3c02c83f90e79059e0b181592d9657ac4ab81e082b319fc56441318d220cdc3fb41258e0e0494055800100aa36c46588e831c8237fc2d581310de601c40a488fd049205640b38e99124206ec2ec8d5d013239d45b49583036a046c449881b2c25059e0b383ad0762268c1948d5c82cf3a543c28b8b0f6239d40afc6110bc5056674a8e831bfe39042d585cb1cc245a421797d722f104c602a8e831bfe02ac72085ab024a0a64124815907825e6cc358e990ece02cc6ae962b16d2238c73a85170261056614c87991bfe398416580bd23f63a6438985bb1111052e0748e230296459208ad113222a115c656405380a604520abc83110860e2a0a8c303022d052e1b18e8318d637fa025c265009502ae0558307279a049209ac32907a65052098c1b506c9049602a820681574f34055411780aa0922071c10110a210f443840b18f2a3b742b940ab97b60156055800900aa02ac0a58055016202ac1c183110175031e14c96cc816302ac00480ab018e02c402a80e30e1e04942ca8131022e181412b4131989e5faa092c0ab018e015405880e3043e04c40ab870f0e0e1d6409241318156031c3ac80550162038c11d970b043e313c09894bd11ce222c0af827902a104c6387870717ba30543d78320822f1d6411d866d256e135408b83cb128e414a071c2330df601142e4860309aa038c4a68117847604c2071c2330b9208ecb858981042a28e2063c0550e1e031c5ac80c7015601540718135022d055e188870f0e0e06441918bfd05de2f9a09ac21f297a239c02a80ab062204d20a8c70d0e1e08dc1f88bbd02ae052209ac70f0e0e0c8c5f3855d0826052208bc1350796045a071c0c70e1e02c40558055043e0564071815082b3031c38780b10156015410f815902a30544a5e88e711160c440afc70f0e0e06441918bf515e22f9a0acc7952bb61cec18786be82a32fac5fc8243179d031e3878055008a031cbd38bee818f0154022870f0e0e02c40b880ab043e545c0718135297a031c194831117ea06045fe40c7a97a239c450870f018e0c443878707045216045fa912317f9052e1888322818f2c2c582892f161224b406341358e1e1c1c092c3111829045ea60830f1341038e4f686412981031ea5e88ef116e23948cb877d2546186443683b90a22194c86b96de816302ac117805501622424187970b05fa0334063812d1256578c26d830d240a1bf2063c2fd061e033438f8607123618bc3b295772bc502c606380ab0622015410f80b10efa1c1c38783230b0a2f9ca5e88e702921a3c3428368816302ac18880b100aa038a063c0ab0622074c0b88055043e1eec90c81170efa031c2ca94bd11ca465c383870f045215745fa895d12b213a4951861910da14448fe82e12e35031e099816713fa0e7401280c6822f02c4071c7070525031e0998855045e079430581f501c60a440e88135287d02ae00080ab00aa031c3878a5a818f01541c08385030902ae00080ab00aa031c0928117026f171c1a2412580aa031c022812500aa087cc0b814b0e1e0e545b88bab1776104ca5e814911cd04960928055018e0114055821f026e052e0ba811682771e6c2f385ff2b820a64b5b89e3039104dec0b83810e1e2c0c5be8b87043a1df4a5e851111de185c45b8baf0a4a04da092c0c701560154022821f024a605c3878117072a04ec5b88bab0826052447394bd299a2eec5748bb4829322fc44585390a821d6ca9e413b8e1e0154022821f070205d45c394bd11ce222c1a0814906c20ec45b741258c1a058c2e384a70462106422480cd052a604cc35924682030cac1514045808a04040c5832b05365e6a022c51d0b8a1ddc0b1879b0426011410240c78002031a08cc1bf0629031e063812500aa087c0a5818f0f46239c44581250e1e0e540bb8381175658bc5d640c7818e0cbc0a58055043e1c3c1ca8119175e04ec1c08bb1176a262c5d6413b97022df44c58b7882331c3c0a5818f043e06e43d188ef116e239c45f813b018e05c402a83490a3e04642068137176a19dc0a88690826f0e045be8b03161e50d208cc1190276) (ReplayFast.packedGroup 6 0x42e04b806700aa2744385805a81131e042d2965f11ca225447688c7043e10bcb2e87150ad202243544097862209c401180970046038e302811713a9026e033805511a20c44033805513ba0154385827e80cf019c01180550136329c02a968503720922058c6031305026e011809b0162015472b82490216038c6fb842f0f1638ec2cc810f1ce204645ed410f8a2a187c4429209112e103407488a12bee4efa022c055008902c6011809b00ce015465389192d09026e02a8067004609246538e5716c637dcb42809b1c7602c4085ce8b030a2f6a058c0b101c7073474940b18b32046c28a853b111222549128611303639c45ed86f702163c9204dc023065e2f6a033c3110491016e9108bb28047016c011805518b20e046b583110046019a02dc02300aa37da022c3ad2cee0532011c04501620154b0d8311008a008c02a8e7c808b015401180b100b6274402287951dba02c402a802300b6274402285eb0f2a1c8c3de81a104cd016e3ac804581c602c42db821f0046015404d88d10e6e058ca5e88e511de465c45b810f031a011402d8601298a1844b8e88f92a7e281c1d6871330ee54da02dc05511a20634481821f0b6e1cdca5e88ef116e23948cb812500b60ca44d183ad171601d66cd8381191d016e080805b00e9049650383930c2e5c7203ac60d00ea04bc092404581c602c402a809b11a2008c10f87370396043c0c685b701e21494022832930d6268c0f982a10425011607180550162087c2db8737039603c42928023021e52f447788b711a2011402d834702ca52dc50386112e3903c64e394bd11de22dc09a89db01e104d61c0811b05d6366a087c10f1949026e188809a81e3127c647409b81c61e6c05885b7043e008c02a8e91194a52f41c188e515ea465c0b1862502020f2c162827102d203c414c809b018a2752078c3b506b21dbcc3b839b240d038e07180f101c602c42db821f00aa1ffc3d188ef026a0c4439b81c510de200a09ad5170162087c2db87ff0f46239444a8055026a240c39b8a230a2223e41f28d913036366a09ac31101c7008c058821f0b6e5f7c3d188ef116e01547488e551be621bcb8e8e39279a3862058c055016239fa05dc11b205a1ed2058c055194e02c405d80e30f2a1eac4b940e38046015474740bb8162015405d85950b3e16e4277839d1cae2bdc2fe80e3290902ee02a80231d1e3a4ca8b8e3b039e36a4b4280bb1cae149409a8329134607cc5ed413580aa3a4c0c696991b5205341a3921f0c22505c5ed821d02822d8a05dc135067202ea0b2c1c9218502ee28a878710de24043fb886d0cea2e645ed40b180aa329c05d802300aa39c474787592d0a05942cf84ef1cae1ddc080818b0161059602a87591b52059471d818116c605d428b89f11cae3a2c309878b20d210bc90e88971132482470d88a1116a10342ed41818f2a087408d92151db6224c1d6885e82cb015460593cd0e22386a05dc1cf03ae015473880bb0b3e13bc72b810103162f6a05dc0551d26185c0118e8f1b52078c5b18bdb0c1a03c4745969902ca395c0c081410652268c1d694170f62084405d88fc8283486408080551d265a640a6805b02d2505c015821100ee04bc0a04165b036226c0b241e380aa3a4c30b8da9311222d445880f11132465c745969930361ec472b83ad0c3a05320ebc0552d09073e011805506223a3a05dc88b1142089a011c0bb0e86008a0e5c05511a201140e2d7951b0906066d48ca716c638ec1bf921915ed02ee05d874300aa06043859221044106063a1824881771d6402a80bb019f1c2c5bf40bb8302015406796e1053202ec08083cb02c6604c19d82c52bae0eb40e2805509de1d0c12486ff043e27da067c74300aa02ec08083cb0c4a0b14067859509de14740b340cf819e07163858c0c819f1d0c03884f1049209c467791fd041a033c3b78b9081771d0c12483830175060602a84f10302167c3858c0d1816186410f91fc83031c2c5f841659202226445a818080b70064013816500b6254a0c8c939096904d676383e5243502261d68088813719e424e80cd071a1b4a03cc329282a04d41cc83d100f20c140f140798cfe070415c897f01360b3202ac07900aa0546188814a824b0274b3c4117818a121427d8c56812f481417e89d51256121404b95e280f3015403c811700021c3c18381248257502c095406580ca24d420e813d0aad04965358b8506fe2ee208bc055000201e43838dfc81574d94211855280f301e4188815100f3049402a80790156073409a82488157045c183812500f2045c0558055040e0c14098c60506520afca0a820d07a228144958485086e12c208bc11700f20ca409280ab0002015409881630b8e268c2538a050c6616448ea895709c21bf2098c18f02621c3c5e686db182104c6be0870f179a2fdc60884130a2a3a5cb1786770261045e08b8799053204941d98218822f03c408b407983220c1c03c41878b32061a03cc191038a01e409241c580aa554c0e281cb00aa049400081cf0b8e059c3b982d2839f104c41f85151d2e47ec3838889196235741ab8e94839702ac02a8ef6838b0644183812503220e8402a955300aa02ac0928ef708260a641d98799017a1c4c3838d5d1b62398474c83b123f61e1ca534191824a045c0e68190837f107c4ef419180020154be080550156)))) (q (q (ReplayFast.packedGroup 6 0xa8489b408d855a0a9c885408394863d2202bd03d1e8a07c2007c45708ba003c15082ad2271003e22b815d054e4432003c3e302e208bc09a813706220c3c0a2948900460c344ea84bb035202bc099812f024606bc0038ff71fca3fbc7598083001e3edc02b8fc1054e277c58d854d04ba09849d085ca80af07fc12582df0d4247bc9bb80d302823e7a007cfe51fee008c15082ad1f823fd4366869b06a60b7c68f828d0dd2055a003c3e302e208bc09a813706220c3c0a29489061a275425d81a9015e07fcaff81d301b6492c410881d10024a4c003805708aa003c04682a1054e3ee2007c35302b60554217800f051502367d882ad1f89015e7f68fe31f6a4ffc16f82a11f7d001e1f181d302e208bc09a813706220c3c0a2948900460c344ea84bb035202bc0ff924b103a036c09995ff00ae3fb47f193ff05be0b6c7df8fc7054e46444ef8007083d015e1f181d302e208bc09a813706220c3c0a29489061a275425d81a9015e07fc925881f0fce208440080db035e165409981112bfe0c0c22a80d7011a015c047408d800600e40aa8f7106a6023206bc31108aa07c45218eb8811f04dc308822f02e2074c18881f70c0e180406b808f09da13ac24d842081af3d8c7b8936b011b0a9c7b3405783a6492c40e80db03d2015c7b58f711ee60a9c9ff82df1ecd015e925881f0fce036c047808d092a126c02b82c92636510c7e440af83a6035c7cd8f911f263e3c04180db08aa3e6415682a71f0e3e2412582df29f61a848f7882d106237a43f3882303d202bc7b084eb2419035e0e980d702ca115c0b18033129e4b0c13687db03fa13ac3f3907f011e07a480f4165a19642fc22e90c9055a0a9c84b909f129e092c92c94fa82c7115c2379095055a43120aed2c308ba00cc88d414da49620843ee846f129e44620a2c4d506022424665414183d23db209fc4df13a904f62ba813b82de4e2400c815c826f0c44092413589b62752098c023053d04ae0cb932d032e075200bd569002e282a092c0230d85046601187cf0046339c1ba8ac0821f008c08783810d29043e0118cc306ee35c2085c023021e339462e810b001235ba087cdff00463772085c00106e6317205cc5f9172d027630684b5273a0274212406580ca1b5410f86e70cf254bc05c8001021e0a1c085847e821f1f8c2a1839f028902e6032821f06da02e4086c13f0266040205cc77700ca4e843b5821f06da5494a9786e72a560fec23f8275058604ac5ef40658046019418386b680cb000433c86f1101e01941b6952508f21c843bb93a1020248648ef83a70d92239c3b580b911425d1461182af296601f2085c36d04f60402032c6f10b2a19e439095252a5e0194086810b10150436305813d13e60e743b5828680cb182c032810b84be616a083d197171504060118c4a81e34ebc9dc8752818f22ec9dc89328167008c4d840a18b425a5204cc0991a460cfc05040b187321dc408640a1972e1c3c68d409b84de000461640998e0e346a04bc13304624fc2044c1332b4901e6a4d8171095e4ccc81897770cd22d5203ac6b328d9019e25e849711e5016e26b874080ab235c36940238002008a025c4f12a11011612d804a8047008c1838075043e016c022806700aa23444e885c702c60ecc08084a7120602c416b80890e6e232c38a85b12cba189c8cc4075808a019c02d802300aa22b42e381630766040425380b105ae0254098809b02cd019e033807900aa016c04b89d080cf01140338101031601e4011805509de028418189d12c36204c278809900aa586c3068163043e1cdc8fe80b30c22185c06394c500e9028602280670202062c03c805509de087c011805b13a2586c4098089138e13c40508d4302760f0403a89030a2e1dfcb31905711de046c45b89db0cb10286044961b01e214348fe407980f2025204dca97070d01e602d804500460154456809b00f2026649081bb0782179c04c407980b6015445680450136008c05989a32f360a5403c83dc8137015402d8045115a04040c58089194e23745b1811b1b5239fc5b1821d1bee13bc27886592c1e22cc0d9888b0a76485428990c31ce1011602283070045011601180450606015446e8095012f1c245034089838a38ea022c06700460114181830502e2028404483890045022602a88cb021e025c16b8088812f26e4208408980aa350c46e809b021e232c011813100aa0d2404b81c50a2a022204bcca71b5238ec6ab8515012d02860118067008a172408389fc808b01540118067008a0c0c30680a102f6232c085810f0b3e0eacb8185cb02321e6414c86cf13c619ec0bb411980aa043c08588cb0b3e01c40cd842f0137240c7454097885e1c5436f87872ff20ec447e88ff1092226445c88af26d215a499d8208808b015402d88cb0216043c46e84f1279a172c04b80450596026a022c4f10b3e1ea43c3861903de48e402240978b3e1bcc0388097230e10bc83c9178821f200c72b410bac3639fa04bce37012e369204dce8116ca39646548dab1c7a13c4ac0409796be5604651406780b60154456405b8606008e04d805b0046019c085810102c6171c09b8a930425016e04b806700aa016c409810f0e22281a087c06700aa025c40185a50f02008c085821f030a240c3d188e5112a0cbc0e281df20d210343088b9d277e1bdc24282ff0e5d) (q (ReplayFast.packedGroup 6 0xddc6fb40e380460ef206ac02306da0ef2069ca6f1245031600081408183037c1a888f8817f00046a88023186a0ddc65e400f801e157c08f873f019a03ac077988a801f003c07c85fb285d003e00780c481533ae4037cf4908a23d02007c02300de003c265406f801e18c42fd80eb00de519c44082e70152209c07c876b0ff217c40b98861134e08fc8a08967017d02a600786310bf625d426e80a909c219ac2f8959b234208fc05fc1a7000a1bcc0df406f81d618c42fd87c10f861dac17485f109ba0332007c631017e03044a1806f047a03343e187310476192c379800e818302fc318988b018a03043e140c5801a622a060c0ef128902fe0698631298203042fd80cb018a038cc4584d109f602fc26b80d505f1038e31880c10bf608d417c84dd07d21f0a069c5fb0f4e1d8409b83090d7d02a631e84dd106d0276011836d020100ee01d81008117041404598ee81270c6c0c3407780ee30b200bc09d0bfe122c2df82d505b21c0c38080d30ede1c9c13983710be2024c00b409d813a120c4b9409d8bfe1e9c04e80a92ad1027604e80a989fa141448b409d8eca5f7418385ff193102660c5810080f305c4080830300f101be11e806f0abe033203cc001194e008c0b8814e801f004c007807906ea0df40008c9e80f3008c5778a8f000229ea009c1010026000401d40138202008c00940438132343201dc02306da5b92007c03b001e007e08083110b65003e00f812d007602a4080830f001e008c03c88fb00f6526c0238113013a010c8cf8ecf0826329c1ba8d1a8087007c096803b02020c3c47d949b001e4cc4021812b0046050c04583031a2901e600f812d00760404187800f01c60c0c03c40e38202003c18180e2822f181408b40a98232317a04ec09d18f501e60118d15025602a40a1808b008601e4a4d818303264acc7b0414380465bc463640798046010ca4d85c325663dbc0bf90208087044c4e0403b825a003c01180f70075007e0808009028604040a68375003e2e141858d20803f05340a183751912054c0078023003e31ec08981470b3a05b42e89050803f0b1c0aa800f020205341ba81431912010c653815300460c3c1888cb1003e5bf441580a300f2006420e8c5f02d61b9429140438b4e231200fc14d06ea050c08083111962329c64481530046055c00f8afb2f66433a00fc14d06ea050c080831119620c3c6538c8902a6003c095802318be1b940b6801f20aa06240ec8f9921060aac1528a250085007e007825510ae148c334801e82af05340a183751912054c0118c5f0dca05b48114155828605341ba871118d9053e3878d14829b008c0a181010027346c3878b970616004a0a1c12d06fa0e0c007802301ee309a096c009020104ae095837506fa0004592412b80462cc41c180011625003e080812d0c0e008c484871f046a0b9c0a195e3019a091c25580e103f607dc58f81dd0256160c0048571024a003c4ef412b8f725ccc095414392120b9c09680ef019904b63038023019603140a784d51256134c080871f0606050cc28812d285a164c0a6412d8c0e50ba06acef1025a1dac06a414f829e04060008100829f1d14af18633029b5c0c2e84145994a0446088814180460a1209fc1c32a6d04f6080802315020dac53e4133ac3204ca09dc02319ee000463983771c6504de31880f905ea1f0209ac3fb2ade440a033d8db25a2019a099d1030b1104be76c87a6825703e40e8412380460db2088c02306d503fe0118001183d035e0b88090813f027c01180011361034e0e380fe813f3a2c069830b013d034e3838e94815f28dc3c4409f836e3a2a04ec02306ea33f2047c2f3232233ba046c023183d020e01188f480ef2cc408d8cfc80af5924630403b80465b92017c0232c21009e01182af19125d84683400f8a963922003c0231191000e188830f045e008c09f800f05620a9c1f5830d0006572456d81b1025e2bb43794003801e0ac4117830307d6008c09e81a9026604dc188830f028a04fc1868a430006001c20a400f801e0c441178137028a000c09f802f21f6009c01d845d08aa3eaa01dd0f908de3ea2007c311045e04dc0a28003027e00bc87f91051322114c7d79109054a0aac0cf81a5001e43b4875909120c61bbc878402f861e08bc18683ea8007000c27189d4800704dc188814500060ac409f8303005e089401d80dd029e107a01dc003062204fc71f807100060ac41888145005e00ec3068f510f4d00ee1888137027e015c229803a80af183404187a680770ac404f402f845e000c013c3eb001f0bf409b8311061e051403b82b1027e0aac18181351c7e2754152800f005e009c0d2860d033e015c1d180710f4e3d2476c8f4d1dd23c4c7918f2d1eba0fd435080f30076093a02bc30f05fa07442f680d50c725c0c2e5402785fa0c0c09a813700ee0ac409f8e3f13aa0c441878145001e00bc0139703013900be0d2822f01ba0fac01781c104cd00be14483a30e01003e117812b001e06940be400f845e06ac112812302662c6c12e841f07fa1c7c3068071285e163c77a87a6800704fca448311061e04dc0a2830300460c34001813b027a486412982011486001e8d2841e800752244ea84bb061e0c34188822f026e051409a817103a60f8c0d480af03fe001c0bc8003006600bc95e8353001e015c237808d029a) (ReplayFast.packedGroup 6 0x3d4449b84bf0fd23d04023819f271d021e0158777000a1de4011811106da1c5403e40578ec6048c2ee402b80ae00ac17f897306b60354ac2402b80ae00ac07387610eca0bfc4b9808706b616240cf801280af0ac4015c0570055035646b98a4810f15e446b98d480cb3d4475c80d50079015e188806500ae0c1c3bb8779011a013c05982b323e600f4b1f86db010d03563f4934908c63d02049c46f1e75019603280570ea21d342ac87630126255c37e4093813e1d8c06380d301261bf2069cf1d1ea61a847a240c79d4e3abc3508eba812700f43bb846308ae3cdc00a83fb00a23b42032c74d0ec61de437e895700ca171c06a40658ec21d940d0858880af0a9402b82a70056171c011803d05ca1d8c3bb829f232200a458d80f113be016437f405785ca0a9c09883130eee00a44b998d509fa00f498d80c6807b03ac01e802306da005c07b98b100c900f607a8124800b001400b803c800b001401e870701a60312002c005037900f600080d3005d0016002803d01a6000407d87952c4a1c34b55403d800200146538005000203ec0af400580961d848cf800501a6000402b802e800b1da407e87230dfa00142428972800b012c00787930f2203f43b487230dfa45043ca884f23220394b73809f01be0014074841f085e44b48fd91630d3a2224b69803d012503f604a80fb80961d848cf40e58f26012c3b08e570e1a467c70740939a36024c72b40df81ca037c0c78e3a81cb0c0c07f40df81a603fa025c0010096034c06ac017005d012e02580d50ec258aa06ac0df01ca1e4404f80d50f261da439186fd2282172c20f800501d20b72072c7930291037e3c98e0f0e1a395a04cc70d1c25012e025879301be1e4404f879501323a0c6918e611d1e39d418d86771832042a04cc0e50f265b9c06f8791013e03543ca877b0ed21c8c42785cb000a1bf48c88479228203f42178099226645ec68980fb1cfd03f66838e5706362d5a04cc42f0132484c8998e711a1a03ee34e841306365292072c0df0f22027c3ca8793027638a467e8e2d1c760c6c33b8c190009012e3c980df0f22027c3ca804b027638a467e8e2d063638ec33b8c191b9d012e3c98cab0e0e39fc3838e710e861e4404f80d50c26012c09240df800234840008ca700025f040008c7b01aa1e4404f80010ed2329c33b8793191214543ca8c2d0ef61c8ca0d8c37063e2d4c00240d58f26388a069c3030002008c1b68311018603e41bb80c98e16036a009c0250025030e1918b7f0e160512022c04526c1030633c8c8a81630ddc6854013802604f400f40ab80021bc4050c3110165011601180ab014201141c0800112d102ae022837b014302840048023008a0db44cf837712f90286050800112dd0286022802306ee263a04cc613231e14643c5842f0b3e5c1a030d4b10201011602280610002261a030c06106e6274a03fc4a9103101e6011919080c328ac38789610e0e0c2c51d4045804626a200bc01700020354011836d000203dc02297030119011600285b70002008c1b6870d0826018409680270bb20464ac1889111de5ad40598ae90e0e044200bc02306da000403286e700460db400080650252011404680d50b5a1c1c0a0870f0e1a52f409688e71116042408c8361067e005c558406580460d7a030c6e704850116000802301ee027490c836d025205c406a802700c2168430c9713297a23e438988ef116e0194022971d025a502c03c813f023101e62d094bd11de22dc30c971d11ca2254b8988f905c21df444280a1303648e421694ea80cb1684a5e88ef116e239444a88e711425c4c30c88f905c21df4289851f0182037c2b28119099a4b045df807f093d018601180f706da1b6437180b300ca050202bc70d02590096012837506fa01e2015c311020100960b880128037006c080813900ad006e00d949b0a3a04042e2822b019200949ac802b0362011c055893907fe0fe403092670df901862c4876d0686015e041870d009f00bc0958ca68057526c015804f01ca0912027d49b005620f412681010b8a1d1c0d64045821e015a015c30300c1006eb81830302021ddc28e8793008a013c015857701a6006c01180b10b8a026407e80c281a7096c34080fa818702c4000833302aa050cb4b40998b8a006c3bb8023009e02c428e80aa8057011400d83030eee008c02780b10f261ccc9f98679041600acc0381010b8a062c09a811c808b008c0278777060602c4022873304160262022c3030202008c027877701620c0c061821700361e4c000851d0b8a2fb4064804501fa0cca061c68101330654080401b8606006c04c8023009e000418182fb02ae0252058c00101a5013e0279703064d013e9e6804f00c34864080404f809e1714080404f8eee1e4c28e804f04b601842fe9075124a1a0a030c023057e1e4c261812100c24cfc06181330161055e07b802e82ab05840154115822a32b42318b1c82a72fdc1b68bf081fb03f45649806804b0094937414f8606301a0a6c09f00460db405940db97260db45cb4025804a27f498f407f81b601fa09ec377000204f20a3c023152902863c080a0828719e40ac4137802e0bb203ec02300f904b60118c1c8257008cb4140898c160222094c0230251047e0a28cb08233008c3f74113a63e0bc2082c023301903e601188a881d7000462c802319c6))) (q (ReplayFast.packedGroup 6 0x3ac440c8495008e0a9c03a8ea71d7653f4039882c808f00f400387630ec21d9c3bb87790eca3ae434684651d6a172c32e98430ace3adc029824113ca31c201ac007007646a400e90792b3e03bc01e8777006a011c02b817100b201242e5865d0cd2017c2348ecd1eb60174781405f8eee001c01e80590092172c334865d00ae05c40778ec31df23cfc02ec0a33086080c0e9805307c64b0a02cc47108ce3d0202bc03d000e1ddc35285d100933cf42348f56808f134c3a889d501de582c18b4035806a00cc784403b804200f4066803b25fa01160548041807e55ac757403f889e1174756403b9d9a3b1422e8e9a80431d8c3b082b1054a0064367802100763b34038877906221d3c68480b28077010403f40218ec21d8c367802100e21d3c37e4021807a001c3d287771e263b347918f491e9a4bf4998805d049600941fa8f41089a00fc0224019854a0ac407780070ec61d848d491df09a641e4014801d0d9601ec174874f0102016412094ad27220f1cc2b400380160b1c00387a50026006400182b1054a037401d8f1d1ea21d8c3b087791e8a1b3c34d80a100e1000e00c800b00260b1c01e80471d663d1422e845b1ea23d3c15380028033002c00982c7007a00540238a87058e002c0098015008e007c153804900071ddc00385cb058e002c0098047003e038401e87a50ef2008c00196fd0146562c00c811500ae587c337804f033a03dc010809a80af197cb9c4003803e1de438e80030e1e013a024c0e1007a001c3bb8201263e562c0118ae503da5722023c0e1000e1e948ef8cff0962029c469801d009211149b784410196007c01e80070eee1c742e588bb30c61bc418b4015800e1e94998882b01ba005401dd1df19fe12c200ac2a5056200f43b187610ef21b3c00a8f4900e20c4405986db009d0056158803d000e1e943bb877908aa114c7ab85cb034a1c740978003002a00de21780b2802700f400387a50eee3b240098ec3083e05ec25a8ec507f6115c21280471d35004e01e846108c63b341588e9a801700ec04282c7007a001c3d287770016004c01b805102f6107c02b805b01263ab202dc46908c23aca02bc7770f4a001c04282c70076002c009803700a205ec20f91df007a016c16387a50eee1de479d8f3908d6007c24d8f3d014a06941098b4b01163b3a028c03d0f4a1ddc7a2846108de3cdc0478eae806f1b5401e80070ec61d843bb805100ae3cdc23484651d5e3d1c15285cb0d9e01c45ce82a88027002c01b805100263d22028c2e311ad004e17182a70ea2004c37940378016021400387a50eee00dc7a4817b083e016c7a04037801602143d28777054e0ac401b84b900a2016c7564051807a001c3b1955523be00e603a86fc806f021401e80070f4a1ddc20f849502f612d47578f451e163c6c1fd80d108da008c012801f259601447a387d90fb63b442e5926b0fce00dcc3998b71df6045c4408f308017021401e80070f4a1ddc215803900d2034422e845108ae116c02f87e91e763d3c78682a7083e174425a817125961f6493586f90015017e06680571e8100e602f842b010a00f400387a50eee021c06480790072033475c8057054a3d04791844d07de092c012801f008b3d5c2e581a50cba19a40cf812f1eb63c0c774820301e6158c02240cd8ea2003452140c9885600f43d2877701920ac4759844b1d5a107c25a83fb00a23a7400a842f0df202ac52140c9807a1e943bb8f511d72112c0478f40810f021401e87a50eee113c22a80871e763acc047c41f263e2c6c0238190810f00f422c844f0daa10ac04280070f4a1d8c3b087770ef203bc02b8ead1e123cf415285cb10ae19a43678f191d9e07ec77c869b03b61f4a02bc7630eee107c252800d0df900ee042803d000e1e943b187770076107c0bd8057010e117458d808f008e044a047cea905923a92043c0850076021c3d280070eee107c0bd82c7007a1d8c37f820d0e06109425280470fd21d341244087803e008c3d280070eee107c0bd803d0ec61de4c2c86ff041a1c0c26e8051084a12943d0804701ee1fa43a680658e1603e201dc085007a001c3d2803b00ca05ec02b844f007600f4228807905923cb41588ea880f314dc78940658eee016e10980e880af3c2c1648f2880773c241648f2680173c7406994fd1ea5001e005801f00f20c0c18880230ef2092400b800701921de41bb80ce803f1de4012803b003d002e005876300560bfc37883132d42033202ac4a5083d014e3b1876101de0034c1d831680571de40a087790e0e013a009c7630ec2003402a400b80561bcc01587790016013c383814080171e940158013001610643b08765061e1d5c5a0836700e20164453958526220192005c05b0ef2004c0118057013e00ac3b187610eca052c03e81410e2a3d748df943b05d2002c270808f00a65614988964a80f31e942e385a880b700ac03840578ef2015c011814d14e5015e015877900ae0a5c3b18777000a00acc2c8cef00b61be47ae80791e461a844ab8f4880b71ddc002802b0ec661642ac87610eca07843578f4d0dfa12ec02d84e11ea256147a4858907ea03544348877093211f202bc7630eee0014015985919de15643b087650db2021c7ae805b0e8250ec27084dd1ea212ecac28f490b123d341fa80d510d221dc23e849b1d9a0b3c02b40d59e92) (q (ReplayFast.packedGroup 6 0x18e0278061005d01760e4800a803f016c0348023003d014e001807680230024008404b80465f4403182bf0cca0e941d4833126260174008403d80ea0c44011803d009600ea01ec053066a00f400c4053800200ca01ec70f00a600ca00dd3cd00ee006c039403980f61e2c01e9208801f003c01c405386e6014a033c0230075019600a807300c700541838076809b227c8cb8679009e01bc03184790dfa1af4389886d0099018e027918f00dd00f6217803c80c316ac01e400b8bee002a02fc48b001501762f4800a808f17f40054033808e0c1c019804b8e1e0062023c11f00531c1c00c40178236486a007c373028d000e00c8003060e0004002c70f0009000e0118003001e01b2001c307000604dc0394003860e1c8c023801700061da442786fd0622012c0148a1f28ae490a025c00f058a480cb939242808f0c4400782ff03324f340254013803200040104005800a00ca007c00d0032021c18582bd00c601ec33b80130002086c042800f0016019403080b500be01740338519008e0c6c3c781b5075e212c1cb4087801a01ca042c70d0031006e185801a803f0dcc0224005800a007a00cc0050031010e002804281030014c1b407f800a02e203dc005013d01e600280ac80ef001404a4075800a0922039c00517b501c60028cd480df0014730406b800a352a034c0051a61019e0028cf280cb00146364061800a383a02fc0051af901760028b4a80b7001461b4059800a30b202bc00517d101560028c0480a700145dc4051800a305a027c0051d0501360028e98809300146af4047800a3502022c005198101060028d44807f001465a403b800a2e5a01cc005167d00de0028b32806b00145fb4033800a2e12018c005164900be0028e40805b147c005402b8c2200962eb800a800b008c00240218e1a020a00fc0232ddd007695f92ac80330544000804e8007000c2b94017800600c2009c0032741004600187a6801317fc00540058026005c07b8009000a01840098017000a003c01e86e701ee002407f85b10826027409482310e1a52f4473888b00220c941b085df005a1c3c28a8ab12cda14f2008c0010105001601e80130dce00240058011000a03fc2d88109112223bca5e81288023004c07b8009021a004c00b80f70012040430385c90eba025c118808917961dbc256804d25fa07d438180110ce20b0c2f6401380120004017400980260ddc004836d06062e4c188836d00c9004e18180090622030a005c00b0046004c00c836d1a150066000802306da5eda005ce710132000c8d2800a802b000c8d2400b8016004e00081188017008c005400d8006467a005c00b1ce21c3c1818bfe8017002c07b80b08017000464a80f7191d001e209803c8007001c01e800b00260ba4001801509c24dfc0068ead11ae016a006c015001a006418180130e9e00aa006c2ab002a001c00984e126fe51b48ef842b001a000c005803d0f4a1ddc3bc84b1003a6334786868d01d200844f2401d800e004c00a9715003a039c03d82ab09c24dfc0068003007a1e943bb846b08c23cf478c8f090b9606940d3819f0cde3b3c771830d0dde3cba00ac00d00061b54009800b0ec61d843678071060e1d3c00f8eaf1e8a0054028401f800601c41888032801b000c009800b007a001c56682a51d5e11540068eb28007000c153800300160a9475c40038026000c01e80070ef2007ca3680251e92008c019830302a610bc0a68c06806700f40038779006e009a012c0130e9a1bca00fc0130016000c00387a50eee009415886f11d4e008c00f802b06060c3c06d8353069e3a7c755932f1a3a0c34b0f85ca804b004c174800b0ec61d8436792711d71008600387610181004e010800b007a1ddc01282a705420a940098eb90082008c58d854c804b001c3b180ed0042000c01e802500e23424183809f0dce301a012c0250562008400187791e923d7479186a1016605340a740258042002c00387630dfa477c06380251d7202ac37940258016001c8ef8eaf007a1ddc22a803f00aa3aca010c0070ec2008415380bc80435b64009c763000e03b2005c00b0f4a001c009817b19fe477c01084b109a626ba010c00b000e477c3d2801302f633fc25891a9010a1de48f980348027001c00591df0ec600e43bb841f000e002c8ef8069007a015c02c81710092172c32580210812004c237805b1e750086003800b23be54941ed40139e9a3d440338f408017002c066800b055a004c78582a71e36092c3bc8025004600cc001803d000e1ddc7a2955508da036420f931f1e8e01ac24a85cb0fb21f6c04887fd104a3b1492980b71da210dc0b78d4d15a207a47728efb1dde0d4c93d401380160a9c1568003007a001c3bb877908ae116c22880211e1a3cec78e801f1e9e00cc20f931f004600942e584950122192c00980b7086e05bc7738353007622940d18231009e3b5407b807680773b9c03487770ef23bf40d484e503a62b42010c0cd001701a4001803d000e1ddc005841f092a00847a487e908b612bc7ab8ecd01ae1742010c777083e1254001803d000e11bc238845d1e8e3d142e884af02e20244762400b80d201040374003807a001c3b187610eee1de4163800323e60aacb1f82ad05425c5c222804480070b1c003800b0006008401d91a923be567c83c801d0d2600d474d8ea51d5a) (ReplayFast.packedGroup 4 0x194006800100320024001801300960012001c003003600240068001004e01f4011838f00e2001c0088ebf001d001e0118009001a0e3c038800100fa00640058003005a00240809897024e001c000801900be0082005c0030036002401380e3254623f4424870d0066020c95481b3000600b4304805f0015004e004801e8023146401f805b0062016430f810280130024131400d80a600269e68002800f011c02e40038006004c1318003800200cc00e801100120c2c00b838f0006008c038800d0032038c0468105002a001c0078f7b017656cc4448043004e465c9fe8024803b0044004830b000604a2004c00d002e004400180190e1e015c0288b5900aa001c014952500f619dc3c2802b001200bc79994a5006a144c012800b0c2206cc011838f00fe00ec00e8828805f0c7c033402b8f0a145c30b9583294a5da44448391020d00a623c920f00bd005e006803d0046000c008830b0096005c00a8036802f000c008830b0096010405f8061008a0064003804900e202bc034801700561eda008c07506060132001c0290002000c0a0800300520064017800d00c6001c008822d0071005e025806b00921e1c0348041017e01e4040821d282e005c90d80712eda00ca026c029018900e6027806f0c2647e4444804d0071)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41838 : (runProg 6 (evenMask 217) (s41838,get4 s41838 0) p41838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h88 h94 h100 h114 h117 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41838 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,Z6884,(R u1 Z4 1)⟩,⟨(R u7 Z713 7),Z4594,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5292 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2384 126),(R Z5706 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,Z7185,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z915 u114 114),(R Z4797 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1897 u53 53),Z5383,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5842 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3885,Z7477,(R u65 Z421 65)⟩,⟨(R u88 Z1217 88),(R Z4903 u124 124),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2070,Z5474,Z2070,Z2070⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6338,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z555,Z4295,Z7835,Z555⟩,⟨(R u28 Z1407 28),Z5203,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2232,Z5608,Z2232,Z2232⟩,⟨(R u57 Z3021 57),Z6746,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3471,Z6913,(R u65 Z26 65)⟩,⟨Z777,Z4670,Z777,Z777⟩,⟨(R Z1760 u100 100),Z5318,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2418,Z5751,Z2418,Z2418⟩⟩,⟨⟨Z293,Z3735,Z7223,Z293⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4826 u100 100),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1937,Z5402,Z1937,Z1937⟩,⟨Z2632,Z5966,Z2632,Z2632⟩⟩,⟨⟨Z462,(R Z4026 u114 114),Z7598,Z462⟩,⟨(R u121 Z1265 121),Z4947,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),(R Z5501 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2852 117),Z6438,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z583,Z4350,Z583,Z583⟩,⟨Z1485,Z5232,Z1485,Z1485⟩,⟨Z2248,Z5635,Z2248,Z2248⟩,⟨(R u28 Z3091 28),Z6776,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3583,Z7020,(R u65 Z62 65)⟩,⟨(R Z806 u79 79),Z4734,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1813 u100 100),Z5344,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2449 u79 79),(R Z5786 u124 124),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u71 Z319 71),Z3780,Z7274,(R u71 Z319 71)⟩,⟨(R u117 Z1064 117),(R (R Z4847 u100 100) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1986 7),(R Z5429 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2656,Z6042,Z2656,Z2656⟩⟩,⟨⟨Z486,Z4103,Z7670,Z486⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z4991 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5540 u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2876,Z6622,Z2876,Z2876⟩⟩,⟨⟨Z631,Z4434,Z631,Z631⟩,⟨Z1578,(R Z5249 u100 100),Z1578,Z1578⟩,⟨Z2267,(R Z5658 u100 100),Z2267,Z2267⟩,⟨(R (R Z3260 u125 125) u128 128),Z6813,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,Z7075,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z851 65),Z4775,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R Z5362 u100 100),Z1830,Z1830⟩,⟨Z2489,(R Z5814 u124 124),Z2489,Z2489⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z3841,Z7368,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u7 Z1149 7),(R Z4874 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z5447 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2674,Z6198,Z2674,Z2674⟩⟩,⟨⟨Z523,(R Z4247 u124 124),Z7801,Z523⟩,⟨Z1385,(R Z5044 u114 114),Z1385,Z1385⟩,⟨Z2204,(R Z5587 u100 100),Z2204,Z2204⟩,⟨(R u121 Z2949 121),Z6714,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4495 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1605 u79 79),Z5270,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5681 u100 100) u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z6861,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3441,Z6888,(R u1 Z12 1)⟩,⟨(R u7 Z720 7),Z4610,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5300 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2391 126),Z5712,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z264,Z3707,Z7195,Z264⟩,⟨(R Z940 u20 20),(R Z4801 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1903 117),(R Z5388 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2570,(R Z5854 u114 114),Z2570,Z2570⟩⟩,⟨⟨(R u65 Z428 65),Z3955,Z7484,(R u65 Z428 65)⟩,⟨(R u88 Z1222 88),Z4928,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2077 u100 100),Z5480,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6370,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u28 Z560 28),Z4310,Z7846,(R u28 Z560 28)⟩,⟨(R u28 (R Z1418 u20 20) 28),Z5208,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2236,Z5614,Z2236,Z2236⟩,⟨(R u57 Z3031 57),Z6751,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,Z6924,(R u65 Z33 65)⟩,⟨Z783,(R (R Z4686 u114 114) u124 124),Z783,Z783⟩,⟨(R (R Z1764 u100 100) u114 114),Z5322,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2426,(R Z5759 u124 124),Z2426,Z2426⟩⟩,⟨⟨(R Z297 u69 69),Z3750,Z7257,(R Z297 u69 69)⟩,⟨(R u84 Z1006 84),(R Z4832 u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1954,(R Z5407 u114 114),Z1954,Z1954⟩,⟨Z2638,Z5982,Z2638,Z2638⟩⟩,⟨⟨Z472,(R Z4042 u124 124),Z7602,Z472⟩,⟨(R u121 Z1274 121),(R Z4954 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),(R Z5509 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2856,Z6466,Z2856,Z2856⟩⟩,⟨⟨(R Z593 u92 92),(R Z4363 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5236,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2252,(R (R Z5641 u114 114) u124 124),Z2252,Z2252⟩,⟨Z3211,Z6786,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z7031,(R u65 Z66 65)⟩,⟨Z811,(R Z4739 u100 100),Z811,Z811⟩,⟨Z1817,Z5349,Z1817,Z1817⟩,⟨(R Z2453 u79 79),(R Z5794 u124 124),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u71 Z329 71),Z3799,Z7285,(R u71 Z329 71)⟩,⟨Z1082,(R Z4853 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5434,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2660,Z6082,Z2660,Z2660⟩⟩,⟨⟨Z490,Z4190,Z7771,Z490⟩,⟨Z1341,(R Z5006 u114 114),Z1341,Z1341⟩,⟨Z2175,(R Z5553 u114 114),Z2175,Z2175⟩,⟨(R (R Z2903 u24 24) u64 64),Z6646,(R (R Z2903 u24 24) u64 64),(R (R Z2903 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4447 u114 114),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1583,(R Z5253 u100 100),Z1583,Z1583⟩,⟨Z2281,(R Z5665 u100 100),Z2281,Z2281⟩,⟨Z3318,Z6823,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z7145,Z141⟩,⟨Z859,Z4781,Z859,Z859⟩,⟨Z1834,(R Z5367 u114 114),Z1834,Z1834⟩,⟨Z2498,Z5820,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z367 71),Z3860,Z7392,(R u71 Z367 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z4882,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2035,(R Z5453 u100 100),Z2035,Z2035⟩,⟨Z2683,Z6226,Z2683,Z2683⟩⟩,⟨⟨(R Z541 u79 79),Z4255,Z7813,(R Z541 u79 79)⟩,⟨(R Z1389 u92 92),(R Z5054 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2213,(R Z5591 u100 100),Z2213,Z2213⟩,⟨(R u121 Z2955 121),Z6723,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z683,Z4535,Z683,Z683⟩,⟨(R u88 Z1640 88),(R Z5275 u124 124),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2330,(R Z5686 u100 100),Z2330,Z2330⟩,⟨Z3375,Z6866,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3449,Z6894,(R u1 Z16 1)⟩,⟨Z758,Z4631,Z758,Z758⟩,⟨Z1724,(R Z5305 u124 124),Z1724,Z1724⟩,⟨Z2401,(R Z5726 u114 114),Z2401,Z2401⟩⟩,⟨⟨Z270,Z3713,Z7200,Z270⟩,⟨(R u84 Z945 84),(R Z4807 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u117 Z1914 117),Z5392,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2584 u58 58),(R Z5861 u114 114),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z440,Z3990,Z7537,Z440⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4934,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2082 u100 100),Z5491,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6390,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4322 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1459,Z5215,Z1459,Z1459⟩,⟨Z2240,(R Z5619 u114 114),Z2240,Z2240⟩,⟨(R u121 Z3055 121),Z6758,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z6938,(R u1 Z37 1)⟩,⟨Z797,(R Z4702 u124 124),Z797,Z797⟩,⟨Z1787,Z5327,Z1787,Z1787⟩,⟨Z2430,Z5771,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z305 7),Z3758,Z7261,(R u7 Z305 7)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4837,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1971 u118 118),(R Z5415 u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2644,Z6006,Z2644,Z2644⟩⟩,⟨⟨Z478,Z4058,Z7613,Z478⟩,⟨(R u121 Z1280 121),(R Z4964 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,(R Z5519 u124 124),Z2136,Z2136⟩,⟨Z2860,Z6574,Z2860,Z2860⟩⟩,⟨⟨(R Z598 u92 92),Z4386,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1557,Z5240,Z1557,Z1557⟩,⟨Z2256,(R Z5650 u124 124),Z2256,Z2256⟩,⟨(R (R Z3234 u61 61) u64 64),Z6793,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3606,Z7049,(R u65 Z70 65)⟩,⟨(R u1 Z825 1),Z4748,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,(R Z5353 u100 100),Z1822,Z1822⟩,⟨Z2472,(R Z5800 u124 124),Z2472,Z2472⟩⟩,⟨⟨(R u7 Z335 7),Z3824,Z7291,(R u7 Z335 7)⟩,⟨(R u88 Z1114 88),Z4861,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u71 Z2007 71),Z5438,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2664,Z6142,Z2664,Z2664⟩⟩,⟨⟨Z500,Z4218,Z7778,Z500⟩,⟨(R u28 Z1347 28),Z5022,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2185,(R Z5570 u124 124),Z2185,Z2185⟩,⟨(R u88 Z2923 88),Z6682,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4462 u124 124),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1590,Z5258,Z1590,Z1590⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5671 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3326,Z6851,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3651,Z7158,(R Z165 u20 20)⟩,⟨(R Z885 u20 20),Z4786,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1838,Z5373,Z1838,Z1838⟩,⟨(R Z2505 u128 128),(R (R Z5826 u114 114) u124 124),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z387,Z3864,Z7459,Z387⟩,⟨(R u71 Z1172 71),Z4888,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z5461,Z2047,Z2047⟩,⟨(R u84 Z2699 84),Z6286,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z546,(R Z4266 u100 100),Z7821,Z546⟩,⟨Z1393,Z5195,Z1393,Z1393⟩,⟨Z2220,(R (R Z5596 u100 100) u124 124),Z2220,Z2220⟩,⟨(R u121 Z2962 121),Z6729,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z696,Z4562,Z696,Z696⟩,⟨(R u1 Z1666 1),(R Z5279 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),(R Z5692 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,Z6872,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z6898,(R u65 Z21 65)⟩,⟨Z771,(R Z4650 u114 114),Z771,Z771⟩,⟨Z1735,Z5314,Z1735,Z1735⟩,⟨Z2407,(R Z5740 u114 114),Z2407,Z2407⟩⟩,⟨⟨Z289,Z3719,Z7218,Z289⟩,⟨(R u84 Z952 84),Z4813,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u54 Z1927 54),(R Z5397 u114 114),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2620,(R Z5872 u124 124),Z2620,Z2620⟩⟩,⟨⟨Z458,Z4010,Z7550,Z458⟩,⟨Z1235,Z4941,Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z5496 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2843,Z6418,Z2843,Z2843⟩⟩,⟨⟨Z576,Z4338,Z576,Z576⟩,⟨(R (R Z1471 u30 30) u61 61),Z5221,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2244,Z5624,Z2244,Z2244⟩,⟨(R u121 Z3059 121),Z6762,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,Z7011,(R u1 Z41 1)⟩,⟨Z802,(R Z4722 u124 124),Z802,Z802⟩,⟨Z1802,(R Z5340 u100 100),Z1802,Z1802⟩,⟨Z2438,(R Z5776 u114 114),Z2438,Z2438⟩⟩,⟨⟨(R u7 Z314 7),Z3763,Z7265,(R u7 Z314 7)⟩,⟨(R Z1049 u53 53),(R Z4842 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1976 u118 118),Z5421,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2649,Z6022,Z2649,Z2649⟩⟩,⟨⟨Z482,Z4082,Z7625,Z482⟩,⟨(R u28 Z1291 28),Z4982,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5530 u100 100) u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u117 Z2865 117),Z6606,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z618,(R Z4422 u100 100),Z618,Z618⟩,⟨Z1568,(R Z5245 u124 124),Z1568,Z1568⟩,⟨Z2260,(R Z5654 u100 100),Z2260,Z2260⟩,⟨Z3256,Z6804,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,Z7060,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z843 65),Z4770,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,(R (R Z5357 u100 100) u114 114),Z1826,Z1826⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5806 u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z3833,Z7304,(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z4868,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z5443 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2668,Z6162,Z2668,Z2668⟩⟩,⟨⟨Z517,Z4241,Z7792,Z517⟩,⟨Z1378,(R Z5036 u114 114),Z1378,Z1378⟩,⟨Z2189,(R Z5576 u114 114),Z2189,Z2189⟩,⟨(R u57 Z2941 57),Z6698,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z657,(R Z4478 u100 100),Z657,Z657⟩,⟨(R Z1600 u79 79),Z5265,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2310,(R Z5677 u100 100),Z2310,Z2310⟩,⟨Z3351,Z6857,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3665,Z7172,(R u84 Z184 84)⟩,⟨(R u84 Z892 84),Z4790,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,Z5379,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5837 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z402 1),Z3880,Z7469,(R u1 Z402 1)⟩,⟨(R u88 Z1210 88),(R Z4893 u114 114),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2055,(R Z5467 u114 114),Z2055,Z2055⟩,⟨(R u117 Z2761 117),Z6318,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z551,Z4282,Z7828,Z551⟩,⟨(R u28 Z1400 28),Z5199,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2224,(R Z5602 u114 114),Z2224,Z2224⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6733,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4578,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1689 65),Z5284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2347 u125 125),(R (R Z5697 u100 100) u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3412,Z6878,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,Z6885,(R u1 Z5 1)⟩,⟨(R u7 Z714 7),(R Z4598 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5295,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2386 126),(R (R Z5707 u100 100) u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3690,Z7186,(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z4798,Z917,Z917⟩,⟨Z1899,(R Z5384 u114 114),Z1899,Z1899⟩,⟨(R u54 Z2561 54),(R Z5850 u124 124),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u65 Z422 65),Z3886,Z7479,(R u65 Z422 65)⟩,⟨(R u88 (R u84 Z1219 84) 88),Z4921,(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨Z2071,(R Z5475 u114 114),Z2071,Z2071⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6342,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z556 28),Z4302,Z7837,(R u28 Z556 28)⟩,⟨(R u28 Z1410 28),Z5205,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2233,Z5610,Z2233,Z2233⟩,⟨(R u57 Z3022 57),Z6748,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3472,Z6915,(R u65 Z27 65)⟩,⟨Z779,(R Z4674 u114 114),Z779,Z779⟩,⟨(R (R Z1761 u100 100) u114 114),Z5319,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2420,Z5754,Z2420,Z2420⟩⟩,⟨⟨(R Z294 u69 69),Z3737,Z7224,(R Z294 u69 69)⟩,⟨(R u84 Z1000 84),Z4827,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u54 Z1943 54),(R Z5403 u114 114),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2633,Z5970,Z2633,Z2633⟩⟩,⟨⟨Z467,Z4030,Z7599,Z467⟩,⟨(R u121 Z1268 121),Z4949,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z5506 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2853 117),Z6442,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z585,Z4351,Z585,Z585⟩,⟨Z1487,(R Z5233 u124 124),Z1487,Z1487⟩,⟨Z2249,(R Z5636 u124 124),Z2249,Z2249⟩,⟨(R (R Z3092 u58 58) u64 64),Z6777,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,Z7023,(R u65 Z63 65)⟩,⟨(R Z807 u79 79),Z4735,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1814 u100 100),Z5345,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2450 u79 79),Z5787,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u71 Z321 71),Z3782,Z7275,(R u71 Z321 71)⟩,⟨(R u117 Z1067 117),(R Z4848 u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1987 7),(R Z5431 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2657,Z6070,Z2657,Z2657⟩⟩,⟨⟨Z487,Z4110,Z7671,Z487⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z4996 u100 100) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2164,(R Z5545 u114 114),Z2164,Z2164⟩,⟨Z2878,Z6626,Z2878,Z2878⟩⟩,⟨⟨Z632,Z4438,Z632,Z632⟩,⟨Z1579,(R Z5250 u100 100),Z1579,Z1579⟩,⟨Z2269,(R Z5660 u100 100),Z2269,Z2269⟩,⟨(R (R Z3261 u125 125) u128 128),Z6815,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3633,Z7080,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z853 65),Z4776,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,Z5363,Z1831,Z1831⟩,⟨Z2491,Z5815,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z364 71),Z3854,Z7375,(R u71 Z364 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z4875,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u71 Z2023 71),(R (R Z5448 u100 100) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2677,Z6202,Z2677,Z2677⟩⟩,⟨⟨Z529,Z4250,Z7802,Z529⟩,⟨Z1386,(R (R Z5045 u114 114) u124 124),Z1386,Z1386⟩,⟨Z2207,(R Z5588 u100 100),Z2207,Z2207⟩,⟨(R u121 Z2951 121),Z6715,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4502 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,(R Z5271 u114 114),Z1606,Z1606⟩,⟨(R Z2321 u61 61),(R Z5682 u100 100),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,Z6863,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3443,Z6889,(R u1 Z13 1)⟩,⟨(R u7 Z722 7),(R Z4614 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R (R Z5301 u114 114) u124 124),Z1706,Z1706⟩,⟨(R u126 Z2393 126),(R Z5715 u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z267,Z3708,Z7197,Z267⟩,⟨(R Z941 u20 20),Z4803,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1905 117),Z5389,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u54 Z2572 54),(R (R Z5855 u114 114) u124 124),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u65 Z430 65),Z3974,Z7494,(R u65 Z430 65)⟩,⟨(R u88 Z1223 88),Z4930,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R Z2078 u100 100),(R Z5482 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6374,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u28 Z562 28),Z4314,Z7849,(R u28 Z562 28)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5209,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2237,(R Z5615 u124 124),Z2237,Z2237⟩,⟨(R u57 Z3032 57),Z6755,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3498,Z6925,(R (R u65 Z34 65) u69 69)⟩,⟨Z784,(R (R Z4687 u114 114) u124 124),Z784,Z784⟩,⟨Z1765,Z5324,Z1765,Z1765⟩,⟨Z2427,(R Z5762 u114 114),Z2427,Z2427⟩⟩,⟨⟨(R Z298 u69 69),Z3754,Z7258,(R Z298 u69 69)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4833,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1955,Z5409,Z1955,Z1955⟩,⟨Z2640,Z5994,Z2640,Z2640⟩⟩,⟨⟨Z473,Z4046,Z7603,Z473⟩,⟨(R u121 Z1276 121),Z4957,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z5511,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2857,Z6478,Z2857,Z2857⟩⟩,⟨⟨(R Z595 u92 92),Z4366,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5237,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2253,(R Z5642 u114 114),Z2253,Z2253⟩,⟨Z3231,Z6788,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,Z7032,(R u65 Z67 65)⟩,⟨(R u1 Z814 1),Z4741,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R Z5350 u124 124),Z1819,Z1819⟩,⟨Z2454,Z5795,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z332 71),Z3800,Z7286,(R u71 Z332 71)⟩,⟨(R u54 Z1095 54),Z4856,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1995 7),Z5435,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2661,Z6086,Z2661,Z2661⟩⟩,⟨⟨Z491,Z4194,Z7772,Z491⟩,⟨(R u28 Z1343 28),(R Z5010 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2177,(R Z5557 u124 124),Z2177,Z2177⟩,⟨Z2910,Z6650,Z2910,Z2910⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4450,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1584,(R Z5255 u100 100),Z1584,Z1584⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5666 u100 100) u114 114),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3319,Z6827,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3645,Z7150,(R Z162 u20 20)⟩,⟨Z864,(R Z4782 u124 124),Z864,Z864⟩,⟨Z1835,Z5370,Z1835,Z1835⟩,⟨(R Z2501 u128 128),(R Z5821 u124 124),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z3861,Z7409,(R u88 (R u71 Z368 71) 88)⟩,⟨(R u71 Z1167 71),(R Z4883 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z5454,Z2041,Z2041⟩,⟨(R Z2689 u20 20),Z6234,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z543,Z4258,Z7815,Z543⟩,⟨(R Z1390 u92 92),(R Z5056 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2214,(R (R Z5592 u100 100) u114 114),Z2214,Z2214⟩,⟨(R u121 Z2956 121),Z6725,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z685,(R Z4546 u124 124),Z685,Z685⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5276,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2332,(R (R Z5687 u100 100) u114 114),Z2332,Z2332⟩,⟨Z3382,Z6867,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3451,Z6895,(R u1 Z17 1)⟩,⟨Z762,(R Z4642 u124 124),Z762,Z762⟩,⟨Z1726,(R Z5310 u124 124),Z1726,Z1726⟩,⟨Z2402,(R Z5730 u124 124),Z2402,Z2402⟩⟩,⟨⟨Z286,Z3715,Z7201,Z286⟩,⟨(R u84 Z947 84),Z4810,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1919 u69 69),Z5394,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2613,(R (R Z5862 u114 114) u124 124),Z2613,Z2613⟩⟩,⟨⟨Z452,Z3994,Z7539,Z452⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4937,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2083,(R Z5492 u124 124),Z2083,Z2083⟩,⟨Z2825,Z6394,Z2825,Z2825⟩⟩,⟨⟨(R u28 Z566 28),Z4326,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1461,(R Z5216 u114 114),Z1461,Z1461⟩,⟨Z2241,Z5620,Z2241,Z2241⟩,⟨(R u121 Z3056 121),Z6759,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z6939,(R u1 Z38 1)⟩,⟨Z799,(R Z4703 u124 124),Z799,Z799⟩,⟨Z1788,(R Z5328 u100 100),Z1788,Z1788⟩,⟨Z2432,(R Z5772 u124 124),Z2432,Z2432⟩⟩,⟨⟨(R u7 Z306 7),Z3759,Z7262,(R u7 Z306 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4838 u100 100),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1973 u118 118),Z5416,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2645,Z6010,Z2645,Z2645⟩⟩,⟨⟨Z479,Z4062,Z7614,Z479⟩,⟨Z1282,(R Z4977 u124 124),Z1282,Z1282⟩,⟨Z2140,(R Z5521 u100 100),Z2140,Z2140⟩,⟨(R u117 Z2862 117),Z6586,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z599,Z4403,Z599,Z599⟩,⟨Z1560,(R Z5241 u114 114),Z1560,Z1560⟩,⟨Z2257,Z5651,Z2257,Z2257⟩,⟨(R (R Z3235 u61 61) u64 64),Z6798,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3609,Z7050,(R u65 Z71 65)⟩,⟨(R u1 Z827 1),(R Z4749 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1823,(R Z5354 u100 100),Z1823,Z1823⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5802 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z3825,Z7298,(R u7 Z336 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4862 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),Z5440,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2665,Z6146,Z2665,Z2665⟩⟩,⟨⟨Z503,Z4226,Z7787,Z503⟩,⟨(R u28 Z1349 28),(R Z5023 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2186,(R Z5572 u114 114),Z2186,Z2186⟩,⟨(R (R Z2925 u118 118) u128 128),Z6686,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z652,(R Z4463 u124 124),Z652,Z652⟩,⟨Z1592,Z5260,Z1592,Z1592⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5672 u100 100),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3328,Z6852,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3656,Z7165,(R Z166 u20 20)⟩,⟨(R Z887 u20 20),(R Z4787 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1839,Z5375,Z1839,Z1839⟩,⟨(R Z2506 u128 128),Z5831,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,Z7461,(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z4889 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,(R Z5462 u124 124),Z2048,Z2048⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6294,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z547,Z4270,Z7823,Z547⟩,⟨(R u28 Z1395 28),(R Z5196 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2221,(R Z5597 u100 100),Z2221,Z2221⟩,⟨(R u121 Z2963 121),Z6730,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4566 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1669 1),Z5280,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2344 u125 125),(R (R Z5693 u100 100) u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,Z6874,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,Z6899,(R u65 Z22 65)⟩,⟨Z773,Z4655,Z773,Z773⟩,⟨Z1743,(R Z5315 u100 100),Z1743,Z1743⟩,⟨Z2409,(R (R Z5741 u114 114) u124 124),Z2409,Z2409⟩⟩,⟨⟨Z290,Z3722,Z7220,Z290⟩,⟨Z958,(R Z4814 u100 100),Z958,Z958⟩,⟨Z1928,Z5398,Z1928,Z1928⟩,⟨Z2623,Z5954,Z2623,Z2623⟩⟩,⟨⟨Z459,Z4014,Z7559,Z459⟩,⟨(R u57 Z1239 57),Z4943,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2099 57),(R (R Z5497 u114 114) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2848 u53 53),Z6422,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z577,Z4342,Z577,Z577⟩,⟨(R (R Z1472 u30 30) u61 61),Z5222,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2245,(R Z5626 u114 114),Z2245,Z2245⟩,⟨(R u121 Z3060 121),Z6763,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z7014,(R u1 Z43 1)⟩,⟨Z803,(R Z4723 u124 124),Z803,Z803⟩,⟨Z1803,Z5341,Z1803,Z1803⟩,⟨Z2439,(R (R Z5777 u114 114) u124 124),Z2439,Z2439⟩⟩,⟨⟨(R u7 Z315 7),Z3764,Z7267,(R u7 Z315 7)⟩,⟨(R u117 Z1053 117),(R (R Z4843 u100 100) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z5422,Z1977,Z1977⟩,⟨Z2651,Z6026,Z2651,Z2651⟩⟩,⟨⟨Z483,Z4086,Z7626,Z483⟩,⟨(R u28 Z1302 28),(R Z4985 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5531 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u117 Z2866 117),Z6610,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z620,Z4425,Z620,Z620⟩,⟨Z1569,Z5246,Z1569,Z1569⟩,⟨Z2261,(R Z5655 u100 100),Z2261,Z2261⟩,⟨Z3257,Z6809,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3616,Z7061,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z845 65),Z4771,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R Z5358 u100 100),Z1827,Z1827⟩,⟨Z2482,Z5808,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z343 7),Z3835,Z7305,(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z4869,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z5444 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2669,Z6174,Z2669,Z2669⟩⟩,⟨⟨Z518,Z4242,Z7794,Z518⟩,⟨Z1379,Z5039,Z1379,Z1379⟩,⟨Z2194,(R Z5579 u124 124),Z2194,Z2194⟩,⟨(R u57 Z2945 57),Z6702,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z663,(R Z4486 u100 100),Z663,Z663⟩,⟨(R Z1602 u79 79),(R Z5266 u124 124),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5678 u100 100) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,Z6858,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3666,Z7173,(R Z189 u100 100)⟩,⟨(R u84 Z901 84),Z4792,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,(R Z5380 u124 124),Z1893,Z1893⟩,⟨(R u121 Z2547 121),(R Z5838 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z410,Z3881,Z7470,Z410⟩,⟨(R u88 Z1212 88),Z4895,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2058,Z5470,Z2058,Z2058⟩,⟨(R u117 Z2764 117),Z6322,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4290 u114 114),Z7829,(R u28 Z552 28)⟩,⟨(R u28 Z1401 28),Z5200,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2226,Z5605,Z2226,Z2226⟩,⟨Z3018,Z6740,Z3018,Z3018⟩⟩,⟨⟨(R Z704 u94 94),(R Z4582 u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5286 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2377 126),(R Z5699 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3417,Z6879,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3428,Z6886,(R u1 Z6 1)⟩,⟨(R u7 Z716 7),Z4602,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z5296 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2388 126),Z5708,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z247,Z3691,Z7193,Z247⟩,⟨Z935,Z4799,Z935,Z935⟩,⟨(R u117 Z1900 117),Z5385,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u54 Z2566 54),Z5851,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u65 Z424 65),Z3911,Z7481,(R u65 Z424 65)⟩,⟨(R u88 (R u84 Z1220 84) 88),Z4923,(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨Z2072,Z5478,Z2072,Z2072⟩,⟨(R (R u117 Z2771 117) u125 125),Z6350,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z557,(R Z4306 u124 124),Z7843,Z557⟩,⟨(R u28 Z1413 28),(R Z5206 u124 124),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2234,(R Z5611 u114 114),Z2234,Z2234⟩,⟨(R u57 Z3029 57),Z6749,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z6920,(R u65 Z31 65)⟩,⟨Z780,(R Z4675 u114 114),Z780,Z780⟩,⟨(R (R Z1762 u100 100) u114 114),Z5320,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2423,(R Z5755 u114 114),Z2423,Z2423⟩⟩,⟨⟨(R Z295 u69 69),Z3739,Z7225,(R Z295 u69 69)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4828,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1951,(R Z5405 u114 114),Z1951,Z1951⟩,⟨Z2634,Z5974,Z2634,Z2634⟩⟩,⟨⟨Z469,Z4031,Z7600,Z469⟩,⟨(R u121 Z1270 121),(R Z4950 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z5507,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2854 117),Z6446,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z587,Z4358,Z587,Z587⟩,⟨(R (R Z1495 u94 94) u125 125),Z5234,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2250,(R Z5638 u114 114),Z2250,Z2250⟩,⟨(R u126 Z3205 126),Z6784,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3586,Z7024,(R u65 Z64 65)⟩,⟨(R Z808 u79 79),Z4736,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1815 u100 100),(R Z5346 u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2451 u79 79),(R Z5790 u114 114),(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u71 Z322 71),Z3787,Z7276,(R u71 Z322 71)⟩,⟨(R Z1070 u69 69),Z4849,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),Z5432,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2658,Z6074,Z2658,Z2658⟩⟩,⟨⟨Z488,(R Z4114 u124 124),Z7682,Z488⟩,⟨(R Z1339 u94 94),(R Z4999 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2167,(R Z5549 u124 124),Z2167,Z2167⟩,⟨Z2884,Z6634,Z2884,Z2884⟩⟩,⟨⟨Z635,(R Z4445 u114 114),Z635,Z635⟩,⟨Z1580,(R Z5251 u100 100),Z1580,Z1580⟩,⟨Z2272,(R (R Z5661 u100 100) u124 124),Z2272,Z2272⟩,⟨(R Z3263 u125 125),Z6816,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3635,Z7140,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z854 65),Z4777,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,Z5364,Z1832,Z1832⟩,⟨Z2493,(R Z5816 u124 124),Z2493,Z2493⟩⟩,⟨⟨(R u71 Z365 71),Z3858,Z7380,(R u71 Z365 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z4876,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2024,(R Z5451 u100 100),Z2024,Z2024⟩,⟨Z2678,Z6206,Z2678,Z2678⟩⟩,⟨⟨Z535,Z4253,Z7808,Z535⟩,⟨Z1387,(R Z5046 u114 114),Z1387,Z1387⟩,⟨Z2210,(R Z5589 u100 100),Z2210,Z2210⟩,⟨(R u121 Z2952 121),Z6716,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4506 u100 100) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u28 Z1612 28),Z5272,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2323,(R Z5684 u100 100),Z2323,Z2323⟩,⟨Z3372,Z6864,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3445,Z6892,(R u1 Z14 1)⟩,⟨(R u7 Z723 7),Z4618,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5302 u114 114),Z1712,Z1712⟩,⟨(R u126 Z2394 126),Z5717,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z268,Z3710,Z7198,Z268⟩,⟨(R Z942 u20 20),Z4804,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1909 117),Z5390,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2576,(R Z5856 u114 114),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z431 65),Z3982,Z7496,(R u65 Z431 65)⟩,⟨(R u88 Z1224 88),(R Z4931 u114 114),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2079 u100 100),(R Z5486 u124 124),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6382,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u28 Z563 28),Z4318,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z5210 u100 100),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2238,Z5616,Z2238,Z2238⟩,⟨(R u57 Z3033 57),Z6756,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z6934,Z35⟩,⟨Z795,Z4698,Z795,Z795⟩,⟨Z1767,(R Z5325 u124 124),Z1767,Z1767⟩,⟨Z2428,(R Z5766 u124 124),Z2428,Z2428⟩⟩,⟨⟨(R u7 Z302 7),Z3756,Z7259,(R u7 Z302 7)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4835,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1957,(R Z5410 u124 124),Z1957,Z1957⟩,⟨Z2642,Z5998,Z2642,Z2642⟩⟩,⟨⟨Z476,Z4053,Z7605,Z476⟩,⟨(R u121 Z1277 121),(R Z4960 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z5512,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2858,Z6486,Z2858,Z2858⟩⟩,⟨⟨(R Z596 u92 92),Z4370,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1553,Z5238,Z1553,Z1553⟩,⟨Z2254,(R Z5645 u124 124),Z2254,Z2254⟩,⟨(R (R Z3232 u61 61) u64 64),Z6789,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z7038,(R u65 Z68 65)⟩,⟨(R u1 Z817 1),Z4742,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,Z5351,Z1820,Z1820⟩,⟨Z2459,(R Z5796 u114 114),Z2459,Z2459⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3822,Z7287,(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u88 Z1103 88),(R Z4857 u124 124),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u7 Z1996 7),Z5436,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2662,Z6094,Z2662,Z2662⟩⟩,⟨⟨Z492,Z4202,Z7774,Z492⟩,⟨(R u28 Z1344 28),(R Z5015 u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2180,Z5558,Z2180,Z2180⟩,⟨(R u88 Z2911 88),Z6666,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4451,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1586,(R (R Z5256 u100 100) u124 124),Z1586,Z1586⟩,⟨(R Z2290 u100 100),(R Z5669 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3322,Z6848,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z163,Z3647,Z7155,Z163⟩,⟨Z871,Z4783,Z871,Z871⟩,⟨Z1836,(R Z5371 u124 124),Z1836,Z1836⟩,⟨(R Z2503 u128 128),(R Z5823 u114 114),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z3862,Z7421,(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z4886,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z5457,Z2042,Z2042⟩,⟨(R Z2690 u20 20),Z6238,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R Z544 u79 79),Z4262,Z7818,(R Z544 u79 79)⟩,⟨(R Z1391 u92 92),Z5193,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2216,(R Z5593 u100 100),Z2216,Z2216⟩,⟨(R u121 Z2957 121),Z6726,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z689,Z4554,Z689,Z689⟩,⟨Z1659,Z5277,Z1659,Z1659⟩,⟨Z2334,(R Z5690 u100 100),Z2334,Z2334⟩,⟨Z3384,Z6868,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z6896,(R u1 Z18 1)⟩,⟨Z769,Z4645,Z769,Z769⟩,⟨Z1727,Z5311,Z1727,Z1727⟩,⟨Z2403,(R Z5736 u124 124),Z2403,Z2403⟩⟩,⟨⟨Z287,Z3716,Z7208,Z287⟩,⟨(R u84 Z948 84),(R Z4811 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1924,(R Z5395 u124 124),Z1924,Z1924⟩,⟨Z2616,(R Z5866 u124 124),Z2616,Z2616⟩⟩,⟨⟨Z453,Z3998,Z7541,Z453⟩,⟨(R u88 Z1228 88),Z4939,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u57 Z2086 57),Z5493,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2830,Z6402,Z2830,Z2830⟩⟩,⟨⟨Z573,Z4330,Z573,Z573⟩,⟨(R (R Z1469 u30 30) u61 61),Z5219,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2242,Z5622,Z2242,Z2242⟩,⟨(R u121 Z3057 121),Z6760,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7005,(R u1 Z39 1)⟩,⟨Z800,Z4706,Z800,Z800⟩,⟨Z1790,Z5333,Z1790,Z1790⟩,⟨Z2433,Z5773,Z2433,Z2433⟩⟩,⟨⟨(R u7 Z309 7),Z3760,Z7263,(R u7 Z309 7)⟩,⟨Z1023,(R Z4839 u100 100),Z1023,Z1023⟩,⟨(R Z1974 u118 118),(R Z5417 u124 124),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2646,Z6014,Z2646,Z2646⟩⟩,⟨⟨Z480,(R Z4074 u100 100),Z7615,Z480⟩,⟨Z1288,(R Z4979 u100 100),Z1288,Z1288⟩,⟨Z2145,(R (R Z5526 u100 100) u114 114),Z2145,Z2145⟩,⟨(R u117 Z2863 117),Z6594,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z609,(R Z4414 u124 124),Z609,Z609⟩,⟨Z1563,Z5242,Z1563,Z1563⟩,⟨Z2258,(R Z5652 u124 124),Z2258,Z2258⟩,⟨Z3254,Z6799,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z87,Z3610,Z7051,Z87⟩,⟨(R u1 Z830 1),Z4768,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1824,(R Z5355 u100 100),Z1824,Z1824⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5804 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3829,Z7299,(R u7 Z338 7)⟩,⟨Z1129,Z4865,Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z5441 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2666,Z6150,Z2666,Z2666⟩⟩,⟨⟨Z514,(R Z4230 u114 114),Z7789,Z514⟩,⟨Z1355,(R Z5027 u124 124),Z1355,Z1355⟩,⟨Z2187,(R Z5574 u114 114),Z2187,Z2187⟩,⟨(R u57 Z2939 57),Z6690,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z653,Z4466,Z653,Z653⟩,⟨Z1594,Z5261,Z1594,Z1594⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5673 u100 100),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3335,Z6854,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3661,Z7167,(R u84 Z179 84)⟩,⟨(R Z888 u20 20),Z4788,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1842,(R Z5376 u114 114),Z1842,Z1842⟩,⟨Z2507,(R Z5835 u124 124),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z392 1),Z3868,Z7463,(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z4891 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z5464,Z2052,Z2052⟩,⟨(R u117 Z2757 117),Z6298,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z548,Z4274,Z7825,Z548⟩,⟨(R u28 Z1397 28),Z5197,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2222,Z5599,Z2222,Z2222⟩,⟨(R (R u121 Z2964 121) u125 125),Z6731,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z701 u94 94),Z4570,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1672 1),Z5282,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u125 125),(R (R Z5695 u100 100) u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,Z6876,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,Z6900,(R u65 Z23 65)⟩,⟨Z774,Z4662,Z774,Z774⟩,⟨Z1756,Z5316,Z1756,Z1756⟩,⟨Z2411,(R Z5742 u114 114),Z2411,Z2411⟩⟩,⟨⟨Z291,Z3729,Z7221,Z291⟩,⟨Z961,(R Z4820 u114 114),Z961,Z961⟩,⟨Z1931,Z5400,Z1931,Z1931⟩,⟨Z2626,Z5958,Z2626,Z2626⟩⟩,⟨⟨Z460,Z4018,Z7562,Z460⟩,⟨(R u57 Z1242 57),Z4945,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),(R Z5498 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2850,Z6430,Z2850,Z2850⟩⟩,⟨⟨Z579,(R Z4346 u114 114),Z579,Z579⟩,⟨(R Z1473 u61 61),(R Z5223 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2246,(R Z5630 u124 124),Z2246,Z2246⟩,⟨(R Z3069 u124 124),Z6764,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,Z7017,(R u1 Z44 1)⟩,⟨Z804,Z4726,Z804,Z804⟩,⟨Z1805,Z5342,Z1805,Z1805⟩,⟨Z2441,(R Z5778 u114 114),Z2441,Z2441⟩⟩,⟨⟨(R u7 Z316 7),Z3775,Z7270,(R u7 Z316 7)⟩,⟨(R u117 Z1056 117),(R Z4844 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1981 7),Z5424,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2652,Z6030,Z2652,Z2652⟩⟩,⟨⟨Z484,(R Z4098 u114 114),Z7627,Z484⟩,⟨(R (R Z1313 u30 30) u58 58),Z4988,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2160 u58 58),(R Z5536 u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2868,Z6614,Z2868,Z2868⟩⟩,⟨⟨Z621,Z4427,Z621,Z621⟩,⟨Z1574,(R Z5247 u100 100),Z1574,Z1574⟩,⟨Z2262,(R Z5656 u100 100),Z2262,Z2262⟩,⟨(R (R Z3258 u125 125) u128 128),Z6810,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3618,Z7073,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z847 65),(R Z4772 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R Z5360 u100 100),Z1828,Z1828⟩,⟨Z2485,(R Z5809 u124 124),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z361 71),Z3837,Z7366,(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z4870 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5445 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2671,Z6178,Z2671,Z2671⟩⟩,⟨⟨Z519,Z4243,Z7798,Z519⟩,⟨Z1381,(R Z5040 u124 124),Z1381,Z1381⟩,⟨Z2198,(R Z5584 u124 124),Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z6710,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4490 u100 100) u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1603 u79 79),Z5267,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5679 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,Z6859,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3668,Z7179,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),(R Z4793 u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1894 u53 53),Z5381,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2548 121),(R Z5840 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3882,Z7471,(R u65 Z415 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4896 u124 124),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2059,(R Z5471 u124 124),Z2059,Z2059⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6330,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z553,(R Z4291 u114 114),Z7830,Z553⟩,⟨(R u28 Z1404 28),Z5201,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2228,(R Z5606 u124 124),Z2228,Z2228⟩,⟨(R u57 Z3019 57),Z6741,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4586,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5289,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2380 126),(R (R Z5700 u100 100) u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z6881,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3430,Z6887,(R u1 Z7 1)⟩,⟨(R u7 Z719 7),Z4603,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5298 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2390 126),(R Z5711 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z261,Z3696,Z7194,Z261⟩,⟨(R Z938 u20 20),Z4800,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,Z5387,Z1902,Z1902⟩,⟨(R u54 Z2567 54),(R Z5852 u124 124),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u65 Z427 65),Z3935,Z7483,(R u65 Z427 65)⟩,⟨(R u88 (R u84 Z1221 84) 88),(R Z4925 u100 100),(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨Z2076,(R Z5479 u124 124),Z2076,Z2076⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6366,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4307 u124 124),Z7844,(R u28 Z558 28)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5207,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2235,Z5612,Z2235,Z2235⟩,⟨(R u57 Z3030 57),Z6750,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z6923,(R u65 Z32 65)⟩,⟨Z781,(R Z4682 u114 114),Z781,Z781⟩,⟨(R Z1763 u114 114),(R Z5321 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2425,Z5758,Z2425,Z2425⟩⟩,⟨⟨(R Z296 u69 69),Z3741,Z7226,(R Z296 u69 69)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4829,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1952,(R (R Z5406 u114 114) u124 124),Z1952,Z1952⟩,⟨Z2637,Z5978,Z2637,Z2637⟩⟩,⟨⟨Z470,Z4038,Z7601,Z470⟩,⟨(R u121 Z1271 121),Z4953,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z5508 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2855 117),Z6462,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z590,(R Z4362 u124 124),Z590,Z590⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5235 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2251,(R Z5640 u114 114),Z2251,Z2251⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z6785,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,Z7029,(R u65 Z65 65)⟩,⟨(R Z809 u79 79),Z4738,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1816 u100 100),Z5347,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2452 u79 79),Z5793,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u71 Z328 71),Z3789,Z7281,(R u71 Z328 71)⟩,⟨Z1076,Z4852,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5433,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2659,Z6078,Z2659,Z2659⟩⟩,⟨⟨Z489,Z4118,Z7769,Z489⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5000 u100 100) u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2173,Z5550,Z2173,Z2173⟩,⟨(R u54 Z2890 54),Z6638,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z644,(R Z4446 u114 114),Z644,Z644⟩,⟨Z1581,(R (R Z5252 u100 100) u114 114),Z1581,Z1581⟩,⟨Z2275,(R Z5663 u100 100),Z2275,Z2275⟩,⟨Z3317,Z6822,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3642,Z7143,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z856 65),(R Z4778 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,Z5366,Z1833,Z1833⟩,⟨Z2495,(R Z5817 u114 114),Z2495,Z2495⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z3859,Z7381,(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z4878,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2030,(R (R Z5452 u100 100) u124 124),Z2030,Z2030⟩,⟨Z2680,Z6214,Z2680,Z2680⟩⟩,⟨⟨(R Z540 u79 79),Z4254,Z7810,(R Z540 u79 79)⟩,⟨(R Z1388 u92 92),(R Z5049 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2212,(R Z5590 u100 100),Z2212,Z2212⟩,⟨(R u121 Z2953 121),Z6718,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z679,(R Z4510 u100 100),Z679,Z679⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z5274,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2325,(R (R Z5685 u100 100) u124 124),Z2325,Z2325⟩,⟨Z3373,Z6865,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,Z6893,(R u1 Z15 1)⟩,⟨(R u7 Z725 7),Z4619,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,Z5304,Z1723,Z1723⟩,⟨Z2396,(R Z5723 u124 124),Z2396,Z2396⟩⟩,⟨⟨Z269,Z3712,Z7199,Z269⟩,⟨Z943,Z4806,Z943,Z943⟩,⟨(R u117 Z1911 117),(R Z5391 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u54 Z2579 54),(R (R Z5860 u114 114) u124 124),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z436,Z3986,Z7535,Z436⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4932,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2081 u100 100),(R Z5488 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6386,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z564,Z4319,Z564,Z564⟩,⟨Z1447,Z5211,Z1447,Z1447⟩,⟨Z2239,Z5618,Z2239,Z2239⟩,⟨(R u57 Z3034 57),Z6757,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,Z6937,(R u1 Z36 1)⟩,⟨Z796,Z4699,Z796,Z796⟩,⟨Z1773,Z5326,Z1773,Z1773⟩,⟨Z2429,(R Z5768 u114 114),Z2429,Z2429⟩⟩,⟨⟨(R u7 Z304 7),Z3757,Z7260,(R u7 Z304 7)⟩,⟨(R u84 Z1012 84),(R Z4836 u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1963,Z5411,Z1963,Z1963⟩,⟨Z2643,Z6002,Z2643,Z2643⟩⟩,⟨⟨Z477,Z4055,Z7607,Z477⟩,⟨(R u121 Z1279 121),Z4963,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,(R Z5515 u114 114),Z2131,Z2131⟩,⟨Z2859,Z6570,Z2859,Z2859⟩⟩,⟨⟨(R Z597 u92 92),Z4382,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1554,Z5239,Z1554,Z1554⟩,⟨Z2255,Z5646,Z2255,Z2255⟩,⟨(R (R Z3233 u61 61) u64 64),Z6791,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,Z7046,(R u65 Z69 65)⟩,⟨(R u1 Z823 1),(R Z4745 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R Z5352 u100 100),Z1821,Z1821⟩,⟨Z2463,Z5799,Z2463,Z2463⟩⟩,⟨⟨Z334,Z3823,Z7288,Z334⟩,⟨(R u88 Z1105 88),Z4859,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u7 Z1997 7),(R Z5437 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2663,Z6138,Z2663,Z2663⟩⟩,⟨⟨Z493,Z4214,Z7777,Z493⟩,⟨(R u28 Z1346 28),(R Z5019 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2183,Z5569,Z2183,Z2183⟩,⟨(R u88 Z2914 88),Z6674,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R Z650 u69 69),Z4458,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1588,(R Z5257 u100 100),Z1588,Z1588⟩,⟨(R Z2291 u124 124),(R (R Z5670 u100 100) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3323,Z6849,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3649,Z7156,(R Z164 u20 20)⟩,⟨Z882,Z4784,Z882,Z882⟩,⟨Z1837,Z5372,Z1837,Z1837⟩,⟨(R Z2504 u128 128),(R Z5825 u114 114),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z3863,Z7457,(R u88 (R u71 Z370 71) 88)⟩,⟨(R u71 Z1171 71),(R Z4887 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,(R Z5458 u114 114),Z2044,Z2044⟩,⟨(R Z2691 u20 20),Z6266,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R Z545 u79 79),Z4263,Z7820,(R Z545 u79 79)⟩,⟨(R Z1392 u92 92),Z5194,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2217,(R Z5595 u100 100),Z2217,Z2217⟩,⟨(R u121 Z2961 121),Z6727,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z691,Z4558,Z691,Z691⟩,⟨(R u1 Z1663 1),Z5278,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,(R (R Z5691 u100 100) u124 124),Z2336,Z2336⟩,⟨Z3385,Z6869,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z6897,(R u65 Z19 65)⟩,⟨Z770,Z4646,Z770,Z770⟩,⟨Z1729,(R Z5312 u124 124),Z1729,Z1729⟩,⟨Z2404,(R Z5738 u114 114),Z2404,Z2404⟩⟩,⟨⟨Z288,Z3718,Z7210,Z288⟩,⟨(R u84 Z950 84),Z4812,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,Z5396,Z1925,Z1925⟩,⟨Z2619,(R Z5868 u124 124),Z2619,Z2619⟩⟩,⟨⟨Z456,(R Z4002 u100 100),Z7547,Z456⟩,⟨(R u88 Z1232 88),(R Z4940 u100 100),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u57 Z2089 57),(R Z5494 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2842,Z6414,Z2842,Z2842⟩⟩,⟨⟨Z574,Z4334,Z574,Z574⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5220 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2243,(R Z5623 u124 124),Z2243,Z2243⟩,⟨(R u121 Z3058 121),Z6761,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7007,(R u1 Z40 1)⟩,⟨Z801,Z4707,Z801,Z801⟩,⟨Z1791,(R Z5338 u124 124),Z1791,Z1791⟩,⟨Z2435,(R Z5774 u114 114),Z2435,Z2435⟩⟩,⟨⟨(R u7 Z310 7),Z3762,Z7264,(R u7 Z310 7)⟩,⟨(R Z1046 u53 53),(R Z4840 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1975 u118 118),(R Z5419 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2647,Z6018,Z2647,Z2647⟩⟩,⟨⟨Z481,Z4078,Z7616,Z481⟩,⟨(R u28 Z1290 28),Z4980,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2151,(R Z5529 u100 100),Z2151,Z2151⟩,⟨(R u117 Z2864 117),Z6602,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z615,Z4418,Z615,Z615⟩,⟨Z1566,Z5244,Z1566,Z1566⟩,⟨Z2259,(R Z5653 u100 100),Z2259,Z2259⟩,⟨Z3255,Z6801,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z88,Z3611,Z7059,Z88⟩,⟨(R u65 Z840 65),Z4769,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R Z5356 u100 100),Z1825,Z1825⟩,⟨(R Z2479 u64 64),(R (R Z5805 u114 114) u124 124),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z3830,Z7300,(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z4866 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z5442,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2667,Z6154,Z2667,Z2667⟩⟩,⟨⟨Z515,Z4235,Z7791,Z515⟩,⟨Z1358,Z5031,Z1358,Z1358⟩,⟨Z2188,(R (R Z5575 u114 114) u124 124),Z2188,Z2188⟩,⟨(R u57 Z2940 57),Z6694,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z654,(R Z4474 u100 100),Z654,Z654⟩,⟨Z1597,(R Z5262 u114 114),Z1597,Z1597⟩,⟨Z2295,(R (R Z5674 u100 100) u114 114),Z2295,Z2295⟩,⟨Z3337,Z6856,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3663,Z7168,(R u84 Z181 84)⟩,⟨(R u84 Z891 84),Z4789,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1844,Z5377,Z1844,Z1844⟩,⟨(R u57 Z2509 57),Z5836,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3875,Z7466,(R u1 Z398 1)⟩,⟨(R u88 (R u84 Z1209 84) 88),(R (R Z4892 u114 114) u124 124),(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨Z2053,Z5466,Z2053,Z2053⟩,⟨(R u117 Z2758 117),Z6302,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u28 Z549 28),Z4278,Z7827,(R u28 Z549 28)⟩,⟨(R u28 Z1398 28),Z5198,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2223,Z5601,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6732,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4571,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5283 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2346 u125 125),(R (R (R Z5696 u100 100) u114 114) u124 124),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3410,Z6877,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,Z6910,(R u65 Z25 65)⟩,⟨Z776,(R Z4666 u124 124),Z776,Z776⟩,⟨(R (R Z1759 u100 100) u114 114),Z5317,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2413,(R Z5750 u124 124),Z2413,Z2413⟩⟩,⟨⟨Z292,Z3733,Z7222,Z292⟩,⟨Z969,Z4825,Z969,Z969⟩,⟨(R u54 Z1936 54),(R Z5401 u124 124),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2629,Z5962,Z2629,Z2629⟩⟩,⟨⟨Z461,Z4022,Z7597,Z461⟩,⟨(R u57 Z1248 57),(R Z4946 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z5500,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2851 u53 53),Z6434,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z581,(R Z4347 u114 114),Z581,Z581⟩,⟨Z1484,(R Z5229 u114 114),Z1484,Z1484⟩,⟨Z2247,(R Z5632 u114 114),Z2247,Z2247⟩,⟨(R u28 Z3080 28),Z6774,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3581,Z7018,(R u1 Z45 1)⟩,⟨(R Z805 u79 79),(R Z4730 u124 124),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1808,Z5343,Z1808,Z1808⟩,⟨Z2444,(R Z5781 u124 124),Z2444,Z2444⟩⟩,⟨⟨(R u7 Z317 7),Z3776,Z7273,(R u7 Z317 7)⟩,⟨(R u117 Z1058 117),(R Z4846 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1984 7),(R Z5425 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2655,Z6038,Z2655,Z2655⟩⟩,⟨⟨Z485,Z4102,Z7628,Z485⟩,⟨Z1322,(R Z4989 u124 124),Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),Z5539,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2869,Z6618,Z2869,Z2869⟩⟩,⟨⟨Z625,Z4430,Z625,Z625⟩,⟨Z1576,(R Z5248 u100 100),Z1576,Z1576⟩,⟨Z2264,(R (R Z5657 u100 100) u114 114),Z2264,Z2264⟩,⟨(R (R Z3259 u125 125) u128 128),Z6811,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3619,Z7074,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z849 65),Z4774,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R (R Z5361 u100 100) u124 124),Z1829,Z1829⟩,⟨Z2487,Z5810,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z362 71),Z3840,Z7367,(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z4873,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z5446 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2672,Z6182,Z2672,Z2672⟩⟩,⟨⟨Z522,(R Z4246 u124 124),Z7799,Z522⟩,⟨Z1384,(R Z5042 u114 114),Z1384,Z1384⟩,⟨Z2200,(R Z5586 u124 124),Z2200,Z2200⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6713,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4494 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1604 u79 79),Z5268,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5680 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z6860,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3670,Z7181,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z904 84),Z4796,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1895 u53 53),Z5382,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5841 u114 114) u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3883,Z7472,(R u65 Z418 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4901 u124 124),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2064,Z5472,Z2064,Z2064⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6334,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z554 28),Z4294,Z7834,(R u28 Z554 28)⟩,⟨(R u28 Z1406 28),(R Z5202 u114 114),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2230,Z5607,Z2230,Z2230⟩,⟨(R u57 Z3020 57),Z6744,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4590,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5290 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2382 126),(R (R Z5705 u100 100) u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,Z6883,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41838 ok41838)
