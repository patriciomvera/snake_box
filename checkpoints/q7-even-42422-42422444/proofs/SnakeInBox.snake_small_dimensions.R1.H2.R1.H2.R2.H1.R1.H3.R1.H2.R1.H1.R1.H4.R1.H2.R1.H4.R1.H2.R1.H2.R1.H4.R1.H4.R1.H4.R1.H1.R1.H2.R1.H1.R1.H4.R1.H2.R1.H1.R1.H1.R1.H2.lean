import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s17159 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8053850184) (lf 155653) (lf 155653)) (lf 95119165653132) (lf 53332287332425) (lf 83571943997464)) (node (node (lf 10805715081) (lf 119854821326938) (lf 10805715081) (lf 10805715081)) (lf 8120623129) (lf 1053967672365564066) (lf 8412697165899917639704)) (node (node (lf 102814874558611) (lf 936839987327189014) (lf 102814874558611) (lf 102814874558611)) (lf 56630687899719) (lf 1859763) (lf 11543314476)) (node (lf 125906229436579) (lf 14966989007) (lf 3522875) (lf 8634103146174271488052))) (node (node (node (lf 1122439) (lf 119860458373196) (lf 1122439) (lf 1122439)) (lf 11879702701) (lf 1794139) (lf 1106022)) (node (node (lf 29139004497941) (lf 983142) (lf 29139004497941) (lf 29139004497941)) (lf 104466155389082) (lf 8121016361) (lf 98966515908636)) (node (node (lf 88521223397525) (lf 8191147092427720228900) (lf 88521223397525) (lf 88521223397525)) (lf 48933166964745) (lf 7986667575) (lf 11543511084)) (node (lf 819750800968704134) (lf 14027423888) (lf 3408215) (lf 918834385984782390))) (node (node (node (lf 80999653353768227677749252) (lf 981901273845153876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12282388643) (lf 6510321749) (lf 756688308335345688)) (node (node (lf 954862087250813074) (lf 7305658325498614562824) (lf 954862087250813074) (lf 954862087250813074)) (lf 105015911309487) (lf 130857656139978) (lf 100066832859176)) (node (lf 12819112095) (lf 113813212455107) (lf 3178761) (lf 837768494790950964)) (node (lf 792726454291169416) (lf 46734814781461) (lf 3424613) (lf 12214599734))) (node (node (node (lf 1433735) (lf 14362083414) (lf 1433735) (lf 1433735)) (lf 1499191) (lf 122610177917086) (lf 819738703118647320)) (node (node (lf 5972959257) (lf 8191291194421656813580) (lf 5972959257) (lf 5972959257)) (lf 15235375299) (lf 16040935630) (lf 8412526040109193527340)) (node (lf 11476967587) (lf 100344827939109294114947084) (lf 3490077) (lf 954862085102796852)) (node (lf 1053937981860438178) (lf 135804250415303) (lf 3449251) (lf 13690830920)))) (node (node (node (node (lf 1204359) (lf 835656) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 48933972287513) (lf 94567060668460)) (node (node (lf 14027071633) (lf 15301640288) (lf 14027071633) (lf 14027071633)) (lf 8120508441) (lf 107598678076771388835266596) (lf 83570937561112)) (node (node (lf 120407194820755) (lf 936857579513495574) (lf 120407194820755) (lf 120407194820755)) (lf 113263053914246) (lf 958565) (lf 112161729380396)) (node (lf 125906229502117) (lf 16040714443) (lf 3260743) (lf 98964100399156))) (node (node (node (lf 79791760533807327459983364) (lf 112158239883340) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686289) (lf 12765570287955625000986) (lf 1106040)) (node (node (lf 86321931657363) (lf 666607513118081032) (lf 86321931657363) (lf 86321931657363)) (lf 4094124061) (lf 6778593321) (lf 116558702215196)) (node (node (lf 87971467575436) (lf 8191327237512327004198) (lf 87971467575436) (lf 87971467575436)) (lf 44535120437257) (lf 991321) (lf 11543560236)) (node (lf 26940786663433) (lf 6107619411) (lf 3391835) (lf 954863183003811894))) (node (node (node (lf 112711552868493) (lf 116556286394452) (lf 112711552868493) (lf 112711552868493)) (lf 6863008549520194945170) (lf 6241820701) (lf 6715425574329711493144)) (node (node (lf 84022336846697872777953286) (lf 8781397851398063046664) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1564833) (lf 7315742821) (lf 11274879016)) (node (lf 14966841503) (lf 129206375243971) (lf 3244301) (lf 98962489540660)) (node (lf 96768365985928) (lf 102762974726246480931749908) (lf 3391851) (lf 12214648886))) (node (node (node (lf 1695919) (lf 1053959967663243350) (lf 1695919) (lf 1695919)) (lf 3691307031) (lf 12986944728738600452128) (lf 83569326751768)) (node (node (lf 119307280490633) (lf 972858889278242836) (lf 119307280490633) (lf 119307280490633)) (lf 55530505183301) (lf 958563) (lf 7527091331768779194412)) (node (lf 12013854883) (lf 114912724082829) (lf 3457325) (lf 8634040095779488186420)) (node (lf 24741897609229) (lf 1108007568621101254) (lf 3391869) (lf 116554675683400)))) (node (node (node (node (lf 1597587) (lf 983112) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 66526963769369) (lf 13690830855)) (node (node (lf 10403094675) (lf 15704342624) (lf 10403094675) (lf 10403094675)) (lf 11584834534455804051498) (lf 125909249589412) (lf 10201382936)) (node (node (lf 981871590655615122) (lf 1071975465952673814) (lf 981871590655615122) (lf 981871590655615122)) (lf 44535120453701) (lf 991351) (lf 954857687056285740)) (node (lf 1026919682631073957) (lf 1712209) (lf 3342673) (lf 918834384642572342))) (node (node (node (lf 92368641532038) (lf 128656551526476) (lf 92368641532038) (lf 92368641532038)) (lf 3691421747) (lf 122060489244874) (lf 702645112806801432)) (node (node (lf 117108525670547) (lf 972852292208476168) (lf 117108525670547) (lf 117108525670547)) (lf 1564735) (lf 59930565173323) (lf 10469818396)) (node (node (lf 2214846487) (lf 7674737355146901635140) (lf 2214846487) (lf 2214846487)) (lf 5973352521) (lf 761917) (lf 11543707692)) (node (lf 2751766537) (lf 14295916739) (lf 3539291) (lf 8412679167994082541622))) (node (node (node (lf 112161729937549) (lf 14227914836) (lf 112161729937549) (lf 112161729937549)) (lf 4094074901) (lf 6510338139) (lf 8412526029114077249560)) (node (node (lf 1677910037) (lf 7305793433487435923464) (lf 1677910037) (lf 1677910037)) (lf 13356277955) (lf 7315693613) (lf 119858042454056)) (node (lf 10805829789) (lf 129207314768067) (lf 3162391) (lf 8633995059783214399540)) (node (lf 129204361732267) (lf 118761551708308) (lf 3195245) (lf 12482838586))) (node (node (node (lf 3288473613) (lf 1053959968602800214) (lf 3288473613) (lf 3288473613)) (lf 135252682399922) (lf 7181492323) (lf 954846690329395224)) (node (node (lf 118757524668552) (lf 7969930269934786052116) (lf 118757524668552) (lf 118757524668552)) (lf 117111747289283) (lf 974899) (lf 8412535047308448284716)) (node (lf 8338730055520019054755) (lf 114362968260748) (lf 3391797) (lf 8412697181293080428596)) (node (lf 90673421238057828838834188) (lf 48934106603593) (lf 3506557) (lf 117654187327560)))) (node (node (node (node (lf 1409392645) (lf 116561923440716) (lf 1409392645) (lf 1409392645)) (lf 16040452263) (lf 119311374647448) (lf 119855828107354)) (node (node (lf 14161240211) (lf 128658162139236) (lf 14161240211) (lf 14161240211)) (lf 105015911211163) (lf 61029808136231) (lf 756690504137375772)) (node (node (lf 18143888236557) (lf 8191210137324945391642) (lf 18143888236557) (lf 18143888236557)) (lf 48933703852103) (lf 974935) (lf 8634058105779951190060)) (node (lf 100617059360931) (lf 53331750363153) (lf 3473749) (lf 1053942375476953142))) (node (node (node (lf 352267) (lf 8412679184486756958292) (lf 352267) (lf 352267)) (lf 12550840499) (lf 6510321755) (lf 7822176175558769311768)) (node (node (lf 117110136316053) (lf 8191075019440519381000) (lf 117110136316053) (lf 117110136316053)) (lf 12819325103) (lf 13355938164705535475754) (lf 6715425583125804515368)) (node (node (lf 6375596059) (lf 8191327255104513048646) (lf 6375596059) (lf 6375596059)) (lf 1663051) (lf 210014640521278) (lf 100067638165556)) (node (lf 97318121824421) (lf 14430134419) (lf 3440993) (lf 8634058111277509328950))) (node (node (node (lf 1302673) (lf 8412697199984778100822) (lf 1302673) (lf 1302673)) (lf 12148162724) (lf 122610245099679) (lf 7822239225953552613400)) (node (node (lf 2214797333) (lf 7969885227341442498568) (lf 2214797333) (lf 2214797333)) (lf 13624729795) (lf 7449960551) (lf 11275124776)) (node (lf 10805813393) (lf 1053962173263995074) (lf 3244315) (lf 954862083492184116)) (node (lf 102816082649251) (lf 103367511432038939215151174) (lf 3391859) (lf 954865383637680186))) (node (node (node (lf 9731940489) (lf 119854821277786) (lf 9731940489) (lf 9731940489)) (lf 3691421721) (lf 15369789635) (lf 8043744270026546003992)) (node (node (lf 50031738724379) (lf 855768595756695574) (lf 50031738724379) (lf 50031738724379)) (lf 116561924366530) (lf 2023651) (lf 837764093523214380)) (node (lf 99517145063587) (lf 7449747535) (lf 3227961) (lf 1026919677798645812)) (node (lf 95119232770189) (lf 53332287348761) (lf 3408255) (lf 119853210615880))))) (node (node (node (node (node (lf 286725) (lf 125351171489864) (lf 286725) (lf 286725)) (lf 96768634421388) (lf 66526963769429) (lf 1053925882802143239)) (node (node (lf 11879456905) (lf 128657491050586) (lf 11879456905) (lf 11879456905)) (lf 3557105689) (lf 1876069) (lf 119856968712216)) (node (node (lf 120407060603027) (lf 972868784883023894) (lf 120407060603027) (lf 120407060603027)) (lf 98531217785703672605851654) (lf 1728691) (lf 94566053642284)) (node (lf 99517413531813) (lf 16040730831) (lf 3162431) (lf 125356405981236))) (node (node (node (lf 1368199) (lf 981896877006602316) (lf 1368199) (lf 1368199)) (lf 11879702697) (lf 51133398212635) (lf 15704580202)) (node (node (lf 46731190542357) (lf 15704457322) (lf 46731190542357) (lf 46731190542357)) (lf 102816283967642) (lf 6912811049) (lf 810733702887145500)) (node (node (lf 88521223397517) (lf 7969786164642314584102) (lf 88521223397517) (lf 88521223397517)) (lf 4899528713) (lf 16577650871) (lf 94566053838892)) (node (lf 819750800901554310) (lf 1728595) (lf 3424599) (lf 8633995060882726027318))) (node (node (node (lf 81000833945388945089052676) (lf 8634058127770183745620) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12282388627) (lf 6510321741) (lf 6715389545532692463640)) (node (node (lf 954862087519248530) (lf 7453232278088559411208) (lf 954862087519248530) (lf 954862087519248530)) (lf 860289795624386718) (lf 130857656139946) (lf 918826688061177896)) (node (lf 14966595743) (lf 120410416455883) (lf 3260681) (lf 954862082686779444)) (node (lf 96768366002340) (lf 51132995510293) (lf 3457381) (lf 100063611977782))) (node (node (node (lf 1695879) (lf 117655798022230) (lf 1695879) (lf 1695879)) (lf 3691405335) (lf 122609909481630) (lf 918817891968155672)) (node (node (lf 5972893705) (lf 8191327223218675843084) (lf 5972893705) (lf 5972893705)) (lf 8338874188302428700867) (lf 16040935598) (lf 8633886968994110799916)) (node (lf 12013838499) (lf 100344827939107644646129676) (lf 3178785) (lf 8043744285419708792884)) (node (lf 1053944578930204834) (lf 999917878962176198) (lf 3187075) (lf 112158239719496)))) (node (node (node (node (lf 1335431) (lf 8053899336) (lf 1335431) (lf 1335431)) (lf 11879702699) (lf 66526426865689) (lf 954863185621057590)) (node (node (lf 14027202705) (lf 125352379449440) (lf 14027202705) (lf 14027202705)) (lf 1405189058061565976) (lf 125909316706469) (lf 8634103130781108699160)) (node (node (lf 120409073901723) (lf 999913472794427414) (lf 120409073901723) (lf 120409073901723)) (lf 117661100425350) (lf 958549) (lf 918828890037256236)) (node (lf 810742502202319010) (lf 14966972615) (lf 3391821) (lf 128654940913716))) (node (node (node (lf 92919001391241) (lf 1026932873280389196) (lf 92919001391241) (lf 92919001391241)) (lf 11879653521) (lf 12765570287955624935450) (lf 983051)) (node (node (lf 99516071190675) (lf 5903624711100845686792) (lf 99516071190675) (lf 99516071190675)) (lf 4094074925) (lf 8120770601) (lf 954848890963263516)) (node (node (lf 86321998758028) (lf 8781623047872106397734) (lf 86321998758028) (lf 86321998758028)) (lf 5973286981) (lf 958573) (lf 94566053888044)) (node (lf 2751782921) (lf 5839151123) (lf 3440987) (lf 8412670160794827784246))) (node (node (node (lf 112711552966797) (lf 8634103163766457532500) (lf 112711552966797) (lf 112711552966797)) (lf 1482805) (lf 6241755165) (lf 810731500642664472)) (node (node (lf 84023517438318590189256710) (lf 7969759126551875895304) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1450145) (lf 7315742797) (lf 92367030386728)) (node (lf 1318945) (lf 129207314784459) (lf 3162383) (lf 12080185396)) (node (lf 1400875) (lf 102762974726248130400518164) (lf 3441003) (lf 128655075131446))) (node (node (node (lf 927837191354318982) (lf 14362132566) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015642841255) (lf 12986944727638820388896) (lf 1053925882802536472)) (node (node (lf 119307817394313) (lf 1071938082556788756) (lf 119307817394313) (lf 119307817394313)) (lf 55531042054213) (lf 958547) (lf 7822239236948668891180)) (node (lf 15235080355) (lf 112713566560397) (lf 3522861) (lf 117659824472116)) (node (lf 59926403915789) (lf 1108007568553951430) (lf 3416479) (lf 14227767368)))) (node (node (node (node (lf 1597603) (lf 8043735291414593568844) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 66526426767385) (lf 14630469639)) (node (node (lf 12013707411) (lf 128650914381920) (lf 12013707411) (lf 12013707411)) (lf 11584834534455804051482) (lf 125909249589412) (lf 128653061865496)) (node (node (lf 981886983952629915) (lf 8191075029336124031002) (lf 981886983952629915) (lf 981886983952629915)) (lf 48933166964805) (lf 8121147479) (lf 8412679162496524402732)) (node (lf 88858040197222780681601030) (lf 53331750412361) (lf 3375445) (lf 981884780365283382))) (node (node (node (lf 92369178402950) (lf 1053954471044661324) (lf 92369178402950) (lf 92369178402950)) (lf 3959857203) (lf 122060489244826) (lf 6641584554839210524696)) (node (node (lf 117110136283283) (lf 999873890375352328) (lf 117110136283283) (lf 117110136283283)) (lf 4228341815) (lf 61030076801099) (lf 128653330300956)) (node (node (lf 4228128799) (lf 7969885260326791331908) (lf 4228128799) (lf 4228128799)) (lf 48933703852041) (lf 1711431637323710524) (lf 7822239241346715402292)) (node (lf 3288670217) (lf 14295916691) (lf 3318163) (lf 963870383869182006))) (node (node (node (lf 112161730035853) (lf 128657088397396) (lf 112161730035853) (lf 112161730035853)) (lf 3557072917) (lf 6510338135) (lf 98966247473176)) (node (node (lf 2214797335) (lf 7674728314962298044424) (lf 2214797335) (lf 2214797335)) (lf 13624713411) (lf 7315497005) (lf 11275075624)) (node (lf 10805829785) (lf 981897982156300482) (lf 3227927) (lf 112162266251316)) (node (lf 102815948431523) (lf 117112082825364) (lf 3285391) (lf 102262635036730))) (node (node (node (lf 3288473609) (lf 14362280022) (lf 3288473609) (lf 3288473609)) (lf 135252212596902) (lf 7181459523) (lf 8412670144302153367576)) (node (node (lf 118757994471560) (lf 8191291198819703324692) (lf 118757994471560) (lf 118757994471560)) (lf 125907840311491) (lf 811091) (lf 8633895976193365557292)) (node (lf 1351717) (lf 112713499443340) (lf 3424565) (lf 8634058110177997701172)) (node (lf 90673421238059478307602444) (lf 66526426882133) (lf 3539325) (lf 1053959967663112264)))) (node (node (node (node (lf 73735) (lf 954875279242330188) (lf 73735) (lf 73735)) (lf 16040583343) (lf 119311374647448) (lf 8053850119)) (node (node (lf 945853788618653843) (lf 1053967665184194660) (lf 945853788618653843) (lf 945853788618653843)) (lf 102816351084699) (lf 8121016421) (lf 756690507358601244)) (node (node (lf 18143888187405) (lf 8191327230915257237530) (lf 18143888187405) (lf 18143888187405)) (lf 5436416071) (lf 974903) (lf 119858310889516)) (node (lf 6715398561535624495238) (lf 12396576851988690042896) (lf 3490133) (lf 12214403126))) (node (node (node (lf 614411) (lf 117661971955796) (lf 614411) (lf 614411)) (lf 12148170915) (lf 6241869909) (lf 7895963151853741735960)) (node (node (lf 117110136348821) (lf 8191093033839028895752) (lf 117110136348821) (lf 117110136348821)) (lf 12819325087) (lf 13355929156955920744490) (lf 98967321215016)) (node (node (lf 4228112407) (lf 8191291228506517274698) (lf 4228112407) (lf 4228112407)) (lf 50033081294923) (lf 210014103650366) (lf 819754096281436212)) (node (lf 92919941079177) (lf 14698569923) (lf 3490145) (lf 119858981978166))) (node (node (node (lf 1433745) (lf 119861129461846) (lf 1433745) (lf 1433745)) (lf 12148162708) (lf 122610177982670) (lf 8412535036313332006936)) (node (node (lf 1677893641) (lf 7969930263337716285448) (lf 1677893641) (lf 1677893641)) (lf 14161600707) (lf 7449960527) (lf 11275272232)) (node (lf 10805780625) (lf 1053962173398212802) (lf 3277083) (lf 8412670159695316156468)) (node (lf 129205167055019) (lf 103367511432038939215151126) (lf 3424627) (lf 12483084346))) (node (node (node (lf 10805715085) (lf 8634103167064992415834) (lf 10805715085) (lf 10805715085)) (lf 8120623157) (lf 15369789603) (lf 963853889584152600)) (node (node (lf 85231410240267290920763402) (lf 999883785980035094) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 125358017388738) (lf 2023635) (lf 102266124582956)) (node (lf 125905424130211) (lf 7449731143) (lf 3277113) (lf 12080382004)) (node (lf 97318390243469) (lf 66526426882121) (lf 3441023) (lf 14630469704))))) (node (node (node (node (node (lf 286739) (lf 15301640264) (lf 286739) (lf 286739)) (lf 3288719399) (lf 53332287332377) (lf 83571944390680)) (node (node (lf 14026940553) (lf 1053962167626055770) (lf 14026940553) (lf 14026940553)) (lf 8120606761) (lf 6778806341) (lf 981868289704280088)) (node (node (lf 120409073885339) (lf 972881979022753814) (lf 120409073885339) (lf 120409073885339)) (lf 118211393151171) (lf 135255098540210) (lf 7822338316140471222316)) (node (lf 125905692598437) (lf 13893198023) (lf 3350935) (lf 1026919679140855860))) (node (node (node (lf 1630343) (lf 1053954470105055308) (lf 1630343) (lf 1630343)) (lf 11879686313) (lf 50033349713947) (lf 128651921129578)) (node (node (lf 46732801155093) (lf 936825696159399948) (lf 46732801155093) (lf 46732801155093)) (lf 4094124085) (lf 8121000009) (lf 10469572636)) (node (node (lf 86322065875085) (lf 7969849215037097885734) (lf 86322065875085) (lf 86322065875085)) (lf 48933703852101) (lf 16577642678) (lf 8634103141776224976940)) (node (lf 1384489) (lf 5839167571) (lf 3490135) (lf 918834387595395126))) (node (node (node (lf 95118293082253) (lf 981901275053113428) (lf 95118293082253) (lf 95118293082253)) (lf 12550824099) (lf 6510321693) (lf 7822194189957278826520)) (node (node (lf 954862087519273109) (lf 7674593206973476683784) (lf 954862087519273109) (lf 954862087519273109)) (lf 12819243169) (lf 130857655943338) (lf 954855485617012776)) (node (lf 12819095707) (lf 129206509478091) (lf 3293449) (lf 963869282075738164)) (node (lf 92919873962120) (lf 102762974726248130400632900) (lf 3228009) (lf 8634103147273783115830))) (node (node (node (lf 1433759) (lf 8634103164865969160278) (lf 1433759) (lf 1433759)) (lf 4228309031) (lf 12986944728738600517712) (lf 954846689523990552)) (node (node (lf 88520954912905) (lf 8781623033578455236620) (lf 88520954912905) (lf 88520954912905)) (lf 1613893) (lf 131407344681134) (lf 98967589650476)) (node (lf 15235063971) (lf 100344827939109294114897932) (lf 3326241) (lf 963869282746941492)) (node (lf 1053944579064422562) (lf 1108007568621101266) (lf 3219847) (lf 963886874261880904)))) (node (node (node (node (lf 1597575) (lf 15704342600) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 66526963769417) (lf 100064618807350)) (node (node (lf 1543675923) (lf 835680) (lf 1543675923) (lf 1543675923)) (lf 1405189058061467672) (lf 15369781444) (lf 125354526933016)) (node (node (lf 120409073868947) (lf 1071971067906097174) (lf 120409073868947) (lf 120409073868947)) (lf 117661570228358) (lf 958517) (lf 8412670155297269645356)) (node (lf 1026915284316102818) (lf 16040714439) (lf 3457357) (lf 1053941276905127988))) (node (node (node (lf 756688309946753158) (lf 13691043916) (lf 756688309946753158) (lf 756688309946753158)) (lf 797232803100295312) (lf 12765561280206010400794) (lf 702645109585575960)) (node (node (lf 117108257235091) (lf 7969660047360073564168) (lf 117108257235091) (lf 117108257235091)) (lf 4094074909) (lf 1621361843396739112) (lf 8634058096983858167836)) (node (node (lf 87971467526284) (lf 8191327243009885143088) (lf 87971467526284) (lf 87971467526284)) (lf 48933166948361) (lf 893021) (lf 128654404042796)) (node (lf 335911) (lf 14430150867) (lf 3473755) (lf 8634031089679745056822))) (node (node (node (lf 94568470151309) (lf 125358553464916) (lf 94568470151309) (lf 94568470151309)) (lf 4094074931) (lf 1826911) (lf 7896017195049270280216)) (node (node (lf 1253401) (lf 7969786148149640167432) (lf 1253401) (lf 1253401)) (lf 12752126112) (lf 7315742765) (lf 116559507521576)) (node (lf 53328528777241) (lf 120410416439491) (lf 3244303) (lf 98964100153396)) (node (lf 58827831877675) (lf 119311307415701) (lf 3457387) (lf 1053942376416755766))) (node (node (node (lf 1140957193) (lf 117655798071382) (lf 1140957193) (lf 1140957193)) (lf 104465887019174) (lf 1859683) (lf 10201137176)) (node (node (lf 87971199090824) (lf 7969714097152671875092) (lf 87971199090824) (lf 87971199090824)) (lf 55531042086981) (lf 974947) (lf 8043600165833586163756)) (node (lf 12013887651) (lf 114912724033677) (lf 3309873) (lf 963869284357554228)) (node (lf 90673421238059478307651620) (lf 1777753) (lf 3441021) (lf 116556286296136)))) (node (node (node (node (lf 106663500726406) (lf 954875277631717452) (lf 106663500726406) (lf 106663500726406)) (lf 16040452267) (lf 119311441764505) (lf 14630838362)) (node (node (lf 14161191059) (lf 983136) (lf 14161191059) (lf 14161191059)) (lf 11584825526706189451290) (lf 15369535652) (lf 1053925883742339096)) (node (node (lf 981886983952621714) (lf 7674593216869081333786) (lf 981886983952621714) (lf 981886983952621714)) (lf 4899528773) (lf 8121147447) (lf 8634040091381441675308)) (node (lf 100616656707747) (lf 53331750395977) (lf 3391829) (lf 100062001168438))) (node (node (node (lf 106507) (lf 13691191372) (lf 106507) (lf 106507)) (lf 3959873587) (lf 122060489179290) (lf 6715371531134182948888)) (node (node (lf 99516339658901) (lf 7674539163777948139528) (lf 99516339658901) (lf 99516339658901)) (lf 11732412989545260630046) (lf 61030076604459) (lf 10469965852)) (node (node (lf 2080595991) (lf 7969930296323065118788) (lf 2080595991) (lf 2080595991)) (lf 5436416009) (lf 210014640652382) (lf 7896026217641687826484)) (node (lf 401449) (lf 14698602707) (lf 3375457) (lf 981884780768084022))) (node (node (node (lf 81605370723245044590002182) (lf 1053958869091172436) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 93091568025196665124454420) (lf 6376087639) (lf 810731503863889944)) (node (node (lf 1677910025) (lf 7969876220142187741192) (lf 1677910025) (lf 1677910025)) (lf 14161584323) (lf 13429720636300764741676) (lf 92367030583336)) (node (lf 88521223381137) (lf 1053955576194228418) (lf 3277079) (lf 918833288083767348)) (node (lf 129204227498147) (lf 118761551593620) (lf 3482023) (lf 918836586618650682))) (node (node (node (lf 5436088337) (lf 1053962166686449754) (lf 5436088337) (lf 5436088337)) (lf 135252682399910) (lf 7181459491) (lf 116558433779736)) (node (node (lf 972865490711117960) (lf 8191327227616722354196) (lf 972865490711117960) (lf 972865490711117960)) (lf 125908377182403) (lf 679987) (lf 100067101294636)) (node (lf 55528894341157) (lf 114362968211596) (lf 3522869) (lf 119858847760436)) (node (lf 97318390292645) (lf 53332287348809) (lf 3359103) (lf 14362001480)))) (node (node (node (node (lf 188423) (lf 981896875395989580) (lf 188423) (lf 188423)) (lf 1450033) (lf 14564376728) (lf 9060679776)) (node (node (lf 1220629) (lf 15301804132) (lf 1220629) (lf 1220629)) (lf 104466155454634) (lf 6913040457) (lf 8633850931400998748188)) (node (node (lf 85837127663781805736280084) (lf 8191291205416773091360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 44535120453641) (lf 7986798679) (lf 981879284820557868)) (node (lf 783718705347707014) (lf 14027440332) (lf 3539285) (lf 100063611781174))) (node (node (node (lf 1155085) (lf 963886876543598676) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 6241869901) (lf 756688306724732952)) (node (node (lf 810733705035423890) (lf 6272640657369000624136) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819292335) (lf 131407411765419) (lf 819747495990444072)) (node (node (lf 6375596055) (lf 8191327260602071187536) (lf 6375596055) (lf 6375596055)) (lf 58829979623499) (lf 3260675) (lf 837768491569725492)) (node (lf 97318121824393) (lf 14698569875) (lf 3514795) (lf 981884782378696758))) (node (node (node (lf 1695889) (lf 981902374564741206) (lf 1695889) (lf 1695889)) (lf 99517749035156) (lf 1004422578034032798) (lf 8633895965198249279512)) (node (node (lf 5972893717) (lf 8781623031379431981064) (lf 5972893717) (lf 5972893717)) (lf 15235342531) (lf 7449960495) (lf 810742495758942252)) (node (lf 725166411895472272) (lf 1679437) (lf 3375389) (lf 8634031088580233429044)) (node (lf 129205167022243) (lf 119311441748167) (lf 3506547) (lf 12483231802))) (node (node (node (lf 11879456909) (lf 125358956118106) (lf 11879456909) (lf 11879456909)) (lf 3691323417) (lf 15772442819) (lf 963853891194765336)) (node (node (lf 102815008792731) (lf 972865486348091414) (lf 102815008792731) (lf 102815008792731)) (lf 125358554259650) (lf 2023603) (lf 837764096744439852)) (node (lf 99517413499043) (lf 14027448523) (lf 3359035) (lf 98964100350004)) (node (lf 96768634470564) (lf 48934106505241) (lf 3506559) (lf 119854821228616))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 125352379449416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4228259887) (lf 66526426865737) (lf 1053936879865249836)) (node (node (lf 11879587985) (lf 14630715482) (lf 11879587985) (lf 11879587985)) (lf 8120606745) (lf 59930162520133) (lf 10201333784)) (node (node (lf 102815008776339) (lf 999903577189629974) (lf 102815008776339) (lf 102815008776339)) (lf 963883583311200390) (lf 991349) (lf 918828888426643500)) (node (lf 125906229469349) (lf 14966972619) (lf 3547567) (lf 12080431156))) (node (node (node (lf 79790579942186610048679940) (lf 13690994764) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318390276241) (lf 12765570287955625001034) (lf 983047)) (node (node (lf 46732801187861) (lf 1071971068376105040) (lf 46732801187861) (lf 46732801187861)) (lf 4094124077) (lf 8120999977) (lf 8633995046589074866204)) (node (node (lf 87971467575444) (lf 7969930279830390702118) (lf 87971467575444) (lf 87971467575444)) (lf 5436416069) (lf 991351) (lf 125355869110316)) (node (lf 3288670247) (lf 6107603027) (lf 3359067) (lf 8043735279319965663286))) (node (node (node (lf 112710479126669) (lf 14227865684) (lf 112710479126669) (lf 112710479126669)) (lf 12550824083) (lf 6241820749) (lf 774702706844860440)) (node (node (lf 47832447000599) (lf 7969741112153366380552) (lf 47832447000599) (lf 47832447000599)) (lf 1564849) (lf 129207784521898) (lf 92365822427176)) (node (lf 14966579355) (lf 120410282221763) (lf 3178765) (lf 981883680853655604)) (node (lf 96768366002312) (lf 102762974726248130400632852) (lf 3359083) (lf 125356540198966))) (node (node (node (lf 1695903) (lf 1026938370838528086) (lf 1695903) (lf 1695903)) (lf 4228309015) (lf 12986944728738600517664) (lf 963853888912949272)) (node (node (lf 119307817394325) (lf 720657306387398676) (lf 119307817394325) (lf 119307817394325)) (lf 46734412161093) (lf 16040706222) (lf 810742498980167724)) (node (lf 11476983971) (lf 114912724082885) (lf 3309863) (lf 8412679166894570913844)) (node (lf 1417261) (lf 1108004270019068102) (lf 3375485) (lf 981901273039798344)))) (node (node (node (node (lf 1335443) (lf 128650914381896) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 53332287234073) (lf 1105992)) (node (node (lf 1812127763) (lf 8053899360) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 15369781412) (lf 1026904285978066968)) (node (node (lf 837756402579759250) (lf 999917870841004054) (lf 837756402579759250) (lf 837756402579759250)) (lf 963883583311200390) (lf 2023543) (lf 8634031084182186917932)) (node (lf 1026919682362613922) (lf 16040845519) (lf 3490125) (lf 12080578612))) (node (node (node (lf 83572548509830) (lf 112158239932492) (lf 83572548509830) (lf 83572548509830)) (lf 1466419) (lf 122610245001371) (lf 85772107743256)) (node (node (lf 99516339626131) (lf 720650709317632008) (lf 99516339626131) (lf 99516339626131)) (lf 4094009373) (lf 1925227) (lf 1026906485001322524)) (node (node (lf 2214846491) (lf 8191327250706466537534) (lf 2214846491) (lf 2214846491)) (lf 4899512329) (lf 892989) (lf 1053936878858616876)) (node (lf 3288670245) (lf 14698586323) (lf 3490139) (lf 116560447045686))) (node (node (node (lf 112160656195725) (lf 1026937271326900308) (lf 112160656195725) (lf 112160656195725)) (lf 3557187605) (lf 53332690034775) (lf 810731502253277208)) (node (node (lf 18143619768341) (lf 8191147077034557440008) (lf 18143619768341) (lf 18143619768341)) (lf 4765294659) (lf 7315693645) (lf 963862687287787560)) (node (lf 10625473221738958618640) (lf 129207314800843) (lf 3293455) (lf 8043699249423435006004)) (node (lf 102816082665643) (lf 118761551708356) (lf 3506539) (lf 12214796342))) (node (node (node (lf 2214731789) (lf 128657222615126) (lf 2214731789) (lf 2214731789)) (lf 1107989974220161190) (lf 7181475939) (lf 83570937364504)) (node (node (lf 118757994471572) (lf 8781397857995132813332) (lf 118757994471572) (lf 118757994471572)) (lf 55531042021381) (lf 974931) (lf 819749696624312364)) (node (lf 15235113123) (lf 114362968260804) (lf 3375413) (lf 981883681256456244)) (node (lf 90673421238059478307651596) (lf 53332287348821) (lf 3473789) (lf 981902372551442504)))) (node (node (node (node (lf 872488965) (lf 8634031101774372962380) (lf 872488965) (lf 872488965)) (lf 12819226791) (lf 14564376788) (lf 14630469643)) (node (node (lf 12013756563) (lf 15301656676) (lf 12013756563) (lf 12013756563)) (lf 105015911276699) (lf 7449927751) (lf 10201530392)) (node (node (lf 1286173) (lf 7674638252865355120666) (lf 1286173) (lf 1286173)) (lf 40136939708425) (lf 974951) (lf 963864886311043116)) (node (lf 100617059377319) (lf 53331750395921) (lf 3424597) (lf 100062403821622))) (node (node (node (lf 221195) (lf 963886874932985940) (lf 221195) (lf 221195)) (lf 12282405043) (lf 120410617757850) (lf 756688305114120216)) (node (node (lf 117108525703317) (lf 7969714090555602108424) (lf 117108525703317) (lf 117108525703317)) (lf 12819325111) (lf 13355938164705535475786) (lf 774711499716657192)) (node (node (lf 4228112411) (lf 7969930297422576746566) (lf 4228112411) (lf 4228112411)) (lf 5973286921) (lf 210014640652350) (lf 8412535051706494795828)) (node (lf 335881) (lf 14430134467) (lf 3408225) (lf 8412697182392592056374))) (node (node (node (lf 1187975) (lf 14228062292) (lf 1187975) (lf 1187975)) (lf 99517816152213) (lf 122610245099727) (lf 819738699897421848)) (node (node (lf 5972893719) (lf 7674737322161552801800) (lf 5972893719) (lf 5972893719)) (lf 15235326147) (lf 1957999) (lf 125355600674856)) (node (lf 10805813401) (lf 1053962173398221003) (lf 3293463) (lf 7896161325630509187124)) (node (lf 129205167038635) (lf 1761367) (lf 3359091) (lf 116560715481146))) (node (node (node (lf 5436219409) (lf 14630518874) (lf 5436219409) (lf 5436219409)) (lf 3691421737) (lf 15772459235) (lf 954846691940007960)) (node (node (lf 1269787) (lf 8781623037976501747732) (lf 1269787) (lf 1269787)) (lf 125908377247941) (lf 13651122103079349665842) (lf 819749698234925100)) (node (lf 95119098552483) (lf 5436465223) (lf 3211577) (lf 981883682867068980)) (node (lf 97318390292621) (lf 66526963769431) (lf 3383707) (lf 117655797940296)))) (node (node (node (node (lf 581639) (lf 8634058123372137234508) (lf 581639) (lf 581639)) (lf 1369121227842846736) (lf 14564360344) (lf 8053850123)) (node (node (lf 46732801122323) (lf 15704342630) (lf 46732801122323) (lf 46732801122323)) (lf 104466155454618) (lf 8121016393) (lf 94568469331996)) (node (node (lf 85837127663780156267462668) (lf 8191327234213792120864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 5973286983) (lf 7986798647) (lf 1053936877919010860)) (node (lf 819747502366670982) (lf 14027440272) (lf 3359063) (lf 7822338321638029361206))) (node (node (node (lf 42334217805837) (lf 981901273442500692) (lf 42334217805837) (lf 42334217805837)) (lf 12550856883) (lf 6241869853) (lf 92369177608216)) (node (node (lf 954848893111279762) (lf 6494001586253917896712) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819292319) (lf 129207851638955) (lf 8633895973994342301736)) (node (lf 6375858207) (lf 58829979639883) (lf 3318163) (lf 102266661453876)) (node (lf 97318121808009) (lf 8043744303020015894674) (lf 3375461) (lf 1026920777310273590))) (node (node (node (lf 1302663) (lf 1026938369496318038) (lf 1302663) (lf 1302663)) (lf 12148048020) (lf 122610177982622) (lf 100065759117336)) (node (node (lf 2214797321) (lf 6272586616372495335436) (lf 2214797321) (lf 2214797321)) (lf 14161633475) (lf 7449927727) (lf 7527082324569524437036)) (node (lf 11208532131) (lf 100344827939109294114947140) (lf 3440925) (lf 116560312827956)) (node (lf 837765199746654370) (lf 135804653084887) (lf 3252619) (lf 963882476215304264))) (node (node (node (lf 14026940557) (lf 14630568026) (lf 14026940557) (lf 14026940557)) (lf 8120623145) (lf 15772442787) (lf 981868288093667352)) (node (node (lf 120407194837147) (lf 999887084514967574) (lf 120407194837147) (lf 120407194837147)) (lf 125358554316997) (lf 1859795) (lf 1053936877918814252)) (node (lf 125905692565667) (lf 14027448519) (lf 3391803) (lf 1026919677932896308)) (node (lf 96768634470540) (lf 66526426882073) (lf 819738704125280280) (lf 786504))))))
set_option maxRecDepth 524288 in
private def p17159 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe144fd4a1989720ac40e5829c942f13b429a4a1580fa0142509c2b7047e0a72508c04b0259283e2988a0d08a6164c42385349207099c4814a0d874a0fbc1e34a07874a281a505c53107de114c4d98467141316ec2fe4a0787de26cc1e385970bf5281605a825a94070ed42194a018122043a4ffc4ff091927f61d783ce93f70b6418449f98096080a4fbc9ef07950da61b4839c93eb0dac4f9c2d305f127c6280849293df166c2ee49ed875e0f424f5c3af07a527a626b853493cf0ebc17b83d28b17162c2db49e58a460faa4f1c18704bd27862e885c70975277e1d683d093bb08dc12e49db85ee124a4ecc52304e1275e0c4896a93ab075c15149d388ee13024e8c34b0861273e2ca8453139b16dc23249cb8a4610541f249c9820a10ca4e3c47b00292716228842a93870e9c4d8c5ab0b2e0f1a48cc1830bed241e23d8479002923ee2c885d691f30e44232455788060f1c1e2809d05ca04b41ba814b072211aa2a8c0bb04b9151e0eb84c2852b11dc247419383ae0a7209fc239053904ee1198294826f11bc25d411b84260a644d84041823604d4020411b823623e409e8918823704ec09b813f11f5010609c8137120d00a60a180890325007600c801d00de010401485510a8d010608d804088ff115c1da8430832306440c6823b04b502660878113013210c216ec47f0aad0b6e16e82db0a09270616b82f8937f0e0c27349bd875a0f3a49fc5c50b56109a2fbc23704b117ce074802e8ae715cc12a45f188ee12322f7c2bb00d517b605f80c5012609622f5c083005d17a616b82fc8bcf111c29945df871e177a2f2c2d105f1178600982fa8bbf086c27345db82f200520b1c163031517661c6845e8bab01e401845d385a20bf216bc2d705aa14122e6c5dd04eb16ec232426d86be163c2ee40cf84da13f413a40298262033a00dc01b00511226284848881f700dc07d4303803e0c0a020c0350081032e00e80ca819300740644043806a010a12ac50d04a90f2e28583ca8793142c1e443c78a160f1a1e2c50b078917162f085da8b4717842d145c18bc217022dec5eb0bb1162e2f5858a8b0f177c2e245798bbe15e22c0c5870b0115d62c385748ad7161c2b545bb8b7a16ea2d7c5bd0b5d16962de85a48b3716f42cd458f8b7a163a2b0c5bd0ac1171e2ea85cc8b1b17542c645c38baa170a29ec5f70a7916462fb85c68b0b16142c8457b8ba615ea26ac5e509a914ce2f985328bbb17c429945d98bd214ca2ebc5e70a6517462f785328b6717b429944f78bba13da29ec5d709ed13562e884d4800f14f4003419b8046066a0d1c0230345067e011819e833b008c0ce41a180460682185c02506150c36012830c860f0b641834569804624fa2b3c079005d156623c82e28aaf11f400a45458baa15a2187c477098d06a6012830e800306a4000442588c2118c039c3b5086d00060398000819f023406780c8806300840184423884a108c2fa4541810200ba0c9c38100d5001625985f48003035400040038bd6176427b4001803600042d985670326001400185408003006c2a285570001154e2a98558937705840ff49b982c2062a4dbc4390752113c214457f8bd615fa4dac157024d16a62fc854f8bd616a202ac54f00a916562f585949367146422985389363051416149af846a0acc14949ad871e11822bec5f70af9252e03382c28beb13dc299894b0bad178e2a685388adb141c4cd854d8a66252c2fa40278a9a0152000c027000203222a9c5df0aa514fe29f856c8aa3178c2a8455b8ba6156a017c021005d00b6010802c8a97053c02a854b0ac5150606480270aa2178c2a049ab842e09ca4d4c5f90b9317ac2e4454b8bc6152a4d3c05b05852696011821702be066a019c0210065268e011821702be06724d0c39106dd267e0c3825882d705a40b58504933b11140a68466823b03e408e499b8a2214e22b8c5eb0ae1266628e830107b1263e11b825a88d314cc234898f0bd105960b28014932f146c29c4995816a264e11c825a932311942ca898f8bd616da4c6c0b7024d259e1d68415016e0f422b9c53312ce15ca4c5c0b904b5176e2ed84f68abf157c2cbc5e10b2d26262c985a78bee169a4c3c4f70b5617842ed498587b2164c2cfc5f70b3d260e14f82a1048a07824c0c5e10ae525fe0ac8047025125f629083f9018e0f6a4bdc21303bd25e610881e087430bdc1b7439d873a01741d049778a160fc41d283c492eb004417c416382c605841514973853e0a8c0b089718426078218fc31f11b60c6c46c431f86620c7c46b496f80b2017423045838bc6160a4b6c05d00ce0572184c02506111626010808101ca00ba2aac5890ba615524b5c23904b125a6031801492cf17842f6416582c605942824307804a0e141834965870e0d6a4b1c4f909fe0f9222ec14308b903ae040802101d600ba4b0c381073d06fe0108083037e00c21f4c20f09cd0f8e1f484fb07c5257e1c0839f00b211824aec1870929256e1f1895986fe117e01282d10611116e22f806708b5255e0108085006125561db83b90a0609644a9c1810029254621e833d0996253e213894d8a66169c4a5c5f70bcd25260b381de928f14cc2b485d50bdd251621e833d0859250e21c8428908f17dc2fa483b9076211c430c3f310c120ee1fb8403107525061d883b3002924fe0b382110345) (q (ReplayFast.packedGroup 6 0x11b4246448596ae142c38c877310f6221443a82ab09a205d42888403165a17742e8859b0b86093c12983c1090a17d25abc43b088221d25aac5fd16a7136428b853496a30e9c4f746ed84f61bb23a3c4a50e8d2d3e21d850b15aa2bc44a64b4d878217d2454c2ab1151207621d8447088220725a5c06900260782596c50b169613440ba85b31302165c12a84f516592d2e38c8ae70e3d2d2607b82a0968f114c29a48a9888e22a25a2cb330e5d1b8626484cd0dc1271e4e3848e95a709ec3d44743881a1d0a2d2c5bb0b4a166c28c83a508a62b4a52bcb1b06860414553843309fe140c4b9829f0926084c1b581e102522aac0058a5693df142c4f74b4394260adc59d4aab808e04a4555812a8ae715cc3e64b4184f61f1259fc27b0de12cf626c8788967725e454b4b3984f61eaa59bc27b0f3d2cd613d86ea91530bb4265850b0bba16cc558858f0b820d8c0f488a8966709ec3794a6785be299a598c5d10b8e2ab2597c27b0dd1217e1f9840310bd2cb629483c6955b11c426c84b68dbf133426586de95432ab45508105025204ac0ab80c0965717044544573846215ca594c57504a92c9e1188254964b08fc15b829e955b003c0088aac964706140fe4b2185c2120258fc4f909192c760e48a9504052c6e1de810d08652c662298a48962f0b641c28354962b140c14f4b1386fa0e7a588c05d06b52c3e4a083cf07a20b4c586c0b100292c2e13d82850d812c26252874a960f146422a85e2960b28242324b0386b60df41ba468b850e1a2a42cc45310b107de0fb82cc960309ec3e34aff8a0e14243c24afd801e00440f2806906b52bee007811495f31a1413c87bc8aaf00342ab4af7844a080a57ac3b70029094e1e583c504a60f0209bc4c9026d2aae0aa80c093c303f4094455780c60d6a275c3a715aa16ac2a785970b6e155a274c9e109d213ac25d8a5f085927862eb89e10b4e2aaa579c16f02c2123a578c3a708062b5457485aa95df09ec3d74aed8806101c3ff4aeb85ca1232044c089073d2ba62cb8251078d2b9e56a83a7080626c2572c0f7053d2b8e406888315b6270e20089c315a92b864a68ad495bf08bc14f4add844a06141014adb8d66029c4294ad988a60f6a56bc4d910111f961fb840d0fc92b561d38a4c95a70f141ec831108c92b461dc8504959f29344c483c482770a9409d4acd8512193a565c22904052b260b08492958f26cc3b44ac58d6a029c42b4ac38a0e142c3b04ac18802100c4074abf84fe192255ec27b050e0a1431a4abb8a122ac255cc03101d92ade0b3821103c92ad62cd8a0c9567100420183ef0fed2ac6264846f13c1294620183ef0ed928fe20084030e99283e2258a50843f081c10f445f8a32283a102c41508bd0006102800091531324454411d85520472511c43b147d032e24d8a22811f023c06549c588722712217c147085d287e2648a1e941b1104506494984222522550caa100a12abe1ab8355075e0b4c1e94aad83c201a41aa4aab89e610b2554c10508692a9e0828aa58866140c1514aa380a2014c02e8a9906ad2a8602d805d03c2004c1aa4a9f842a01aa54ec4fd05392a6e0ba81f0953304145484a97847e09ba53fc20d0341067e0af819e91cf140c13948ad84720a7a454c2ed143d0c8e47388b101a222b206ec0dd11510c7e18f832314fd201629182729007201c4028802952b01e40274a9382c20632548c3af0865047621f811c951f0a8c161497982ce25e2217c387085e1182546c47d06921302271c15f03451386270806909c52a2e0eb81fc91d322b406a88e8943710ec1d383c488d7286c2354a89891a2a1e27f83d2950b107c20e83ad07a529f6012802114fa234419388d694fb0c6c53e4a83804a13fc27c83ea9503140c27e83ea88bf148c22f4a3d887628f253fc335066e24da53ec31511a529ee27f84f907cd29e6288853494ef0d2c2604a7580960dd206cc02101b129ce21c85e2915f0e941e248ab81ae22ba06cc8e71156036406988a89157239c01088af01a222aa473c0df01b603544734a71867a0d82537c18913e327c412c4a6d874a2664232859f0b6929ae4b4830894d30dac16983528a9704cc2a5421f836a087a533c2e10a092996169801494c70d0c23f4a61867210d252fc5c70b5929761d68a5b8a46141252cc3b5086227ec1f54a578282154a52ac4b7135214d21e0c4f307821222503c441140d29461578a5094a7014409449f393e61232528c4d3007e0d962e8858d06c9293e1a28370949b10e422884269497012c0ff40c7889e031a28fc51f08e217d2522c4410a162912063c0c711fe037c4594a499436119a523c4f70b360f12522c235056628c2521c50104b1290604e812a947f101451ec3a7078d16762ba859c9477073447dc8fb097114de2a6853694630a9c5184a3988a210a251bc5c50bf527be4f783c4946b08440b3819c837308340af81b90339117e1d683cf07ca0f9c1c5845e9467133426c85bd0bf228b2518c4cd039a175c2be829082db05b40b78504945f14140b782a2945b145c29b4a2b828601aa514c38d0619289e10581f5144b05840ef402d810200b2511c4a51011201624f849b100928861da89c8943f11bc24445a98b5210a250ec02507c5286e2dd85dc8aa7084c03540cb826a03ec2a980ca86f708a402481fe86070dec24b830293f7) (ReplayFast.packedGroup 6 0xa3c1ce82b5072e13764108613088614342ee85bb09ba1fec1ca840d08c9137622982870d06259c42d439788a200ec1558709067a24ec1ca87008077114421c85110a1a045c1ab85d70bba178c01d833d067e211c2dd839714f21194233828709ba01d4308854a856b045c40f82c11106144428684510e5a0aac2eb85dd0bc6292442385bb04f60a1c0998a7908ca082403a82b5029e160c2b1466388e2136450c8a2c8b170d7c2c58464872f0fdc208840d0fbe259c33142c18822103416089670cd507be0f783970e33228c26687308e2b1c5426584cd0e151c5639784d310650e5e1cb81ef110d1a4e4b38af88c2f09e4342439783de13a40cc839709d70aac398439788a210e428685dd0b760e5c4518357067a20d2217c1cb16910e5e1d08373072211941f683cf07aa13fc281812512e6276a0f7c4e9033207bc1cb842f16f6132c410442f89d60dca1cbc27b050e0e5c217837316f613343f943978d26133437a41ef89d207bc38a83970c270aac38d44db88a60fdc5828a78872f220c28681171042184c30b84430bae177442385bb0e32216c22983f7136629e423384650412136c14383970a951c664b382870d051c5638a871905c30aac384833d05c11fce2288709067a1c041ce8721872a24ea38ac7150e33114421c850d0bae211c38c835716a60cf44164719850e09ec34946b3964a284c07b8979136e2a5c29188688d271f2c349842f0c2b02dc43a41ef833213a41d08373072207bc275c61509d6151613d87ba83df1acc0f782ab04f610bc37a41ef88a210e401e850d0ba2175c234856d06ae09ec2a2884702960ac42178a79059a12d410e81ef0de91ace359871585561cb2359c451087214342ee827b050e16ec217865d08ca02dc1f683d489d313a443b46a7856e2a5a343c4ff08f611e458683d289d32244274889489d72c94509812509d60f4c0ec894089d31a1c17b84e905561c82274c6a704f6209c3e0833d087a2c9450980f7039613a2353c4cd0e411a1e13d82870d0d10be5928a13056e048c21746878f821a1c50982b702ae10be275820b059906660cc8387085e118434ec0650292260a0ccc24b03310b86228870915ce1ca20ccc19915321cc417084bb84f61bd21abc439097506660cc83570d3a2a6426682ab0a1a0ce435986a70977175c2d385d10b8e11444e28a4d01ee13cc27784bb0bc61bbe0e58b5c8d6710e4353c7bb04f6221a34eca9905c10d5e54c82e106ae181e377827b0e450d5e54c819905c20aac26683570a1a17442e387c1067209ec59643579532181a170ca1305c20d5c5a583588c0f21dc21e8827112a0b841bac27b0f810b8617b8557164a284c08084eb00b601a40ec835b05be0e7c1ba424f81ee10b20ccc24f0fe606645b782e10a1a214c44884410c0e1a7405385b30b2e283438a8b450c470adc50985231675181e1708199049e214c44884410fe62dbc286889915b605d42d989810b2e095427a8ac1078d07c628685b30ba226042a2825503e200f45204485813a0d860a58126849f06645b782e1067222441b0824f05be2724551436185c2224424282ab0c0e188c0828aa7068610cc4bf850306c20a7a311c2ab06721a9a242c2e1090a04145538b1b068610cc281829f12e2084c0058aab0bdd1216170889110a606645b78339088214342eb85a715aa12121b0c2bb0aa506660cc82d305ca0b8419c889106c22c6c3118015114609ec3e58af314251a9e38c872e86c3210c429880d110610041d38ace849f0d645508aa68333093c19c8891033214343f986a716f61cb43598831007e17742c783610d5b0e5440641998d5a0d1c58d819911451ab612782e10672224442986ad15c5093e170824f15c32a9c52b8aa0849f093c4514aa38a1a1cb4155884310a62b84441424f85c2093c448471990860aac3878af10e31210e22084391085093e19c885311062d5c5a7824f16f50b8617088a290df114c4ce42e196e20b8454c8b1b0a1a2de4448886f05ca20c439686b3101a0e54507486f85c22a6458d83af16f222441e78aa3050e0e74418872d0d6621bc406803f08a60e544704b7b9062134c39646a7888a110c3534b79868e0bdc0ccc27b0c461f2c50984eb03320052170c2e111452dde0a68a4896eb0aac3974b738b4616aa170c2e116e32264252880c90df21bc20a869296df2264268872c85c30b841ab835900d2004c0f08a1306fb09ec3e542e185ee09ec142837d05c2123235fc2b7019d0df617b855709fe0ec4249835b00d213ac50986bf02f62502170c2f707a6155c280847b05c225c41ad809100ce0df41ba811096db284c15b8979019d207e2218439103d1ab622284390d591fce15682ab0d390b061fb840d0fe506660cc82c1019d2dae15581750b812166228885896d32da421e843910512da643c844310452d9e05b841c96cb1154228886286eb00541698375024a0f4a4b8c2a312e20a7a3bcc77108721de232dc2870cb51efe13d87bf08721eda5b1c39508c92d8627a848896bf08fc52e4b5d85620a825acc501053917062d984899302170412a8b5909112d6e23d817b091d2d66172809d07a52cb6556888e89d713ac0f04ae7899626a655689a916a52b2613183da8ca30a04328487582ae04b2275c47b1591093e28883a70a160ce456a8ae709d616ac127836b0b8a))) (q (q (ReplayFast.packedGroup 6 0x27e3d184cd0dd1006613d87bb0a1a17742dd840304f62d4400c82e70f320cf45a740198f2211441938464800f00ec356811702c6001c1558606800f2074286828f0bba163c2cd85af018e1f0c41488010c3e186c1c08879112617fc11882e70a3625442fa833d06c60db409c847508e6006404f80fb0ab6001a063c0c7103a14342ee859b04f61e843ca87b505ce286a356c6ad0dbe1e9c13d88448dbf1b7c37182ab166a1c42371c50d0dc621540f0881a8dc7143459b827b03c21eb236fc6df09a6132c38746df902e133438246ad95a62122327c33d15a9193636f86ad0dc5192601d875e8c270e9c4a145ff90520e0443c89451125147e00982f88813102422184391025102640a843d107d0ffe1fd8973091d0b861d38a3882c7058c26584cd0e0d058e41284d30e3d01be23d84790c250186204806280bf100c203840b0cd1015e23d817b0925002602b800907f6123424782f312e601842c182c700bd015e00483fb02c6123a004c0090076041407e810107fe123c24682f305c205ec4b4861306b6118402b8a1d073e107c037837085c30b84384878e85c3002408283ff091a0bcc1708a13091e192415882e501ee00ec286864f0e32215c1df851f0bfe0e9c32684011582202c2ab87028c9f00241ff848d05e60b845098b0a8a3f14343e18723111e0e0444982310556147a204c40508122002326c3bf078a27bc2c982ab0b4e1c8c51c871c8c9326e40c58601848a0a722ffc50d110a1c744408557855628ca063c27b0806031a1ffc10101fa041423d847912d2193c30943fb8a0211ec4b843bf888210ec43c4061853e0a841228060870321e41d3884886db21e4424843b079107660ec874d0efa10043b041d983b228fc3a141d98e92101c3ac40c78f52101c3ca406f824a048c07680210baa05ec30940638d1219bc200867680130024082803b00de1a7423180630686031c21b82f30a060ef400a8af3054503664d989970f65031e1c0834306dd01be52b8aa880470e1c2314009807601bc20b802305e60db4063800903b1031e179836d05e6160c309800f0182271c079817b0c922c440184023807601bc20b82f301b20b84509877b08b61d8c06382c900460ffa063c12d0ace031a1b6c1570592048406080090cd50c8e1fd8ab30fca19320ecc02101e6030206ccb6d00de0bcc17081d905922a7406c41d980de2db401d841705e61d8c06c868709f2076424742e195e601820ecc2f3025a0db42b3832303b2184c012831f0c010766191817b0d2e19b4255863e81b300ec20b876303b2184c030800900ae018c2ab83bf073e17fc1b880d902460b2415041d9801e0efc1704023804625e40b8c5830539002e005817103b201aa2ffc52505c2184c1cb827b0bfd1a1e34383fb87f621843a2476382ae03ba030c0610c250fee41b884907f61fa2324c2f312e60494309837102f6255a1ffc3ff08b61dec27488f51252243c06882690c911d1640083f110c51a1e559865d0c9b20f41fa87ec80df0d64037464384f6190a037c4dd008e01bc0318557073e0dba1acc479091901be309847b0919017e0108023038d00ee3a7805f00760ebc54c8105086e0e1c037403b8076017c17a82f706b21e3c34389670c461932343c39d08b61dec27486868e6b11443b945158a2a10341fa876c8a2b1d341fb874487ff0ffc3be876d07f21952289c5150a261cd2063c76b0eea194c06387388ea30f3c5b383d280bf00ec02f83af153204141e783d3086e1a7405b80bb070e118c1ef82e112e208fc326878e8e9f08e4390c0bb04b51a1e3a987750f161d2c19e872089d3114c228876280bf00ec27483ad12ce0f4c05d878f00be1936326865280bf2d7c1d683d3016211ec23c868712d2017c327c46115051936140873889d313a405b89ff0e9d078619e835680c301840f043ff8c9a193c1ff87648e3726cc3b5464d88220fdc32644e987aa13a420e41418282049a274c4e90c051c2635d84ab0e95180e0ab812d0c060142274c70909d21c6c3a7c41d079d1c6e27f85030762276c4b9812509b91c2605b8a888d5b134c3a84685888610e43a7466b8b060a7a32ec41107ee103433346138b060054308c10112e1183630683ff08261fc2306c66907f619ea302c71d136e1c5a301c07901d9160e1228247002913a654283d489bb2c0c1b942b586e601fc1cf403b80760ebc082843715320e1c037869d08c60f3c1ef82e112e208fc4b382b50d2e09e43e743978c1a09e430242b592e208fc13d81ef850e197a0ccc27b050e1972037c2f705a60d5201dc19900de07bc22d896707ae113428684e9056a0cec01d8b69106a1374234871d0ffa0e5c2b144dd8a1a0cf42758356807700ec26e42b58a1a0a3c40f833b056a20cc3978695101e1ab41cbc2ab081e1732170c24508f6141201dc2e1007507be4af83a080df07bc17b806f06772dec26584cd0e1101be0f784e903320e5c037833b110d158e342896710b911a61ca87fa86770bdc286833b05561fca19dc357067a0bdc41a406f872e07bc17b84e90332207c037888484eb177422983f504e901be17b839d05ca143408b845116ea175c2ee88470b4e16ec2b186ad06ca11a449d8465006a00f4037814b067604a409680f7016e10a427785e30a6a082407086030a95158e17b8832872f07bc17b84e90332) (ReplayFast.packedGroup 6 0x1cac26c8648818f07c421c842100861bcc0f68509018e284c592897901ee1a9c27d845101b203ec2d78605128605d415584f309ea170207dc5fd0bba0aac3978b530e550366228878d0eda1e2407d89b6818f07c421c80430de607b428480c701ee1e3c1b088710f661c5c23782310a3605d415585b30d5a17d2063c45108721bcc284829f056203642fc85fb0b7a1e3c155872f0dee1c5c23783a9018d0d8621c84210de60ea4371435f89e62d820f8c04303da07c4005877706be188c3de435f87ae09e42b1400b820a25cc4b882a312f2002a0f8c0430da2221a0f6c721008607c40f642ef92ce21c20f8c40907fe2db450287bb05021a0a0f6c04316da281423a416f800a10ba021c007113a215c379835f0086224c391877d02de0aac11f87c30a3608bc237850903da0efc1c085f483db140c30e8105086e0ce445486df105105be021872306be1df415588930de6215c284816f077e16f42eb85f90b22198c447416f8e4605d415588930de614240828b25053e0a8c4b989710f860ac44bc82310a3607c400583c310c5010e0218730818f08c428d85c480170414151816f00260a7c15d8a21076a115c21b800b12fe0d52038c09d06c2282a021c85706be01c411f822f08821bcc284878f055605d429985d70aea169c12a809d014a031c02188850d2a0b840ab853a808705d42848441055617442e185330aea09541e0811708de16642fa851b0a2e1ef40218357096a10ba063c17505561424299857504aa0274082864f024e072c0ab82a10cc20ac40f8407190ae11041af86f30a12031c038878d110a0aac22885bd0bae17e42d382e101ee2c9414f87cd0562265a038c6f30882142408b846f00e2284c0e581ed055616f42eb86ff0bf21644331804283db2c9407b8a13039611043bb82e10b5a171c59e84b880e311bc37984410a12045c3c782ab02ea16f429985d70ba21bfc2fc85750b4e16442e186630086072c27787bd0462146c5a68254808705d42848441055617442e18a1f05de0bac299856b153607b403880430a92161c0da84ac89e308740f640c788821bcc2848105164a0a7c15880c70f1a1f340ba81f0818f041415181cb053e0ac422086f30a121e3c15585bd0c9e2ac42fc84f10672031c29c46ff888214240f0859902ea1dda1afc89510ae08e450284410dfe25ac4b980f705c216ac2cb835f0d2d1bfe23588868de71344264872e8ddb17ec4d941f1820a146c11882ab03e2178c0e5844d15491ba613d87668dc71424371846f0e5e221415586788dc71ba415586050dc61bda374c5b30bba1a742d789b70f791b8e34e85aa8b3314242cc45ff85da0bac3f045bf8bfe10a21e1c46f0a120e9429e85bf0ade287c1e182548c23003c30846df868e160a368c3af0c351ab61d184888d3b08c429085c48a7703dc09344858ed21d745058485140d108e21c85d70b4e16f42fc8519136626dc21182b101ee2b7a277c45108720a7415182b101ee178c2778942885f114428585bd085e17e450b442f88a210e42de85d70bf2169c2c8853b05c212e4158842e8d0b2dbc26684c90e4d19e64a689b68c9f05d40f8464d88a2114c33c464988de12e230fca2f12e1186e08289c9086e1a740114607888210e43f34409820a10222ffcb7307b5166659585b28b1b0f941f3838b08c1156e06081268013017423140078012001c235c10508d513ae20787ec89670edc4a944758f5e0a0433a4473867226821afc35f144500ee17281870921001e01d8473000e08e44cf87fb09561b42239c03b110d01be1db8504807701bc003803b0472267c3ff84ab0da500ee11c899f00760ffc23984ab0d9911ce01d83ff0fd501be44a803b1022215c037800687ff11441d384410472100c1ff85ab0bf60b844cd80f7056222b21ffc59708e501be2008451088208e41ff80f705c216ac2a785970b6e286c23282e506520e442468a7d00dd11ce1af83c688d708e4204c97312d50fee2d3842886db10044e7897686bf027412d433b85ce0e542008991143507662d58597143503ee2d78b54801307643c7836d0076001c082800903b22b0c1fd80fb089a0cec298875f08061d4c1af85fd0b7611941ca874a86bf1e2c5a9878686770cec3af84090882100c0a585b3024e165c1af44098ebe11042018a4886db1dec0ecc0090076001c07d844d03b22254275850d0676215c22085bd0bf2228c5a988a086c716f42fc853483b300ec003810501f61134592800903b20d8c15584ba86c70414592850d06760fec01d8aef0882100c2d98a490b2e052c093835f813a2bac1e541d9800e0414592837482c70e1c1aa40fb820a2b8421a40c7889a2aa204fc0a51445006640e8408800f001c004803b0ef6076404f87750d0a19343a9874b074e0b9c1ca801914360cf42ca87351399027e324800796da0024003401985ce0e541e2835f0b1a1662003c03b0d5a207400380190556027c38e872f0e161c0c1d3833d08020b9c567409f85561bb404f83a708060aac2978b4f08a22ba419e85b916c61bfa04fc2ab165d006628680190e2a17742cd809f0ffa208c20082e7072a0f2c2358365013a052c01e812c813f14342eb88470bba16bc170809f018e10041738b50818f193c407409f8a1a20cc3d283570a3611441188423096614d200cc01904f6027c26984cb0de5)) (q (ReplayFast.packedGroup 6 0x31a038c00700161a1411f8239045e010c00181370a22141c0f08075074e01c209bc0070006010c005823f0d0a03ec510844d0a06041421b833913521f1c11c827b0efd03ee003800b0d0a08fc11c85030086000c30d816f0a0e078409b80c7016e055c07d812704c603dc33c416f8006001c00585030c36010c11f82390a220784117850700ea04dc1d2807181f61cdc131816f169d002e001800b03da001c038843910f9066623884b880e32db403880070016010c001819904cf259c063419980e2001c005868503da010c001819884c71bc41558736826f1ba43d840718e42002e001800700161104426400b80e2188c0218003000e002c3e380fb84f61e0a063c0c70cb61cda063c27b0ca101d659c875a801701c400580430006001c0638075140a03ea03aca05000e01c4005800300ea010a038cb6d000e000c021813700e2133459f86e080e3000c0038071008604dc0ccc8590a0e07840cc878283c31edc13d8770833309ec37887b105560e6a09bc071000e000c0218a05018e01d407dc28107fe19ca038c0070006010c07d81050c360a7c59283a305621a142358071026e0aac386871315d21bb209bc56d04f6114c3d840718a22141c3ad876708a6281c03885e281f7217c1fb8838818f1eac1ff87b680eb1edc14086808087000c003889c8007010c03a8003112901d600180c7047e0dd2021c003018e08e43bd4003818e140c001804300ea0fb41e880b705821a54207880e80eb031c001804300ea04dc0ba823f01f505d611f8503020a272421b8387078202dc0cc413780ea010c00180c7047e08bc28185090de61f3439782ab0a3604dc442843908a2178c21185b304ce09e427985a30d2a0f6c177413780061cbc15581750c4a1bcc02180c7047e091c12285030a12041430d89c9086e115c1e0809d0ae600542218347106503ee599827b06be1ee2021c0c70006010c03a823f06f901d606382390f16000e063823f045e140c0018075026e0f0c0f080fb12ce0efa0f0c3c30006031c11f833f078604dc00180c7047e12ec0f08360826f01d400180c7047e08bc28182630852259c08284370672288422683bf08de13240ba82ab0912172c2fd81368853259c11c84a508520a043254429847e08e439c4263818e01d4510844d000608fc1e18263067f100c5774263820a140c21b8339099208fc11c824704c6055c093809d097604142818437047e08bc2848175055609ec12a85750a661104221860b0dbe1e7a131c55b029610a4131846708820cfa214c4c90a120aac524844104f60a1c32c43c3818e08e4584800284c716dc2da85c9108e04de09b86ef133503ee23784c9084610e42a2407581f6031c281861b000608fc25d807506c103ee06382390a06186c131823f000611bc28487750a2a03ec39c83c30701098e06385030c36000c11f8239045e098c23785090eea144c07d875f0e721dac1c080f7074e055c09384f7013a2ad2211c50916d501d6143852900e90e5e25b8a5f0855000e21183970006010c063823f045e140c398846f099214240ba82ab091216cc21c86928847031c11c878e872f000c02180c7047e08e41238245045e140c54c8105086e1e3c19c844d12ce13241cb8609161e00541f683470e06108c38543978672113423784c90a1205d415584890b66110c1cb8015068e26a4417442388860ba41ca858a8007010c23780c7047e08bc28185090c36108c37b87170e3a148422783a9000617142d085ab12fa18141e1864688471424063822f047208fc23780430a06186c21184c9048e09140ba82ab091216cc21c8b690c321ef400a82f107a602dc30b44238e761db42908777089e0ea400185c50b4216ac4be89b70caa0f0e07b80b713690f061e9812b06d62aba063c0cb018e22521cdc3a90bba2c1c2d7835785622b9421441ed80161b420c6c2f107a50366009818c818f031c29481ed01b2031c1ab872d06bf114421c850909a20aac13d856d0bba126c15885af0d661f2a1abc1ed01b2031c1af81e104f6188c37a433f8c8a0a0437541e188a2132421c850905560f040a7c14b149101d621c84c908a2142408b82ab094a16f41ab81e10ada29242db833f0266119403a814f073616142b2435f86be055c1e0849b0e510f062288511099210e42848175055616f429983570ada17e42b582b10a6a0b3425a84f086bf0d7c5b683bf850e190a1afc4c908de142415584a506ae0a1c211866683db031c0f68b0881f7114428884390e721dac1d480fb06be26ca1c0c2810ca50d7e13385be81b3036431180c703da03641af800b06c3129413d879286bf002c3a340d9818e0364368835e81b3031c06c835f893621fa07dc5f90bf6000c2d18ac881b3031c0f68611020a0a7c15180d901f6041459284ba81f70ac407d8441020a2c9457740d9820a2c94003861b0d0a072c1d181f101b2098e1fb8a510ead07c6220875e81b30ac4288850901b2121423781f102ae049c38d809d0bf217ec2ca80030b460f1c399875704c62b620f8c2c90ab503ee15584d10a2214242f18453093621aa06cc5090b7a17442b685f90b8e11345638a61026d031e0f6804303e2031c1d684390de61424228878f01b203dc3988175055616cc2ee85af06be250a06cc6f30a120a7c151861f0562072c28785390bc617e415585c90e5e) (ReplayFast.packedGroup 6 0x1db2069c0d311fe035445c40d381be034c4594695850a194a231c96d08c50ca6030832911b1038607086948dc30eb409c46df89ae187a1e2c0a914210bb61d282ed088e0f12368c14908c51ace0eb84c68d5b0d2c26341e1802a25040c640e386de0dcc06ec07f0099035e28581e081a3034406b80e301b9032e40180cb10211a9e27084e70712131a338c36b00a105ae0b5819c862f0c5c02d803089c7046c166441388ee124a1bcc08b073d082614f81e4804f0de410480268747019c02c839e837b06f4166431d842a139a16bc2d700290c5e0af81bb03390206040803086230114096406180c2235418e893480c30c4418b88da80bf01841d1805f0826103433843dd87c20f7428241a189c6068234ac695116e035447e469581c622aa271c4e303910c0e1e089d8859f0b3c181410f874e26c42134097812e043a349c9f305fd0fce1d283f3078d12d645e84b511910926009801104911a2e17b8a8713b51a1600883bb086e00e4218468382ae02dc508468183ae2a2c100807d009d19fe23d817f13b519ee22285bc8437086c2614679850219b2339c345098119a62ea81bf03fd199e35580a50d4503d60ab80f4872f132c19e843d072d089e11382028ccb024c00a465d83a60a8a204c185091d04e617b83ce826b102400a412f826a04bc09c88fe8cb70eb432cc52307cd12a61d689ca894f22bc1d2898485230acc11a82908937024404a843282db05b425386d709361b62253c4a1094e225a0b6c6db102212a444e40e181a6037c07088b0803705b40ef4017802e006a328c339086100e60a3810e806f00e401b88de8337059c108819a8c9f159c0e0464d8172097a325c3c3002a02ac12d4549846e15242564649946e14e21f2c50309fa0f92323c153057f0afc1664645844a2a2a321c1870bed18961a884308c47055c166462183b6073c001461f88ee130a307c621093e183a1d5c1051629023604683ab07b5187626181cb0275186e19c84c08c3303e44db461782ae03ca308c449079518360e581fc8c1716544574609950e124a29fc54703ae2d62000c2690001087e0258372840f143457f4055840e015429f821e8abf11945048538845308a4110806a823b10fc1d380a3078e157c08e46059146132c41a45fb8406080411081e48bdf11444cb45df808a2b2a2edc20b0459172e0c383fe8b930f9c24483e486db11041b64409878210222e0c2f7091916fe2c18015015204041dc809a8b6b11e417a848c822b01640aa81148b5b1254247847905f116a621d8b508b33140427c82708b1710c421b847f028e01aa2c3c47b02fe123a2c2caf303c915ce096856b82520244060406396ca018c43c435586aa00522b2c015020219aa2b1c3b705c501be291806e8ab7114c2e641d983b22b522a4c15f100914ee17a83b107a509b61ca844104d9145657d81de822b04540944513878213da287c47905e61232133c10304cd13de1da8a5a8417082c10784c289e727cc4e944f182c2078a06dc27d05061cea068c8e901b6034445844ef828a04520c5c00f031513ae10981e4897702ec1e9850304b512ce21c89c288d711ac20484b2896f143456144ad900a276424ec2170339008e011843689130e2c1844485854e26ba23ac34706dd11ae11b8a5a86ab0ef4081835502c7058c21b4355886210cc1aa810312d110be03580ff88b203fc219440b92a60f0c205442b85a20f0a214c2331461108e32e860c86cb110c1b24411899a27ba205c0af04b510262918ad087ff290c24743fb891e140423c847b04ba0fa60578014878708ec11e8014878309041218014877f08640ce43a38746199420887e88747102c201866880c7114c42e406180c2018c275884886cb0e541b2439b8a460ee4121850486fb0ea422a899886eb250400a80b107a10d86025837086bf02d412f433f8c9a19fc22a867a836b06dc0da81ad117d024e04980950a090bbe364880909422042160c0450251099e1de8432801b11dc0eb84c304ce00340eb8477098e130c1c483e91495099e0828aa50bbe0a82006c1d708ee131c261838903da0d4c0068263054203f4035822103fe048c1664263857217ba0f6c045045207fa0f0c3a7087601c20bac27704f219020b7c105086d04de168830a81f7127445040758bb60962005c2ed001501c61fd85d68087146422a83a90b5214d2005c2eb0fc5001e1d383a91079000e001800b000e2222005c003000e002c0218439088221ec038884a8087001c001800b113601d43c08043047e2d02021c0070006002c03a87810086226c07d886512ce1a2a07dc0070006002c39280750f020aac021807110f6226c283844f026d01d63a7804280e3001c001800b11360ebc0828a99086e0e1c1e080bb0f0205d40f64043800e000c00580710086188c3e24043800e000c005889b109601d400380030016226c235804280e3001c001800b1136212c283872510ca114c038823f01f621ec1ff8781055604de342839a81f701c4063c105164901c600380030016226c42587c500e201d643d83ff008501c60058003000e1f1444d861b0a061024021c27b0f01002e063800b047e08e40218003000e099c0388441001608fc11c80430006001c03a40c780e2002c11f82390a06010c00180070c361efc3bc407181f601c44b38007001608fc11c80430006)))) (q (q (q (ReplayFast.packedGroup 6 0x141c1218ab70e2610a424f87ff0b521c044068607146510a64468787113e1f6c39483db0851042606584a1091e140440281970b32298c084806b00560b1c0e4475782f60052328c44d0ca11d3e24886eb0e9b11e423d86f28e9313e436cc50109fe05aa364c85108822232255c89f099a1ca2250c4ab0d92128440444ab8956127c36c473785e61cda0b2c5b5091a13fc27c81648e8f02c41e9439b88ee0e6a3a2c18503910466471891b0232247a3a1ca35077e130a12ecb5b046e061c4ae848f04ba11e437982f88b93148c2e4473d809e07fa2cfc5010b3d1b8604e86fe8dbf0bdc4ff81388b3f13e42cf446b8dba11e42354665892a0bcc36f408181e20204077459f84e609c4332849c8b3b16d417b8721091a11ec21d4555882a1b82293c4790b390fce265833d16610f6e21c844110810f66229852681ff0ed407f4317876a11644f242cf867e0a1c18b400980b20022064c60b0bf1023622084530a0e175c2ee85e31492211c2cf859b02660e341f983a5115e02341ec83db0192155416746f7850e1a4209ec6f7027907ce26981f28de702cc00a469d84560b32346c69d0d1914a605880148a4f149c29480a7074a28342c988470b3e1bcc53c46ed847e1bb22c5c3a5014e162c1e34737878201ba39ac091017d0a4e15482b30bde114407c82930bf11be61a884c086430c8422884550fe11af602581288caf114453945eb844a193c57b45a98bd616a439e4603816e180a31bc2870cd9126e24d828104fe18da24dc65705121af213ec27d0f3902f624d80bc81fb03f411445eb854a0aac37c41c3838a17ac0e14141828a0502307c6f704b904d63078134827b183c09e41318c1e04c2037c60f00dd02e630780b882cb183c0b240958c1e025221dc60f0875028e30780a28633183c18c442f8c1e10ba378c60f0de1037e30780de8deb183c37a42d78c1e0b5a0f0c60f03c10c0e30783028e67183c48341718c1e05c2114c60f0451192e307864a86ab183c1aa45658c1e15922dfc60f0b7d0cce307833287f7183c1fd472f8c1e2992289c60f0a25102e307840a88d7183c23542638c1e098a1bac60f06e90f0e30783c28783183c1e045838c1e160a335c60f0cd51b7e30789c68aa7183c2a940298c1e00a236ec60f12a516ee307895480d7183c03540158c1e0052127c60f1281026604c8434822b011c08a421f8096087c0958339049d16a615382a50db9109e2eb85dd0b52169c2dd82e5084d196e0eb8b590d650eae1d5816e80171fb400588068c4b183c09886250029141628282dd8c1e0b7203ac60f00e918c632d86308c53072c36f429985e20f3a089c29902250fa61f4860f8c1e18a2396c18907fd1c9e16182cc8e4b061c065455181761c942a8435388420d4a1eac0bb07a91c8e0c381c085830564160471783ba0a8a34fc69f055a1b920c8c5210e2d02e6393898b047a1c8c05c825f002a14ec0c8472b80ba139a393c0b904be0a5c0c4816c8e4b140c1e8401b8982131c10a801a8e4708ec4c5472185ee2a2238fc2ad0e3d199623d815f091d0076470890b123a007447944e984f61e6a18bc4e90cca1dba0ddc1bb062d1c7e30880a70b1504f629183e714f6140c037413592820f4a037c06f026904c61de83bb002904be098812f027a244a38ec4770639151e35983890a8d1c6e2b481c08d3b0a1c3c1468583ae07fa14bc18304bd025e0a28297012d199622a87648b3b16744b1402180421992084c10908b2280a317c6e30c5e029c329466780ca016411640958a0a096c04a82d68cb70f5c211880107f219ba318c4230cfa1fdc20788628aff01341b84539827213fc4ed44058a2e114429c411d829a101408e42938afe153c14984f51285169600880c28b3b122453d40a38782148c4d583028143167433380a301421d822cec6770c62029c32a42198ad2068c10c861e8b17167412a43e393f60f8a28ac7831602227227dc2b3136511ce1598996887702b400a43f187e21692121c2430dd90e3628c8b46821f10ec087406d868e1a1200bc06d002d00de20a865a806b00d401b426d8a1609b219dc50b148d0cce1da858a865b090c13943298a1a1a72192c441067505d613d817485c310ec17043218fde114c3fc43198982131c1c68a9e862b0a6402c805b09de14540488310859f0c54167431389f6239a030c32500c20c8418c831311a50c961948333065a0c9446b433392620ccc4684329865224ca213c46508e6109a38bc4530566178a231c4510abd050e0a184628b4b11042d24071887e03e403846e98dd20bea38ac14502250ca619489368e2708945914611814e18421bbc8a109b2228a02ac34705e60dca00fc01f06ee0152217c58b069e10ba0f9c2af007e112c4a381f2863b131c18e84c08e1f08cc15282548e1b11145bb416b84e209cc10b816a8e13085c0d1446b846e11aa383c2b7047e2762382c3b513a1066626c819885db0fbc17645ff835a249a215c5ff0fd60ba440c4025804a10aa37fc50b13ed1bde00780be8deb025457a41bd837a033a252c197057a033a07dc4c704020e2453440cb819603ec252849f112d03ee07d889c83c7004c0ef81e3042a2a32379c49707b11bc648384908ddb0adc13846eb8922140412e46e9802202f2371c6e30146029435046e38d5202843af40df870e28aa06ac6cf0506) (ReplayFast.packedGroup 6 0x20d41ca85fe802f105c19180cb0302061c39680cd049603cc0ad804d05961b6c0da819f02be0efc130806905160ddc044830d0af6239446e831f0a86005a26dc41701e5132e018805b00b2020c39344b5836e12d217ec2fd0e5d12d60d684b485fb0b4c0c082fc896b12d446143fd87fa103c1fa867c87fb1a241fe886289770e5441a44ab80d2252a107c20f09c902e605c864c892f25b40444495831217b412f43a18e660f0452e42d785ee0b5a03fc2f70a76137409a867f009a017403f835b074101b611f806d078112164fc8a4b14ea0d840b082d30e5e15941338afc88eb1a2c4ed80ad0e6511a629985810909112e17b867f0269087e51e8a1b013a087a188c189089505560aa831088bf10544de444b84b2140411e823b09260bcc00a442f8a1e1b743324163875e058c548418d831a096a214c2f308e910461ca8752881b12ec17a83f28137026c11c89930e6a25c2205c68b13b6066e0588732827f26940cd813e828b06140a244098c5e1b8c33a420d841a068a0a2c1fd040615a4327411393b61d3434540b98172032a07dc145022501de07d84c2803f01dc00f426d85ce09b2203c3b5085d0fce205826a87b3107c1f342278092089a1e1c7c108821eba0c6c503031a0f0a03ac3c300e90cee13f833a84bb000c12e421f85ca087a12ec25d0e7e0a9c372409b8302026a19dcb0b0e7101d6325800f00e9071e0fd8a14820f00440b8866b039e041c03541a18342071a16bc4ff0e8e1cca04bc097028a280412d415384d605e40a942af8a060f9a135c3c304b1054e1e183e904b5026e11d860e811b054c079403b87e6032c39682af07b20fcc06584a100760e5c33c403b855e09ac35282d7011a0abc1f984070fc20abc1f980cb0942061c4cf809b0a021fac01d833a880f032c20484a085af0abc1f9840d01950abe06583f30e5a127c1f980cb09420abc01587c9072e0a0434842af893e128406583f3055e026c42842af893e1ca435883f3019612842558409105a112c1578187080e0b9c16b4409830e1024332440d80561e5c13f85cb0d8d102611e899e87ef04042b282c9024d059617b816487e70c5c1288317093e00ac1edc27b0f9101ee03d81fe876702ec29d855107a20ecc36e43d980561e6a1dcc0f7023d0e5e0c3835e8137026c4f1899f07030bd411d86f283df07bc13d838083df07bc39c436586ca09ec140863286db0f0c379825a86cb1ae414386348173061c05c433b888e0abc57682d78dc2097a135c80d099a1c02128c02b09d1093634f8251055e1a820dec2ad0b15057e0af819c82f70bd41ba414b812602fa084c3b90b9100ae01584a104d6032a04dc1870e9d00ae14380cb0942026c23b84090be200ac2da8b5b049a0bdc084850702f6127c33687f50e021f8421d84d30ffe114c1fb8443163215b40a582b1037a03b20bdc0cb0942026c23b84090be200ac12682f70d221ca441684d302f5094612582ab0d3d059639084950162059204dc2870135090e1d9875682df110c2a6838c81370cec16b802b0196090c24f880d0fea026c17b87e10996127c23884d90056141c12886a5016e055c09380f70ffe114c221838d09b626a41cb85f908d20ce42de83af02de0a943e8425189960ab422583f30ff60ebc1ec4243894200ac065889f01360bdc17a882d099605ec15582a5055a1ca43ed86b10b0e09420bdc8090a0e0bdc41682e502f602dc0ab812d111a00f41b2417b85ee05ec56e8225152a1d120bdc6b1105a0b943948a0f072a223204dc02b0942032c24a817b049e1d4424a817b049e16d424683c10eae10ec27c824313d6026c38a8598867700ac10282d785ae1a42128c2b70ac900ae06584a104d600ac1ed424d85561ca4046c49f0e0100ae065808d0be2093424f802b10760b9428887ff0fea110422988af094e164c24b884707190936015883b05ca1444435888d0d92114c1b6408d850e092c250808d054a0ab412e824d0cea1f5c35482b7044a188a126c08d0056092c25080cb107609740c28409092a11b4172824d093e1ffc3fa880d15ae094422f424d8a62144443583a5049a0cea046c08d07b7214424f87ea811b00ac41d808d07b50f662eb8591108e2d4c3288aac811b127c28884a1019609843ff87f5101a02341ec84cd09961a9438087e10807012c56e43db805620ec28884a101960984435888d0d92114c04684ab030a1254172836d90120db418d84a6862f1e1c24f874a8057032c250802b04d709ac24f86430e950b5e24f866c84d7190c3c3402b8942032c084802b0dee127c31b425d85560a9434f80030df504262918477052a17c41cd840916b61d5c39782d705aa08fc00d402b819612840848185030e00ac12e82e5091a14042cc8733100a0ac4214425d84d61fec3ff87eb0e9620343808439074e100c12e426b893e22343c3885110fe227c39483db081a0e9c12ec2ab082100ae06584a1021206140c3852300561664158825d089a296212ec50704ba127c3ff87eb0e96203438084410aad0976283888d0f0e214444f87290882144415584cd0bc500ae1da84a1019604240bd851300de123416889e5062e115c252806b005608ac0ad869d04d6071a084c4a10196042412e89dd01561992084c4a101962d6c24784790b32005424a85230a0227041588805021210a606584a10a46)) (q (ReplayFast.packedGroup 6 0x32c010802585de128405d81188043004c00b899f030e278c2dd84fd0a0208ec010804d01d200941f3404d82960bd42494013809a004c4c780af002e17dc23580ca8027013400b8013019610340c48a6f0b760d7c12c826b05a213f41ec4013819601341f98011081a004c4ca8239133e01d2009c04d01960fcc0088013002e1034046815102ae107c1658075030e267c4f181c1013613f41f282af024208641c58b17084901d620f8075010a10bc01a408d809a032c1f98011011a0b3406880ab025a050409382c309de016c21480508157004c20680b500be107c0708709034e1c8c31f408d809a032c1f98011085e023405a835f038e04b2046c011010a0134206841f006a01d4111818701190096012849281170a9c234406f88a2043a026c0ab0bee01340be8919002e148c11b898f0dea05aa026c017015617dc2a480ab002e08dc2fb808b0c8605e4059804d0a4617a40378b2101c5013600b8523046e190c2f4898f01c627ec02680e6816702ac32185f702f2005c11b898f0116297405982dd1642120417880e2815702ac077808b13f6036405c825b0a020094078848d02d903c614b80e281b327ec1bf8959056902e605c89fb06de0b442e98309031201742bf40b993f6005c12c823b004a17b43258305056a0dba055c0ab011603d412d40ab81de0364089819f011604f421781890156107c03a831f092e02e407080f0827b03640b640b981720de2089c08b04b203d611e842f019503be045818d011602cc21780ef02d903c60da863e81df022c39281130195022e04580ef0bee152400b40ef8116190c065408b8116036609e82230e4a023612c81c50476068a045c13d01de023412f899304b6140411e808b004a02fe24680ca8117289c0b98a7f043a032c0c480b9091a0bf4187820f011603c425a827e811b04f4077839d002e03d412b813f017e02ac04680d90e660f740adc03505dd023600b817d14d60b6c182822907c2023205fc0bf0196125400880b9061104fe53f82ef01170e74045811881b302e406c8308827b04f439281c8827b03d40cf81b50233128436d40f587fe05b2077c0f504b608f4077825e81eb03d412b823b09fa02cc00b86f302320b44378816c823302cc1d683e7079a1bc406540f584b202cc077c0cb0b6a1b72073c41f027902ee25188a0817301a402e822c806b0c7c2f280b9066e0cac19888d2802f00d407380bb002e03d409680ef0acd03d60ab854081cf02ec00b80b50b1200cc017822b059a02ec017805b00b21c94072c5f712d60b0a05dc0bb006b00d420b40bb802e03d405d80cb05e60fca05dc0f5002e039405d83b30a3e04642458187035204fc07382c9019e1d0c020413f802e03d405d83b3023203940d4818700e9046607a801701760ecc28f80e50bee06a4408849b038608340e440bb85fe178405d824f07a103d606580f50c861d2424640f58196005c1ea80e50d0e0fcc07a8011030e021405c807481eb1244375847b08f20fa2073c0e10cd9039605a80f481730c6c193832f11b5025617a80ca810f0d34035407589361b2c24d866f093609f2020c03b1021005e00b807504b2097c02083810195010603a82590a06010400b40758e4a005c043807502d9021e0b6818106b20db200fc01f0c6101d60c082f506d901061e78017006b02e420e401f88460ff200bc017008200d412c896b04be140c27e85010476008400f801b05a6104c065401f803e00d412f804104b2140400b84fd029617dc4b58589044a2bdc1668a95009a12ac18e404d869201d2020c01f006a072400f80350bee013412c40358e4a007e00f8033003e005c020803100b601740b6872d0302192c00884e7006901062fb825f12d6039201ac33515260b7421784f2803f007c00b829502d9007e01a8041003e264c05f8091059222b200fc041006a08e400b89930156039c16e832302da06040c485f1012a021c00f81db02be1afc292404189b600d4343841b02b604fc4c9809d017e038404888ad05620102078c6990d8a1adc361850b03e5022e0db81ad0355019635384c280830b1c0d3863b0c72281c31e40358116105c00b80f10d0e05b4396818108ee021c032801f8be211dc187861f060e27d417e869307120d2c1b3823d08ba0c7c12d82c90122010401a8321125e24b449c801f1279021e04385da81e3105c00b80f1015605b439681810be20bf418789d3012f08540ef408b802e105c26d868701c205b4396818108ee17c404582cd012e25ec187861f060e27d434983890d5a0d9c36881188117005c23b8a2704160c3c116830701160c7c336433585ba130a032c06503bd0c6e49a833511a9046619f831f023218b20d5c8c1063623120d3c3a3034e06ac46643a3918e06cc4914265874609a413289048747240c49242e394520b8a1cac2251639039607284ca809b071411d804c81a30344166427f8f3209fc4074017802e0a2e01d88a2802f00ec00b41a985f20e74168831e82b7263c39a8b2480cb016c03240d189560e8c4d3839e80cb01940ae409b85e627c2042c42f0739005e00b83ff0195013611181a2802f005c20d80cb0e5a061c04d803309e21a5c07080d1017e0044343841b12da125c36d81a9036e0c7c4658703039a1f4a00bc0cb0302061c1918417002e00c40dd80850c96143c40888950db6) (ReplayFast.packedGroup 6 0x59442b403790e60fd439882ab05c6083c44e850d016a16740374027841e0a9400d81a5113a1e3c1718731110e143422882ab05fe009c42b8401064a20d403887070fba029401b871908ee0e6c05c821d022a0f0418180a3045a00c440289a3035d029642b86b5158a08344c48a3c80e3083c44e801b034a0a94171878f004e215c141862b0c4e21cc0d988a0804f0bfc3c787310556221c228850d031a21cc1fa83a900de09ac23a86b50316044459287dd00861c64038401b80361b6c10782a50882227407f829910ae0bdc05282d713d6144c1a38055024a01ca00dc78f0db6009c00d813901ce143439882ab01e31cc429188a101ea1c644518b4301e103d61da852308ee090427b813d047e0aa407a40e7827202d6191850d0e6221cc05a885705560fc42fe85dd071a09fc38c401b804e04e428680e7003606f40b8401b8a460ebc23b819b07362d7c00d83510ead05c645087310e32228c5b680f186ee11c451d87dc81cf039c1fa887281cf009c09c80a5016b14343988873055601ba052c3af03860bdc20e8057038a039c0cf406f84e604f42ad4065805e1a3a013c0270f1d00de1d38426804f1b6c0378139004e10041fa8857006e21ca013c06f04c2033414681390af2143439882ab0c4e18ac44388a10a2e009c078871908ee027c42b81b300ca21ca013c4510b9a0abc1b186570732009a04fc555048501be09c806f081e1a5a037c73102e2221c228869701e21c644508517016a215c04f80a500de096e2c98339108e27a44e940b588ee070c17b841d00ae0e6c05a41718e620aac286825b110e11442d985bd114217342d185f90a2e2d4c1be840504e60d8c45188730562135c30f8523151a05c41e0894904dd096e28688870b7a16dc2288697133a1ad209cc20f113904de1d7841d13fa04e4019839d026d090e23b82f700ae093c09a825b087501960f184a50e0e01920e1c1c30a72090c09c427f89ae11dc53b41b38802114c1f8827f14da17f42d085a307320e4c1c689b30b2a16e426f8a0d08ce029c2a541b1870a0c620d7c1b3036206bc467430785e60f0211dc351049208ea099c6410daa1a6c09986ce85ff199c32340438466146422280f90752010c30c84d70b5616c42e2858108da187217ec8950882215a038c6b500e2221a0ecca7506c20b9419c81d885d30ab438642e38f1e0a0c34b42db8efa0a0c34441f183e21dea05dc0bb073906ce49081b311750b0e08082dc857f1d8438787d8856f09cc1ce88f0829b19dc424814d0d55018e22d806311e908e620e823882c307fc1018161030d0ad606782cd156e048c0ff42af94922252154c33900350a9e22d8063073a09cc00f841d127900be20e80bd0012050c01780e0816b2d7c05a42a5912a10e44434299912a110c41a42978fba0a943c7428985121b9c153874085130aac15286fc80170e7417f841700150326064838c84ff10041d28453133109f622983628017002c191893504e7225425d8810848327441a5824883c709040f1415582aa2ae2136c417010109ae0ab8615016e1754076425f8a4600442c683b7002909760e98600810b101c042835482f305e414482870d75055605b815484b70bc4546834905c509660fc837284af012c2b58a10849303a4260423d8692005211dc2670c4908e60e18374846f0404054812684570d141c1836e81fb03f434241dd951a130c0ee801484470d14131421d88c226b4339421983da098a0b8c1710ac9083e24180ca841b03e4170417183ba05c2105c1730c8907ce0eb81930a8e0dec13141e3832a20120efc2850f05076e36982851599072601d80ca838f2af41b28289157d04261e886e9079d00460088108838b259c3a8418983120fea043c47d010d070e1d8829880e30aa403841bd84ba09320dbc449037906b6034871c81f70c5407d40bd817a27b207ec1d70cb60a8429f838901f906ae1248a66835325bc4f241a789ae186a0cdc4130736066a0cfc9fd13d610ec20e4037882a00da0cdc2f5074100de1d684a9006e122417a83ce831b0eb420a85230b1904de09b831e830f0adc27541838b3e123a0c0ca35019d05f60a882be82f31a5431f41458e2608940a2815709c626320a9c15305ea057c0e981fd058e05c20afc375002a0f341fb41538926066c304414b86761b0413d86ba81330d2c53b86b3063a0e3c033809880ef075c03b403b852a00ea099c3f910dd009e099802682830ce4187413f89fe130203fc9e700fd04f607887308227228c264889c81ff1ad422288948137100437f400b8136002a07ac83510ae2044136889481e3134c41a40b585ba02d400a40ef85ba1be400a40e9871e0c72073c34701c50396531834b063903664fd85d909810346010873081772c4c1b940ab8156227205cc47d016b078c04340b380b61caa055c4cf1069026e04d80ab109d02be54a871a812f131c04b84c081570b9c175882a81370ba4175881a811b223c229886c80cb077c03240878692131a011c0230865021607f8087066501d61658128809b0aec456402189a2227200bc73111461f7444a87cf148a215a009c013002e00842fb82370a4606ec13940218026008402680330baa055c05a812c809b01341cb80ca809b054c00880130ace1504017805b00b208ac16680e5058604a40c18003020a0c5416e80648043))) (q (q (ReplayFast.packedGroup 6 0x1a64b380ce806728441658a11075a0f44075804b0066033400a8103002627e400c804b019a063c52581590186079457e80690109030e00881d1034100ce0808033009628440f082cb019900ce019800d01a900ce08083ad018a005401981d30186036616381fc81ab0eb406240cf844a021a066c9bb0405031e00a85830cb9031617d83d28187097400140bd8226181400c87188173240424c8908816b0fd401d40b384f6004c32940af862e1e3a054c6490bf2121c305407b8b2a153c03d40a5802209dc3e7408988f2124a043c013010e0222051c1fd03a60052043c0cd0026021a050c11b03fd02660668091805a09e414080130f1d02360f58254805b004c008802d03de1cea016c08d050e00b2046c0110cbd021e00881c701b6004404340898022071c32a81750cc1020e0e782b905410206008814a80f70e9c10f405f925609a4488404f80220f0c17e801304f607c2016c0110f9d00a606f802906c1008e562878e8033020402581890b0e143c03d8019081617ec2b282c904ad006628780b50032284404886bc803300641658a4a803301ec201802d02a2056428780b50b0e02040fa808300d2084c10881b5010a0d6c00c81310206008c027805f083e09943604087838e1b6a042c39f06c1020e2c282c90ac9020602584770622170403d8573059605640a88a4b03a201ac1a28a4f137e274a03dc157010101de21c846280e7146c159865680df114456a81a706c501b60e581410859018e156867a80b7004428a405582b201aa022c71315ba08940c28145015d01060a48552807700ec009874a8077094440840378752115449f403588ee00340eb841300ee1ab4340403382fe0052018c263053d00ae0eb8477005500be4ea85010d6500ae043858303e5007618781ad1449006e28682ad0ba100660258055089619fc29440118026018c008801b006e161c01d84ad0a0600744b3859f091a148c247805b05a2279401789f3047e0b940ab80330492006423f807304520ad40b082bd008a021200cc9e5089a19641f68173035200c4076809d003200ac44a40198032028423285b70ae216541e5806f057d00ce323814703f601d2008c03b006e006c019858700c601ec044841f091a00443978015076e143c168839d13ca00d4124804080c700dc00e801b0076018c20b806d02ae161c30b85d50062020c096812903da02cc3118161015203bc07d40818a1e0f1405a406d882e00cc036839d02b501b6025857305920b2c0c08a4a80c7161c2da8375002a1074056815702a9016e1e080a2805f0bcc18380a2803b00bc00e803700360204017806d0a46007400d80370076016c027808d019e1b6418985ad13e60294061848d05a22794124818700c619a4076408d807600bc00e839d0066107c0ad408989fe11e4046402f80da006c01b803b0b0e143c01740818a3e01c2031c2c500c5016e51a819d00b6088439e406d80da007401d80810b4a09b2040c06d003a006c01b803b01020be458f80a48103161c20b830b0b3e060c040809d011202e42ea8957037e058404c8371067200ac177889510ae12cc44340b9859203ca044c0cf033a06e40dd8069059a022418f82ee816b161c00a40a587820be403880a3802a0cb424e827080db007401d817900da02d422980d50b2a16dc1718132803b006c01b803b00f60072046c523078205aa03dc5870b6a00be00a804f0146067200ec01b006e00bc01d81e70b0e16d42ce843b00f62ae407680090baa0074015808d05de128c36d401d873a098400e80a1805609ca03dc2c90596033c51a806280e311ec0bf8492805f00dc01d8071026e00bc052866e80e300dc20e86df00560a9a036c1db0171018e03d873c806f00ec1078037027100ee015801b007604e4291871300c601b40f184a50e0e08140f28477073617c406c82f90e5e0edc12483ea80db018c11281850e260e7413985eb032a065c036817d0bbe0214038841f04bd01c60cd815303c901b60c285eb032e0654036805f0142107c06288f080db1c4c0c2852303361bb40f240638e26078c252870703ca11dc39b85f0809f148c196403b807600ac439403b80c600ec066802b10ae1e3c313862b112a2284027881080c700ec00d8063030a11d43898225030a161c14a8395030e188a031c20f00562272027c441036500ee00d80cb00c6013c0c2803b044a1c4c2f582a702fa06540cb80c70262008c0f2810308ee08ec00a40638036032c201804f8036018c0278419018a1a1c03681850076028415b406d841e081c03280ab1116219c35787850d1e114c1fc82e880cb083c346404f80c6006c032818515ba00ec20e82a7017a0024027406580c6006c03281c9083a05dc127810880cb083c03282a680c701c4343801b0832089406581850e26089c2f58167032e018c073813100da03c40c381e504120b34085815c81cf0314167845b081223d2031c687018a1064050806301ce04c4078c477048101c603880ca80df01bc36640e786ee138447b40d588321a1c06280a111ea28340a1814d11d902e616d86d4816b035433e401b8056006a052c66d050e1d2a00dc01b102101c620e81c280df0a143af403783be1b5a00dc02b00362252013c47111f5006e3c7850d004e006c107889d05c61cc4155806f006e0814078406f841e227422080ff0532) (ReplayFast.packedGroup 6 0xde04c8603005900ce26c8517004e1bbc29b40298016046a006c46d09da01ba001c001026e002c0018011020203dc0548013096e002422881310242037c170851b08da16bc2fe853509ae0772004c1050011001e08d80af055614da000cb250016000c06a800100ba001c52980290066033c11b85bf05ba003408a40338016000c292803705ba005428282d5010900a62808583010a003617980ca800f055c0674001964a002c001800d0012045c0148129024e0274019833906d200ec02c804700fa01e40c38039027a0d4c16c82d300c20fb4020829f054612f4000814b021e034c0168603132a12dc003813902760aac4a74001851e0f5c0ad80b30132054c05c808f025e22d448b8001122901060058003001a00a4094803306d200ec03c8009008e0d4c16982d900c20fb402c81870672049c04e8a810296043c069802d0c0604c201dc0d50ce20144018824700c900ce0058003001a00a40058003006600de11b80ce80670b7418e40098016000c006800902f2060c0c0838f027d003631082a30542140410d40098016000c00680d5005204a409385650b060054151811302ce08dc0208009030200b403c84bf01260f7c070402982a20152006c16902ee0602005c02901de00a408280c7006600a40828083058200ec0068263070e03ec00540338052041414f850300e900a60198069051600a401c8033026e00dc5928120806f051419e8451001a016c23785090a3600dc27a822f149a0a7c2d782b10bfa17ba014c03301d600a2034c1d713aa0a842808068806704dc006805b0a12004400980af01760a2c23780c1009600cc0e98601058e0332019c00d00b6142407b8011002602bc05d828b08de030401980df88a20484098851b0462037a019c0330d0608e206fc3a7130e184a060c28b08721144090851b046200de0a2833d127e00dc1d38147006604c205dc45101ee02ec32d853f0672135c4e285af0bfa14d428b815a81770b0c034407b8872062403d407581060b040c080a101be0e1c094826303ee0a8201dc16300760282014c04b00261af40958083058201d40ab82c900521214066829f0176091c08180c081d7075c0258a4b058e03f201ec451026d00360068105031e00f41c380c7830205a40b380c6807b041404182c100d600c413180eb0a0614041238245054207e40c0872f092500ee0b5817100d500360ad803b001a05341458471003200e405e871315ba072c01e81530972173c0a2858f14e1063e08281830226028416f80c6830704140c14143874a0f2204bc06700ba06c201dc03b023100e621c843d0285003e0bd8097030203fc0078038831b05ec0c1403b894600ea0c5c30100750626200803a830f108423040a1886602820c1c4350141060621b80a082fb0d0c050417b869602820bcc34f0141042e08580a082ef0d440504175868e02820b8c457014105ae22c80a0821b04340504105820a02820b4c3bb0141059e1de80a082c70ed405040378a3200da031c50d00c502ce10b80b281930fbc06440c585ea03120a4c0810291032622080c8807f143401f88a48137104c172809b007505860a08445026d03b613a803a817f03b405f403f81da00fa04ac0ed0129057e0768296817b03b405e415d81da0a62011c0ed0045056e07688a082b303b4144400b81da002a0aac0ed1589054e0768272827b03b409e40ab81da02aa068c0ed01a1005e0768016804303b4010414d81da0dda003c0ed000d052e0768b64829303b4146414781da21ca0a2c0ed1069050e0768828828303b435a413b81da1d8209cc0ed0e2104de0768894826703b43ee413181da215a096c0ed0c0904962d3884706ae265a091c0ed0e31048607687ce823703b43984115860a0d042b1408985e60222089c2670141044629281aa8213113438280a081db0044076410385e2057a07fc431014103ee54880a081eb0b9c01d4005929e00141b140f38a7e075c262837b044503c607b81cb00ea292a077c04b014203ac082808305821af403582c906860eaa030c0610075039607280a081db004c01d849f07b602ba02dc01300b503ae0a889e08143221c05080130ee9039e175803a80f7114403d40b1873a143405888a681b70e9419440b181621dea06ac2450e2d02e605c890c819f026401640c587621562061c38f0da102fe419870b039a1f52036c43f0afa169c07c806d027502ce0d1856902d22a3a058c411007502a600980ae814b0acc11a85090a360e9422989b307de02a40c840818026069404081a5012902860088544805b00b40598696812b02bc05281188123142c2f3407b80f607642db88f8807f1d54351803f0dcd021e2668198806b061401a4085868a08ac26040698a8e075c10c4065847a0dba019c03300d204ac025896700220214009896700ca024434b4085808a021a034c0cb00d20eb41e7808502f605fc14a4085875a01a41e78095075a00cc0588069002a0f3c05081510d7a0212050c03301620054050816314c6012c11480cc81430eb40588069002a0f3c05f895b07c6028205fc3ad006602c4034801505820f3c4b2896101430d84042c5870bc101a605880690e66032a034c3cd017d00ce0198121024a259c00880cf01420b32019c3ad07a602541d683d312ce0044019806905f602140c28086810b080c0fe812309c5)) (q (ReplayFast.packedGroup 6 0x4da004c003000e0534002802d02b6145c000828b08e2009406582f708ea01fc02b8185015a005409180e302ea0ce40a58a548007009400980030196001401682f708ea015c0c28135016e10ec008811101c5000e0028007029a13840128013005a04b406580b1002201140ac860302c2000c05f814702de04da003c0cf004a0014003809f0195001e0088153073a0094002802d00120c2c0058013019601140a38137000e057409e860300a600fc076400b82b60014016841d003e0e740a989370316051a004c00508fa002400580c50195002e002802d012e0c32004c2d30be2032a002c0050026001e057815f055a0aac0148140800b001c0008137009e04c428580090bba166c0028147141a02744c98022800b04c4285804f001204dc2eb85a7000e008400881210a36002c22883a715aa0b84092833901ee08bc01780050515002e00380210022048402781310a16002429985750002006c0b98013015e008c5934007815204cc0988007028204dc285804f0012175c2d3820d0bba166c2de85f90a6616040aa8a0d0022051c09081630015001e099804f000e04c428580090a661604006804b0022048414880f1135d0036099800d0022005a006c11b0262142c004804f026e001c0218073011603dc00c4007804a001c00e8131028a111c2858009026e003c0088035024200340998191028d003e0048131028a111c09b850b0bba166c02d82ed028e0044006c009002604c40a28447015e0074003813703ce142c2de85f90a66160409082310a3600340b1800b026600a400d81730061002e4d7800f08e5001e0658131028a111c28580090bba166c00e8013015e03d400581330022048428d85330b020acc1488629000d002e00080210282002c0a3401d80260514098801d00b6002428584470ba2170c21585dd0b3602bc0198252803b0a2c0988145088e142c00480810026046400e80390e25007605781310a1600240a284470ba2171c2d9815b023611c404381cb039a04cc0108a13028e036c090401982f606340c084ff0491003e07b844d01410026004813d0102004409680ab0242046423b851b0be200d456e851f026600cc0a9897513ea04dc1598077002a0924013400b814e050a004c00900b61324145813101a2039c00980af0066003c099800b0022050409082310e3e082c04a400f8012016c264828b01a200cc09b8013015e04c4073852d0a5e00640a0807b009605ec1b88391008604dc159851b001e04242af40198466184438f8593002202540b9857d024208943068290801f05ec0a38137014a04cc07986b30cb613fc06180fe801300640a08131001214b42978013015e008c00e80210236048c09984770466003c1d380f900da15742b7808d023d007609b81e700320504098848306ba0074257802b0076135409980370aee04741498148803b004409080190026008c270814d012a06143898225044e00cc2b481c1003a23bc13488ea803b13842f9805e8033010400c8001001204c405e8137007a11440248ad506720074019841305ca286c2c98847008d01262d785fd008f11cc021c011024101060008132801300240a38323008204cc05e814102620e9409b828b099a046c2958011024214844eb80af004608c450681b70b2605cc2d3853d003612c4526404180120a2c266811b028e0c4405e81370262008c50685930022211c27d81208013051c0988041026e00240bd89d309ae010c17280c8808705ec4e98477098e0854249804706e6289400080dc80130c8c098852d00120b942f84009826e051c227800880830064295814700560c440a08133015e00ec09b8043006f11dc0bd89d3098e00dc00a816701d203fa007c163001d00ee23b807102fe075401d403785e609640444033826e06240984031828204840a2813100460ab41188b290121006e00d810b00b2019c018850305760a840eb828b0396013405782450a02041c005816103020ce43978493006e016a00dc01b0442073c0fe401b8082006c4b58a8b051602bc019805b03fa140c005816103960a6c0c08339006f00dc55d4041803600cc112816c80671404247401b92d602bc005816100660a2c0a081370082016c024812d0036018c2e385f90cc6056a024c08900920b1c14e829f03a6043400a40498406028c024810d02ce01ac0be8180808302bc0058141055a0a2c2868161099216cc2cb8041028e00b4098802301ce06241e540418016058405781410516132403185f9055a143422989b30562025411280b5029e0b32019c1d701b2064a010c001004100361d3800d0be9008609b80a9002204841188141023600b40988155049609342868161004216cc4c082550196010414585dd0ac2056c001803303d20ee2020c50d0b66260412a81730135008600881210a3604dc08d802d026202a40aa81610042048c02083a708a20624087825b078d011e0bd836e8083034409e803d88ee0392016c02d019500ee100836b098d00de1568140805b00b420a80ce805b277c067802d08be02b417a8757004900b604c8037005900e60e58002806f1054293848e804f05a407f400982b614740c584a68007056c013828a8003000401b80028003002c09e8009006e04c40148001015203dc155803d01ad009e0a68026806f032c0b2800b006d00362ee85af0019) (ReplayFast.packedGroup 1 0xcf0196001c004812d000605342708005005a056c28b800102c2009400980b100220114126814704fa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17159 : (runProg 6 (evenMask 217) (s17159,get4 s17159 0) p17159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h52 h56 h63 h64 h66 h69 h75 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17159 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1127 u94 94) u118 118),Z2253,(R Z4002 u100 100)⟩,⟨⟨(R u71 Z365 71),(R (R Z5830 u115 115) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1404 28),(R Z2556 u115 115),Z4877⟩,⟨⟨Z631,(R Z7222 u75 75),Z631,Z631⟩,Z1773,(R u121 Z2962 121),(R (R (R Z5255 u56 56) u100 100) u120 120)⟩,⟨Z899,(R u71 Z2012 71),Z3596,Z5404⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5729 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u96 Z1210 96),Z2295,(R (R (R Z4698 u56 56) u115 115) u120 120)⟩,⟨⟨Z452,(R (R (R (R Z5866 u56 56) u115 115) u120 120) u124 124),Z452,Z452⟩,(R (R Z1497 u94 94) u125 125),(R u52 Z2675 52),(R (R Z4949 u56 56) u120 120)⟩,⟨⟨Z679,Z7519,Z679,Z679⟩,Z1827,(R u57 Z3034 57),(R (R (R Z5295 u56 56) u112 112) u120 120)⟩,⟨(R Z968 u115 115),(R (R (R Z2082 u100 100) u112 112) u120 120),Z3718,(R Z5457 u112 112)⟩⟩,⟨⟨⟨Z268,(R Z5763 u115 115),Z268,Z268⟩,(R u121 Z1276 121),(R u62 Z2360 62),(R Z4766 u124 124)⟩,⟨⟨(R Z490 u66 66),Z6811,(R Z490 u66 66),(R Z490 u66 66)⟩,Z1590,(R (R Z2766 u118 118) u125 125),(R (R Z5099 u56 56) u120 120)⟩,⟨(R u71 Z739 71),Z1898,Z3351,(R Z5338 u124 124)⟩,⟨(R Z1017 u92 92),Z2145,Z3778,(R (R (R Z5491 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R (R Z5799 u56 56) u112 112) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1341,(R (R Z2451 u112 112) u127 127),(R Z4811 u124 124)⟩,⟨⟨(R u28 Z565 28),Z7028,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u65 Z1704 65),(R (R (R Z2872 u115 115) u120 120) u127 127),Z5202⟩,⟨(R u65 Z843 65),Z1948,Z3456,(R Z5380 u124 124)⟩,⟨(R Z1072 u69 69),Z2223,Z3861,(R (R (R Z5660 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5699 u56 56) u100 100) u115 115) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1149 7),Z2257,(R Z4246 u124 124)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1414 28),Z2585,(R (R Z4887 u112 112) u124 124)⟩,⟨⟨Z638,(R Z7273 u75 75),Z638,Z638⟩,(R (R Z1814 u100 100) u115 115),(R u62 (R u57 Z2970 57) 62),(R (R Z5265 u56 56) u120 120)⟩,⟨Z908,(R u71 Z2019 71),Z3647,(R (R Z5410 u115 115) u124 124)⟩⟩,⟨⟨⟨Z163,(R (R Z5736 u112 112) u124 124),Z163,Z163⟩,(R u96 Z1222 96),(R Z2318 u61 61),(R (R (R Z4722 u56 56) u120 120) u124 124)⟩,⟨⟨Z467,(R Z6731 u75 75),Z467,Z467⟩,(R u62 Z1510 62),(R u52 Z2682 52),(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7627,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1831,(R u52 (R u28 Z3091 28) 52),(R (R (R Z5304 u56 56) u115 115) u120 120)⟩,⟨Z976,(R u57 Z2095 57),Z3735,(R Z5466 u112 112)⟩⟩,⟨⟨⟨Z289,(R (R Z5772 u112 112) u124 124),Z289,Z289⟩,Z1282,(R u62 Z2367 62),Z4784⟩,⟨⟨Z514,Z6817,Z514,Z514⟩,(R u128 (R u96 Z1642 96) 128),(R u62 Z2777 62),(R (R (R Z5135 u56 56) u100 100) u120 120)⟩,⟨(R u71 Z751 71),Z1903,Z3375,(R (R Z5356 u100 100) u112 112)⟩,⟨(R (R Z1022 u92 92) u116 116),Z2161,Z3803,(R (R (R Z5500 u56 56) u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5807 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 Z1349 28),(R Z2478 u64 64),(R (R Z4842 u100 100) u112 112)⟩,⟨⟨Z587,(R Z7049 u75 75),Z587,Z587⟩,Z1724,(R u57 Z2935 57),Z5211⟩,⟨(R u65 Z851 65),Z1954,Z3531,Z5386⟩,⟨Z1082,(R Z2240 u75 75),Z3874,(R (R Z5665 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1167 71),Z2261,(R (R Z4541 u56 56) u120 120)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1469 u61 61),(R (R Z2610 u116 116) u122 122),(R (R (R Z4895 u56 56) u115 115) u120 120)⟩,⟨⟨(R Z647 u69 69),(R Z7289 u75 75),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1819,(R u63 (R u57 Z3019 57) 63),(R Z5275 u124 124)⟩,⟨(R Z916 u66 66),Z2030,Z3696,(R Z5443 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z5747 u56 56) u120 120),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u57 Z1239 57),(R (R Z2342 u110 110) u125 125),(R Z4749 u124 124)⟩,⟨⟨Z473,(R Z6760 u75 75),Z473,Z473⟩,Z1553,Z2725,(R (R (R Z5048 u56 56) u115 115) u120 120)⟩,⟨⟨(R u7 Z710 7),Z7798,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u52 Z1835 52),(R u62 Z3193 62),(R (R (R Z5310 u56 56) u120 120) u124 124)⟩,⟨(R u28 Z984 28),(R u121 Z2117 121),Z3741,Z5475⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z5780 u56 56) u115 115) u120 120),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u28 Z1300 28),(R u63 Z2404 63),Z4793⟩,⟨⟨(R u28 Z549 28),Z6856,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u65 Z1689 65),(R u62 Z2790 62),(R (R Z5169 u56 56) u120 120)⟩,⟨(R u96 Z787 96),Z1914,Z3422,Z5369⟩,⟨Z1053,(R (R Z2185 u110 110) u122 122),Z3811,(R (R (R Z5529 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5812 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1390 u75 75) u92 92),(R u57 Z2518 57),(R Z4861 u112 112)⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z7163,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,Z1743,(R u57 Z2941 57),Z5216⟩,⟨Z859,(R (R Z1974 u110 110) u118 118),Z3564,Z5391⟩,⟨Z1101,Z2244,Z3878,(R (R Z5673 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5714 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1174 71),(R (R Z2291 u112 112) u124 124),(R Z4642 u124 124)⟩,⟨⟨(R u65 Z431 65),(R (R Z5857 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1487,Z2632,(R Z4909 u100 100)⟩,⟨⟨Z654,Z7367,Z654,Z654⟩,Z1823,(R u63 (R u57 Z3030 57) 63),Z5288⟩,⟨Z954,Z2048,Z3712,(R Z5450 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5755,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u121 Z1268 121),(R u62 Z2351 62),Z4758⟩,⟨⟨Z482,Z6790,Z482,Z482⟩,(R u96 Z1581 96),(R Z2741 u61 61),Z5073⟩,⟨⟨(R u7 Z720 7),Z7827,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1871,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5324 u56 56) u120 120)⟩,⟨Z997,(R u121 Z2125 121),Z3760,Z5484⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5790,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2440,Z4803⟩,⟨⟨(R u28 Z558 28),Z6865,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u65 Z1698 65),(R u63 Z2836 63),(R (R (R Z5184 u56 56) u115 115) u120 120)⟩,⟨(R u96 Z798 96),(R Z1922 u69 69),Z3445,(R Z5375 u112 112)⟩,⟨Z1060,Z2210,Z3835,(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z5821 u112 112) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1397 28),(R u121 Z2541 121),Z4868⟩,⟨⟨Z609,(R Z7179 u75 75),Z609,Z609⟩,(R (R Z1760 u66 66) u100 100),(R u121 Z2955 121),(R Z5223 u100 100)⟩,⟨Z892,(R u7 Z1987 7),Z3583,(R Z5397 u112 112)⟩,⟨Z1108,Z2249,Z3882,(R (R Z5680 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5693 u100 100) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1128 u94 94) u118 118),Z2254,Z4033⟩,⟨⟨(R u71 Z366 71),(R (R Z5832 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1408 28),Z2560,(R (R Z4880 u56 56) u120 120)⟩,⟨⟨Z632,(R Z7223 u75 75),Z632,Z632⟩,Z1788,(R u121 Z2963 121),(R (R Z5256 u100 100) u124 124)⟩,⟨Z901,(R u71 Z2013 71),Z3606,(R (R Z5405 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5730 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u96 Z1213 96),Z2304,(R (R Z4710 u56 56) u120 120)⟩,⟨⟨Z453,(R (R (R Z5869 u56 56) u120 120) u124 124),Z453,Z453⟩,(R (R Z1498 u94 94) u125 125),(R u52 Z2676 52),(R Z4950 u124 124)⟩,⟨⟨Z680,Z7584,Z680,Z680⟩,(R u52 Z1828 52),(R u121 Z3060 121),(R (R Z5296 u112 112) u124 124)⟩,⟨(R Z969 u115 115),Z2083,Z3719,Z5460⟩⟩,⟨⟨⟨Z269,Z5764,Z269,Z269⟩,(R u121 Z1277 121),(R u62 Z2362 62),Z4769⟩,⟨⟨(R Z491 u66 66),Z6812,(R Z491 u66 66),(R Z491 u66 66)⟩,(R Z1605 u127 127),(R (R Z2767 u118 118) u125 125),(R Z5127 u100 100)⟩,⟨(R u71 Z740 71),Z1899,Z3355,(R Z5353 u100 100)⟩,⟨(R (R Z1018 u92 92) u116 116),Z2154,Z3780,(R (R Z5492 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5800 u112 112) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u28 Z1344 28),(R (R Z2452 u112 112) u127 127),(R Z4838 u100 100)⟩,⟨⟨(R u28 Z566 28),Z7031,(R u28 Z566 28),(R u28 Z566 28)⟩,Z1706,(R (R (R Z2873 u115 115) u120 120) u127 127),Z5204⟩,⟨(R u65 Z845 65),Z1949,Z3469,Z5382⟩,⟨(R Z1074 u69 69),(R Z2237 u75 75),Z3866,(R (R Z5661 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1158 71),Z2258,Z4330⟩,⟨⟨(R u71 Z370 71),(R (R Z5841 u112 112) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u28 Z1417 28) u32 32),Z2596,Z4890⟩,⟨⟨Z641,(R Z7284 u75 75),Z641,Z641⟩,(R (R Z1815 u100 100) u115 115),(R u62 (R u57 Z2971 57) 62),(R Z5266 u124 124)⟩,⟨(R Z911 u66 66),(R u71 Z2021 71),Z3672,(R (R Z5412 u56 56) u120 120)⟩⟩,⟨⟨⟨Z184,(R Z5741 u124 124),Z184,Z184⟩,(R u96 Z1225 96),(R Z2319 u61 61),(R (R (R Z4723 u56 56) u120 120) u124 124)⟩,⟨⟨Z469,Z6733,Z469,Z469⟩,(R u62 Z1518 62),(R u52 Z2686 52),(R Z5019 u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7629,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u52 Z1832 52),(R u62 Z3188 62),(R (R Z5305 u115 115) u124 124)⟩,⟨(R u28 Z978 28),(R u57 Z2099 57),Z3737,Z5467⟩⟩,⟨⟨⟨Z293,Z5775,Z293,Z293⟩,Z1288,(R u62 Z2368 62),(R Z4787 u100 100)⟩,⟨⟨Z515,Z6825,Z515,Z515⟩,(R u128 (R u96 Z1652 96) 128),(R u62 Z2780 62),(R (R Z5136 u100 100) u124 124)⟩,⟨Z758,Z1905,Z3382,(R (R (R Z5360 u56 56) u100 100) u120 120)⟩,⟨Z1023,Z2162,Z3805,(R (R Z5503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z5808 u56 56) u115 115) u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1378,(R Z2480 u64 64),(R Z4845 u100 100)⟩,⟨⟨Z590,(R Z7052 u75 75),Z590,Z590⟩,Z1726,(R u57 Z2936 57),Z5212⟩,⟨(R u65 Z853 65),Z1957,Z3534,(R (R Z5387 u56 56) u120 120)⟩,⟨Z1095,(R Z2241 u75 75),Z3875,(R (R (R Z5669 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5709,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1169 71),Z2262,(R (R Z4637 u56 56) u120 120)⟩,⟨⟨(R u65 Z421 65),(R (R Z5848 u112 112) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1470 u61 61),(R (R Z2611 u118 118) u122 122),(R (R Z4898 u56 56) u120 120)⟩,⟨⟨(R Z649 u69 69),Z7304,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1820,(R u57 Z3021 57),Z5279⟩,⟨Z938,Z2035,Z3707,(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z5748 u124 124),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u57 Z1242 57),(R (R Z2344 u110 110) u125 125),Z4752⟩,⟨⟨Z476,(R Z6761 u75 75),Z476,Z476⟩,(R u63 Z1566 63),Z2731,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨(R u7 Z713 7),Z7799,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1836,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5317⟩,⟨(R u28 Z987 28),(R u121 Z2119 121),Z3756,(R Z5479 u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z5783 u56 56) u120 120),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u28 Z1302 28),(R u63 Z2407 63),(R (R Z4796 u56 56) u120 120)⟩,⟨⟨(R u28 Z552 28),Z6858,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u65 Z1692 65),(R u62 Z2792 62),(R (R (R Z5175 u56 56) u112 112) u120 120)⟩,⟨(R u96 Z790 96),(R Z1919 u69 69),Z3425,(R (R Z5370 u56 56) u120 120)⟩,⟨Z1054,(R (R Z2187 u110 110) u122 122),Z3823,(R (R Z5530 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R (R Z5814 u56 56) u120 120) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1391 u75 75) u92 92),(R u57 Z2524 57),Z4862⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z7164,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,Z1744,(R u57 Z2945 57),Z5218⟩,⟨Z864,(R (R Z1975 u110 110) u118 118),Z3566,Z5393⟩,⟨Z1102,Z2245,Z3879,(R Z5676 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5715 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1175 71),(R (R Z2292 u100 100) u124 124),(R (R Z4665 u112 112) u124 124)⟩,⟨⟨(R Z436 u75 75),(R Z5858 u124 124),(R Z436 u75 75),(R Z436 u75 75)⟩,Z1490,(R u52 Z2668 52),(R Z4919 u124 124)⟩,⟨⟨Z663,Z7392,Z663,Z663⟩,(R u52 Z1824 52),(R u63 (R u57 Z3031 57) 63),(R (R Z5289 u56 56) u120 120)⟩,⟨Z964,(R Z2053 u56 56),Z3713,(R (R (R Z5451 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5758 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u121 Z1270 121),(R u62 Z2354 62),Z4759⟩,⟨⟨Z485,Z6803,Z485,Z485⟩,(R u96 Z1582 96),(R Z2744 u61 61),(R (R Z5085 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),Z7834,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1873,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5325 u124 124)⟩,⟨Z999,(R u121 Z2126 121),Z3762,(R (R Z5485 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5793 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2448 u112 112) u127 127),Z4807⟩,⟨⟨(R u28 Z560 28),Z6874,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u65 Z1700 65),(R u63 Z2839 63),(R (R (R Z5190 u56 56) u120 120) u124 124)⟩,⟨(R u96 Z801 96),(R Z1923 u69 69),Z3446,Z5376⟩,⟨Z1064,Z2212,Z3837,(R (R (R Z5578 u56 56) u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5824,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1398 28),(R u121 Z2542 121),(R Z4869 u112 112)⟩,⟨⟨Z620,(R Z7185 u75 75),Z620,Z620⟩,(R (R Z1761 u66 66) u100 100),(R u121 Z2956 121),(R (R Z5232 u56 56) u120 120)⟩,⟨Z894,(R u7 Z1996 7),Z3585,(R (R (R Z5400 u56 56) u112 112) u120 120)⟩,⟨Z1114,Z2250,Z3883,(R (R (R Z5684 u56 56) u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5695 u56 56) u100 100) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1135 7),Z2255,(R Z4042 u124 124)⟩,⟨⟨(R u71 Z367 71),(R Z5833 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1409 28),(R u52 Z2563 52),(R Z4881 u124 124)⟩,⟨⟨Z635,(R Z7261 u75 75),Z635,Z635⟩,Z1802,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5258⟩,⟨Z903,(R u71 Z2016 71),Z3613,(R Z5406 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5734 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u96 Z1219 96),Z2313,(R Z4714 u124 124)⟩,⟨⟨Z456,Z6081,Z456,Z456⟩,(R u62 Z1507 62),(R u52 Z2680 52),(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨⟨Z683,Z7601,Z683,Z683⟩,Z1829,(R (R (R Z3069 u115 115) u124 124) u127 127),Z5299⟩,⟨Z970,(R u57 Z2086 57),Z3722,(R Z5462 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z5766 u124 124),Z287,Z287⟩,(R u121 Z1279 121),(R u62 Z2364 62),Z4774⟩,⟨⟨(R Z492 u66 66),Z6813,(R Z492 u66 66),(R Z492 u66 66)⟩,(R u96 Z1640 96),(R (R Z2769 u118 118) u125 125),(R Z5128 u100 100)⟩,⟨(R u71 Z745 71),Z1900,Z3357,(R Z5354 u100 100)⟩,⟨(R (R Z1020 u92 92) u116 116),Z2157,Z3795,Z5495⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5803,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1346 28),(R Z2475 u64 64),(R Z4839 u100 100)⟩,⟨⟨Z583,Z7033,Z583,Z583⟩,Z1712,(R (R Z2874 u115 115) u120 120),(R (R Z5205 u56 56) u120 120)⟩,⟨(R u65 Z847 65),Z1950,Z3475,(R Z5383 u112 112)⟩,⟨(R Z1075 u69 69),(R Z2238 u75 75),Z3868,(R Z5663 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5702 u56 56) u100 100) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1161 71),Z2259,(R Z4362 u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5844 u56 56) u112 112) u115 115) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u28 Z1419 28) u32 32),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4891 u56 56) u120 120)⟩,⟨⟨Z644,(R Z7286 u75 75),Z644,Z644⟩,(R (R Z1816 u100 100) u115 115),(R u62 (R u57 Z2972 57) 62),Z5271⟩,⟨(R Z913 u66 66),(R u71 Z2022 71),Z3675,(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R (R Z5744 u56 56) u115 115) u120 120),(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1231 u120 120),(R Z2320 u61 61),(R Z4739 u100 100)⟩,⟨⟨Z470,Z6744,Z470,Z470⟩,(R u62 Z1519 62),(R (R u52 Z2691 52) u56 56),Z5032⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z7727,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1833,(R u62 Z3191 62),(R (R Z5307 u56 56) u120 120)⟩,⟨(R u52 (R u28 Z979 28) 52),(R u121 Z2112 121),Z3738,Z5469⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5776 u56 56) u120 120),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u28 Z1289 28),Z2401,Z4790⟩,⟨⟨Z546,Z6835,Z546,Z546⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u62 Z2781 62),(R (R Z5154 u56 56) u120 120)⟩,⟨Z771,Z1908,Z3385,(R (R Z5361 u100 100) u124 124)⟩,⟨Z1032,Z2177,Z3806,(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5809 u115 115) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1388 u75 75) u92 92),Z2507,(R (R (R Z4846 u56 56) u100 100) u120 120)⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z7078,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,Z1729,(R u57 Z2939 57),Z5214⟩,⟨(R u65 Z854 65),Z1963,Z3550,(R Z5388 u124 124)⟩,⟨Z1098,Z2242,Z3876,(R (R Z5670 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5710 u112 112),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u71 Z1171 71),Z2272,(R (R Z4638 u56 56) u120 120)⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1472 u61 61),(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4899 u124 124)⟩,⟨⟨(R Z651 u69 69),Z7327,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u52 Z1821 52),(R u57 Z3022 57),Z5281⟩,⟨Z945,Z2041,Z3708,(R (R Z5447 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u57 Z1248 57),(R (R Z2345 u110 110) u125 125),Z4753⟩,⟨⟨Z478,Z6774,Z478,Z478⟩,(R Z1574 u32 32),Z2735,(R (R (R Z5054 u56 56) u120 120) u124 124)⟩,⟨⟨(R u7 Z716 7),Z7808,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u52 Z1837 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5318⟩,⟨(R u52 (R u28 Z988 28) 52),(R u121 Z2121 121),Z3758,(R Z5481 u112 112)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5784 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1313,(R u63 Z2413 63),(R Z4797 u124 124)⟩,⟨⟨(R u28 Z554 28),Z6859,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u65 Z1694 65),(R Z2795 u56 56),(R (R Z5176 u112 112) u124 124)⟩,⟨Z795,(R Z1920 u69 69),Z3427,(R Z5371 u124 124)⟩,⟨Z1056,(R (R Z2188 u110 110) u122 122),Z3830,(R Z5540 u124 124)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5819 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1392 u75 75) u92 92),(R u57 Z2525 57),(R (R Z4865 u56 56) u120 120)⟩,⟨⟨(R Z598 u92 92),Z7167,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1746,(R u57 Z2947 57),(R (R Z5219 u56 56) u120 120)⟩,⟨Z882,(R (R Z1976 u110 110) u118 118),Z3570,(R (R Z5394 u56 56) u120 120)⟩,⟨Z1103,Z2247,Z3880,(R (R (R Z5677 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5725 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1182,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z440,(R (R (R Z5860 u56 56) u120 120) u124 124),Z440,Z440⟩,(R (R Z1495 u94 94) u125 125),(R u52 Z2669 52),Z4933⟩,⟨⟨Z675,Z7480,Z675,Z675⟩,Z1825,(R u57 Z3032 57),(R Z5290 u124 124)⟩,⟨(R Z966 u115 115),(R (R (R Z2077 u100 100) u112 112) u120 120),Z3715,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5759 u124 124),Z247,Z247⟩,(R u121 Z1271 121),(R u62 Z2356 62),(R Z4761 u112 112)⟩,⟨⟨(R Z487 u66 66),Z6806,(R Z487 u66 66),(R Z487 u66 66)⟩,(R u96 Z1584 96),Z2761,(R Z5090 u100 100)⟩,⟨⟨(R u7 Z723 7),Z7843,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1879,Z3323,(R Z5328 u100 100)⟩,⟨Z1002,(R u121 Z2128 121),Z3763,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5794 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1339 u94 94) u122 122),(R Z2449 u112 112),Z4809⟩,⟨⟨(R u28 Z562 28),Z6880,(R u28 Z562 28),(R u28 Z562 28)⟩,(R u65 Z1701 65),(R u63 Z2840 63),(R Z5196 u100 100)⟩,⟨(R Z806 u112 112),Z1924,Z3451,Z5378⟩,⟨Z1067,Z2217,Z3840,(R (R (R Z5584 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5825 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1402 28),(R u121 Z2550 121),(R Z4874 u124 124)⟩,⟨⟨Z628,(R Z7198 u75 75),Z628,Z628⟩,(R (R Z1762 u66 66) u100 100),(R u121 Z2957 121),(R Z5233 u124 124)⟩,⟨Z895,(R u71 Z2007 71),Z3589,(R (R Z5401 u112 112) u124 124)⟩,⟨(R (R Z1124 u94 94) u118 118),Z2251,Z3885,(R (R Z5685 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5696 u100 100) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1137 7),Z2256,Z4238⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1410 28),Z2566,(R (R (R Z4886 u56 56) u112 112) u120 120)⟩,⟨⟨Z637,(R Z7262 u75 75),Z637,Z637⟩,(R Z1813 u100 100),(R u62 (R u57 Z2966 57) 62),(R Z5261 u112 112)⟩,⟨Z905,(R u71 Z2018 71),Z3620,(R (R (R Z5409 u56 56) u115 115) u120 120)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5735 u56 56) u112 112) u120 120),Z162,Z162⟩,Z1220,(R Z2316 u61 61),(R (R (R Z4721 u56 56) u120 120) u124 124)⟩,⟨⟨Z459,Z6685,Z459,Z459⟩,(R u62 Z1509 62),(R u52 Z2681 52),Z5008⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7623,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u52 Z1830 52),(R u52 (R u28 Z3080 28) 52),(R (R Z5300 u56 56) u120 120)⟩,⟨(R u28 Z975 28),(R u57 Z2089 57),Z3733,Z5465⟩⟩,⟨⟨⟨Z288,(R (R (R Z5771 u56 56) u112 112) u120 120),Z288,Z288⟩,(R u121 Z1280 121),(R u62 Z2365 62),(R Z4782 u124 124)⟩,⟨⟨Z503,Z6814,Z503,Z503⟩,(R u128 (R u96 Z1641 96) 128),(R (R Z2770 u118 118) u125 125),(R (R Z5133 u100 100) u115 115)⟩,⟨(R u71 Z746 71),Z1902,Z3372,(R Z5355 u100 100)⟩,⟨(R (R Z1021 u92 92) u116 116),Z2159,Z3801,(R (R Z5496 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5805 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1347 28),(R Z2477 u64 64),(R Z4840 u100 100)⟩,⟨⟨Z585,(R Z7038 u75 75),Z585,Z585⟩,Z1723,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z5206 u124 124)⟩,⟨(R u65 Z849 65),Z1951,Z3505,Z5384⟩,⟨Z1076,(R Z2239 u75 75),Z3873,(R Z5664 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5703 u100 100) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1165 71),Z2260,(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5845 u112 112) u115 115) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1447,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4892 u124 124)⟩,⟨⟨(R Z646 u69 69),(R Z7287 u75 75),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1817 u115 115),Z3018,Z5273⟩,⟨(R Z914 u66 66),(R u71 Z2023 71),Z3677,(R (R (R Z5415 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z5745 u115 115) u124 124),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1235,Z2336,(R (R Z4748 u56 56) u120 120)⟩,⟨⟨Z472,(R Z6749 u75 75),Z472,Z472⟩,(R u62 Z1520 62),Z2719,(R Z5045 u124 124)⟩,⟨⟨(R u7 Z707 7),Z7791,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u52 Z1834 52),(R u62 Z3192 62),(R Z5308 u124 124)⟩,⟨(R u28 Z981 28),(R u121 Z2115 121),Z3739,(R (R Z5470 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5777 u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u28 Z1291 28),Z2402,(R Z4792 u112 112)⟩,⟨⟨Z547,Z6836,Z547,Z547⟩,(R u1 Z1663 1),(R u62 Z2789 62),(R Z5163 u124 124)⟩,⟨(R Z779 u32 32),Z1911,Z3388,Z5365⟩,⟨Z1051,(R (R Z2183 u110 110) u122 122),Z3808,(R (R (R Z5506 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5811 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1389 u92 92),(R u57 Z2512 57),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z7106,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,Z1732,(R u57 Z2940 57),(R Z5215 u112 112)⟩,⟨(R u65 Z856 65),(R (R Z1971 u110 110) u118 118),Z3563,(R Z5390 u112 112)⟩,⟨Z1100,Z2243,Z3877,(R Z5672 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5713,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1172 71),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z4639 u56 56) u120 120)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5854 u56 56) u115 115) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1485,(R u52 Z2619 52),(R (R (R Z4901 u56 56) u120 120) u124 124)⟩,⟨⟨Z652,Z7348,Z652,Z652⟩,Z1822,(R u63 (R u57 Z3029 57) 63),(R Z5283 u124 124)⟩,⟨Z948,Z2045,Z3710,(R (R Z5449 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5754 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 Z1265 121),(R (R Z2346 u110 110) u125 125),(R Z4756 u100 100)⟩,⟨⟨Z479,Z6789,Z479,Z479⟩,(R u96 Z1580 96),(R Z2740 u61 61),(R Z5061 u100 100)⟩,⟨⟨(R u7 Z719 7),Z7823,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u52 Z1838 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5321⟩,⟨(R u52 (R u28 Z990 28) 52),(R u121 Z2123 121),Z3759,Z5482⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z5786 u56 56) u120 120) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1322,Z2438,(R Z4801 u100 100)⟩,⟨⟨(R u28 Z556 28),Z6864,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u65 Z1695 65),Z2825,(R (R Z5180 u56 56) u120 120)⟩,⟨(R u96 Z796 96),(R Z1921 u69 69),Z3428,Z5373⟩,⟨Z1058,Z2189,Z3833,(R (R Z5548 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 Z1396 28),(R u121 Z2538 121),(R Z4866 u124 124)⟩,⟨⟨Z599,Z7169,Z599,Z599⟩,Z1755,(R (R u57 Z2948 57) u61 61),(R Z5220 u124 124)⟩,⟨Z891,(R u7 Z1984 7),Z3582,(R Z5395 u124 124)⟩,⟨Z1105,Z2248,Z3881,(R (R Z5678 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5728,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1207 u32 32) u56 56),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨Z450,(R (R (R Z5863 u56 56) u115 115) u120 120),Z450,Z450⟩,(R (R Z1496 u94 94) u125 125),(R u52 Z2674 52),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z677,Z7483,Z677,Z677⟩,(R u52 Z1826 52),(R u57 Z3033 57),(R Z5294 u112 112)⟩,⟨(R Z967 u115 115),(R (R (R Z2081 u100 100) u112 112) u120 120),Z3716,Z5454⟩⟩,⟨⟨⟨Z267,(R Z5761 u112 112),Z267,Z267⟩,(R u121 Z1274 121),(R u62 Z2358 62),(R (R Z4765 u56 56) u120 120)⟩,⟨⟨(R Z488 u66 66),Z6807,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u96 Z1585 96),Z2764,Z5098⟩,⟨(R u7 Z725 7),Z1885,Z3326,(R (R Z5337 u56 56) u120 120)⟩,⟨Z1008,Z2131,Z3775,(R Z5488 u112 112)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5796 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2450 u112 112) u127 127),(R (R Z4810 u56 56) u120 120)⟩,⟨⟨(R u28 Z563 28),Z6920,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u65 Z1703 65),(R u63 Z2843 63),Z5197⟩,⟨(R u65 Z840 65),Z1945,Z3454,(R (R Z5379 u56 56) u120 120)⟩,⟨(R Z1070 u69 69),Z2221,Z3854,(R Z5654 u100 100)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R (R Z5829 u56 56) u115 115) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z1403 28),(R u121 Z2551 121),(R Z4876 u112 112)⟩,⟨⟨Z629,(R Z7199 u75 75),Z629,Z629⟩,(R (R Z1764 u66 66) u100 100),(R u121 Z2961 121),(R Z5254 u100 100)⟩,⟨Z897,(R u71 Z2010 71),Z3591,(R Z5403 u115 115)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2252,Z3990,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17159 ok17159)
