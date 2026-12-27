import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24268 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963853888912719896) (lf 155653) (lf 155653)) (node (lf 1368229) (lf 8486484176279750525014) (lf 1368229) (lf 1368229)) (node (lf 14698602707) (lf 8560262110191096102934) (lf 14698602707) (lf 14698602707)) (lf 2023635)) (node (node (lf 112710479093893) (lf 954848888547016732) (lf 112710479093893) (lf 112710479093893)) (node (lf 135252682358950) (lf 1130534357481406472) (lf 135252682358950) (lf 135252682358950)) (lf 16711885015) (lf 3178761)) (node (node (lf 84023517438318590189256710) (lf 1008922871206674476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14295867589) (lf 1130496976098770982) (lf 14295867589) (lf 14295867589)) (lf 9445746397716005191888) (lf 3195211)) (node (node (lf 86322065875085) (lf 8265105217603160948794) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173263995074) (lf 8191075019440519381000) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 15638257893) (lf 3391869))) (node (node (node (lf 1597575) (lf 7822257240352062128152) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 14362214486) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 8781650085962545086532) (lf 119311307415701) (lf 119311307415701)) (lf 2007221)) (node (node (lf 1140957193) (lf 9150395794262824747036) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550665770) (lf 1130485979774369812) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12765696389844703002650) (lf 3227927)) (node (node (lf 5972893719) (lf 1117021358502264876) (lf 5972893719) (lf 5972893719)) (node (lf 14430036163) (lf 1130534359763107882) (lf 14430036163) (lf 14430036163)) (lf 15504007331) (lf 3490133)) (node (node (lf 6375858207) (lf 128655343566906) (lf 6375858207) (lf 6375858207)) (node (lf 130306155323589) (lf 5903624713299868942348) (lf 130306155323589) (lf 130306155323589)) (lf 131407411962059) (lf 1026906486007955484))) (node (node (node (lf 10000375941) (lf 954846691403137048) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 128657893703776) (lf 7449468971) (lf 7449468971)) (lf 103367511432038939215151126) (lf 1153058410315284712)) (node (node (lf 14161240211) (lf 8634058096983858167836) (lf 14161240211) (lf 14161240211)) (node (lf 1432179320012783646) (lf 1130512368188047382) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 14832853197) (lf 3227943)) (node (node (lf 720660063086346376) (lf 7896161325630509187124) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14564335813) (lf 1130534361910591562) (lf 14564335813) (lf 14564335813)) (lf 9003074083391570215076) (lf 3375461)) (node (node (lf 6644129827) (lf 1035940071998275660) (lf 6644129827) (lf 6644129827)) (node (lf 6375989319) (lf 8559964867118130970636) (lf 6375989319) (lf 6375989319)) (lf 13503521126143398363182) (lf 1035944471588290644))) (node (node (node (lf 9739988966106397196292) (lf 9150593950447406153752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3557187621) (lf 15704391786) (lf 3557187621) (lf 3557187621)) (lf 66526426882133) (lf 2105581)) (node (node (lf 117108525703317) (lf 1026919677798285356) (lf 117108525703317) (lf 117108525703317)) (node (lf 14161584323) (lf 1130493677161185312) (lf 14161584323) (lf 14161584323)) (lf 122610245099727) (lf 3277113)) (node (node (lf 120407060603027) (lf 9150593965840568942644) (lf 120407060603027) (lf 120407060603027)) (node (lf 58829979623499) (lf 6272559592575707807752) (lf 58829979623499) (lf 58829979623499)) (lf 131407143297191) (lf 3342703)) (node (node (lf 15369281699) (lf 8486511196778003169364) (lf 15369281699) (lf 15369281699)) (node (lf 12396644407632502292496) (lf 7969714097152671875092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974947) (lf 1035953267681312868)))) (node (node (node (node (lf 286731) (lf 1053925882802307096) (lf 286731) (lf 286731)) (node (lf 1908903) (lf 8486511197877514797142) (lf 1908903) (lf 1908903)) (node (lf 14698569875) (lf 8191327234213792120864) (lf 14698569875) (lf 14698569875)) (lf 2056371)) (node (node (lf 13691486349) (lf 1053928081825562652) (lf 13691486349) (lf 13691486349)) (node (lf 1107989973884518550) (lf 1130484879725854732) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 123709622493337) (lf 3326217)) (node (node (lf 118207768879251) (lf 1008923970718318636) (lf 118207768879251) (lf 118207768879251)) (node (lf 14295801989) (lf 1130517866820010022) (lf 14295801989) (lf 14295801989)) (lf 9445746397715736690848) (lf 3375437)) (node (node (lf 990879889489084564) (lf 8634058113476532584506) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535388921869) (lf 7674728314962298044424) (lf 44535388921869) (lf 44535388921869)) (lf 16712016101) (lf 3506557))) (node (node (node (lf 873787397950718084) (lf 8633913979596758794264) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12483649698) (lf 123159932829786) (lf 12483649698) (lf 12483649698)) (node (lf 9003002017000365523092) (lf 8781695136252470034526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986798679)) (node (node (lf 5435957257) (lf 8633913981795782049820) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276699) (lf 1130496974890811412) (lf 105015911276699) (lf 105015911276699)) (lf 122610379350219) (lf 3195163)) (node (node (lf 5972893717) (lf 16643981356) (lf 5972893717) (lf 5972893717)) (node (lf 15503909063) (lf 1130525565012131902) (lf 15503909063) (lf 15503909063)) (lf 1876069) (lf 3359067)) (node (node (lf 10625473221738958618640) (lf 8265096220299510841420) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8707800064226900869260) (lf 7010429357724455305228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9224444023324234498250) (lf 117656804573228))) (node (node (node (lf 13221666949) (lf 8265105198911463276568) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 9150621013826612281444) (lf 1466419) (lf 1466419)) (lf 119311441649815) (lf 1007723)) (node (node (lf 29139004497941) (lf 9150620974244193681436) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564833) (lf 1130525562327777302) (lf 1564833) (lf 1564833)) (lf 15101304989) (lf 3195179)) (node (node (lf 972865490711117960) (lf 954862084565925940) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15637979273) (lf 1130534362313244752) (lf 15637979273) (lf 15637979273)) (lf 61029942616135) (lf 3506533)) (node (node (lf 11476983971) (lf 128656551526476) (lf 11476983971) (lf 11476983971)) (node (lf 14027448519) (lf 8560262104693537964044) (lf 14027448519) (lf 14027448519)) (lf 131407344877774) (lf 1008923973335646294))) (node (node (node (lf 1188963496839159814) (lf 125354526933016) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 93091568025196665124454420) (lf 137999447662624) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 66526426882073) (lf 17249018081)) (node (node (lf 99516339626117) (lf 12080021548) (lf 99516339626117) (lf 99516339626117)) (node (lf 15235342531) (lf 1130512368859136032) (lf 15235342531) (lf 15235342531)) (lf 122610177982670) (lf 3473723)) (node (node (lf 119857237680274) (lf 126455917625396) (lf 119857237680274) (lf 119857237680274)) (node (lf 120410416455883) (lf 8559955857719852957704) (lf 120410416455883) (lf 120410416455883)) (lf 9076843046387410583718) (lf 3359091)) (node (node (lf 15369281669) (lf 8634103163766457532500) (lf 15369281669) (lf 15369281669)) (node (lf 123709085573325) (lf 8191327227616722354196) (lf 123709085573325) (lf 123709085573325)) (lf 1007699) (lf 15435874315)))) (node (node (node (node (lf 548899) (lf 6862999526919656341528) (lf 548899) (lf 548899)) (node (lf 1908873) (lf 8486529212276024311894) (lf 1908873) (lf 1908873)) (node (lf 12544308436063486623812) (lf 8781695104366632828964) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 9224480056518695862450)) (node (node (lf 647185) (lf 6862999529118679597084) (lf 647185) (lf 647185)) (node (lf 1531963) (lf 1130507969470382092) (lf 1531963) (lf 1531963)) (lf 16711950553) (lf 3162383)) (node (node (lf 1253401) (lf 1117012562409111596) (lf 1253401) (lf 1253401)) (node (lf 125908377182341) (lf 1130507971483648042) (lf 125908377182341) (lf 125908377182341)) (lf 7181475939) (lf 3178833)) (node (node (lf 2214846491) (lf 123157785346106) (lf 2214846491) (lf 2214846491)) (node (lf 1495239061920104460) (lf 8560199052099731406856) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 61030076801099) (lf 810731504870522904))) (node (node (node (lf 2483101701) (lf 8412634115505134338072) (lf 2483101701) (lf 2483101701)) (node (lf 128655344099490) (lf 126458467762266) (lf 128655344099490) (lf 128655344099490)) (lf 52232775720983) (lf 16577781975)) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 1126002723126591642) (lf 1130517865612050452) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 122610245001371) (lf 3440925)) (node (node (lf 5972893705) (lf 8486340042399976734772) (lf 5972893705) (lf 5972893705)) (node (lf 14027382981) (lf 1130514570432561222) (lf 14027382981) (lf 14027382981)) (lf 13134604253569890156580) (lf 3490139)) (node (node (lf 15100813469) (lf 9150566957436944203852) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (lf 9224444022773874507946) (lf 12080021511))) (node (node (node (lf 188423) (lf 9150548914451132366872) (lf 188423) (lf 188423)) (node (lf 12148170915) (lf 1117018059967430756) (lf 12148170915) (lf 12148170915)) (lf 9076798002144061571270) (lf 2056411)) (node (node (lf 86321931657363) (lf 1116978477548830748) (lf 86321931657363) (lf 86321931657363)) (node (lf 17181425824) (lf 1130494776270176282) (lf 17181425824) (lf 17181425824)) (lf 1826911) (lf 3375405)) (node (node (lf 50029859659795) (lf 9150548929844295155764) (lf 50029859659795) (lf 50029859659795)) (node (lf 15638143113) (lf 5534653800828964536328) (lf 15638143113) (lf 15638143113)) (lf 61029808365639) (lf 3359083)) (node (node (lf 15235113123) (lf 8486466160781729382484) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 6051207677487115059220) (lf 14966972619) (lf 14966972619)) (lf 62129856913489) (lf 1117010364392734806))) (node (node (node (lf 106507) (lf 126454038577176) (lf 106507) (lf 106507)) (node (lf 1098977826827436180) (lf 1130485978969063432) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 66526963769369) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 1035930175722176556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1613893) (lf 1130525562998865952) (lf 1613893) (lf 1613893)) (lf 53332287299617) (lf 3350935)) (node (node (lf 1286173) (lf 136351522422836) (lf 1286173) (lf 1286173)) (node (lf 129207314784459) (lf 6051207670890045292552) (lf 129207314784459) (lf 129207314784459)) (lf 62129454243941) (lf 3408249)) (node (node (lf 10847144907794593103878) (lf 9150621005030519259220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 5903651740395191353366) (lf 1728595) (lf 1728595)) (lf 679987) (lf 6641530511643681980440)))) (node (node (node (node (lf 1335429) (lf 8412526029114077249560) (lf 1335429) (lf 1335429)) (node (lf 58827026571307) (lf 126458199326806) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307530437) (lf 8560289142783976652842) (lf 119311307530437) (lf 119311307530437)) (lf 958517)) (node (node (lf 647215) (lf 8264952078723155656732) (lf 647215) (lf 647215)) (node (lf 34638576115755) (lf 972854493581082636) (lf 34638576115755) (lf 34638576115755)) (lf 52232909905947) (lf 3293455)) (node (node (lf 2214797335) (lf 1053967664244621356) (lf 2214797335) (lf 2214797335)) (node (lf 12027736546106338197510) (lf 1130517867088445482) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15369789635) (lf 3375445)) (node (node (lf 4228112411) (lf 8634112156672061128762) (lf 4228112411) (lf 4228112411)) (node (lf 121509793849541) (lf 8781650052977196253192) (lf 121509793849541) (lf 121509793849541)) (lf 13355992209000575549482) (lf 10201653272))) (node (node (node (lf 4630814725) (lf 8265096191712208519192) (lf 4630814725) (lf 4630814725)) (node (lf 11068316684945203691532) (lf 14630649946) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 65427317907527) (lf 8121147481)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (node (lf 4094074925) (lf 1130488178931875862) (lf 4094074925) (lf 4094074925)) (lf 9224362949183415074970) (lf 3244321)) (node (node (lf 88520954929289) (lf 8265060178308352278580) (lf 88520954929289) (lf 88520954929289)) (node (lf 15638077639) (lf 1130517869235929162) (lf 15638077639) (lf 15638077639)) (lf 130307497435301) (lf 3408225)) (node (node (lf 2617548835) (lf 1026932872743518284) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 8781316788803793485836) (lf 7449747535) (lf 7449747535)) (lf 130307833233612) (lf 12483354682))) (node (node (node (lf 1237127) (lf 119856968712216) (lf 1237127) (lf 1237127)) (node (lf 1466515) (lf 128658296356966) (lf 1466515) (lf 1466515)) (lf 9076798002144061472918) (lf 2105595)) (node (node (lf 117108525670547) (lf 918833285130780716) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033746499) (lf 1130514567479771162) (lf 5033746499) (lf 5033746499)) (lf 12913148743045081579550) (lf 3473717)) (node (node (lf 85232590831888008332066826) (lf 119858847760436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1044953874094915720) (lf 8190984947447971807240) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 65427854647335) (lf 3162479)) (node (node (lf 55528894341157) (lf 117661971955796) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040845519) (lf 7969669061156398088212) (lf 16040845519) (lf 16040845519)) (lf 974965) (lf 14630469639))) (node (node (node (lf 1155085) (lf 10201464856) (lf 1155085) (lf 1155085)) (node (lf 16577454247) (lf 1130514566271811592) (lf 16577454247) (lf 16577454247)) (lf 119311441764505) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 12482723884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14295802051) (lf 1130517866685792292) (lf 14295802051) (lf 14295802051)) (lf 123710025179345) (lf 3227975)) (node (node (lf 10478020867438799962132) (lf 7896161328929044070458) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 129207314768067) (lf 7969669054559328321544) (lf 129207314768067) (lf 129207314768067)) (lf 1621357445551800420) (lf 3506553)) (node (node (lf 1368227) (lf 1117009263874408532) (lf 1368227) (lf 1368227)) (node (lf 14430150867) (lf 7453367393773962166294) (lf 14430150867) (lf 14430150867)) (lf 2007267) (lf 85772107743256))))) (node (node (node (node (node (lf 286725) (lf 1008889885857513496) (lf 286725) (lf 286725)) (node (lf 11208532105) (lf 8634058128869695373398) (lf 11208532105) (lf 11208532105)) (node (lf 14430134467) (lf 8191327230915257237530) (lf 14430134467) (lf 14430134467)) (lf 2023603)) (node (node (lf 10470137988) (lf 1008892084880769052) (lf 10470137988) (lf 10470137988)) (node (lf 135252682358934) (lf 666609718516678668) (lf 135252682358934) (lf 135252682358934)) (lf 14564384921) (lf 3227913)) (node (node (lf 10256777031044749778950) (lf 1026937269984591916) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 15369609413) (lf 1130507971215212582) (lf 15369609413) (lf 15369609413)) (lf 8302034753247350751392) (lf 3244363)) (node (node (lf 121506572230805) (lf 9150548933142830039098) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173398212802) (lf 8560009900915381501960) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 15638257893) (lf 3416479))) (node (node (node (lf 1335443) (lf 7896044216647034552344) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 136353804124246) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834406084) (lf 8560289160376162697290) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023543)) (node (node (lf 2214731789) (lf 98966515908636) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665754) (lf 1130491477332590612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12765696389844702937114) (lf 3277079)) (node (node (lf 18143619751945) (lf 15704342572) (lf 18143619751945) (lf 18143619751945)) (node (lf 15503777987) (lf 1130512370872401982) (lf 15503777987) (lf 15503777987)) (lf 15772442819) (lf 3539285)) (node (node (lf 1318945) (lf 1116994970223247418) (lf 1318945) (lf 1318945)) (node (lf 130305886822541) (lf 6051198665889813790732) (lf 130305886822541) (lf 130305886822541)) (lf 131407411962027) (lf 1035913685262712860))) (node (node (node (lf 11074117765) (lf 9150539907251877609496) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 1117015860944175200) (lf 4228243495) (lf 4228243495)) (lf 119311441748119) (lf 1153058410315284696)) (node (node (lf 7748434236364146507923) (lf 119857237147676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1432179320012783646) (lf 1130514567211335702) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 14832853149) (lf 3260711)) (node (node (lf 7969714099905612644488) (lf 8043735278220454035508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15638077637) (lf 1130522267685158992) (lf 15638077637) (lf 15638077637)) (lf 9003074085041038983332) (lf 3391845)) (node (node (lf 11476967587) (lf 9150621000632472748108) (lf 11476967587) (lf 11476967587)) (node (lf 7449731143) (lf 8560027917512914272268) (lf 7449731143) (lf 7449731143)) (lf 13503516619794991923246) (lf 116557293158484))) (node (node (node (lf 9739988966106397196292) (lf 123155503644696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3557187605) (lf 136355146301546) (lf 3557187605) (lf 3557187605)) (lf 48934106603545) (lf 2105565)) (node (node (lf 99516071190661) (lf 1035926877187244076) (lf 99516071190661) (lf 99516071190661)) (node (lf 15235326147) (lf 1130494776672829472) (lf 15235326147) (lf 15235326147)) (lf 123160269373654) (lf 3309881)) (node (node (lf 120409073885339) (lf 123157382692916) (lf 120409073885339) (lf 120409073885339)) (node (lf 58829979607107) (lf 7010429355525432049672) (lf 58829979607107) (lf 58829979607107)) (lf 9076870068535266394310) (lf 3408241)) (node (node (lf 125906229436579) (lf 1008922872280514644) (lf 125906229436579) (lf 125906229436579)) (node (lf 12396716465226540220432) (lf 8560027921910960783380) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 974931) (lf 125353386180708)))) (node (node (node (node (lf 548875) (lf 83570400264216) (lf 548875) (lf 548875)) (node (lf 1351817) (lf 1008923971792142422) (lf 1351817) (lf 1351817)) (node (lf 48933972369477) (lf 8560262115688654241824) (lf 48933972369477) (lf 48933972369477)) (lf 1859795)) (node (node (lf 112160656171140) (lf 85769423519772) (lf 112160656171140) (lf 112160656171140)) (node (lf 8120606745) (lf 1130491476795719692) (lf 8120606745) (lf 8120606745)) (lf 16711885013) (lf 3195149)) (node (node (lf 14429659287) (lf 1117010363385823276) (lf 14429659287) (lf 14429659287)) (node (lf 15369543813) (lf 1130522264866586662) (lf 15369543813) (lf 15369543813)) (lf 9445746396616225063072) (lf 3391821)) (node (node (lf 990879889489084556) (lf 9150566947541339553850) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 42336231399437) (lf 8191246156226359771144) (lf 42336231399437) (lf 42336231399437)) (lf 1908965) (lf 3539325))) (node (node (node (lf 1089541) (lf 9150422813661565763608) (lf 1089541) (lf 1089541)) (node (lf 15704875170) (lf 125358956118106) (lf 15704875170) (lf 15704875170)) (lf 9003002018649834291348) (lf 16712130791)) (node (node (lf 5436088337) (lf 837755300114546716) (lf 5436088337) (lf 5436088337)) (node (lf 105015911211163) (lf 1130507970007253012) (lf 105015911211163) (lf 105015911211163)) (lf 122610379350171) (lf 3244315)) (node (node (lf 2214797321) (lf 7822257255745224917044) (lf 2214797321) (lf 2214797321)) (node (lf 127008023044291) (lf 1130531062570352702) (lf 127008023044291) (lf 127008023044291)) (lf 57731139018789) (lf 3391835)) (node (node (lf 10625756950164884652048) (lf 116561923440716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8707854109071898132620) (lf 7231790286609372577804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9224444023324234498218) (lf 954862086109429812))) (node (node (node (lf 13221798021) (lf 8486466127796380549144) (lf 13221798021) (lf 13221798021)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 135804250415255) (lf 1007707)) (node (node (lf 46731190542357) (lf 126454307012636) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105535) (lf 1130534358420930582) (lf 2105535) (lf 2105535)) (lf 14832804045) (lf 3244331)) (node (node (lf 1269787) (lf 9150539922645040398388) (lf 1269787) (lf 1269787)) (node (lf 15638143185) (lf 1130534362850115672) (lf 15638143185) (lf 15638143185)) (lf 61029942616103) (lf 3539301)) (node (node (lf 12013854883) (lf 1117004865827897420) (lf 12013854883) (lf 12013854883)) (node (lf 14966989007) (lf 8560289126291302236172) (lf 14966989007) (lf 14966989007)) (lf 16040935630) (lf 1026938371845161046))) (node (node (node (lf 10268778629) (lf 8634112137980363456536) (lf 10268778629) (lf 10268778629)) (node (lf 99517816152213) (lf 137999850315814) (lf 99517816152213) (lf 99517816152213)) (lf 66526963769429) (lf 2105593)) (node (node (lf 117108525670533) (lf 963872580610506796) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161633475) (lf 1130514567882424352) (lf 14161633475) (lf 14161633475)) (lf 1843297) (lf 3244351)) (node (node (lf 119859250954395) (lf 128654940913716) (lf 119859250954395) (lf 119859250954395)) (node (lf 129206509478091) (lf 8781316786604770230280) (lf 129206509478091) (lf 129206509478091)) (lf 9076870068535266164902) (lf 3424627)) (node (node (lf 125906229436549) (lf 9150611997831264501844) (lf 125906229436549) (lf 125906229436549)) (node (lf 15101206735) (lf 8560262109091584475156) (lf 15101206735) (lf 15101206735)) (lf 1007667) (lf 1106032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822230218754297856024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554490237064) (lf 125358687682646) (lf 127554490237064) (lf 127554490237064)) (node (lf 12544308436063486623764) (lf 8560262118987189125158) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 991349)) (node (node (lf 385035) (lf 7527082315773431414812) (lf 385035) (lf 385035)) (node (lf 34638710399019) (lf 1130514566540247052) (lf 34638710399019) (lf 34638710399019)) (lf 15101272217) (lf 3211535)) (node (node (lf 13745439023113) (lf 14630469676) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172895966150788) (lf 1130511270018580522) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7181492323) (lf 3211601)) (node (node (lf 2214846487) (lf 8634103149472806371386) (lf 2214846487) (lf 2214846487)) (node (lf 1495237412451287052) (lf 8191327221019652587528) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 61030076801067) (lf 954846692946640920))) (node (node (node (lf 4630585349) (lf 9150503878454858579992) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 9150639022727563657306) (lf 33538124898341) (lf 33538124898341)) (lf 48934106488855) (lf 2023655)) (node (node (lf 10403094675) (lf 8412670146501176623132) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 972858891627593748) (lf 4094124085) (lf 4094124085)) (lf 9224371956933029675210) (lf 3490077)) (node (node (lf 88520954929301) (lf 9150422829054728552500) (lf 88520954929301) (lf 88520954929301)) (node (lf 14564253893) (lf 1130517868967493702) (lf 14564253893) (lf 14564253893)) (lf 13134604255219358924836) (lf 3277151)) (node (node (lf 15100813465) (lf 9150593979034708475980) (lf 15100813465) (lf 15100813465)) (node (lf 5436465227) (lf 7969660049559096819724) (lf 5436465227) (lf 5436465227)) (lf 15906726117) (lf 12080701492))) (node (node (node (lf 319495) (lf 117657945423896) (lf 319495) (lf 319495)) (node (lf 12148170899) (lf 15301738596) (lf 12148170899) (lf 12148170899)) (lf 8191327264458147414166) (lf 2056379)) (node (node (lf 99516071190675) (lf 10469900316) (lf 99516071190675) (lf 99516071190675)) (node (lf 1597507) (lf 1130496975293464602) (lf 1597507) (lf 1597507)) (lf 53332690034775) (lf 3522861)) (node (node (lf 50031738740763) (lf 117659824472116) (lf 50031738740763) (lf 50031738740763)) (node (lf 1044953874766020804) (lf 7231754255613330292744) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 56631493189671) (lf 3391851)) (node (node (lf 8338730055520019054755) (lf 8634040113371674230868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714443) (lf 6272568606372032331796) (lf 16040714443) (lf 16040714443)) (lf 1657386792662138960) (lf 14362402902))) (node (node (node (lf 221195) (lf 1053925883205468184) (lf 221195) (lf 221195)) (node (lf 134152566636692) (lf 1130488177992351752) (lf 134152566636692) (lf 134152566636692)) (lf 123709622509781) (lf 3195139)) (node (node (lf 7822122132367603810436) (lf 1053944574500093996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 55531042021443) (lf 1130534359092019232) (lf 55531042021443) (lf 55531042021443)) (lf 1585320401457315920) (lf 3547567)) (node (node (lf 18143888236565) (lf 8633995063081749282874) (lf 18143888236565) (lf 18143888236565)) (node (lf 120410416439491) (lf 6272568599774962565128) (lf 120410416439491) (lf 120410416439491)) (lf 66527500755045) (lf 3424633)) (node (node (lf 1324114368157466630) (lf 126458065109076) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5839167571) (lf 7969714098252183502870) (lf 5839167571) (lf 5839167571)) (lf 111830139851395718072385586) (lf 8412417942723020161048)))) (node (node (node (node (lf 1597573) (lf 810731503327019032) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 9150639020528540401750) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307530389) (lf 8781650071668893925418) (lf 119311307530389) (lf 119311307530389)) (lf 2040053)) (node (node (lf 81605370723245044590002182) (lf 8412526031313100505116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576115739) (lf 1130525561656688652) (lf 34638576115739) (lf 34638576115739)) (lf 52232909840411) (lf 3326223)) (node (node (lf 48930482233367) (lf 15301640236) (lf 48930482233367) (lf 48930482233367)) (node (lf 12027736550504854511622) (lf 1130522265135022122) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 15369789603) (lf 3391829)) (node (node (lf 6375596059) (lf 9150620990736868098106) (lf 6375596059) (lf 6375596059)) (node (lf 130305886871749) (lf 8781695088973470040072) (lf 130305886871749) (lf 130305886871749)) (lf 13355992207350703931434) (lf 810733703893778460))) (node (node (node (lf 9463472261) (lf 8412670144302153367576) (lf 9463472261) (lf 9463472261)) (node (lf 1351112876580175884) (lf 136354072559706) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 52232641372183) (lf 8121032793)) (node (node (lf 12013723795) (lf 8486466129995403804700) (lf 12013723795) (lf 12013723795)) (node (lf 4094074909) (lf 1130491477466808342) (lf 4094074909) (lf 4094074909)) (lf 9224371956382669815962) (lf 3277089)) (node (node (lf 119307817394327) (lf 918833287546896436) (lf 119307817394327) (lf 119307817394327)) (node (lf 14027382921) (lf 1130522267282505802) (lf 14027382921) (lf 14027382921)) (lf 9003074085041039229124) (lf 3440993)) (node (node (lf 2885984291) (lf 9150611993433217990732) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 7231799293808627335180) (lf 5302214727) (lf 5302214727)) (lf 1957999) (lf 963886877550231636))) (node (node (node (lf 1368199) (lf 8486511163792654336024) (lf 1368199) (lf 1368199)) (node (lf 12550824099) (lf 1117019159479058534) (lf 12550824099) (lf 12550824099)) (lf 9076798001593970114710) (lf 2056429)) (node (node (lf 117110136283283) (lf 954862082686615596) (lf 117110136283283) (lf 117110136283283)) (node (lf 6644359235) (lf 1130517866014703642) (lf 6644359235) (lf 6644359235)) (lf 123710025195735) (lf 3522869)) (node (node (lf 85232590957989897477251082) (lf 8486511179185817124916) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1044953874766020744) (lf 5534689829625983565832) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 131407277777095) (lf 3260783)) (node (node (lf 55528357404677) (lf 8634058127770183745620) (lf 55528357404677) (lf 55528357404677)) (node (lf 8781650092566125297862) (lf 8559964871516177481748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 958563) (lf 14630838362))) (node (node (node (lf 42334217805837) (lf 136349643374616) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577454231) (lf 1130522262853320712) (lf 16577454231) (lf 16577454231)) (lf 15101272279) (lf 3350935)) (node (node (lf 7822230220957885309060) (lf 1117004865827602476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15369543875) (lf 1130525563267301412) (lf 15369543875) (lf 15369543875)) (lf 123710025179297) (lf 3260743)) (node (node (lf 10478020867438799912972) (lf 8265096210403906191418) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 981897982156300482) (lf 8191029983444245594120) (lf 981897982156300482) (lf 981897982156300482)) (lf 1621361843598311524) (lf 3187075)) (node (node (lf 15503515811) (lf 14227996756) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 7674728322658879438870) (lf 14698586323) (lf 14698586323)) (lf 2007219) (lf 810731499300421656))))) (node (node (node (node (node (lf 548869) (lf 1026904284635430936) (lf 548869) (lf 548869)) (node (lf 15637733541) (lf 9150566962934502342742) (lf 15637733541) (lf 15637733541)) (node (lf 14430134419) (lf 8560262112390119358490) (lf 14430134419) (lf 14430134419)) (lf 2056419)) (node (node (lf 112160656171140) (lf 1026906483658686492) (lf 112160656171140) (lf 112160656171140)) (node (lf 135251876954262) (lf 1103463281961631756) (lf 135251876954262) (lf 135251876954262)) (lf 136903762043033) (lf 3260681)) (node (node (lf 10256777031044682629126) (lf 1117009263874179116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13758931077) (lf 1130512369261789222) (lf 13758931077) (lf 13758931077)) (lf 9445746397716005191840) (lf 3260747)) (node (node (lf 88521223348365) (lf 117660227125306) (lf 88521223348365) (lf 88521223348365)) (node (lf 1679437) (lf 8560054936911655288840) (lf 1679437) (lf 1679437)) (lf 16712016103) (lf 3441021))) (node (node (node (lf 1597587) (lf 8043618169236979400728) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 8486511200076538052698) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834406036) (lf 8560289168072744091736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121147495)) (node (node (lf 5435957261) (lf 8412553052910864777244) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 738671711003901972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12765696388194831515674) (lf 3293463)) (node (node (lf 2214797333) (lf 136347495825452) (lf 2214797333) (lf 2214797333)) (node (lf 14430101703) (lf 1130514569895690302) (lf 14430101703) (lf 14430101703)) (lf 15772442787) (lf 3359063)) (node (node (lf 53328528777241) (lf 12483166266) (lf 53328528777241) (lf 53328528777241)) (node (lf 8707854109071898132676) (lf 6124985642184786214924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 131407411765419) (lf 85770967580700))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 15033303136) (lf 7449468967) (lf 7449468967)) (lf 122610110881991) (lf 1153058410180968664)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 174826577051678) (lf 1130517865746268182) (lf 174826577051678) (lf 174826577051678)) (lf 15101305045) (lf 3309863)) (node (node (lf 972861642219094152) (lf 8265096207105371308084) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14027366537) (lf 1130525566220091472) (lf 14027366537) (lf 14027366537)) (lf 1892455) (lf 3424613)) (node (node (lf 12013838499) (lf 126457528238156) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 7969930265536739541004) (lf 7449862223) (lf 7449862223)) (lf 131407411994831) (lf 1117009264881107028))) (node (node (node (lf 1188959098322862084) (lf 1026904285441196056) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4094074901) (lf 16643981424) (lf 4094074901) (lf 4094074901)) (lf 66526963769431) (lf 1941725)) (node (node (lf 117108257235077) (lf 98963563118636) (lf 117108257235077) (lf 117108257235077)) (node (lf 13624729795) (lf 1130496975696117792) (lf 13624729795) (lf 13624729795)) (lf 123160269373646) (lf 3359035)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (node (lf 99739700883462732043010058) (lf 7674512142180183867400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9076870068535266394278) (lf 3457393)) (node (node (lf 12148056197) (lf 9150593983432754987092) (lf 12148056197) (lf 12148056197)) (node (lf 12396716473473078771728) (lf 7969759133148945661972) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 974899) (lf 126452897808486)))) (node (node (node (node (lf 286739) (lf 1116976278525018136) (lf 286739) (lf 286739)) (node (lf 1908901) (lf 9150593984532266614870) (lf 1908901) (lf 1908901)) (node (lf 46734814781461) (lf 8560289137286418513952) (lf 46734814781461) (lf 46734814781461)) (lf 1859763)) (node (node (lf 253969) (lf 1116978477548273692) (lf 253969) (lf 253969)) (node (lf 20938391576) (lf 738667312957390860) (lf 20938391576) (lf 20938391576)) (lf 14564368537) (lf 3244301)) (node (node (lf 14429642899) (lf 14362001452) (lf 14429642899) (lf 14429642899)) (node (lf 125908377247941) (lf 1130525563401519142) (lf 125908377247941) (lf 125908377247941)) (lf 1859683) (lf 3457357)) (node (node (lf 990878240020267148) (lf 119859250413626) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388872717) (lf 7674755336560062316552) (lf 44535388872717) (lf 44535388872717)) (lf 2040041) (lf 3383707))) (node (node (node (lf 872488965) (lf 102264782405656) (lf 872488965) (lf 872488965)) (node (lf 15704998059) (lf 8634112174264247173210) (lf 15704998059) (lf 15704998059)) (lf 1761367) (lf 16712130775)) (node (node (lf 1204243) (lf 9150422815860589019164) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078634) (lf 1130512368053829652) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 122610245066955) (lf 3277083)) (node (node (lf 48930482233353) (lf 8043618184630142189620) (lf 48930482233353) (lf 48930482233353)) (node (lf 127008023109831) (lf 1130534361105285182) (lf 127008023109831) (lf 127008023109831)) (lf 13134604255219359170628) (lf 3440987)) (node (node (lf 10625756950164884619280) (lf 9150548943038434689100) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8707854107422429315212) (lf 7305577262904345001996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224444023324234301610) (lf 1035926879402246196))) (node (node (node (lf 7231862348606289805445) (lf 8634040080386325397528) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482931) (lf 9150639028225121796196) (lf 1482931) (lf 1482931)) (lf 122609976631495) (lf 1007675)) (node (node (lf 46732801155093) (lf 9150638988642703196188) (lf 46732801155093) (lf 46732801155093)) (node (lf 17248542881) (lf 1130491477735243802) (lf 17248542881) (lf 17248542881)) (lf 14832803997) (lf 3260715)) (node (node (lf 32437673631771) (lf 116560312827956) (lf 32437673631771) (lf 32437673631771)) (node (lf 14564335753) (lf 1130534363252768862) (lf 14564335753) (lf 14564335753)) (lf 65427989127239) (lf 3309929)) (node (node (lf 15235080355) (lf 136353133035596) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 8781650055176219508748) (lf 16040730831) (lf 16040730831)) (lf 16040902862) (lf 1035945571099918422))) (node (node (node (lf 1122437) (lf 1035911484695953432) (lf 1122437) (lf 1122437)) (node (lf 134152566751396) (lf 138000118751274) (lf 134152566751396) (lf 134152566751396)) (lf 53332287332377) (lf 2105569)) (node (node (lf 117110136348821) (lf 1008908577555300396) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235375299) (lf 1130517866417356832) (lf 15235375299) (lf 15235375299)) (lf 53332690018385) (lf 3277119)) (node (node (lf 981886983818403986) (lf 1116991671688364084) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 120410282221763) (lf 5682272789415183171592) (lf 120410282221763) (lf 120410282221763)) (lf 9076870067985174806694) (lf 3506547)) (node (node (lf 1026919682161262724) (lf 125358553464916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15101206733) (lf 8781623037976501747732) (lf 15101206733) (lf 15101206733)) (lf 811091) (lf 16644104312)))) (node (node (node (node (lf 1106053) (lf 7896017195049270280216) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 8634112172065223917654) (lf 1400875) (lf 1400875)) (node (lf 12544308434414017740820) (lf 8781650069469870669862) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 958565)) (node (node (lf 385031) (lf 7822230220953321111580) (lf 385031) (lf 385031)) (node (lf 34638710399003) (lf 936825696562053132) (lf 34638710399003) (lf 34638710399003)) (lf 9150593986187843240088) (lf 3244303)) (node (node (lf 1677910037) (lf 1117015860944044076) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 1130512369530224682) (lf 1630279) (lf 1630279)) (lf 15504023779) (lf 3244369)) (node (node (lf 6375612447) (lf 9150611983537613340730) (lf 6375612447) (lf 6375612447)) (node (lf 114912724082885) (lf 8560262102494514708488) (lf 114912724082885) (lf 114912724082885)) (lf 61030076604459) (lf 963853892201398296))) (node (node (node (lf 1409392645) (lf 112160387203096) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 128657491050586) (lf 24741897609229) (lf 24741897609229)) (lf 52232641470535) (lf 2023639)) (node (node (lf 12013707411) (lf 954848890426392604) (lf 12013707411) (lf 12013707411)) (node (lf 4094124077) (lf 1044916485665652756) (lf 4094124077) (lf 4094124077)) (lf 9224371956933029675162) (lf 3522845)) (node (node (lf 84122774184073) (lf 102266661453876) (lf 84122774184073) (lf 84122774184073)) (node (lf 15637995717) (lf 1130525565549002822) (lf 15637995717) (lf 15637995717)) (lf 130307497681061) (lf 3318163)) (node (node (lf 123156108116120) (lf 123158993305676) (lf 123156108116120) (lf 123156108116120)) (node (lf 5436465223) (lf 8191020978444014092300) (lf 5436465223) (lf 5436465223)) (lf 15906726093) (lf 12080021515))) (node (node (node (lf 581639) (lf 8265123213309972791320) (lf 581639) (lf 581639)) (node (lf 1532083) (lf 136354743648356) (lf 1532083) (lf 1532083)) (lf 9076798002144061571222) (lf 1007677)) (node (node (lf 117108257235091) (lf 136349911810076) (lf 117108257235091) (lf 117108257235091)) (node (lf 4765294659) (lf 1130507970409906202) (lf 4765294659) (lf 4765294659)) (lf 12913153249393756454942) (lf 3391797)) (node (node (lf 50031738707987) (lf 8265123228703135580212) (lf 50031738707987) (lf 50031738707987)) (node (lf 972891882010476680) (lf 7453115184498247565320) (lf 972891882010476680) (lf 972891882010476680)) (lf 65428391780423) (lf 3441003)) (node (node (lf 1351717) (lf 963886876006727764) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 7010438369321756573716) (lf 14966972615) (lf 14966972615)) (lf 202317723713640) (lf 14362001419))) (node (node (node (lf 352267) (lf 128653061865496) (lf 352267) (lf 352267)) (node (lf 12819259543) (lf 1130491476527284232) (lf 12819259543) (lf 12819259543)) (lf 14564384981) (lf 3227907)) (node (node (lf 7822230220957885309074) (lf 102262098051116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 55531042086981) (lf 1130514568150859812) (lf 55531042086981) (lf 55531042086981)) (lf 1585320401457315872) (lf 3162439)) (node (node (lf 18143888236557) (lf 9150503897146556252218) (lf 18143888236557) (lf 18143888236557)) (node (lf 129206509461699) (lf 7010438362724686807048) (lf 129206509461699) (lf 129206509461699)) (lf 66528037642343) (lf 3449251)) (node (node (lf 1324114368627269638) (lf 9150639019429028773972) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 6107603027) (lf 8191075027137100775446) (lf 6107603027) (lf 6107603027)) (lf 2023669) (lf 702645112269930520)))) (node (node (node (node (lf 1204359) (lf 9150395792063801491480) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 128657222615126) (lf 58827831894059) (lf 58827831894059)) (node (lf 117112149942421) (lf 8781695107665167712298) (lf 117112149942421) (lf 117112149942421)) (lf 2007269)) (node (node (lf 1695879) (lf 8486313007608072929308) (lf 1695879) (lf 1695879)) (node (lf 34638576050203) (lf 1044912087619141644) (lf 34638576050203) (lf 34638576050203)) (lf 50033349713947) (lf 3162391)) (node (node (lf 1677910025) (lf 1117019159478976556) (lf 1677910025) (lf 1677910025)) (node (lf 98531217821735768159698950) (lf 1130525563669954602) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15772475619) (lf 3424597)) (node (node (lf 4228112407) (lf 126456320278586) (lf 4228112407) (lf 4228112407)) (node (lf 112713566560397) (lf 5534689831825006821388) (lf 112713566560397) (lf 112713566560397)) (lf 130307900334283) (lf 954848891969896476))) (node (node (node (lf 10000343173) (lf 8486457120597125791768) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (lf 65427317907479) (lf 13872496543863466164312)) (node (node (lf 14161207443) (lf 9150548916650155622428) (lf 14161207443) (lf 14161207443)) (node (lf 4094009373) (lf 1130496975025029142) (lf 4094009373) (lf 4094009373)) (lf 15101305051) (lf 3227941)) (node (node (lf 119307280507017) (lf 9150503893848021368884) (lf 119307280507017) (lf 119307280507017)) (node (lf 15638143175) (lf 1130525565817438282) (lf 15638143175) (lf 15638143175)) (lf 9003074085041039229092) (lf 3490145)) (node (node (lf 2886000675) (lf 125358016593996) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 7453160222693544607756) (lf 6375989323) (lf 6375989323)) (lf 62129856929895) (lf 1008922873824018516))) (node (node (node (lf 1630343) (lf 8634085116382599184408) (lf 1630343) (lf 1630343)) (node (lf 12550824083) (lf 15435956326) (lf 12550824083) (lf 12550824083)) (lf 1777753) (lf 2056413)) (node (node (lf 86321931657349) (lf 963869282075574316) (lf 86321931657349) (lf 86321931657349)) (node (lf 13356277955) (lf 1130525562596212762) (lf 13356277955) (lf 13356277955)) (lf 123710025195727) (lf 3211577)) (node (node (lf 85232590957989897410068490) (lf 8634085131775761973300) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1044953874766004360) (lf 5903624711100845686792) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 131407277777063) (lf 3285391)) (node (node (lf 10773132750418740527108) (lf 9150566961834990714964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1712209) (lf 8781325800401094754324) (lf 1712209) (lf 1712209)) (lf 958547) (lf 1117015861950873696))) (node (node (node (lf 80999653353768227677749252) (lf 810733698323677212) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16577257623) (lf 1130525561388253192) (lf 16577257623) (lf 16577257623)) (lf 136904298930391) (lf 3482023)) (node (node (lf 1237015) (lf 13690830892) (lf 1237015) (lf 1237015)) (node (lf 117111747289283) (lf 1044925281758674980) (lf 117111747289283) (lf 117111747289283)) (lf 123710025113761) (lf 3293511)) (node (node (lf 88521223397525) (lf 8634031091878768312378) (lf 88521223397525) (lf 88521223397525)) (node (lf 1053955576194228418) (lf 8559964864919107715080) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1621361844068098150) (lf 3219847)) (node (node (lf 1892519) (lf 136353669906516) (lf 1892519) (lf 1892519)) (node (lf 14295916739) (lf 7674755344256643710998) (lf 14295916739) (lf 14295916739)) (lf 2056439) (lf 837753097467297816))))) (node (node (node (node (node (lf 155659) (lf 1035911484024389656) (lf 155659) (lf 155659)) (node (lf 1368201) (lf 119861129461846) (lf 1368201) (lf 1368201)) (node (lf 14698569923) (lf 8560289133987883630618) (lf 14698569923) (lf 14698569923)) (lf 2056403)) (node (node (lf 13691363460) (lf 1035913683047645212) (lf 13691363460) (lf 13691363460)) (node (lf 135252682260630) (lf 666609718919331852) (lf 135252682260630) (lf 135252682260630)) (lf 15101272277) (lf 3293449)) (node (node (lf 10268893331) (lf 14227767340) (lf 10268893331) (lf 10268893331)) (node (lf 15369674949) (lf 1130514568285077542) (lf 15369674949) (lf 15369674949)) (lf 9445746397716005126304) (lf 3342667)) (node (node (lf 720662262378037388) (lf 8265123232001670463546) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535388921925) (lf 7453367386077380771848) (lf 44535388921925) (lf 44535388921925)) (lf 1908967) (lf 3473789))) (node (node (node (lf 1597603) (lf 8264979098121896673304) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 8634085152666482901082) (lf 129205167022243) (lf 129205167022243)) (node (lf 9002984002601856041108) (lf 8781650096957661364312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147479)) (node (node (lf 2214731785) (lf 8486340029205837201436) (lf 2214731785) (lf 2214731785)) (node (lf 94905178115550791936065562) (lf 1130494775867523092) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 104576584825607806998102042) (lf 3162395)) (node (node (lf 1677893641) (lf 917548) (lf 1677893641) (lf 1677893641)) (node (lf 15503843527) (lf 1130517868430622782) (lf 15503843527) (lf 15503843527)) (lf 8634112179769926238370) (lf 3424599)) (node (node (lf 53328528777233) (lf 136351925076026) (lf 53328528777233) (lf 53328528777233)) (node (lf 8117504253868195217548) (lf 6272559594774731063308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 129207851638955) (lf 10470088732))) (node (node (node (lf 11074183301) (lf 8043744270026546003992) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (lf 122610110881943) (lf 2056315)) (node (node (lf 46731190509587) (lf 125354795368476) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564859) (lf 1130522263792844822) (lf 1564859) (lf 1564859)) (lf 15101305037) (lf 3326247)) (node (node (lf 972865490711134344) (lf 8412670159695316156468) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14564237449) (lf 1130531063778312272) (lf 14564237449) (lf 14564237449)) (lf 57731273482311) (lf 3457381)) (node (node (lf 15235063971) (lf 9150639015030982262860) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 8191327223218675843084) (lf 14027448523) (lf 14027448523)) (lf 16040935654) (lf 14228185172))) (node (node (node (lf 1188963496369373188) (lf 9150611964845915668504) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3557072917) (lf 137999045009434) (lf 3557072917) (lf 3557072917)) (lf 53332287348761) (lf 1153058959936815324)) (node (node (lf 117110136316053) (lf 1116991671687872556) (lf 117110136316053) (lf 117110136316053)) (node (lf 14161600707) (lf 1130507970812559392) (lf 14161600707) (lf 14161600707)) (lf 123160269340878) (lf 3440955)) (node (node (lf 102265051635858) (lf 9150620987438333214772) (lf 102265051635858) (lf 102265051635858)) (node (lf 99740291233317385788735498) (lf 7969660047360073564168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8781695141208057757862) (lf 3482023)) (node (node (lf 15369412773) (lf 123159530176596) (lf 15369412773) (lf 15369412773)) (node (lf 14027448525) (lf 7674755343157132083220) (lf 14027448525) (lf 14027448525)) (lf 1007715) (lf 15436144742)))) (node (node (node (node (lf 548883) (lf 10200907800) (lf 548883) (lf 548883)) (node (lf 15637717129) (lf 123159664394326) (lf 15637717129) (lf 15637717129)) (node (lf 48933972254741) (lf 8560262117887677497380) (lf 48933972254741) (lf 48933972254741)) (lf 1728691)) (node (node (lf 385041) (lf 10469343260) (lf 385041) (lf 385041)) (node (lf 20938948632) (lf 1130496974353940492) (lf 20938948632) (lf 20938948632)) (lf 136903762026649) (lf 3293453)) (node (node (lf 963853893275631750) (lf 1008926169741606956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 117111747289221) (lf 1130534359494672422) (lf 117111747289221) (lf 117111747289221)) (lf 6913040483) (lf 3490125)) (node (node (lf 990879889489035404) (lf 9150593969139103825978) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1495239061920104516) (lf 8191264170624869285896) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1925227) (lf 702645113813434392))) (node (node (node (lf 1409359877) (lf 7896125281440327368728) (lf 1409359877) (lf 1409359877)) (node (lf 128655344099490) (lf 9150621008329054142554) (lf 128655344099490) (lf 128655344099490)) (lf 52232775721031) (lf 2040055)) (node (node (lf 1812127763) (lf 9150503880653881835548) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998078618) (lf 1130514567077117972) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 122610245066907) (lf 3326235)) (node (node (lf 5972959257) (lf 8264979113515059462196) (lf 5972959257) (lf 5972959257)) (node (lf 8486466157489704943750) (lf 1130534361507938372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13134604255219359170596) (lf 3473755)) (node (node (lf 10805813401) (lf 117661435084876) (lf 10805813401) (lf 10805813401)) (node (lf 8707854109071898083468) (lf 7453151215494289850380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9224435015574619766954) (lf 98965107114036))) (node (node (node (lf 73735) (lf 963853890657894424) (lf 73735) (lf 73735)) (node (lf 12550840499) (lf 128658162139236) (lf 12550840499) (lf 12550840499)) (lf 122609976533143) (lf 2056427)) (node (node (lf 46732801187861) (lf 128653330300956) (lf 46732801187861) (lf 46732801187861)) (node (lf 2105505) (lf 1130493676758532122) (lf 2105505) (lf 2105505)) (lf 14832738461) (lf 3309867)) (node (node (lf 50031738724379) (lf 8265105214304626065460) (lf 50031738724379) (lf 50031738724379)) (node (lf 15638077577) (lf 5460866824533992112136) (lf 15638077577) (lf 15638077577)) (lf 57731273252903) (lf 3342697)) (node (node (lf 12013887651) (lf 8265105231896812109908) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 5903633724897170210836) (lf 13893198023) (lf 13893198023)) (lf 131407344877774) (lf 117656804786262))) (node (node (node (lf 1253513) (lf 9150620972045170425880) (lf 1253513) (lf 1253513)) (node (lf 134152566751380) (lf 138001460928574) (lf 134152566751380) (lf 134152566751380)) (lf 66526426865689) (lf 3162371)) (node (node (lf 117110136283269) (lf 1026922976333217836) (lf 117110136283269) (lf 117110136283269)) (node (lf 8338874188302428700867) (lf 1130522264463933472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 53332689952801) (lf 3309887)) (node (node (lf 119859250946194) (lf 12080513076) (lf 119859250946194) (lf 119859250946194)) (node (lf 129206375243971) (lf 5903633718300100444168) (lf 129206375243971) (lf 129206375243971)) (lf 1908841) (lf 3252619)) (node (node (lf 1324083581831888902) (lf 8634112170965712289876) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 123159329751244) (lf 8781695095570539806740) (lf 123159329751244) (lf 123159329751244)) (lf 811059) (lf 702645107706527768)))) (node (node (node (node (lf 1204357) (lf 8264952076524132401176) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 9150621006130030886998) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308436063486509076) (lf 8560262121186212380714) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 958549)) (node (node (lf 385055) (lf 7896017197248293535772) (lf 385055) (lf 385055)) (node (lf 33539064422427) (lf 1130517865075179532) (lf 33539064422427) (lf 33539064422427)) (lf 1794139) (lf 3260687)) (node (node (lf 18143619768329) (lf 15033172012) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027664488512300269574) (lf 1130514568553513002) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15772459235) (lf 3342673)) (node (node (lf 2080595991) (lf 125356808634426) (lf 2080595991) (lf 2080595991)) (node (lf 114912724082829) (lf 8560289124092278980616) (lf 114912724082829) (lf 114912724082829)) (lf 13355992209000575549514) (lf 1035911486239457304))) (node (node (node (lf 2483134469) (lf 7896161310237346398232) (lf 2483134469) (lf 2483134469)) (node (lf 1351112876580225060) (lf 1117012562409291866) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 52232641470487) (lf 2039929)) (node (node (lf 14161191059) (lf 9150539909450900865052) (lf 14161191059) (lf 14161191059)) (node (lf 4094124061) (lf 1130534358286712852) (lf 4094124061) (lf 4094124061)) (lf 9224371956933029609626) (lf 3178785)) (node (node (lf 119307280507029) (lf 7896125296833490157620) (lf 119307280507029) (lf 119307280507029)) (node (lf 13356277897) (lf 1130534361642156102) (lf 13356277897) (lf 13356277897)) (lf 125909316706469) (lf 3375457)) (node (node (lf 1335331) (lf 8486529206778466173004) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 8559955859918876213260) (lf 6376005711) (lf 6376005711)) (lf 15906676941) (lf 954865384644313146))) (node (node (node (lf 1122439) (lf 9150566928849641881624) (lf 1122439) (lf 1122439)) (node (lf 1466531) (lf 9150639029324633423974) (lf 1466531) (lf 1466531)) (lf 9076770979996205891734) (lf 208915397509180)) (node (node (lf 99516339626131) (lf 837768490630152236) (lf 99516339626131) (lf 99516339626131)) (node (lf 5033730115) (lf 1130512368456482842) (lf 5033730115) (lf 5033730115)) (lf 12913153249393488019486) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 9150566944242804670516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1044949476048404616) (lf 7674476113383164837896) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 61029808136231) (lf 3457387)) (node (node (lf 55528357404707) (lf 9150548947436481200212) (lf 55528357404707) (lf 55528357404707)) (node (lf 16040714439) (lf 7674521155976508391444) (lf 16040714439) (lf 16040714439)) (lf 202317723664464) (lf 1053962168632688730))) (node (node (node (lf 614411) (lf 1116976278525575192) (lf 614411) (lf 614411)) (node (lf 12819161239) (lf 1130496974085505032) (lf 12819161239) (lf 12819161239)) (lf 136903762043093) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 1116994970222805036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 13758931139) (lf 936838890701586468) (lf 13758931139) (lf 13758931139)) (lf 1585320401054597152) (lf 3211591)) (node (node (lf 15944730714125) (lf 112162668904506) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314800843) (lf 7674521149379438624776) (lf 129207314800843) (lf 129207314800843)) (lf 66528037642341) (lf 3473785)) (node (node (lf 10847144907794593103878) (lf 128657088397396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 8560009908611962896406) (lf 6107619411) (lf 6107619411)) (lf 2056437) (lf 9150287705672744402968)))) (node (node (node (node (lf 1335431) (lf 98966247473176) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1117010363386036310) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237781) (lf 8560262132181328658494) (lf 121510599237781) (lf 121510599237781)) (lf 2007253)) (node (node (lf 1687686) (lf 810733702350274588) (lf 1687686) (lf 1687686)) (node (lf 32439015923739) (lf 1130534357749841932) (lf 32439015923739) (lf 32439015923739)) (lf 12765696389844703002698) (lf 3211543)) (node (node (lf 48929945346057) (lf 15435874348) (lf 48929945346057) (lf 48929945346057)) (node (lf 13893165251) (lf 1130531061228175402) (lf 13893165251) (lf 13893165251)) (lf 15504007363) (lf 3473749)) (node (node (lf 6375596055) (lf 9150639005135377612858) (lf 6375596055) (lf 6375596055)) (node (lf 121510062301381) (lf 5682263784414951669772) (lf 121510062301381) (lf 121510062301381)) (lf 130307900137643) (lf 963856091224653852))) (node (node (node (lf 13221568645) (lf 8634031073187070640152) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 126458870415456) (lf 4228243499) (lf 4228243499)) (lf 103367511432038939215151174) (lf 9445854497302812360920)) (node (node (lf 12013756563) (lf 8486484144393913319452) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 1130507970141470742) (lf 1564735) (lf 1564735)) (lf 14832853205) (lf 3162407)) (node (node (lf 119307817394325) (lf 112162266251316) (lf 119307817394325) (lf 119307817394325)) (node (lf 14564253833) (lf 1130531063375659082) (lf 14564253833) (lf 14564253833)) (lf 9003056068993060733092) (lf 3514795)) (node (node (lf 3422904355) (lf 8634112166567665778764) (lf 3422904355) (lf 3422904355)) (node (lf 7449731147) (lf 7674521151578461880332) (lf 7449731147) (lf 7449731147)) (lf 13503521126143666995278) (lf 1026937272333533268))) (node (node (node (lf 1122313) (lf 1008889886931681304) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (lf 53332287348821) (lf 2105589)) (node (node (lf 99516339658901) (lf 1008905279020367916) (lf 99516339658901) (lf 99516339658901)) (node (lf 13624713411) (lf 1130534358689366042) (lf 13624713411) (lf 13624713411)) (lf 123710025162959) (lf 3227961)) (node (node (lf 102814874558611) (lf 1008905280094470196) (lf 102814874558611) (lf 102814874558611)) (node (lf 1663051) (lf 6051198663690790535176) (lf 1663051) (lf 1663051)) (lf 127008828350631) (lf 3309935)) (node (node (lf 12148056227) (lf 119860995244116) (lf 12148056227) (lf 12148056227)) (node (lf 62128917192781) (lf 8559982885914686996500) (lf 62128917192781) (lf 62128917192781)) (lf 1007735) (lf 15033491552))) (node (node (node (lf 81000833945388945089052676) (lf 918820090991181852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 104465551376534) (lf 1130531058946473992) (lf 104465551376534) (lf 104465551376534)) (lf 123709622509721) (lf 3514795)) (node (node (lf 10256524826167014998022) (lf 963886874261880876) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377182403) (lf 1130534359360454692) (lf 125908377182403) (lf 125908377182403)) (lf 123709890961569) (lf 3342663)) (node (node (lf 88521223397517) (lf 9150539925943575281722) (lf 88521223397517) (lf 88521223397517)) (node (lf 1053962173398221003) (lf 7969714090555602108424) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 136904835916005) (lf 3375485)) (node (node (lf 15503515811) (lf 8265123247394833252438) (lf 15503515811) (lf 15503515811)) (node (lf 14295916691) (lf 8191327228716233981974) (lf 14295916691) (lf 14295916691)) (lf 2023651) (lf 954846689523761176))))))
set_option maxRecDepth 524288 in
private def p24268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a208dc11b14f5344630285fd0c9e29ca66ac0af01fd32f61fb84d3094132363278653158d31f664a8d0102812bbe02780a7032606a407f8aa1997a1ae2091c6510ca605ac32e8c7d0166063c03c8c951a222a840918aba8d9f10b42718adc8d1f1b3c39a868e958f07241184a758cae1dc43c1878094e33234031411b82362aec0968a708237047c08d8a7494f72b1c577811714f519fe33f87208e571e0c39547738eea1dca34cc69901352afe56a8c95157d1c6e3c1871a988b014c3278653192607bc66a8ad2842f085c327892294e715942b486e587ae172a10bcc450bee18242fe82170dca1e343688a731a323254680828504de1944329816b1a020ad432e85f70c0a196c16482010412063c29e80790c9e25ac52781d90475346610b86e50f1a1dfc15a8a670c8e195a539ca730dc62b5210bca73042d345e059816e959f193c329822d15a529ce53982bf1a2e2b3c2fb86090c0a17f432d864f050209b4104896b0a7a07645274d17857e18242fe8d1584020a02539c2bf0dc7325430485fd0505085e15a85f70c12191c32782a3054a092c10b896b04de09b46808ad504161b8c5394d138ca2194c016802f15222aac059818102d91b8e02782c9159a029c095828d0dc61b8439a875d0d0e1b0c0308c9300622b441008ace9a23045c0898aa319562a22687c64f1a1b0f342e54d0b95a6165456c4d098c9e172a683c00300c934161e6809e9a070f642724d01816631f267fcaeb03262b0a673cce71572064455d4cfd95ca06440c98ad3192a2af267dc6510c9e2c5c4e08b1499f306f42ab81f699ef014c64981f50aae2c5267ac09b1972324a679c76f0d8129de55e8aa914ee33c608980fe99df1ae4676c76f0d0533ae028809b19760412674c78d0dc9339e0c98197159933960b8815898732c1c2ab8b308ed317cc32b8c390ed1338e5998ccb16893386021808299bf1df43644cb999721b02665c3d51995334e0228086807700ec0414cb38ca626721cbc3c7072d29e61df83c3166119e66598cd30d8a19c433c8a790dfa3342659c6530ca2193c5688b070b2a0b644cc8a2d0632054c33dc6ff013619ec34d46718d7e1b1433886790d021bf465946778cee337634a809a99b7026c34886950ce219dc34086f9196732cc0324cd98ede1be266bc6c50e6a1bf266ac1b70461334e0de81f099a30b6418c43978ca2193c1cb4ccf85b210ec18e4ccb8ca2332a666c0230461332e22784e89993161c2b24cc793822cd2662c6a101fd330e0578cb699831a4434a86710cee1a043508cbf80c2000407f4cb7996e026a65ec76f0d4132ee3508cb98ede1a5265bc69718b603fa65accb515ba067c55c4cb5832e066c5644cb3800a0c62658c07300ea2b4a644c185191132be030809b191b323434046ad8eba1ab2656c19701fd32ae0bf8ca8993b00bc093806099231dec35f4c8b8efa1aa2051c2c90145320e3bd86f481472bcc0518c8b1939028e64f8b21190609dc587823d037a014c5798c91194e01d40888125025e2adc5a580b1021e111c5a68c870146326e04d8c9b0d31327664f8b21190609dc587823d037a2bcc64880a300a607bc0d486bf0ef61ada540c09f076206a404d8c8d0d6d028e5798ca70146029c0558a9f15022d2401d8c9c99072bcc64886090bfa2b2c0288119050a320c07f869d0ce21adc64581a9014e081c5404c8b82e232a46458ade9953194c328816a994f18242fe805900b60a12652c6a30eba1b0a651c0ff00c2328634e877b0d01327e329864f0459327604f83e7010d0e5e1cb837e990702b40578c82993707bc64cc6790d891d4e3c18752992f1b1404d86790d3132563298651191d324632986510322064c6484c93837a07ba648cacb15be323e05c816e991b1dec3484c8b82e205cc0ba8ab7153e32260208082990f194432783c1077a321659b89c116811d962ea867d8cfa1d92641cc7d15bd31fe32e86070bee31fa640c1e7137531fe183842298fb194c328816e839b187c18084cb0845072e0e581cd0c21190e24586428cff19fc3bc4c7b82160a1263cc14f02f11b563c186d498ef037c63ac62118e931b630b8c6c98eb09341374c738c5e31aa638cc51005131be30f83f908f21334070842498db0fcc2094c6b8cd631a630d86428ed71dac2f946b18d621c763ba871c98cf1c64394c78d0e5131960d8850a8e4b1e3439246d78eea1b5a620c6050bf23102631c5b509820dc41d2473b8ee61dd439d4c618c3a14ec3328422838b07140e182b098bf0ac40e1822a889b113c22680c288b30b9422c49c1879e0b941c149bb8c4209b24dbc9b7137326e42b88577138526e64e58573138126de4dd89b90aea26da158c6530561317637d8c5b8eba1a8a62cc24f04d9315e04e802898ab18542998c538cae1d143ba878498a307140e38610989f18b42714c4d87b2027a322c66b0c89312e0998c49816203ca623c4c7075d31163278653134111661e7837a88a711643008452872b0b7c1ca4c4389fa0f2c2724395872a07ae1e3837a83c707ac0f180289883133c3334c3f8c960d8461ec49f1877195c3948c398f1a1dfa61bc1c9045130d63b887438f061d0a619c64b06c21292618c3eb013d30be0608168941730bc4f18461141530be232846b13a930b61fe83ff005130ae32584d307ee127a31ec6130c79) (q (ReplayFast.packedGroup 6 0x3554588827705922af422d8ae5015e10ec577814f130933de64f8cf6965b028c5964cf78c9e19440db89c102a2321c0cd8073009e2c8458082451a4619de33b86c1048a33da21cc1511a4610e46468d550932355e6468c8700e6066c0278ca301361a5c3ae86ed1aae0b0e6468ca30585355e6468c8700e6066c0278ca301361a543b786f9164229b4323829b052a0b6c696c54904122c7a691c0a10152327c6b2443982a2193c3298c9b045a0544643807303360afc697804f01361a543b786f90bfa193c32881b7138218142b684990c8e194c6aa8a6d1602155c4ce829b052a0b6e027821f06360b6c21c4c9b8c9e194c1168b20836f054424d8b41190e066c039804f193e2c5c12081b719362c94668809b0d2a1dbc35086c11a5a348a668c0a71ad9326e58b8653053a1ee404f41b782a2126c5a08c9f162e09040db8c87033601cc02786050bfa193c32983c919a2026c0538aeb05922c9414e89a1193626942de8d3f933a08242b14cd182a2126c5a08c9f162e09040cd804f0d2a1dbc35086c119a234fc5924cd18d2e1d743768cd099372d0430285fd0ca615b461c899c836f126c59c80a902a22d04643819b00e6013c64d81b7162e090404d86950ede1b046918d4580b6027a696c2770592356c69c8aea9a4709046968b069937126c59c80a902a22d04643819b00e6013c1ed831519362c5c120809b0d2a1a5c3b7875d0d421b043768d231aae34fe6968b0704ee34946ad4d2d809e324a691c49b19a32d04120819b1a45326e0a8849b1682321c0cd8073036f013c3278653191a08c458381b7048a326a0a8c15115270f4c68441519a1e193c0a885ca8cdf0ecc0278cd0843f013c18c4151843e2cf45a283d7166a0b645498b2902a22c743378afb8322360a337c21f167a0b641d9804f0c9e34b459e83b3015201cc02786f90df61dbc3ae86950d46026c11e8b0d059209dc5788d391ab505463298b45015201cc027864f191a08c458681b703862bec01880650d021dec337801302a235da549c21f07ae2cd416c83b3015201cc027864f03322a4c58e823f01361a543b786f91a5b0c64683c5450b8d2a4e027864f0ca632341188b0d0386090c6968afa843f193c686864f0b9634fc10f8a930936066c03983d707a62cc46bc8d449527126c32785cb0c9e194c1e98d70843f343c3278d7b1ad608fc6be849b033634fc039804f1ab62ce405780a9076e026c34886930ef61df434086a90d92055c59c80a91a0e2a4c10f4d6b8936066c03986510c9e35d46b583d300420e0a6bec64f1a1a016469f8d6b047e35a432785cb00e6126c59c80a90336013c1db809b0d2a1dbc37c86930efa1b2435486910ef61a0402c83d71662341c10f8a9302ae02b40078001062e018c2168111021d341e0278d06952705c432e865b1526020c044804507492a4e32e865b0ca60eac549807b12ed35ae24d819b00e635d46b78d6b19f535d659c83b715e934fe0a781551aea34fc5648d7d16522bbc6c1c2c915e13606010809e9a7f193c6bd8d3f093635d40aa814f1ab62c945778d6d85922baa69fc49b0ca2193c329829d1ada007c010809d046234fa6bac1530c9e01646ba8d7d165209dc5868d0d1aff013c5a280a91aee35a459e4d77968a01cc1d98c9f1aee2c726bec64f0ca60a741168b1c9aeb343c02c8d6d0936054c0398d751ad235e659c83b71af135d624d8d749af70f4c2e54d79809e2c9459c80a904ee2c1c6bbc23d19e935d602c8d691ae7193c3298d71845a2c5a6b6c64f0ca60a746b6822d1aa935be329864f0462009c32883d3070535b614e81531a0a35ae1e0849b00e635a457ac04f0c9e194c58b8b39191a02a457a4d6987a6027a57ac231160e070c1218af51a5b026c0188d2c95372a6c1cb8b449acf2a7c1cb8b489a6b2ca45938a91093634d26b2cb1d151e2c6424d8397162d349e6938b249ac70a740ae4d618ca2194c6afc29d13191a6e34d809a9abb0a7469ec64f0ca634f26adcac909362b0a6a9cca31aa53566027809b0d2e1d7437682c2990b19443278c849aaf19443278b231652270424d8b249aab33ec24d8b1c9aa72c441208b2c9aa310ec503417395ca05cc5544d4f8226018a6a6c38507c1352e08981009a9313bc4c8443988721da26a3c04f005601926a2c60709a217f418a845b0ca2194c4c68985093610ec5614d43842e342c56f4d418b2a0d9a651c23f194534fe1c18b169a7b16544d04cdb857a1da22e7c64f0b9d164611f829d001e00440ae8363044910f60278cda886f02bc24d859102ba136414d843d086e1da269dc43b19d5331608b80af0ede3312577c11715dd34e608b8cd494f329e459b83bb168134de348809a9a6b0e5c5924d33809e01a2698c1bd03e134be6978245048e2c0a697cb0f04862cb2663ccc7167934b6348877b0d020192695c4391a5310d43b44c978ca22c5c24d8a3083e3325c0f84d278b2a28d2692c11d19a9348e14e82c09a3310b427584e295ff2c8468c8afe9a43013c031498189de10ec4c045cf8ac2173a65fc04f0066018a651c24716411b1627783e48d4b013c35287350d8a07bc006800319451a9602786870d4a32fa643c3c5190d32e665c81f49a3f026c16286971a3b1d743764ae195ca2b8468cc1c31a311bfe37886fe9a371a4c04d4d198c9e194c1174a7b99de) (ReplayFast.packedGroup 6 0x332c14441bf857e134430485fd19c60a2208fc3cb07aa2cca08dc151000a029c05080a9037e055c14e805f0ca2193c18a811f09ca351408d839706fe2bb41ce84fb06a9047e0a883d1023d06fe3288a9718862a2a08dc3150ca218142fe864f0ca634242b6811b18862bac5798ae30b2a190a08dcb391692165408d41578ca204b46218c9f15c904b664f8b18823f0014054815107962a6c59c8c9f1aba2c6208dc3150c0a17f432786530d8a2c22002c151000a0f44006c6510c9e2612002c2d3033205440278651000a0ec427484e5085a13ac006811b1662332c2228ac3167602bc08f81010d3a1dec35b812d0b9e2d041dc8b39188606b4575412d958608fc3528b0682370544002800d0ca20ec427284eb09d2066402f83bf0766342453c81571692332c222869d18861dec579811b0d6e06b2006c651076213942758199009e0eec1da8b39188613e45758b3b025a01a467781ac800b0b4c11f819902a201cc027865101361a543b786a1000a00346ae8b3119960f5456184e9015e10b42228101023e2cea006c00505a608fc0398199009e026c34a876f0d4205440068d0902af194400684e9085a013c59b8157088a02bc080811f1695055e59b8ccb159500361ea83d9166d0016169823f1642357400680730332013c04d86950ede1be4348877b0d02001410f854904122cfa002c04f000a0192006cb21062a0b4c11f80730332013c04d86930efa1b24354800d160e30e4698400d8b7617f418a86050ada0a7411f819900e6191c3278653093a16541128999044600340de81c1037e15540ab8a6b19b52c860a8864f1a320b4c11f80730332013c04d86950ede1be4349877d0d921aa4348877b0e221a040a886510b222c845498317070a0e242168d4709d20f640438a9e9a332d04651c3d90b952c86027865116422a6e1e583d916912a4e0278651062e34641f042d38332054403986510c9e194c54d83d10706009c16982310ca2193c1e884e506fe0d7c67d83b507da2c62169c65107a2193c1c180270ca608c432883d10c9e0e0c169835f009e33ec69686f90ede1a5404d8a9319452a6e0a881a9153629e457ac05d161d2a6e57a824703320544039804f0ca2026c34a876f0df21a8454d8c8d162e348c58a8ccb07aa2af427480af085a1114080811f1635348e16c8d231a5b013c3288b209a4732341e58b191a5a19ba54dcaf502a2327c54d4b2189d210b418b4b0f87aa027a54dc24700e60664027809b0d2a1dbc37c8651162e2c0457f8b1519960f5454d8abc95ff013c32882d90aae0c74337842d16322bee1e584e895eb05440d48c9a953713a4057842d19d510e634a876f0d822c846468b0f057e34bc0278aff037207ba0dbcd0f15e906a61ec8d0882a319443278151035206dc4e08b3508722a6c5378b2915f632d65a68241078601cc027809b0d2a1dbc3508cb5161a0b2413b8cf595e234e45644cb584820f0c039804f037a155c0f84a6f953601cc0cc829d14dd2a6e05080a9153529be327865113822d3459a83c30482013c04d86950ede1b0453786970eba1bb41614a6f969a090459a804f19f22c3221cc1a9193e2c720dbc15103522d3459e81b7014e2bc41648b29193e10e2362c56d0c87155c4cc41b782a206a45a68b3d077e01cc0a5804f036e2ca464f8b1d0482190c58682c904ee2bc40958cb51986356a321c15103522d3464f8b1d048201cc02782c915e2064467a41b782a206a45a681b7191a10e66ae8b1c836f05440d48b4d077e01cc0cc804f048e026c349877d0d922c3464f8b1d0b2a0a740de8224835305440db84390d8a348c69a8151190e01cc0cd8439036e1b146918b2d0482013c04d86950ede1a8437c86910ef61c4467b81a90c862c9c6b2827714d304ac66a8ac48c8733dc32786511382197432c86531342352424cc04f0ca2193c0d585bd0c8506ae02786510c9e35320d4ccf700e6066c120804f01361a443bd86b70932053c14f829703562c9c0d48d648357013c04d86910ef61adc327865113823564027809b0d221dec38886950ede1be4328864f035615542a882db0c870f941f184d3070a0c5c169838085b717dc2fe86470cb2193c2de87690c26185c531864313ed06ae027809b0d221dec35b86950ede1be432382db063629bc26981ab059229a2691c19b00e60a7432786511382348c05080a91ace34fc054805b013e0f1c327865113822ccc2a48209168d34fe30285fd0ca634fa6a6c21f06360b4c2698d4d07011b160db8d550d8a34d605380a1015234d46b2ccf705922bb2362c151190e01cc0cd84391aaa2cb4120804f01361a543b786c10d221dec38885fd0c9e19440db89c10c0a15b432e86590ca633dc6b28d6b133a26842de86c51a932c8c1648ae90a0e3522362c5570d8a2c0c1648ae29ad701cc0cd8241009e026c348877b0d6e053c6b58d6c9ae304ac0d64d659aca2cca6b5c6910ef61adc6b58d599646356416484ef15d135b658182c915c606a609581a89ad71a543b786c10482013c67c4cf78ca2193c67b4d658482013c67c8b089ab32c8c16481ab15d135560a885fd0c9e19440db89c10c0a15b421c819b00e6194c14e8d55133a26842de89a49aab348c05080a91acd348e11f8c871ab133de1e389859b020e0a21cc64f0ca206dc4e085fd0ca6181c21c8cf7191a))) (q (ReplayFast.packedGroup 6 0xa7414a84eb09de13b467d8a6d086e2b9458d8abd0276043c0da80ad19c901fe000811f191a0014039804f0ca2193c329821f033205cc0158b11165a0f4459282d90b2a088c4c48703029a1dbc03f88c10d062a440c28c9d1555087e08f8c8d0002354c0028073009e026c10f86930efa1c042aa8b29165a0f4459282d90445155608f8c8d0002354c039804f01361a4c3be86a90d221dec340821f000a15542c8cc8d163a0f4421cc6950ede1be464684391a462c5a10fc001023e01cc0e08b2d087a15241048b2a838301cc027811b8136001432886531abe1a5c3ae8733023e001426c84351aad000608f8c8d000a194432983d907ae00ac0008b231abe2c52015c19903362ca2000c3d9023e3234039804f0236026c0e08073009e046c04d83d30c9e00ac11f8b250b8e0b640028073009e151433786f50dee1dec3be86810d521c040328367000208740ae402b823e3234039804f0236026c1e983dd0c9e2c446ba85c7191a013c2a2866f0dea1dec340806900ca04ac08e8131024e00ac0168033043e2af458d8aa9151e2c4c0c284211895046e1e9864f1a0e046a10fcae7047e2b920e0cb29047e2c7208dc6950ede1be4349877d0d5219bc10f811b1649047e30485fd02a20a1408f81bf876206fc68480a3190e0f0c1df8ce319ee29e46658b3c837f0ec41ee83b50382164208fc11f02a20b2448781bf03221c4c1e58aec837f243c0a8868d014601cc0df8a2716120f245824445809e26620dfc90f02a21a3405186530c9e21545848cf7160e0b642228241037d2156346815110aa028a487c151194e0b244c2890f03221c4c5878ae8921f26141ee81510d1a028c2fe8609050a0b24002865d0ca219645358b0515c6332c4874a6b80e6289e027824501361a4434a877b0ede1a043608987133304ac030800303dd261e164804f03de324c0dc8ae0930b054434680a30592013c4c2809703222b8c2ab867103e92616346815101460b240028855130a0f4458382d9088a09040db444582a21a34051800500e6013c04d86930efa1c04222498595c60f7432e86510cb2243e2838b0d09de28a242ac073009e09142ab88548d1b054432982c900e6013c32783d9079a1c4c3468b090cf2215411e822d1631215665c809a8d1b054416483d90e260f3432c865d0a0e0f5c32980050ca2193c3468b3515d213bc4c38a27045a243c10d8b148e27066c0c88af08d1b0f340a882c90cb219741ec85070bfa18241428005009e19443468b0d15c613bc0958855035a042c35c89ff0ede10bc3418b0b00c604dc0178aa68d1b0f341ec8ca70d1a35fa364c23d19251a360a883d300e61a3411e86791ae619bc16486f50ef61adc64f86c595ca1a8e2778d708d1b013c04d86950ede1be43608679043e00440fb468b931a0a7409646798c9e341a16dc6510c0a17f418a82da8cef1df4380464380ba027a2c8c6510c9e0edc1d98cc68aab0a740ae800100c90e16027809b0d221dec3408065000607c2111cd410445056e349877d0d921aa40cc8073190a10e42c886930efa1c043548199076200140398c8508720d9414e8385070e0e240ad8b2f153e05c42a8c045010913e6002849d8ca218142fe864f166e15b451a8a310b7a28e2222cd41036d0b6e2b6855714610b4e683866e8447327c58841bf845a2c020dbcc9f1601054630485fd0501046e0cc800500e6003c16c815d053a06da002c151000a046c05380a9037e0b2457683cb023d070632884e509d2197430485fd0cb20b242858447050906fe3288b2718862b9a0b9c14b0322339c13b8ae682ab323432884e509d217f43038b19162213e413b845682a7194462182c9164d046e08d811f994e027a08dc00502a20f5408d8b2307b22cb41d88073009e0b2457481910256047c6468277162a054c560411f82a20f5408d800516460b24574819107b22cb41d88073009e2c141228c9f0ced046e00281510796046c59383d9165a0ec4039804f05922bb40c8812b023e323413b8b19158a054e1208cc2823f046c0a883cb000a2c9c1648aed03220f6459683b100e6013c58482450aae327c0f881bd1631046e002815107b22cb408d824107a20ec4039814b009e047c0a98b25059209dc6738ac3023a330a0a9c153000a05441ec8b2d1a7a046a0a9c11f02a20f44002814f02aa054c59282c904ee2bac5778ac282a70ec4039800502a20f64596811b0482013c0a9809b0d2a1dbc37c86910ef61c4414b829f0ca2127416c866f062e15442aa842d09c613ac16d83e4823f00140a883d9165a046c12083d107aa0ec4039814b009e017c30285fd0ada047c0b98c390cf105ce0a883d9000a34f4596411f800a05441ec8b2d023609041d88073009e054c0a7809b0d221a543bd876f0d6e1b0467c8d6c823705441e883b1000a013c08d8c8d162e2c4416c82c904ee2b9467e8abd023a02bc57780ff02e205d40b9869d0d462a3c020877b0eba021438886fb070a2a4a08dc00502a20f6459683d107aa0ec4039804f0c0a17f42b6811b023e327c5888b010592091457f8cfd0cf5047e61c8cb2823700140a883d9165a0274039804f02a6053c64f8b1116020b241228ae502562a0203fc02d05b20e2403f868d0d161dbc3be86f90e262a4a002c1510ca218242fe82bf000a029c054811b023e35140df8c4315d2) (q (ReplayFast.packedGroup 6 0x90c58041739a1e054c08f411b80020f6409f83b11a1e054c3278ad10486046a007cd0f02a600043288653001e2b540b7801d013e000455f8ad50ca2194c0b780b31556044c6898217009e0ec41e983d907ae2c9459481731645087e0b781c1803a027a007c64f1a1e054c00785ca82a7000405380a101522bb454b8cab15b5003e00083d9027e0f5c1e983b1001e08fc03a8d0f009e1944329809b0d221a543bd876f0d021a840db815315b6061464a816f158a02b4059843b1a962ac20dbc001009e19443298ad7192a05bc56080b3155a00bc6a741538002013c3288653023e2b6459e8c9502de2b0c05680b30876352c557412d992a05bc56180ad1a75003e687812d02a6323458c800f1a8a00045698c95157a1944329816f01662aa4089802f042e013c1e983d907ae054458e815702e70d8c031c43b00c60c5c0adcc830d01053600086510c9e194c56a814d1621054e684812d00020f4c1ec83d702a6055c0a8813f0486056a096c0a90259056e03b83b10002013c04d86950ede1be408f8adb030a19e464a8ccf1589055e00086510c9e194c56b814d1629054e00086510c9e194c568814d1601054600086510c9e194c56c8b17029b33340b7413f833a06845648c9515b9047e327811b9a0e001602780770cf619ba000c11b000202a40538091011a023c0028073009e0b246b28aed15d6327c653809f15ca0f241e68ae9014610dc381876f0d421b044c38ae304ee349455d411b829a001400080a9023e04fc32886050bfa193c0a9805b19ee0544596809f164a0f2408d859504122cac2b185491459054e0a6800500020284054811f027e1944327815115222cb41cb8b250b2a1f5c0a981558792027a0a9cb03165a194430285fd0c9e15b45918557145905460028d61029b001400080a9023e04fc05386050bfa326c0ab815100b6323458e8cf7013e0f240a68209163e158c2a48c9682a306dc08f8c9b000a054416d86430939054600280010152047c09f86050bfa0f242b684f90aae1944518413f8ca2194c3458b26823f343c00080a9014e00142fb86510c1217f432c8653164e2bb4096829d02a208041048af904da19045a3892d1316099c145863b1562209409f8b428003047c02d800100570ec404f400d801e0ec418a83bb001a33dc6848a78801b003459c400f87620ed41dc83b3190a173c0068b308003047c000800f033205cc16481530055003e000811f191a016c0078155059209dc04f8073009e045c03f824101361a543b786a102b60f24169415b809e29a45764155801e000408f8c8d00b6001404f814d822e358408dcb2707922c8a03fc07f16920f2459b411796320f2458a407f879a0f5c599400f8002047c646800500e6194418a800f057e09dc03f8d09014605340578117043e13a40aa842d048233aa03fc00f023e09dc0008c8d000a01cc027807f0146053408b821f07960f4458c8b390482046a08bc3150bfa181c268845b022d0536007811f04ee0004646800500e6013c5628abd19ee0904561811b813610dc33b8692822f19446a8407f862a01cc32885fd0c9e181c1ec83cd030a116c58c8ac5029a02bc21d8a03043a33aa007c001023e32340028073009e01fc6848d5301361a4c3be870102b6003c039804f023e323403f8d091aa6046a03fc001023e3234039804f022e06146a9809b00fe2c9c1e58b2880ff1a4c3be87010002061408f8c8d000a01cc2c8807f07960f4454d8437167106161ec83cd1689045e000811f191a0014039804f022e354c04d86930efa1c040e0815b96222c9c5968cf7086e2c9208bc6510ca60f345938d5f1631003e34a876f0df21a4c3be87010d52047c646800500e6013c328807f09d210b400683170872003c6b1407f800a01cc5a68b1d14de10dc59e40018002351408f4001823e3234039804f00020afc164817304ee01fc08b80a302b60614120809b0d2a1dbc350822307aa0b4e5608d3915d1088e0278cf482b701cc027815b0482026c34886950ef61dbc35b86a11a4a088a0adc04f0d8a2b9455e8cc50d71045e02783d907ae2cd45608ae9023a13bc66a8101954206b203fc001023e09dc15f82c902e632340028073009e194408080a300fe087c1e8815b0482026c34886930d2a1dec3be876f0d6e1c0437c86a105a610b427184eb086e2bac5618117035910de16c8d4085a70c5c00782d9020a2b0a0adc11f04ee0afc1648173191a013c572815b1579087e65a8b1c80ff0c540028073009e17f430384d100fe116c120809b0d221dec35b821f0876088e3518aba843f194450341018002047c13b82bf059205cc02783d902022bc4564815b822e335434e877b0d0201a2080c001023e09dc1ec82c9057e05cc646800500e6013c328864f00fe040404d814d043a28d20a6c6510ca62632080c3d30002047c13b82bf059205cc02786950ede1a840a68aeb1586045c057843b0201053634a876f0df2193c169407f8c0e17f418a845b07ba196432e85070ca22b9455e84ef087627fa000c07f0002066401583d51645000603f811f191a000400286510c9e05345888b23165a2704693414d823e32340008d5300e6013c04d86970eba1ccc349877d0d5201fc00286510ca6056c0a68d5f030b2c741ea8b14829b323402d80730ca2191c327865309b2263451a84d5085a) (ReplayFast.packedGroup 6 0x1af22fbc77b1a6d17ce3bd87588b9f1bcc36d45b18de61b4a2d7c6f30d6916b639f873c8b571cfc39845a98e7e1c822c9c73f0e1d164639f86b28aab1d9c3ab45438ece1c322a0c7670e8d14fe3c687508a7b1bc43b0453b8de21d3a27cc6f10e2d12ee39a875e89731cd43a644b78eba1cca25ac75d0dc112ce3ae86ba884b1df4212449d8f16195a24cc7890cad11163c0865688731dfc32b442b8f0e195a214c7850cad109e3b685f2802719d400944258ce6004a030c0a7009e0182211c29d033208fc160439780a61b22057c0af00a232b21b1c64b19790cbe30d864485b7187429e42718c4209c2169c64f0b550abe32982ae8587186c31f42ad8c3e109214cc65109690a4e32785ae84e7194425b426f8ca212e2136c6510965043e02c810e8447187429d421f8c3a150a10ec61d0a7d086630e8540842f187c21541f78c3e109a0dfc61f084506de30f84288357193c2d641a98c9e16c20c2c64f0b5105ce310826e82af188413941538c3619020a8c6530559053632884ba827f188462c4001800229f2096c00114fd018653d80608247148c014411f80ba0cba08dc7350ddd045e378870682271dec3534103804a0c4a04dc02302dd0036327800c811b014c0fb407f8d2e026a034c4930a15018e1e5809e80bf0174017c3d7013d003e02c809e801b34442e34001801e0034017827700020b24673805f07a2045a000c063001e00bc13b8c8d0592045c000805f07b2028a031c00f005e09dc00682c919cd00060068001042e33f42ca8cfe80bf1944329816f015a32a40b88c95001a017c577819f15e1017e55d8195159100be006808d001e000430485fd0592018c1428c95159a065456e81a902350036007805f00fe01a43298277191a1944164800d195205bc017811702e202b41e9811f0482028a006c05f001e01fc0348cf7059209dc646864f0ca227040008217009e2b5c6588ad31572003408e81130136090410e810315bd044e0278cc080ff003c05380a91ac901a602f8063801e000402786090bfa0b241428c9515a22b3409580690d021dec35f8c45047a09145698d6f15bd017e0078001042e19443298113191a09dc02f815319a204b4654816f02e202b41648d0f023e1654051405f801e044c13b8c8d00c61944329807f02de02b46548171001e000410b805f0592048c63e811f043a08643fe407f801e000410b864f00fe2b4c10e82c91a1e040e2e58adb159a2ae432e85fd0cb2194c30383d907ae2b7422d850713022b5a031c113020600be328865302de02b46548171001e340413b8c8d00b6013c16481170246047c1d880751502026c551802f00c5040e007811304ee32340008ad900fe32c455c811d001e000402786510592343c5668adb0766026c34886950ef61dbc35b86a1035a040c27584ef0d9d044e30485fd022604fc096c0a7001e00041648acc822718242fe8113025a04fe64a8284825b0004568823d159d044e0078001009e18242fe82c9050a325456c8ad1159a01dc08981bf0135044e34886950ef61dbc34086c10889018e0278a70801f000410b804f0ca2193c329800f00c62b5455f8b2d02de344c01280b31556044c096807504821654592838307620f1c1e881531652067c657412d829a018e0318d4500c60004328864f0ca604b409f89c107062b5c012816e827f003c0318117023504b60078063022e17f430283150ada000456f8ad10aae1f9c04f41178ca2194c10f407f8002350a031c06300fe003c64686e3022d047e55e8aef15c9045e000821715b62b7c67b8d0a80ff00040318151027e003c10b86510c9e194c697812d00fe055c64a816f004602b40598231022e165408f89c119ee2cca08fc11f02a60f24598415795b60f2456b41518002085c328864f0ca60f2c54d83d115b62ce40b78595004608c458c412d8bfa003c30283150ada018c0008607025a33dc5a48adb16122d142ab8c95158a116c21d8a18825b003c30485fd02363254144411b8002085c56f8c9f1a15018e00780630dc6046a08fc3b10002085c027811f00ea026c34a876f0d4204b42ca8ac319e22aba096c04f159633c455b411f8762013c02f815100ee026c65d8a768237000410b86510c9e194c56b8adf138208b46854063801e1b8c05483b10002085c027864714ce2b7c1238063191a32c45698d0b0b260f4409f8add01361a4434a86970ef61dbc3ae87110df21bb439984990586136414982991a55018e0008adf062a085c32886050bfa15b45688557193e342c1e88a3100022b7c5688557062a17f4302856d048e02a41ee83b1009e04fc1ed8add0fd2026c34886950ef61dbc38886f90355003e00086510ca6343c0a9800f15aa05bc00e809f00022afc56a86510ca605bc0598aab0226344c02783b107a60f641eb8b2516522c8c16c8062801f193c2e5800f1a1e000432885fd0c0e0f641eb812d02362b6c0c28c95023e2b12096c00107b204fc1eb83b11a1e054c027815700ea08fc04d86910ef61a040db411b80020f641eb83d3001e19442fe860702362b6459e8c951586047e22d8d5082371b8c08d8c8d00020f6409f83b11a1e054c569823f023d046e00083d9027e0f4c1d88d0f02a61944329811b160e054456c8b3d048601d4096411b80020f6409f83b10ca2193c329811b02de008c1188173047e)))) (q (q (ReplayFast.packedGroup 6 0xfcc2084aeb8c5e2b62572c09d00ba01642738ae509c92ba602e805907f2115a573c05d00b2015c5c98b7b08662e2a572c40108ad2b8e0908b6e95bf2b6c56f812515c304645ad4adf80b22b6c02b8add96de04545ae4adb8256049c08e8bce954f023465281048f3718bc553478f8f361e3a56cc05b00b209341424ad780ba016c56ac5150ad12b4e0dc8ad18dfa32640f946a5823a1a922cdc59b01192b3e1188255055d2b36261818e959706e4564c24501191c5607b80f1099a06fa32bc6570e292b1600d8021004e30b40fb4ac385be0dea257c4af02dd2b0624d815c928f04cc08748b3847a023241dc4c106d21af240cc18b1a2e1afa2d0c3d30b420bb41be47ab8856155429847938aaa1cba3c8c7910f261fcc06688b28f270324067883a8f23206444d80cb128d1e3e3c78793019e1e423cdc7ab0f3603343ce47ab819603243d54aa980f60af455446678ca6199a55fc6250c792af61fc86350c2119ee1ac867b06b92aee288852c9573132428340a38c9e171c0514ab78bda103418c4ab18cca26660c5899903112a7e28a8a9e955f18d42284aad8b7a144c2984aab85f60c2c0144aa982f61ac420a4103802e040a315c62b154f19ac0a94aa38cd6123c6344aa183660b4254fc58104452a6e28786150ed12a5e54b8bbf070e2eea54bc38907162fea549cbf102562db2548c90f09e91dae240876a88fb11f43b54a8f85ea14b2545c5a908212a061b08c2a94ff133c1d54a7d80de051a36cc5410db129ee26284730e7d29e6288852e94ef11b4538c3f5082529be2e7872294db10ac33e85d28dd3086c15385970aaa1ba23b2c765085529ae21585410a5929a62aa85968d930eec36446f98df2165a0e8c64d056a0742533c1af05a119fe33f84128e0f1c1c2144a2d8eda1042513c6130c7a1dc43a184450bce14ba242c62d090a31aa150c5e10bda10fa0e8c21b0541073e0e781d10c21280e27d84e693ff0efc16c85570639038e07181569333010404344d789da135a4c4c1c30451261e1908028930301644c049858a220c624c0c05d08a524b602380f6921f16b424c48c1809600a242ac51f0c661842412c3c30a9201f23ebc2c704aa05423c6c935057223e23bac1b3098a1dd23c5c0630a151e26287852e8f0f0fcc22f84128f0b037c0b9478381ce05ca3c0c4c5037d03ee059816681eb03ec00b80f48eff182c111477d87f607323bdc3fb037d1dd628580630a091dbe215867d0bad1db62d484988ed718b46344767897e0fec1564761836619b4285475f89960c040db475d8e361d0c29685ed08211d661fd81b68eaf093c0b9445b8c6a116a3a8c63505051d3e183874d87f207da3a3c307042d1d1621585550b311cfe1fc82ac8e7b121c0df4735861a0862399c2c70e6318d408582828e4f19b431086668e43145c0c247178cda06c4168471389820dc4136470d89861c32388c73909e51c3e31a810b08f21152386c16305311c2e037835c8e0f1c7420945af8b5e1272381c0eb036d1c0628d851900511be629f84388def11ac2098411018a0bc40c783af03460f7427b46f587f609b2379c5f50ccd1bc607082ac894f0fdc25346ef890e1402376c51705b51b8e53a863c8dc31dcc3aa46df8a22166236dc66d0ccd1b4e1fa84a48d9f014c37e8cd919323374004808c8bef01dc1df85f68d97130413746c985b21b1603e815b009d1b06028843b077a317408246bf8992063a35ec4e1080209b235dc0b902cd142624985038a12198c28146b9880212f426d826c8d6f02cc0be81668afb18ec2be42e982ce05ac060826c8247149409142e785d20b9c30843a187420b3a030c19100c11ad612689ba8d670f5408f42cf859e199a354c5b505251a9e28b82228d4702840168d2085970b2c33341dd88ea0fe40e64035806a0772348c0591a09077611a81dc80c300b40ba806085431a4415046a1802201f234ec3d90b991a5e13d82750c211a561e584e68cf319e41cb4037846a00da349c24b05411a4667484388d1f10ec082468d81ae077c014468b85ba047a341cc5103d919ee1e4811e8cf31b0c25a828c8c0f16d43334221804602ec0b981ec83770c0c2db8c41044501c635c8ced1a6500de01b81bb00e21a3c11042e399423482170c2e305c21842057cd21194202ba166c2cd0ccd07760dd82670442077430386ca8cef12642d684f28ceb3264343804e850f043c31a828084ff09fc30182868ce7335c03e46719a3a108a32bcced009d07c602981f0800b0eec002459b80aa19c221bc077086d13661e284d8877b0ef4667406580ba0552027c04f00c9019e02780668b3319242cd45978c921662298c6490b2d129e32584a68947192c251449f8c96127a18cc6150a6107be02981ee844301d4110415980e605620aec07302b901f602a831880e301c403e431780aa0c5a18ec05506390c6e02a831a83e7014c0f941f580a607d2082c051020903fe02880fe86cb01dc1b2438f87be0e3a134c61904d1105e30b8416882b185c20a44138c2e104a112c07504490d9e03b83668543193415044a58c961292250c64b09410a9e32682a6854b193415242a38c9a0a8a208c617082114ce30a85328a5b1854296452f8c2a14ba323c7750ed519163ba87268c831dd43a244458f06111231fc7830e15004e3b780128c371dbc36f46078ede) (q (ReplayFast.packedGroup 6 0x85c1fc80e101d62ab40e282b9121a119c40741c588ba06fc1fc860b07e2192c21c87291abe359c51187d3186630b40a581c50b1208726afc4d308ce30fc41a4aad943a119c43a457f899a15fc15c89231252249c47e8d2707be0d84388890c8aff192c30c84cd085612642aa85ad1abe358c6b383611ad6349c5108aad0afe28626b5ca65155a352c52f4d638c96358a6b3c9cd1a4e26ba6afca6314c2272469383df143a134c2794d5d87f22cb26a9c3071aba357c59f8d530572249c48988fd07be0d84388890d18de30ae145880e8e23134c3888c2a9aa7357c324861908521dcc6a98a3918b235966a58a309aa719246b28d6706c2354a6b3c9af18de0a2c41a4d658c9218646b1c4390e52358669f83629abf133422e846508e206fc10b83f901c2214a6aec307165e356e1458874965f1334070848d042d285666387d702962c441b18b2f0c6a18cc50a4d598c6607f428a85830ac9355e1838a41122e0ae43248a290c32291459f89b508560d842aa8aad198628fa6aac2c7165d324e266860b0a36146464981b699af088c66b821e9aa7331c3eb814b042a16626a8c66105a1349e1fc8477037d312e2db8c4a99f309546934ccb858e1f5c31a8cca8c57192c51a45858b0a18aa66dc64b19f10e461ef807b072100ee01d8356967f16dc545ca8b0fad2cde2618b3719b62cfa6a7c07b151935360ec8c549a9718cc6664d49858e0b426a3c1a51521350e15c89229a831914396438185be0c041c04d3f8296331a69ec58b044534ee0f08c2c9a732c4413f4d37804e08ac3eb4d3582fa05a268bc6531a2d34c636b8d2f8bde09a2696c2b9125134ae15c888c9a4f332c0a84d258c6614843084d23830206da68ec22b0561346661a863c9a2f095455e46e38c261b8a689c51b03c20b6a688c6251389343e17880c5036d2c563198b149a1712fc1fd804b1a13011c0db4b6d8c3227b4678890695172db4115474995161d22683c3f5140b0fcc5024d0183b223ea67fc0cd08252db628d8b6c99fb03141344cfb8346140a131c4990ed216a4131841299f30fd45164cf785ea1d72661c2c703fa330a678c2b919e133d6037835a99e3076464b4cef8196207a673c2150dbd339625c86fc996332c43a4462f84aa1f5c163862f16220a02671cb110fad336e1b48b370456007c04f4cd78c1a317a66ac633050933462008aae945b185c5164ccf8c5e054a666c7d7058e332a61ccc3904d1332e5888b2e998308543eb4b438366141259bc4c3166d2cfe6608b3f1686058c0c5818d035e03da663c255198b0b1c1574cc38c662cba660c023045532f636c8268996732cc1344cbb8ae62afa65cc3c70a0132d61e38506996717c420a4cb18b52105a657c2ed0a4d32b6555822299570aec4634ca5878e0df23b6c76d082d328617a8aec993b194c12a885499370b941e7837c992f19242888c9598a614ba3d5c6490a221eaa649c0d900511b8655686e118b132361458868990f0e0c1e383ae8e771cec31e4c8589960c3c3814c7d8eaa190455d4c79816603c2388c72b0e2131a655f896898cf05bc0c646f780421bda59dc40300511e4e20b841104ce2ada3a2c10b08a51bde04e83828bbb133c3b887790e3616b437b45db8b521d222ccc7450bb617742cc879309491d1621c87450e522cea5fdcbfb0e5931662ba8abe98a3182c2ff845098970c0c54f4c4585e2088a621c283188302e40b44c398be2104a5fdc71d04ca104a5f8c50f0ae229aa5ecc5130e8915fe2bf862a979f033c06687f8977f10143084bbb87ea1b4c6338410971b02c41424b8b880a043422d47378e521cda5b7c5bd13e52db60e1821896cf18f4313895296bb184c30b894a96b714542c082da8e8b19243a24b578ee218f25a6c5870acd20de2328836969719244b54b4988d611b440e481989922062346c1e50d19088605882208dd30ad437444d7876e135a360c19f0d8100160548004968f0adc63c4ac183362b0255ec61f157910de1dd843689b3068426c43bd80aa0ef25a2c4c50e792ce62618b38966312fc598436587660d92580ca7b16011c862b887888cd316cc390447d8cd211f25a1cb3f010d010e02181ec968304ec0da4b3f803208aa59ec5570b352cee2f684a49673058c1394b3782c60a6459ac60f056108e60ec8238966706c455c4b3182c62c5a597c25505012cb623a81be858706fc30082c288a7120c2294003800607ca595c60d0ad12ca628b85b305b51f962bb87e4964b0b540198b250d02320c648807d013207d2593c60f0509166e001859a964b047403348b3837a22ca591c04701f12c8615d82bd11cd2c7e26282ac963b18a43138a5e963704a45ad49bf8f1214bc28889be963327c417a89c2895f030425744f189e20f920f7c1b9048607ba58bc3fb05312c5630882e116271484014436585ae0e1c1b24b11839208aa587c12b014e3482586c3d109621392585c5b50a460dbc0c24b09808a020a3e4cb67023a2f623dec46308ce11a44f247bb8f921ef423287ba8f9311ac23087c89593155c5644b07899e063a582c4cb036d2c0e1fa8410921f243c27b4b0180b20174229809d0ece139257fc59f04552be60de81f095e72e341c58b568ad7145416d45678ad617fc2b34af186e20612362c1d90a65000e00880030d892b7e02c805715bd2bbe2c6879a95db) (ReplayFast.packedGroup 6 0x30fc4944b6d999618bc12e8a3b167f0fec0b141e383c61212545c4750e7d29de0ef81e50051285631981fd0a3e0c8c2b4448584ba184c53b846b0e3e255431582c7090a28d4545844508721dc43948cbb14291216663814b0fae2c44163846b167e244c1fa8ccb04fe355448680fd0c46121259fccc702961f5c58882c708d6184c55d8cf112b20fd4665827f1aaa12944a980fd0c460d8255dc7d7162215cc2bb8d550c66297253bc25d00d627dc38f894d16da15cc6a589f284bb18bc0358a550c5e24a412e862f0c2a1cdc4b882b903b212742d887d7042a08da2b6c32d0ad9261631a8c7a84bb09743c2c62f148d1c7e12787850da72eec634425d98fa2cfc317824f14c628ec4dd8c5f03aa093c3c2887b04ba27343f682b102e6052c267818114ee1c7c38c85410e52261455d86d294ef031406f8a7710f531f631789fc98d31f5c1638b1119f218d42514c538c2a1d942ea87630e861d4c53c82330e19313e63e870c987f0ae43bf4c3b83b2242a61ac63d186a29e2619c46f08c221221b0c36109412eee0118c4e960f02045834b35966a2912597c14b03112cb648d82b912c92c0e22f8ca095770bc41af83a69517350c4b5490f87be243a12ec46d04b929a60ea89ba8f5f28e41b18a208eff30ec1b1470d8a22165a0b1c4c302c61c34335c77f04dd18b63248c5315751666215851114d11626182835689cb0c7c17744e186022cba242c4d306c60d866a0844085630f9c04f425d86c20bd45818bbb0e3e052c2aa8ce70561071630a8cf0831b185464b415388aa115c1ea84e480d701ac0b18c3315162cb4619806b038a166454581630f5e130c30e865302a618b4242840109c21844137825d0319054e261866b02c6139c1e8826f0c0216240a94c3380d62cfe0b18b3e8807100c19082ee97f7093c3c24bd9892a19ea035c62f00d6093c640437f87a20dfa5e2c4030c212cfe1278c5f027d06361be801b01ee2a02022ca81008a063259bc30b04392cd62de8a3e965b16242db830319ad2ab618183a4951701ac4aac163198d1cde3248a628e230f441be459982c6130c59b827284331924222406b80d62564035821912e113ce1ee84d109e5086639b806b12c625ac10c846b127e0d844b783df0e22254c3708969065218c428a858119c615a210cc1c5129901ae39b806b147634b42cc821914c6117430c8a4708be2cb424c85ab12aa052c12a82b1042a27341fa8361187e2f642688a8b144508662cc8619165a12642d483f50826031466d82f10b5625540a5825504312a2e59a8a5e8b3307144fe406b80d6166415c89128b3328a42cc8a8b07e6332c5034a8b88d6186431584990b5228b420982f1019a216416381af05a219845454599838a277a035c7370b322cfc03582b908d60fd4663814b124623f45fd8c3280d701ac59f47338a2a0872035c46b0e6609541fa864b0c32126466d85a90b560bc420980c5019a08640a586d3155a0d8c619887507160e1c2688a1d121e042c24181a308a6050c035833b010e2f12399c25508d60fd432586190932336c2d485ab05e2104c06280cd0432052c1b188350e6626ba59fcb3f0572245a59ac7af0b020ca4318856908a22c4459a4b3f8c96186424c85ab14820fd4663814b186626d2598c633065215a22ccc1c5120e0ae4663814b1982166210cc7af18be347410c80190cca2a02556c3f509412a06043818c92ab1b4c4e6836114c516664aa89ab13be27dc1b0859893b7178c516462b8c9218aa4aec1e9043d2556325864913b5253e15c84449273279c23888448f5f183428d8d1c8f5b0f2c1b483a48eff0f44273473786062cfa0a8c25b02a11cd602c80570289128e163810f04fd071618381c488ef144c2de8596858713cc39b84a2838b13340e283fb1662058c0df826f07a211d427341c5838a093c0f1c0ed02e507160f184cd038a11740df860b0b120b0c3308222838b078c26681c50ade122c16181bf0cc21dfa0e2c1c5099a078c6938963094a11dc2458589184912964ac84d312a5078e2668d5d04aa078c25287ad058e03ac06c82af02fa1ebc39a47ad894a03840e281e301da25c437b856f0f5924de6bd82ee8f5f146c28c85151926315c08f80570f5d1bde37b881708d2253a3d6c97112c62d9c3b8872b12d6256449f8a8112a51cd66a882228def11c42328814894b078c26681b70c1e1bdc0a5817309491bde68e818d0032021a252c1c5099a085c0db860b07e211740f18937043a1bdc4b8860108ba129462c873515ae1eb237bc7710e561bdc4aa89391866257249bc56f12c625c437b8b668f5f0fbc1ab473583c207a461646f78ee21cac4b5895906c630cc49b44a583d21ebc69d41e3899a16dc0f1858b0446087c306851918be060455641e38b6e07142668217036e11741f8860b0c1e0ff41ff8c4b0e6a088c62f856f0696052c1d2835f0dee078c4b88c690ee2256439584a49aa7096c1574c87901a119c4854c4f82be347212dc25b04ba00a2596c64b0c9228ca556cc8707590c360f4821c838b13340e283fb1662058c13783d109ce2cb418682df06f911de27184cd1a4e0c4417f84e307f213346278477055a03645568c5709c92ab630e865304b6146c308457f87f2133459642c38916162416141c59aae0c1c6a98b3f038a18bc51d41c58c3213342bf845d037e))) (q (q (ReplayFast.packedGroup 6 0xb43d9828b018a189c31b845d00b601643cc8d55050a1ee412482b3084e12346bb442780b6015c39185a90b9e1de4134863d03aa15bc1094143805a1f7c02c805702860514213843f0f32119c3e4443f98d61f42213c05900ae0514213879508e21f22213c05900ae051423287c90f31050e6b787d3005a1f7c0a1846508ce1fb45518798828735bc3e987b3013a139c01687df00b6016421f8ae7084e1e6407082851aaa050c3d3860f1aea1ee4601814f0fb510fe21f8799051631cc3f6443f987e12fc04e84e707f60a6402d801d01c235540b3442788ce04745ff42a1857e09fa050c3c3037219ca016cd730f6600b4322408586be0612016c6e7087e18d43f587b31ae600b46b8802d0c4618cc6be82c7131a18dc30987d30f8e1f9c3dc83f31aee092c38c85a9084e1c943bc82a10a8e18f2016c111013a139c300805900ae007400a848d039a2ffc5c98647010a05a45e38c03005a028405746e78fbe35cc31a84650fa5191e26686f0887f1f7c6b986350e7210fc23284710f76050c3ca443f8e721ecc6b9843f0286191614587988287016402b801d1afa0b1c0a1443f8e72052c31a87eb0f6635cc3e987c71afa0fcc3098623057e18cc16387e70f7219341258d790dce1dcc32286470c7a151c21f4739998e18d46b986370fd602742738601053212fc26187bb0f1e007400a80f90f661f7c02c8057028235d40d184f50e721c6c6bb87d29afb016c02c827e8f1f007400a80f90f1e12545f44d7b829e0d8a0a1c167035e038424681429af3092c15982a28fd718d43e98635187e13443d98d730c6e18043ef805b00b2119414587990c6609fc3f382c71aea12346bb85a90fd61de462c4d778fbe016402b84950f8e1e1c06280cf028206bc3d34d7580b2015c00e8015028a051c0d786b701f212fc14c4d7395de1fb26b8c05900ae32de00e8015196d35be02c8057003a005407c80f7035e051a65bc147196e05126b6c47515d135ae31a8ad89acf079c1094d658c1a17fc1424d638c9a1b8a65bc1af01f119fe33f863c953f18cc56c47dd860e2a7a3e2c42d0f761f1422f87dc959f073c5674a158b0e2852599c66d16652aee2618aba8ef712fc3bd49478162251a3bac051196d0ea63368774874f0ea433283a68ce7155c3398ac89ac318542224d5f8652120c1ad4d5b81961c1a6abc62708d218f26a8c2231a262aaa6a6c64d056e1112358c3f50196104c3588b46968712245a14ad780de042c2418144861b096412b863315ae145450a8aab061a112a6a5c44b177d350e083828485ff146417f82229a77130c69d4d418c1a17fc14146bf83621afa69dc6bd013d34e61fd83ff02dd349e12c816e978b00a40af8d52963b18d45e246db963a1b6a68ec1d1143526a623889a8846f086c11b4c87990e2452678c64d0c9226824c6c64b0c9a263204dc09b04512aee0b08aba99cf070c11747c98f92049c08a8b7899af0b7c01448ed85720acc4764ccb856a0acc4744cc188d62082349c2b30d253286175837a992f183c0b94c7b821e0a125aec61916b9281663d8928894b12944b149dd98ee0934143c28704fd128e2518a0513b9324e319844b0c21165e29f859699030a1463ec0bd0c2131ee531821b134d2efe31a8bbe98d3035c014425384a2094c014444b84ae31a2221c44b08861842634c259005130fe3ef87db09a61f4a5ddc635080a09643084b6d899a30b401480d905592cfe3078280966b21642698852816b02d405b8610965b09641404b13898609b255dc40905311b6e3128a188627132436d4021802a008402b805d06260d62426c2b91a991ebe3d7846108de21324e9c469108123fe4fc887708c6287a41fc83f08c211bc400483f91fe11a43ff47af93a611a441f4785920a242c231880c8eff189c510471f923a07644b346d38c9227da317ca771375138649281d912d901a61f6806889470fd41fb89d687d315c42de8c5281fb0fa404f406b81fa01ac51e806b01fa293c66584a30c2603f403589550e3e331c0a58649142628ac596877e894701ac07e862f14a903f612a80fc84bb15dc4b741e388ca243207ec0fd1482332c07e891704ba133436981e301fa1f5c5888bbb1aaa18cc300821509c2128c07081af0eab06dc669818e89c307642888b350b2e1d543208a79051615dc27046d381fa1e12270c4e110bd121628f8b1284bb03f4520825d03c603f430a8917157633c20fdc52103f615a2220c461141d0d86234886283c703f438f896281fb0d845b680fd08e211940f1848508822434637880e8883185461f40fd81fa0d860f18b3f16da12141b08c6f1ab50d86491864b0c2a0ae424c85ab1ac2287207ecccb090a13340f18b3f16da110407081af0312052c369890d09a60fdc3138361058e1f5c07e8d388da7192c24b8615057233c424c85770b561eba220c1e3167e2db46158615057233c42b985770882330c50c44418c9610a432284d307ee189c2208a91023221e20f1cb6d0da611c40f1848518d231bc40f4c6988ca254a369cb3f03c6121436984cd035e03840c4814b18de125c16387d719f22c4425289530c4609fc1fb80fd06c130fe31d8cf0967f332c2428b3f16da30fc2328a06987f078c5b68485167e25644898a35140e07643138c350ae635925b6cccb16da18bc0f18cc70296192c30a8a2312e2) (ReplayFast.packedGroup 6 0x26404a8093015a009400b829104b60aac5cf849b15821aac3578cd9022e0d9c1b2858f1756317c5d181b9002600c45a7834915a516fe1228d05177115f60988bb28767017427680a9026232fc34484f9076614f61e7809e8727152c122808d0d8e14f41c9457984122edc2bc8d448af708fc5d3457987ae044c5d6454d815234821f0c03104022e8a1d9c0a907ba2ebc5e783b307c113c60548ba5175a06e456486c709f204e45d0867309e217441a48bb68a772edc0898ba2815702ac1048ba4815715142ab869d177102a605480ab0a75151e19c8bac8a772e8409c8b4e897304645d0443580622e8a1f1c4b70df50e4e12283b10b810a6e1eb811e852b023c6a28065079a0f1c5d68bb9175e15241038b4f040215f45d140038a9e000a089c3b5006212a434484f90d0e12e434085f3190602a40898bb90ba2152441283e30af219bc16a83930e1214fc2df85c104821b7a089c03109521a0464183d307b22ebc5da866f0de210bc21d84350a9a151c2168bb3173a00c4254868509661a04089829502760d145d0429595062a1c0878c03015a09dc5cf8ac117520a5414d8768868b02a40958da4867f0f5c2e4432f975e0c5616c807c8273081c09c8bb3062a0cfc5d64315862a08445db80571a0a0cbc5d8431b9a0a2ec209cc31502722ec402b8d0482730c541088bb700ae04e40178bac862b0c541a38bb304222edc1a28337176204e45d6431584222edc5d28bb9062a082c58b4315975608445db8ba50a9617445d8820b174636bc56586c70dfe14ec2bd8bb3062a2ed419d83c5175a0b5418d457b8c7615ea58bcba31b5e2c5a672c3d703592a9e2a7854b175a00260178bb8800f001c0048aa698fb02ec63e4b8b86662eca460c05b005e31345c543518b1e08c20d6c057013d01c603881ac82b701f40ad8d32869b0b84460431b80fa153c18d431580ae0cfc1a68bad17620d445db8c4d062904f60c98191173a2e7c09e844718052b4e03e854f176d15f601886c8895302a4027432f82722ecc1a38bab05aa0ed41058ba315a60c6e1038ba4862b04e45d9834717560b545dc85d10416339209cc139062a11742b783dd06a504e602b8db905b22ebc6b48db905b22ebc22e856f076a0c545dc85490c7615f418d842d086610bc5ce8bb50272043c254832f040e02f41568567142d15f62e885490af936e66dc8bb90a9220942e8857d8dfa12e42be4db9876a36e418b8433085e2e745da83d9001d36e637e8c9904162e8c1038ba503de36de1648ba899cb15246d7882519ca15e26c4c3d11b112be603a8af89b6b0044564438580ee0ecc1c24bf380ca2ec2323c2ad0c8e03ea5bfc9bb18ea011c0794a7d890629f2571cae316fe04745f94ae382622b8a3d9c929122e11ac48347a78f4e1eca6d9cadd108936c62258750806b08fc01a4d5f8c6a1152677ccef1abe2204066887c9abf032406588da99df1ffc3f780cf0ff52f9e26783a4979f2f3c5f3838b17612f3e1c68387175d195e05486570fcd13c61da84f0968f012407c47e7870e1f9a570c4ab02d52b765e78cef11452b6e05f81668f572b6c5708adc89530e642548d5e89ef0f7c27b441387e6118420946d1860e35722d7c5af168d165e30a87aa846f08dc10d85970da12cae3018b2a9b5f2e8c2958baa999f18cc0fe85690c1a0a022c6c58d199d36b62db8222821303540848479028936ae012840702ce1b2a6a9c02902ca354a6d4c36909ba09b26d3c2bd0889369627781950359368e1b583a49b3b36744a54da18516214a6cfc2c90501367617a893c83e706e40f94d9b836214126aac2670e4129ae6aa86ba8fa3143c53547bb8f761f426ccc3d708a127864f084711079365e235846f10b5365645b80cd1141364e235846f10bd36464fc857113e12326464857111a1363e0d781489b1b033443b4d8b90de03344b34b35966a218a144c63305110a9e125821b054d362617584ad0705361e05a80289b0b187c1428c81157a043a6c1c0fb0d9508de15a82368ebb1d745ab4d4b9a9600a259cc37116712c562258b14831719940c54d8187f2115e31a810b08ad1c3e1fc870e9aff29ec26284731afb01240df4d77821605126bac4cd036d34f62d98d3c942f285c437846313e12cfe3008b3e9ae70f0c59e4d718996085a339cbab174a2eb41e181b905aa19ca5bcc119025604bc5bc4d6f804608a2174c2ab05d1357e1e88ac29973073c1144c6b890e2c7a61fc48902912b8609281a315b62b8229bc537009504060c98119020203fa601c0b9021d2ffe01e80f6978f0f3c172811e972709340238172962f152c56586c70a7615e2569c54f15a601f2573c6cf00fa002e005801103e119162d9864495470f142e14a2786e21b2a480c4dd197209b241fc10b028d1fae00782848fcf0ecc1f1404b809607b23edc2530052034c0b947c780de357a3dcc615144e17842ef8c948e23039c24681f685db182c14c826f05da1c423d3c7a7100611ac3ff47b3920a2454236880c8f4f11c423789008f0b20fc3c2479583fa09fa3c7c63319911ce62c382128e4b079c35a472386f209b22ccc6150b311c6602b80628de30eec16c83168d1f067c34746ed8b4a172a373c5b30b161bb2322c51705a510fe25f8b16828735cc0a187b30516016c02c805704fe1e64213c2c90281050e3e98d730286)) (q (ReplayFast.packedGroup 6 0x2ee45da8209175e2edc2a486c08027004c5dc807300222e740cb800900aa02645d6401380e600445ce81970012014404b807f18b601545d680ad002502ee1048bb680271a3c5da83d9002502be1e48bb0812f0ec40e0409397620074031405580222e740288009015a190c1d883d5079e0f241eb8bb5175e2ec45dc819f00ee02a434d8ceb09f210c45d98333067a2eac5db85d10fcd004600e8011013d00ae09c8d73169d004602a8ba5002200ac5d383b100a602e45cf80730012025c5d683d5079e0f5c5da8baf1772066c24d85f70b2a1a6c34081170125025e02a8ba5002200ac5d381bd0762014c05c8b9f00e600240568a83150e025c5dc83d907a62ed45d7819b00fe33740f886ad19b2154c2ac8ac10de20a5c14f8d28812f06f41d880b9173e002456485570d8e2be437f819b015e2ed416c83d1175d00460088ba900aa02e405e80a9011a2ec41e583c7029a025c5a780a705922e8204bcb9f01522ec41e38baf07962ed424d83c9177204e40c38097069e159a04bc13917422e940548bb107922eb42ab88bf034e0fac512402b876201545d280b9173e0024015819b03222ed45d083d907aa04e45dc8bad167a2d3a015c3b100aa2e9402980b9173e01cc004807f0d32337434d86ad1932336408b802b1772025c1e78bad0aae36d4057c3b100f9025e05c8b9f00e600241d88055174a014c03f86ad0d36045c0158bb919ba33640568023175e02bc11882911582025a057cbaf17720ec4039800900a61a6c08b8cdd19da33642c780930936025e5da83d5175a155c18a409387620d9c16c82d7175a2eac19b8333169e15f4699402b876202b401183d707b20f4c5d68bb5175e126c56082d90125004602a8ba500a602e45cf8073017600240568023057e0664008808d00561ab40e083b107ae0f641e9869b175a2ed45d7811709362b0416c829d015e0d9a015c011011a02e45cf819900aa2e94029807300120074015807e811b0074054831a802302e45cf8199057e01545d280bb001202b400e802317720044054809f17620f241e583c7175a2ed45d78557093602342178bb3012e1d6c3828aa3086e02be2c780af174d025e0548bb107962ed41e38baf0936024435684b702b213540b884eb034e2d045d0408d93fe0f8c26c4011977202e45cf819900aa2e940298073001203fc080869900fe337464c84b719b2025c216811f175a155c18e80110119047e21680b9173e066400e844f08922ed45d984d909ae125c24d8bb1175e0ac422c409781722e7c0398009033201545d2805302021a6c08b86990976047c5da80970aae152c5d68bb7178e0ce45d783351762126c1b28baa812f0024551858f012d047e02a8ba500a602e45cf8073001206640808cdd19b21a6464c80250d662eb408dc557020b1a840464101817602e41e283c3077e2ed45d68baf089a2f1a07fcbb900aa2e9402980b9003a151407f8631012e04041d883c507722ed45d88c3109cd04062c7854517722e7c0cc807300121a6425d85c2812f02e45cf82bf00aa2e9405d8023015e025c5d340ff8a8a2ee405c8b9f03320afc02a8ba500a602f405d800900462a2454286110a3a02bc5d381bd053a03fc1128595175e2be4012801d07620ee41be82b1176103fe0398009015a1b3466f86ad1a3605741e183bf092e2eb44e08bae815f0abc1184097916619c4361405583fa025c5d6810d01722e7c05e801d00aa02a404f8bb1078e0f341e58baf029a2ee45da849b140e28c4217854917660d2c5db4055812e2eb402a80b9173e09dc5d48199017602f45448a8504fa18440398009015e2ee407f8bb1076a1a6408d81990012008c21182c1174e0a442d1823081ff02e45cf82771752025c5d680af1772007468240af80aa0664039800907861a6408d819900120b1204cc3c3040e2d3c104843d0a922eda04bc0b9173e09dc5d48199017602f45448a8504fa18440868073001200942af8bc7023e2ebc1d883c907aa2ec45da814d0152126c3ec8d1e81270d9c148835080271a3c07f8105176a10b421984e7176613ec25c400980122ee40098201040e08245d18b4f176e15e414a8bb0801300245d680130132023c1238ba901262ebc16c8277173a081c1048b4f176e04742a4815a8127024c1208ba70b4e091c5d48013011e2a24542825904ee09e43088b9d01822e7c100820717462d3c018811d015d002600e80090a7a2eba004c013012e023c0568101175209dc0048b9d02aa2ee41208ba713122e8c1038b4f023a00c417180fe82ab00942b088c10535040612c8093002600945448a85048e08fc5dc8ba70ac2168c5df829a80130a440098097015a09dc5ce8009169e04e45d0811901fe1a7c64581c107ae0f545dc8bb504822b045d382ab173d002600e800902aa2ec2004c097002609dc5ce80ad023a03fc62d86850eae0d7c00e80090126005c01185bb0cd215340f684348127004c0498bb9048202565888ba6812702b40e083d707b20f4c5d68bb5175e024c5ce843b0d1e3174378409380262a2454280b9017a09f413b8ba9159e15ea009c1c1003a2e942df8bb1047a2e9c1218ba9048a2ee404780ad00462a2454283d9176a004c164823104b22e842d184ef190209ec0808b9c802709145dc83d3175e0f5c5d682d907b22ed400e85bf176208f45d382431752) (ReplayFast.packedGroup 6 0x20bc1ef82c2815b025404d879b04fe016c049816f04aa1f5c3a881c9092a06dc1848cd6812b1c5c654866d04fe05a40b5809504b21f5c14182d10bea13fc57f82ce815302a404d80af0159028605088611086117c42840af878e0f3c1a940ad9a8a09fa054c0a9015702643a840a9872a026c054845906b502a61ca839907360e7404d80a9050618cc5e3835a815318242fd825504b20b3c0c7816c814302846198838814311ac41b409b841209fa04cc2551a4d025e04b8bf5023a2e0204bc12b02322dea04ac02303921f5c0b340938c02183c141409190f20a2c4b7408f836a0b42046cb7915c501fe12582bb03b20a9c10d823902ee09a203ec3011ae101de2d9822715561a9a03ac5bb0ba901ce26682ad068235d2032c2b5125d017e1b886a880ab16d4035405381361d5c028c0b31a69013e30685ff050100c62de8513046d00ae3e4812102622c6a009c86d10ee32ec43240118b8e17341e98292801702045e24009959a05ba002c4ab02d1000e0018bb1009e0012001c00500060ce45db400580062edc5d6800500262ee40058ba506862eac16a80a1041a2e8a002c009175a00ac5d88011175e027c6a28ba500b22e740288b4f0cde1bfc34480a9012600141218ba905922b7c6994011976200246a28ba5175a00ac0088bb900621bb45d34031876a01445a780a9047a166a008c24500a22d3c0548d728013000c0158bad013a2edc0288b4f041a08245d18ba5006200245dc8acb0d8e324437f8681161e2e842548bb100c60f1c5da8baf077a27fc0088b9c801301445a78013176202a4004402b80a600ac5d6405397e6013e0018bb7009e190a015c00300162e940158bb100a22d3c5db820d174600c405584a9176a1a043428c91096607bc1a28096809f0f545da833517560cf45d9805107662d3a015cbb700262ee42ab8546801702ec001c051169e000c0278ba500b635141008ba300562eb42a48bb91a0a002a015c051169e00ac057404f8006152c2a78bb900be2eb2001c00300a22d3c027805b00b22e7413f811d084e1e5a027c00300ba016c02c856f16563352004c1f3006219d2001c051169e000c5d28d4504022e8c004804f175a01940158bb0809f01445a780310d922ebc1e3800b82262ec2001c0031772027c1228051169e0ec4005859b175a01941ea83cf17622ed45d785d1070a0e4c0cd81a1037a2e7c5d48ba7055626240dc8ba28017002c37e8c9903e9000e0288b4f1a0a2ec404f83d3175e0f5c5d6866f0dfe1a2437e8c99076202a40018ba5009e01441f08b4e800701440018b4e80a301440548bb1067606b45d6820b1746081c5d28211176e015c02880a9176234145dc854b15961b1c37f8091078e0cba028c20b1746081c5d281b904222edc02b81ad0762014c1228bb919ca01445538bad175e0b64568807c80a708445db81ad0762081c5d281391742014c5dc8ce507b22eb45da854f032a2b9a029c211176e06b41d88207174a014c1058ba302722e842a58acb19e6015466e8195176a0f2c09e83d5176213c45d94055976e2e942a585bb00ee1fa45d783cf0acd01461e981ac805700ac5da83b7015208045d180311a8a0f5c1e78bb9175e08245db85d1009e195c3448bab09f20f942768b8a80570f546a24013976e004c2ad8bad0aba2e941a78b4f0a8a0d0c5d58b250d222e72009c3cd0b990046003842d085e043c09d8bb2801702a45d88d051772019404f8bad078e209416c8bae801302a45d8808f00b63514682806300ca0f1c5dc8bb5175a2ebc2a482d9104a1bf425d8aa30b1e165404a4007804a01545d68013173e001c1d883c107760ed45da8baf176212c41bd83ed1619001e0048bb9000e2ed400e8c4c8013001c5da8055175a01fc5d2855700ea01440088b9d0012002c0c9802b174101460038bb500ea01545d68011173a10cc5d9842d00fe2e940038bb5001201440c98ba1027202345a78d731771014602a8bad00222e742198bb3085a001c5da8009015a01445dc8073011a12e43ba405180fe2e9402a8bad00222e7402880090aae026466e8cd919e6041204cc007176a007403b8baf07a2027a03fc07f040e2d3c02a8bad003a0804104853b013d024e0c9819d012d02361ec8a0280ff001c0498bb480eb0074054809f07962ec2003c007174a02640088b9d033e01545d6843b00262e7c06080bf001202b45448a8500fe33ac03a8077174e2ebc1558ac70b4e09e4308407f80aa2eb4046807e8133001c5d28055175a007404c80a91762341403fcbb900fe152405d409980aa2eb40568011173a067c21d8013173e02fc0048ceb0ea21f52003c055175a02645dc855700222e740cf843b001202b403f800719d502660088b9d033e01545d6843b001202b4046807319d5025e6db8ba080e7004c5cf8025004601d403b8ba7175e0f4c2d2823102ca0e0a005c6cf00160c72009c0971772004c5d28011173a065c004808d00e606b43528b4e80e7025c5dc8011173a065c0398055175a014400483b107a60f6434d8baf176a1bfc16c843b062d025e02a8bad00262e942ab807f00aa2eb41e18011173a065c004807300a21a6c37f86991932004c08d8ba480ff01545d68011173a02b400e80a9013e2ec41e583c7176a1b045d7401380aa2eb40088b9d015a007400980a9176235146828063078e))))) (q (q (q (ReplayFast.packedGroup 6 0x50c2418ae508a5126e0738336892f1234073873481bf037c0a0449188ea121c0a1448181da325c6ba4477890212440a1446d898a1bba22dc5bd0ba5116628785710a5911461fd875e889f18545f8444d9956238415e889a80ff1d043a58ce90b62173c03f443d87f630ba21dc88b0576239221bcabf0c7a189c3e64435856a0adc4464433891a0fa607387350f06183c219823d0fb60be41f4443384a21e0a060c0c1150110c630f80b5083a060a19ac2590e6106f60de80cf066910be25683d11941109e30a861713d5101e24384c5042d0fae61681b681432c746a54013802602820fbc31d03ed0f9632883e487d330b438843e58c220f8e20484070051057654b815d177a0e345fe43e18d660d521e4c961032e263a1e3c64d134d0f165058a43143e117c4fc43c388c2274a0b2c1650187102406142a985522b6a0e7c3c11aba19941fc861f0c9e0a4c0e7840306390f06291852506390efe1c38530877b318c2798712807b015c01e8d86877719940d543b9880211521dbc52306f206a21dac66505250ece04a87f5019e206a1d8c60b0b3a09ba1d5cc2b11d10ea652f8a650ae229521cec9fd08da291a0c3c4bd09ba09ca004c009030d0e6e17a8cb1151d0e6625780fb15c20ab21cac6030c1a15921c9c3ab16120e921c4c3ff01e10e160fc82128707123403e4381891a1df21bdc6151a990d9e30a862c86cb0f7c2eb4351821629f21a7c44b0052149455e434b95ba36cc45c80c91299006e012801b01f10d2608680c2868b0fe43c040cb868a365406580c912950d1642187f7019e207219fc28b10c500d601a8876867b183412c8cac867711bc4d44337805a2ba219aca6f04d10cbe0b3826e863b035407280288637041c58a40b984b202e218bc36d1b550c560d98c3e85c712f4480423d891a08f20e4c66d039107ae33681ea85b3158419f42d7897a36a216ac5171a79071e0e38536859f11e46c042c588ea1d3a161c6370db50b0625f86f4854f16cc353429f87f235fa14ec25919010a6e3248c52852f12241d442958c920fa2110c017044101a62638068852313043d6428384ae3492017c02f0309060e0238c70809303c407a80490ef500160598183000909f63008b2684e303ac06c848484b7131c2db83ed1559091e17a846b0eb9091626680e1091a1d1a121c5870f8d09062878b030ae2176c547423f8c4a15cc371423d81ca0c240fb42398a2a328c2b1423783fe074a118c6170e0d089633684c90f15044e2c5811284230be40df41f587ea29c425080c5165d07ce30b8d5a83e30ca431883f908a107be065867e83d713246cd41cb857a10a20e4c4c51685070617a83f301962aa20dec0cf082d06e629786d9032d069e51c814f11a5068652f8a650b7a298a0cfcd3b06ee027a0cec9d908de214a0cdc5cd0309066626581be832f092c159826883270b1c12a873083231634485417f91d61dac47b417d83b21d0c36a8d2f0a5d05de6af8aaf021a261a0b8c2bd056e23da0b6c6170ed905a65c48389170d057654b8bf882b719b4333415988b207ac1aa4155843611da09ec4290bce14b209dc0b7167504e6190863507f2187c1848337066a112c0968109130a072c0144131856e16ba093cd1712ed04862da8af0823f009c114411b88d61b8a08bc3df0ba502e61638cc701720a0a089cd511a261c04555895c820b0874306827082030c3c58240ff8a2a160459b40bf97261ad205dc329015902be2f185df0e0d02b60fe8b4c81570a2c42c40a586522b5204dc4c50a150266012801b01e1025604a80cb019a227a04ac8b501922522039c925122a0f7c47d40138f7a004c2378471139d00de6cb89e0806b2344064896c80271ef450687bd08da275a003c27f002602bc00382070055001e0578013012a001c04c81b50f55001e05580af012a026c3cd84950c3e004c13f809302e235d42668073068e0c041c087ab1586163c0bf80ad07a602ec2cf8201017e03fc0038035024e2dc201ac12716e62d4401a8b74800f2f540038bd117a62f7412380a5006d03fe08a8007014a03fc08e8b5e81ff04745b58b6316c2091c01b40bf817e2f5c0938b76817f045408e8b6481771eac32782ce815f02cc057875104aa05ba057c0a902fa004c04c8717161a025c046845d04fe02cc04d879b06be016c24a80eb084207f40fc8bc700520d5c1e383ef0b9a2c2c0578a39146228d43708a3a815f02bc2698a47148a29043708a3e815f287450c8a210dc2288a054c0b302d1004e00980b30152004c05981690026026404d879b015e03ac024801b161a09fc0fe80bb01562f1a05dc27f03fa024c22d8bd8815f004c586827f013202cc04d814b06be016c04981f9040200a466b86b510b20b9438a845b08ba2cd41ab83dd0586218a054c71702d1004e0098099840e09fa009c0a9012a02643a88b3506be026c3cd80a908ba025404c82830c66188c0498751092a02fc07f81b705e20c041838013029602ec05740ff899a023a056c09b0f36025404c8751092a05a426680ac817f02a404a845d01361e6c0a5835f04fe016c0498d410cb2197c33180ad002e009412c8bbf19260a0c24a8b350c4606dc1788301060e02bc00980bb894e2162009c72f0026150c4308877071e20ca009c72d0e5e1dcc2a1863d002626dc2ba838f10b502be4238849109e) (q (ReplayFast.packedGroup 6 0x25a429ec28b10e114ee00b8086887f10fc1e885328a6f251c13f409b891206cc04d453387f612fc19780b304dd129659a828b094914c630f865107f61842026c309009914b630f81b908fd13b6126810f016205ca077c0ef09d913fe6be82ac89fb13f44098469128113f6230846f102906760ce846108d221121b0c361141e11c4429436188ca0d82021c3fb008512ae2b78483013e0c943a2806319e9071e17c8028801300242b9857714ba28540fe80090aee071c31984d501210ba612a82c71886331a0e3ca150c6607f41b9856f00de084c17484ab0c1a071c3f58327015a112c1ab44fb899a183c17683090e0513e64af828b10bd0d3e327834e89e711ec03781b3107d13c626d8cd089df01bc2b7837304260d3401482e785ce0d62276c0db005107ce1f981f289b315bc0d98493048e1c2c67a85090d660c7c34544b985f20c721b9c2591a8509ce24981ea81c3137413682d716660dcc1bb8ca48187058406140098012294a027c06f01c212346c74009809e00242ba8c750d6a09cc50a8a4a8013002464689648013136402785750012292a021c61f0ca2342c341400983fa18cc0d7856f00de084c255860b0c0a18342fc8521050a1a0c021810701ba0022255c56f03fa12ac25c404f94a6013c26cc5751986292a258c649149d12b6268870e809f231c25684b10c6607f450a84d519e2013c4cb44d5849a31d45c6849a809f2594309856f051621a412582b703fa18cc037821303aa10a421c86d719d209a406784b90c1618142fc804f0d060afc11e86931206086c4f444b98c6629ca256c4ad14a512c62588a52896f0a7463d44b383fa2cc2258c4b10a3a12b2258c4ad095715bc25544ad8aea292a255c63303fa129e248856489370ba435a44978cca06fa079c0b301e507be23781ee868b11cc1a243b989b60ee2112c4c70a1507ae0d8822503d512462e2809e871b0bc4062874c870f0bc425c415d83b2065a08ec1010051045608e811516d100760ae811d003a2bcc1c3838d16a9073e5ca811d180106b60d68212802b00540e74431802a10c21f5c01507d50f9600a83e487c700541f140a1802a02820fbc01503ed0f0600a83c0869f00541a74183802a060a18ec01506390c6e00a831a805f0054017433d802a0cf2138c01504e1067e00a819e844b00541124139802a04e203bc01500ed04ee00a813a890b00542424177802a05da005c01500150d3600a834c890300546d8447f802a324a23bc0151aa5114e00a870082a300540a8444b802a341221bc0150fb5044e00a811287d300545e24337802a2db2129c01504a503f600a80fc85db005422542b1802a0ac2174c01514ed0aae00a8aaa852f005414b4273802a1a32031c01500c5027e00a809e848f00546184029802a00a20dcc015185905d60ec81b882af15dc17a8157028505a617a824702af17842f187490a59050e67b8b568247017c1558a2680bf16d41b8805f0356147434e40f98e262ce430584c106e2017c174827281ef00541f18723005103a604e861081bf12fc176809d802a048a02ec0d300b7005431740598c9630f202bc2fd033100b600a80e918d100ae058810e804331f4087401d82d22d4a00ac015003a11dc639401d95d6005606f801d002a016c02c805704fe1ad454f82c9041a1fb4229801f96fa04ac5fb401d802a037c00e805b00ae084c02c827f153e0b243f6845301cd007610686b4802b037c00a8021003e007407b8156803f00ac04e84cd003e3574240849102861dec27481ea803f0c1c01584cd00b6015c00a801f005a12440f6821306860cdc3368c64805b00ac0768c74805700843cc80f9005a008402e805900ae007400a802b01e611d46b68981011a180c0da84fd137608341ad402b80b2015c0158adf08f606d207cc0df002a007401080f102ad00b602c805b002a007401080f901e200b406f415780b60164016c02d15bd03e63f6801d00b6016413f82c702ce2b6431186b5041a07541648a9f0e4a008422984a7002a020c010805900ae18f43cc87710e8612dc07c8a9317ee05d45e040f980ae039e08e81191705037e0108798805b0b2413f4021895a00b43f680210ade083423f80df01f2039c0ab40f9895a00b422e84b107d2050a073c4370ee2184c07c80e7028503e600e80150f3a03e409f8d4d0f6d037e256802d01bd11fe010820d095a00b43f6856f08fe037e06f814288ff1f7c23584370ee21c6c3b9847f018a055e0ab814288ff11ac30983a10f0e1ea40e5879e886f18f431387d2805b11fc6b5802c8743177c2f4867e873f0fcc11840218fda016402b8437092e126c31083e9028e329c02e805706b60d64010839f0741126e21b849a892f10dc24d805b00ae359a21bc4b3095a1f7c241849708ba016c02b821318ea031454f81e703aa114c2558771086d12ae3a1871b09aa1e1c3e787cb0e421f32229c1e709b212ac22984d98ae61f9226bc66d154112ae0f387e2893712ac02c8057196e126c0a144d58f7e1f0c39087c0897716d426387268973346429944b78f4a1e8439087a2896712b4016447f88fe12aa24dc47909362c02258c7c50f7512be1a1877a895b124c25540df80b2015c0d780de8957016402b81b3028d12a625f8758894f1e6423487d2866f0cdc0a144a18c9610a2229c5750fc100b6016805d00b2) (ReplayFast.packedGroup 6 0x3be6148c190b2a308a02dc4cb0ad6066415682fd01b603bc02d421b843615f22d2c851141a069445e417384362412023c9bb02e6011c62442b787e6268432682b70461168e2b8839b8a1e0e6a2a7c47b0a9d05962c5830702c9167e42a848508fd167605786e28b37189c23286e2827b1dc43b98743027913462688cfa8b3312fc368458f978e0d522c6c6491b4d0ece409846b102d093e2f6867e812b0ecc04a884081df183c077405d849e0172259c587096505a6235816882fb0ae40be40a58b02029204dc66d013512ee32784ba876319941d844278c26109a2bec6490df104f630a813c8263193409840af8bb202ba2bdc24d16fd15e632485988aef34e432345498a92285a2b4cc9f19710c362c3830c8a6714cc15e82b5115114ce47982b7111111862c18732887f10fc230846f104510fe410846912f10df617786010ad1094e299837d01f610fa128c77f14161b8a077c25101de04041294575982e19e460944ed849a18cc0fe84ed05091436286860d14d214ba21bc253086d07be004864d0bbe17a432488a912fa07bc41444d58c6607f450a84d48ad7183c1ff83fd00b5030618482f901de06e463540878c9a19240438a9d115201ec4b940b58cca196c30880b501811586159828b0ff9157e2af88a5057a23ba2afc2b5056e22122aec55d11560ad4445455d856e0af447a4437886e008c02d41f188ea07c202ec05d0ead038e0f280e28ab707a407f40698cda06cc03443c387862754237884e84c7098c43e82b511211566246870a8aa7033c209453d89de146647482bd114513be15d82b9111d12ae0a480b1028d125e1848047042d114e0dc821101e200a417c83ea84231234156848d04220c72220ca710826281a16dc2db08d6110221dc5130dd110464f9846f10e100ee5e3803a867b0cf444382b711e10cf615e82b5114d0c464f6846b14790b764f9846b147d0aa615480fb02e50a9e665878c84c70af415b88d6844712343bd40a58c6202920fbc55b0ab906f62998766834f069c4d24105887606f415e889e812317a420840878c9a19244794009801215bc0438091060e0a9c08285730ac104160f3810481230a2c25580910aea021c004856f060e0a9c2b980c310e10246004856f01220a9c1838086837b097c15c843a81230a2c0484165890e2d1410f83fd07fe146a048c009010e15bc2bb825f012205920c7c48703d5059643c80c3860e01bc246867b0a320ff46304091810e002431a83f9060e11d416286d1168a199426681f704460c42043c0c304c602442ba80090ade030c59481e7010e25a2061c0090e4a021c2bb855f012300242b580878516021c2298575001202444f9856f165207a42d98d13054e193c30e863303fa2b5419982dd05da13bc4224091810e114c2ba857713e5021e2298575001215bc04382b905660aec04885b31a26063c44388f102260cf40af8cc481230ae42ba80090ae6201c15d82b9110e09cc2ad408788a615d404880090ade021c2d98b29054e344c0ea82f104c60b0c061864b0c9a17ac4388a1914622674089833d020e11840b281bd01a2232a061c0090ade0a9c17885b31a2615d4089833d0c7615f4425810719b605b450080c5019e030c45d42638012063e2b785b30a2e0a9c327861d0c6607f456a82dd053a125a043c4530aea0244004856f0aee0b0c29e887114320fcc230857d0a8e08c451682630cca16dc46580c505e214340d7821d031e07a404344538516154c2ac845313f5156612f80090ade0ae4159843b11ea1f5c66384a182be01da229c4a10aa61564004856f165221e42d985170cda06cc6a4898908a512862a980090ade0a9c1788b2903d216cc68980910efe184c5058a2107e60bec208871d094215f451c864d134a0b1c23b4559801215bc1538b2903d216cc689864f0c3a18cc0fe8ad506660b7417684ef10f1154e14580910aee156415c855309b2202a2a9c55904be154a2acc577012215ec2ac84d9108115662ac846109b2213a2acc58d0ab21dfc26c884f0af221ca2c6c4d910d915f61f9846104c628b42868c448af727ec0488a0b0aee15643bf8a2114ba29842bcc3f30a26098e30982628aef00242b9c56f0c6607f46ac86e515a915ae392896e8ac716dc1a08113021a0ee22a7c6b9193613c2048c0090a9e02440f384ab0ac325bc2afc57512d10246004854f012215d425586b512d1157647182b5057a24c4035889c8ab70ae415982bb11e201ac44344ab8956024229ec64914b112ae2ba80090956153c29e409180121c9425580908ab3192453045579b26278c23888408aa70ae4159843b00d623d22a7c56f0a2a12ca28dc1e903c200a224bc56f16b6344c0f4802888a70044322434186060fb412d82a713820d4a198c1b3029108e63998239068215ac33286610e662ca428584530a0d08e62b586650cc21ccc594850b0a0a0cc411c4135826a09f210fc21d043e182c24b41058ade087408285190a3603ba2a6c625123d114e19982388623357423a84bf02a50bfe30e864f0a2e2eea16dc9e708ca2762111c0b101e2011c16d41f78ade0bfc111860b0a3607da16dc56f043e0b6c188845285230a44273454b8fe620c403d88048a9315244e884691079152623784611095151e15d80cf046112e6246876709721dea0bcc2bd02f11516601827e8a87))) (q (ReplayFast.packedGroup 6 0x5c401883a705e2029a018c24719e219b41e88507034600c40d0842707521d92018c9f910ee234451b86b11345007e6788009058614ca00ec1190af6001433686b5048e027c05b8aef03ce109c0ef80a303aa0314081801d05c6083c19283d5064e140c0d1801f033a03b200ec6b503aa079c08c800504d6011c306847b09da077c05180f30b8e11742bd8103048e027c05b80b30456338457784eb041a082c164835707aa0f3c0a6801d10ea01c45328929105600c44374071801203b42ca80ef032a01c2051c0a3017d03ce00284bb0d6a079c0ef866d01e604642bd81030452027c123820f07aa0f5c1e783bb0a01046600286b503be028a079c6b503ce001425d826b03be121c2bd8047020608a404f824701e5007e494801f0fee20ac098885681db0024161898d067a03b443c40f384020834105828506ae17fc1eb83cf035103b64d288d314721ac44fd401f9446273452a89fd0382235200ec01f003a26da06dc09f048e0c9c1ad40c182e2029e4c6816d13f9028e26280c10ad61cf2002c00518e9023e331808e811b2a44523405b8cc2023a002c6b5000a035c02d82c70402277202dcaef0d6a079c02d84ed0bf6001402d80d7011a17fc1a6408d8d6a031400280d701da016c2768aef092a004c051811903be08a40f3849b039e03cc35a81e7000a13b457780ed092a035c24d81cf0b72043c053801304d603140f281df03aa188412f812b01b6130c1f282cd04f2176404641cf85ee0ac42e1820e82570b0c31e87710e86169c434411983ca02740ef822915de07940f381d505a6199424d811909c6036c269820d184904661db869d01ed036e161863d0ee21c6c3a185c90882093c4f640a381ae097c1068c1f014630dc4ee40a3982e028c3758423180a1adc60182010231028e679861b072e0a3460982030255016e00280d715de1ad413581e503be188431a805b00c2036c0e7856f0012126c09d817701460c8417082e70e320d4a0e7c0db0d6a077c0f2800501ae018431a81e704d6188405381cf03a2182c293832105c205dc031820f86a6083c1aa41d18d6a077c0f280a704d607420e7c6b503be079400280d7014e09ac310809d0141036e35a81df03ca001406b806115de079c2fd80da8147193c0d080a281b7117435a81df03ca001406b805b00c20afc31a80ed15de09ac06281e703aa029c0e78285040a080c0e8809d0a4e0c842df80da83a3188405041cf88ba0afc31084470892110c04e8caf0b8e036c15883da81b7109c06d80f387360684494829b0ae9036e06d85e50c4a247c4ce81d114b1036e678863d0dc61dc43bb87430cfa14342e485d30be61782053c20d041604b2030c329096607f42c385670a3e147462b85ca80b718d435a826b1a29004629180a718ae1732002caef0d6a09ac06281e703be075400280bf008e0d642768495002608a402d866504020a142ff862305a6004403084c109c617ec0e740618bf633c4299839b034224a414d80f280b71ad400280bf03be09ac023857b016602dc1ac80db04522bbc009849509da07940f381d50532138c2fd805b050a17fc3118061086a171c0e7c617083d0186045806080b7138c35a82050406016a06dc60d0d69016e15b81ce800b1ad40f281df01b6016c66382c7093615ac17c82e5084206fc002817685cb1ad423a81c7840216ba02dc2e500b60b9463980db06b213b435a81e503ce077c045834d0c021084154827b038e17ec25f80610d69071e0e381be8843036c35a849b05f206fc33182d1040214da20fc4d30342309a1a6c6030d690b9e0ef862109360d3417342e581b60d6427686b503ce077c22e84210916107c17285ff0c46157c2fd85da8c0b0dbc35445db89c6075411484350b8e185c0d084d3140a306a2afc31709350b961ac86b504d6043c14282050406126c2ed82e50b7d107e245841b083e036c1ac84ed0d6a07940f3808b0c0a1844154827b053217ec030455d931a157419ec63d0ee21d0c371855f0e420cf230bc98d0a650186106820b05920182308c10f0c1b080413f46058d6a0d64301c26b021e180a030c4e3003e2cd45e58b97181a018460343598d6a09ac31a8359008e180e10082848bf700241d4435986b21ad22fcc2011b3d0d6606d81e503be0834105802908ea0be419083588bef11bc43145f58a4606a22bac575138d17ce2de8a4a8bc3264c15a89188ba7174c4de83df14790a6633582988bb70ac467083a68bb3083c08c4097812e21ea1cec39d10f517461bb86bc8737272c5288a5b073627e2127c7210a5e093c4f945cf85ea27e22e4ca5d0f12294a2dfc2f705620d5a2d3cc350f1221aa2d1c64d132d0df601284850ace169c2df837c89a7291c51d84d314450dee447891b06f623e22bac9f514ae168c5264119980215d408c8c0a8b8b2f1c16f837507de0d4a2e1c31f013d17061e683ee8b7f0f341b783ee85370a6c52a44358b6a0b4a0b8c43502e222b2299c5330dc50f6e1ed809e8abb157437141cf966a3092095cb950256073c4a38c0a8a6714cc61a855e8b5f331c1638544875b132c1d642d380220b4a073c0a70b9a00442918c56814f02741694071814e01c200fc0e7003d0ade2d781ce81e7233450d82b713e902fe63a80bf01e6331a128c55d04a116be12680468b4f147c49b85668b2b2e445c285951735) (q (ReplayFast.packedGroup 6 0x7bc13182e780121b8c2f18627065a28b44ec4253850e008437380050012094c11a428785ce0a1c23085810666333a173c0210dce0a1c06dc58100de036c6ac428780421b9c00280090b1601bc1098ce3046b33c43098263012a1b8c3b1836a812b098c2224021846a11740f28021058e1b9c6788235000a002431b82c9050e162c1318095033a1174309876f07ba140c16fc4df013d0256081854f02d60252143c021046a08a622e81a78592162c037814704ee084a010c23508ba07940d384d716b6196c28a86330c3a02940108794834f08d4004800509ae1b9c129858b19e20b84309819d0a9e10e429f816b012a08a406b846f0822203c43a81551059025607a8095034e2f7a10dc513043508d610f823508f6124c373800500120a1c23085810c660ccc0fe8ad4850f0b0c1bc8263071d08d63738005001208d416382c904c633c437185e30c46189417389f312d2151c465423581121b9c002800909ae094c116858b0469094e12a87d704562c440118286814b07f405241bd837a1d9c3bd82df04a50e6e2628cc7087a2c7c27f8c7886a70fec25f835285370fec25f829b0a610d5e0b7853b06ad0e5e03582a686d718941b58d10872706c42648998871f33c4371432d8c66160c0fe8d5915aa0cb42e5437d8ca609541638cf906f217fc55e437984aa0b1c3eb8b1102e508d607a8c17181e2f245f5823519dd08766a0827f041208721b5ca3f06ca297216cc2d9095108de12b8236851318cc12a82c70fae331c5888a6b05110da624481c9013606f457d435b87f211e431a810b02a50d662a686e286af06c440c426389de098a1a9c57705310d3655f8542867b1a5c0a34323835e20fa177c2c70fae089c23b42eb8eee19f41b242e78b0208e2032c06511bd045e3bb867d0ee218fc08b42e58cda13a428242d98132094a06dc21305b2036a170c2cd08de0b5e16b82bb0572220216bc8db057a2252154c2a911250b4e22e81e4859b0b3415d82b90fdd0b363fd82bd0fe10ade44182b911310abe15e82bb11bd087e2c58307090e087a154c2bd057623620e5c65503960aec47440ab8dc6192c055895885372b6c14c427b86e204840cd83cd072502460488444822f0e3c08b835f04f50a4e23585f684f716ec334427988de21d2074c64f01d109ae15883ae840b0814643425f88f21d32128c36b013d093e1f08508849b0e9c1b4809e848311c4660423b88de209a114c6130ec9089617a87d0841f0fdc54d4205840a11c42328800840b200c234890884070bd44d641e787c60db43658b1303021a5453f40b784620e7c2f880b683cb0c1c2c5821e83bf07e400e41d18b9e272a0e7c499085616a42a083190bda143c20a89f0838308ec47b41958c0231aa0c6c64d0c92267a0c5c309095104ee014813b016211520b9c545055d03061f180c082cf189c3128a10827f124466441378b1e0e92095c64b1475047e538841705ea26c208cc835108a05a44314103878623fa079c51d13120a4a077c9f502e625fa076c42b02da28b42a08ab681cf148c08f860481c734341ab40db8b820d6a06bc9fb16de27da069c64b13bd03061bc82ee817f08a435440b79306347448540a787da16d462340a387421672039c64f0c0d01c630a8c94804b009425f8379065d0186683823080bb15c448e403190a22184421886710de20cc12088768023192c326898a800b00140378011092606cc35a820d107e00c406d84d880630014008849309ae01bc0d981470d6a09ec198826b041a12ac09682e68023001400880311a6e0172029c921057a2332023c925057a2342018c72515de014c26a83a9000a31dc07186b503be31d4069806100e6004402384d515de014c0b88433018a07543928cf1034200c41e2807080e70c5c014407180620e6a030c00515de014c39280e300c210dc50a83a880c32bbc023805309a6138c00886b519ce0014088825f09aa171c0d08c291836081433c8c1480a7011c00286b503aa004463b87250866135400482c319e2094416d833c808f001435a824d00de18d424185f9107d00c6213842b0a8210e429f8a6d006201cc4ca8a4902aa2932018c18d18aa26fc3c482f513dd004600280e300de00445fd805d027e1d5c01380250a460b1c3eb8cc70062011c1bc805302661832029cd490cc2198c04f818507b203da023c0531882051a018c1370c1900b634e8184803f27ec2358a448023001463a80d30d6a077c0718029003e004435a80050a462854037820d131210d42e2809f0bea0c7c1e6835a803f001463a80d30d6a077c07180290a46285463a8005026e11740088aef08661c9406286b503aa093463b80e300de080400f827f050a09f433282a90c460a6404f831f06ea0bbc17880c100121572008c00518ea034c35a81df049a31dc32780e30c4218d4241810b02ce08a403080a10c1600441d88152803f148c100820d1312007c149832305be0bac1be8356803f0094013898901cd007611482d2800b31d4002866d0c421ad40ef826b003a035c0f58717036200b423d82c704020834105810f013e091c142831f157217f41ab85bf09ba0c4c669816f0315007635a826b000a19b408c80470c1a091c00e801f0592089200fc1190af6001435a809f016e007416b84c7048e2bbc0f381df014603cc67081d5018a117423d84ed003e) (ReplayFast.packedGroup 6 0x33e09c8344806700cc033409b8a3a11fa042c51d0965007e0ec864d00e10056004809b0042005400f8a3d118e021422e847108ca21a450981390ef60d6a042c021000a259415d89bd147a184c145886914a60f7c0428a4b1986265c326859b0cee12b4509408585d6316200ac0cf0c76033c00f809b002a02144da847108ca20d44d781f104860f2c1f74085802a026c0678169000a037c238881f0ff2203c2c38089043d005604d80cf003e001400a893f116226d44e282bb08e211942878835135e01bc1fc8109047a23f40ec81c500e22724326809d024d005604284ef010a033c09e84650232026c22e801f002a192c0ab83df0392072c48680d7140d072e32583f9047a022c0e5891302721dea0e5c1d91a9d0726325888f118607643bd8afd06862bda0abc64b11a6249c51c80d783b201ec3bd85511519005630984990b26035c52e891f119628640e28391027218d452c835f0029035e21486410fa21e2417881d90ef60d6c4864085819e04f4232811908ba007c002861312de228c4b4895300de0fe4084823d11d20af41ef88a311d2022c06b829512d60274042864b153a2a542578958810b0f7c3e8849914da0bc42c985bb1aba0e443328084827b026c067845d003e00144b18a3f0a1e231415d891703b201ec0388a8d0c9615443bd8a288233026c067800501be11c440f88710a1e1fe415d880f03b201ec03880891519037e19f8962819f033c27780cf000a1462067c009019e037c47e810583b21ee206fc0210136033c00f86130f72076449389170516203c06f844506f6086432587d71246244c11384b881bf1d8c1b240cf803e001404d8963127e228c4b780cf0346069440f80df0c96177c4ac863d027a0bc411140df800a166c1a88952819f184c48784f70bbe1cea00fc009003e026c0108311003e008406f8cab01be007c01088c713da033c05140df803e00140108964803f002408280050136007c16b846b0439007e082845d023218dc04d80df0c26055c21585410f66007c16d81d9046a1c8416e416983fa07ca0abc6370bce17ac3d982db03b22b5c29780c51979041608c809b000a050c15d82b9020a0b5c0ab887e82871ee40ec80da8233001412e8005013603fe4b1894d02d224fa06fc0df0042323406f800901360a2c08c40df800a00844b28005013600240a180ff0c72037a07fc005129a055c49f40df87660cec23880fe8137072c279809b003706cc35a806f0926051c2558149168e006c26b8277048e07cc127409b836619b46a4861f013607242448399079601bc0a38315095603941b484e9085e194406f869709ad07ce03787388397008400486b50c2607cc04481cb05160b3440787f9106a21a40ec807b151a10a436b864104530764362807105e217bc67e8406839708b400486b50c2608dc16682291aae1dcc0e542378d6a07cc044822d0012207c474895301ae189c23486e3090e2a620f9c22d0042002435a81f305160b341a58845033a028a0f9c4fd046e07cc082423789fa2d9c4b2813d129a0bd449f422d80421ad401f80f5045a1e444b2828b0a9608ce0448002845b1ad401f8233020a0b5c17082cd02ae08b2119c6b5007e03d4004861308f608cc145823510e20d2c422880f106a07645528224846b0ca425980bb0a3a328c62842338012253440f893f05ea11bc01b422d85160aa209dc795165a043a01fc487098a18d41a2829f0e7e0be4078802305be04ea01ec03d007e12a2114c8dd057a225a0e5c1cb1145087e0ec807b178507ce16b844d02ae0aa2032c8ed00c900961fd802480af0ff402b4015802a097a09cc139059d048e23181f28187162c06140f9824603e210ec2af1189050e0a1893a81c31324070809e81ff251407f88168287257c0b4894881ff11bc0a140db922e23f40b4890681af228c03d893e816b18d4086840502a502464fd8aed1441021e3248a1c806f184c01b87710c7a177c4ed40378e360242010c6e7004200dc28a846101fe2d6c319808700d608b411b82fb0c3a0bb405a82aa810f18cc2c081b1047100de0108037048a1b9c0028009043e079422e80da806f162c04380210dce001400486370c26035c163822d19e2171c01b81a7813e0e4c1238b3309ba0d5a06bc6e700421c5c0358005010e08b42c580090c6e184c2e38cf1006f036c01b85570f4e035c2ea8c1d18221d8c119844481b701ac678861301570d3404ac2a714e9021e01086e7000a002413981af00de0d44161808708ba069c2558a670cc2044a043c06b19e20e5c37140218dce001431b8021010e0b1c678809508c20bc4183826305ce094c373809508c20c1c1788087058e33c4002826304520b9a04ac087058e1b9c0028009012a0c1c06d82d903ca117423a8263058602aa0f7c96b11d2055449a4095810e1b9c1638cf100420014004861301b608d404a80370aae1d8c06b85d481b7008404382c70dce001400481a708ba08d2043c0db05a607bc06d830708c21b9c00280090c260d343b8858b01120df4043809483df036c24681e481b70084373863703de117410e80db04a70294009421d83de008437380050012087407a80370b16155c2e380d718222fbc09482670765035e06b85bd04f1087601081ef08ba001403782db021635dc19a8b47043907be3738005050e094c23082f10512)))) (q (q (ReplayFast.packedGroup 6 0x2ad2024c049004602bc00480548093010c33680090362352404f80410272263407e8b3309be0f641ea80ad054e0b0c371404189ba091c5994023815e010c024845d03d614a4336845d00460c040e6807d0082029c0904023849e11742628015092e07b4011823b01e20652024c0490516010c05780090c2a14a403a824f00e6098c4a9810b126901d63368009036207ac6a4847301c22d9c4c6809480e7131430f866d04aa0b1c1be817300e6080400a4049815e0eac0ab881e8087001402180af043e010c057800900920156063834b129a14f405140498092258c021804901a202bc004894d01fe05ec32583f500ea0b1c3eb806b19860154113834d0bba002c158823880eb00241538253047e35844b48763017601d44b740d192aa0124021800901fe08741294049815e00240634043815e0344021896308e2207a021c0d10092010c057828b059a0eac145800903b211741b088590c9621341c6814281a302bc00480c712c6002405780490086031c40f86151146256429e81a50c961ee454881d503fe1292063c105075501260578637099a012422e80c7040a0fe439f81bf09fe03640eb82f1015e18dc102800905f20d3c1be817c818f012402180af018e117426680090dee0fe439f81bf09fe036417882f9069e0df44b58367056a01942388810818f1334057800905160ae40ec845d06c2216439f864b01b9012605783ab008602bc00481050092330c1638cc700d60d340a587710e5625644b18363027a254a024c009015e133415380d1018d010e1fd84bf0086117427f8767015e14a407c8049004607b43be8014838b07f466a40f9808611743bd82f1015e002431b895501f208140e2817d03af1fec23888de82fb0a2c2b08367101103e6021895508ba1dec17880af00120d8415381c506ce33c4426896a808703e4057804300120eac0ee82450ee20fec25f861502fa228c2c6811912d5010e05780090a5203e400a81d50086342c31181ed004603c41c384a8838b12fc0c9c5d1013d04fe10a8c3705420a92060c4e7063e030207cc955097e02bc00482a7018e0eac068c009020a24d4326823f12d22a2c13884b2818f0a9c128828b020a203a057c00501a2031c14b81b3027e02bc22e80f9098e047600a820b023903e60d9866d0a0a1d841e580f90e3220fa0a3c20d094d04fe06381b30cda12f4057845d0a0a137404f411d82120cc2057c0c701a20a5c33681b31a92044400480ae8217189c6b140f983660b9206ec0c50285033e0ec8142818f033c06e80c681e718cc0fe813e81bb03cc16d810b0c6a117406e81530592024a079c2db08ba036e085840108ae2bd46af40c7819e0344088800901b6064c057c2630f7202bc4a687b50f6223a414688a3126a00dc0ed81d70dba19341798425018e1672057c7b9020a047413380af120d036e06780d1001203cc661853d05861b8c06d8649023a258c4a680f912d504760828241120d03ce067800904a5033e068811d08ba14a40678009046e14f403781c500a2331c079825080a331040a38051028907160f1891681e718544c6842b0a8211740ec81c5109a1e240a182f1018a0e0c5628217002a0564332825d08ca28fc0798a4084bb28640798a1c846f11740678381097200540e187d706a506be6858236823b14a406780d1001206bc29e825d12c6254c08e895884bb03440d780090a7a0974661817b020a192c1ac425d81a206bc29e8529019e00244c68157122e166c48641af8a52033c004853d04ba258c4a9859b0f722d2c0ea81ae84bb002429e8157122e24342cd87b90c92075449181af823200520abc0090209050e30a814281a309cc02781af01a203761a882da81a3090c0d7804f0012036c06e84cf04a60b1c03580d1013a049c0ab844b0471094e15387b904a20414133890d120e0e841cf425192c6254c49a864d0b3505ee489810512b101661f684c70b6a0e94053835f00f20164268817a849f0a7c53d80f1004607b40ff417d8e8605f468786c4817f18cc28e823b017d041615c810481af095c06b40cf83ba31bc21986350012033c00a804306b508462da837118c60f9c0cd860b0d2a1c4a08ec64b0b35040630f865107f604740808c9d05060c72080c61f0ca20fec08e810104aa167a04dc64f013507fe0ee8014833310141a44135860208441ae81ff033204d410b42458c7a2d9c3138da0827707f4319813a823b194430f83fb062e0a0c18e811c848701bc241832284831b8c3dc82670741074e30085ff037e074c1788215189d08ee011825703f231ea0e6c1cd071201f2108c1b9042108e62da836f05ee2f9a11bc1c303d903de2618abb01ed08b61b782f70a46100a10fc2931271050e2148d3100e1036e06d80ff0572050a068c15f01a2062210ec83b013d08662da84cf0562368c04f41f3899e0e8c69141cb8bfa1bca06ec0dd160d07261d9846f08e225120abc5b504a206120a8c241047625ea09ec4cd07f215fc23a84ff05f2049e09383e881c30fec070413986ae0e4a07cc5b50c7a1de42d6853d0236192c07c895882331df42438118824f089c0a8412187da131c180846d090e2d14203850b1b1232241d340f981f21304090849104f504661b885b503ba0c0414882c081f3182c2918525077a03e4182847680ff01fc53c410989562c8a06bc1f91309) (q (ReplayFast.packedGroup 6 0x136042802c807b008c0008049001e00b40478094805b0044012c4d30c2a291c46a887b1446119c6a3400f8092009425f8023005a0b1c0c983c7001e03ec02684a8805b000402484bf012a009401e8cc71806016c6a0802d06ee027a016c02d058100f6012805b0079026e064886e807b02b4057827e804b0fec327861f0c6607f4661851d0506009404d8d0b0e72187c01e40498162008c0008049013a0b1c32784cd0c3e0b240708d3902de02cc3aa40e3942a13ea070c2c915620b2a04ec09d01630c0410c409d899a02540248615025612642d6809c815f35040ef409d813e02746638c030126350407080b1024d027604f84d3013a02bc0fc8045012635040ef866105a2068c05880e1066e117427a8a4681c303ac1848d7481630dd417c84e4808b1334647810f00560ffc02240af899a09fc59f8c8f005601160228d74813b18cc0fe8795165a043c28e809f092215b2024c0b112aa0f1c30a843919d203840cf8955099a02b402480af0296058404e809f06ee0b0434e81a9027e269a070c2bf12aa193c31981fd0a3a36141248085099a01240a582a3134d02c62668095099a02b4024827f1a8202bc0b080b081b311ec03940d783fa1e3c3058d6518060a6206ac5cb07b20f4c1368abb021e09f201fc005007d019e4948a6311aa25c403389a681030ffc20c841b07d6020463340d3860207741fd82b10532060412640418082027a063c957145e262c488850f02e9030627184d3184902c60fc802901ee0be406040af81d6062a01fc47303d600fa056cc03001d029e25483fb097e321406c802906da079c160826f03e61a541d3409588ea0fe46ae84ff05f21204086834e80af015c19b830f01d6085a045c4b3017607c428e8ca2802f161c0fe8633002e01b41848c7b0426183c684408384b202c40e240278c52083a000c02709e6000401381b3000a01fe139806f0926006e00d8109029101c625e84dd196a061a033c1d900fd018e20a8cb307e630ea029c96d0ae2259a013c005004e2bbc027c0231a5a25c201cc03911ce0ad4499403985720acc47b401f93e227e44a5890512fe143c2b8801e804f00040198529009600145778026806701bc002824315ae120c06d80b5013e2d1c192874500c60d52013c023148e27f452f89710a1e14a401982f105ea00e42fd8026807300e44e640278c2a10a4038871d004d012e03780050c6605a42c3809f01ba0c9c0fd80ad0096038a019c615144624a422f81d90065011e30a893d12661934112402783b2099c01340398256084439b403381da179c2f48749063100be03882670461006630a842b0852150438e802f08b20062017c96d0f2627e2013c787121500664f8879312cd000614b8000801f12fc0244001801e008c088828f096a1a1400c800101ae044401385c70342077403783810602134c2718c2100662e62013c4cb01ca0ac4246858702690006027800f01ca022c00c80d5018a035c0118111051e12d434287370002171c0d0806f01a6009c26984e3005d009e24680d70a52001425f84b9037a025412b81f90fae3334023805303ee06bc2b881d28003035407280d70c6607f466180a7090a0a6c26984e300de05a450a8587000210c42b2844b0ab10066007804f004600642da84cb0c2a009c0ee848d00de0c041588136804f16d432780d501ca035c30f8cc3014e031c08083c702e2039c04184d30872026c1af872907e2127c51d4019809e003c072808b01ae008c06a8111051e12d434286150032123403780d3004e04ac269805109c6331c0b884390e5202bc01c848d00de014466383c10c9e035c30f80e10cca077c07882c9067900e6062800507fa107433d81590ade028c021803900ce2d641c58b8e81e312340378051198e035c59f827f0266038433182d081c305c4095848d037e0136178804c804f123425c8353004e0bba00cc3c10c6607f40a38168801f0e0c00c80d70046044414784b50d0a013c246806f15ae1d9c0a4814509c6134c044800f0b8e0684017cb990d462f32007c5870592003c1938cce80330e0c06b804f00461234037876700a2331c044817101ba12343b3801100de051408380050a5200bc00c81ed013a009c0e1804d05e2085c0ac83b4809b001429485fb008500662468019047a125c3058665003900be06e8767009a02740708217158a19940ac819b030a00bc1e6835481c3001417882f9008600a42b7838481bb147407940d7891e31ca069c0d7059e0c8401440d18c2a31543e8826712cd031e072861f05fa1074176831b0389020e04183ac815f26b44d98975115e35ec4d840a781ae0b3c195831c8147185421585410f12050c4b340958c2a10a436b842b0a8201bc00284b9044607e417880430ade084c0ea83190bde143c134896680fb2bf44b8807583b224a2021c61500861f4448e40558af2298a024c3fb0531010e30a884d0fa2259a011c0050092008c057804308ba07ac170861500aa01d4145812f025211bc46d80d3112a250c24c81310b2224ac69f817880eb02bc40f8043009211740f58023015e0154170800907560d2c42c81d90c96050a02ac04908ba008c02180af00e613f4145805480e719b431a840107720b8c0074055808612f401180af009211740f580f505c219b400483ab0696207c0ce81d909b613c40a185010672) (ReplayFast.packedGroup 6 0x6c46a483c70c2a10e467484290dae12642d481eb08ba002c47b81d91872063c4bf400b8cda027c38b82bf03d611740d88d79032e052c0ec80711222063c538890480032bbc0008005004621ec4b8800b01922352005c023000a000457780070016005c39b861508521b5c008801f00ce0064012847b0469009657785290bf5005e666863506f1002e57780230a5200040038005001603140658a7b098a00940148016804b29ec1638cc71806024c6354017800a00d406580c5078e101c1788043089e014c04d88c880172bbc01180070cda000400286150022005c66183c708521b5c00f800b010a006630a84290dae12642d4801900c614ac0cb882b115a048c4c1400b8046001430a84290dae007c00080850016033c00c401780222bbc003866d0a52005c1638cc7004e17ec000825502e6081c1048c03000a03d4011802517b6045440e40278c6a11ec03982e8804b0954002800101ea008c0b98c03040208241038bdb17c601f408a81d9004a1ffa00bc023000a001c5778011000219b430a83c7093210a42c886d7003e009423d8073005a014c4648027002e076401881cf032e0bc42058059131500b630a83c70932164402180a3018e0bc438f83f500ea011c02c88a0804b00640128027020615c42a44025814607640054019903a2284091895080171e1400540118a52001c00084c5007e00a4000800715de00140118487073625c430a83c708521b5c008801703b2065c4d185711335005e02e8924802318541e384290c821b5c114892880170e7c0c84007802e002c0038001000a008c5778011003227f443d80cd12e100660358cf10c2a10a436b84990b52001400f8019004a11740164025882e367417a8d01187100662c3801903fa0014041892d17fe084a00fc94b12fe057448240178016001c0008023002e007c2c28cc3031a001406580f50c2a126421c85a90a7e00940168585198606343198235047608bc5f280ef073e080c0b64025800a032c0fe845d092a12cc05d860b1aca16842dd8ca30d760534531811f01de1c3200fc00515de032c39b8024802f002c00380010046005c0028aef019603d430a80198032007c016c2350025007e00c8cc3031a18cc11a823b045e2f9409d80ef057e02da00cc1fd092a28542c384b301760ca42908d650b9604343488c5700da162200bc02315de0042005c017003e067c00b800700020014011861515de04ac00584290c8202141ce8019005a074458c8d551b3900b60958615093216a408f89fc804b1854214864100621c7c270845900ea3672005c007002e2bbc0118001000a021400589fd1b1600942b88d8d00a500966c5850f02560344207840d005e25c2005c007002e007c5778023000a00040958615004a002c17880430032073c016805280171f5c11382c7099e16d4116800b04d5009e029861508521b5c24c85a9003214ac61c401f802e001c0008023004e2bbc00f82c7011e064a00fc0050196100400f84c106e21c4c1978d6f00bd007e00280850c2a0f1c2148641003e00c438f84e10a1e15c454789cc804f001c000801700462bbc01340318c2a028c0e78d9105ea26e2012c529003e17ec30a84290dae009424c85a90146031c5388b49005b07643d34027810a0014065863505d214a42fd812b0c2a12642d480c7003e0e745384017802e009c4aa8023000e2bbc1e3802d01ba18540008aef004610a432084990b52004c002801903a22c646ce872104ce27f46368a22805b00040038aef004e005c4aa8023078e004c0028371017e08441788018804f008c000800715de125400280cb01ea004c0138be1005a1694559839e805b210c4f281a5116d009e00081b4802f001c0008aef092a004c00280230c2a128c00b84e309a604ac0138c09005a037430a84990b52004c29480190062367467f89fc805b04ac26784990b5216ac4fe81f500c2049442b402783462bbc00984d302561854046401795de12540098005001f03d406584e309a62fa2003caef0046001c00787d7198608540d08054801f001c0008023001e00b400b802703ba00b2013c0050046063430a81a10852190401383fb08a2360c1af859714c5005e01681dd0c66132c002823b0602005c229808307d500b60c6802d0a5218540d0844508721d8c29f8a6314ca297c4e685fb0a220d9c1df845a805b022c2c381fd0c6614a401685bb0aca159c1ca8d65064e31ec11081ac805b281402a40298b0e2854319823b03fa001400b81b9005207b40418213055a0d1c0db400f8046001c0c68001000a185426684290c82003c016803d03ba009e2948a6312e2288c51d8a5f0bf629e41308026807b034c228402d805a077431984cd0476015c0408c85060228546ba8083005100b630f865107f60a0c0ee8301014d003e0038023001e00464948a6314ca0a5452f400f800e0004007808b01c601140e2400f899a022c0fe80d501ad001e00080230092003c26585b5023200441638cc7198631040038d41030a0c040cd83cd074900964b0891503b20f22008c11900220774012400f801e01240008023005a09541638cc7011e310421e80a90ea20ab40db84e309a60d1c0da8096805b003c0248001004600f4026802d07f218d4327861f0ad211d405a815304ea1a5c074852309fe01b4184866502b206ac2e68d031b31))) (q (q (ReplayFast.packedGroup 5 0x1941578019056d004e009800d05b6162c01180090c7a1dc438d86e3004a258c50789e70c9619243eb85531452290403b88c50812058a000c011000228f2008c011001e0024309801f0c6a003401a802d199a33c4010821f0155008601686350c3a07741fc83070da216641628475004215fc32e8099016a060a00fc011001e0024309800d0586007c4b7895312d2119431e87710ea600dc5a581ef088a01ac29e40378ee21c6c16a82f106060c1c57681171355007e007828b002200341618009003e243442982b90026276416d803702360bc416a8086803f0a2c00682c30012119431e87710e36007c43c801313f6024417882d50085007e00682c30012119431e87770cfa00e41ef801e80730034161800908ca18f43b8871b0516184c01c8013007a0b5402186d3129e241a021c0090aa6104c132859b0c9233c43158955119d00f6178830315da26aa01cc58b0012203c41a82b90b6e0c0c6d6859b02260b542ff80b919e1006666387d7094201aa006c58b0c3a18cc50a8c4b061a07f428a8d59001a0082008caef0002004401680188023003c00480010066012c48d896505720044258859b14250046000816700120ae450984650c7a1dc438d80090b3600442d187d712aa089c46384b90aa627b2019caef002f000400c400f801e2bbc4b8400f801e2bbc01780a5001e005c016c4830066036c1ad401795de003c0178035034200d400b80390c3200b201ac2d50dce0bfc17d851a801b0714140851b001a02f434b40318c660c340fe85151ab2003425b400f95de25c40188aef001e00d43198169142a07f41b9851a806b01bc2c586191a5a00f401a87d7162208ac0f08212807b01bc16a86e70a2e16cc18582fb03c2146c083801d198e0bbc0af80b30256134c028814108ba068c0464013891a030c0f28c7f142a156c28a81e10a59003e30c803d0026125400783790072010c2c5861d0c66156c18685730a2a08ec1f280c080870de401a400f8c3a193c16a86e70a2e16cc18582fb03c2044c007801d0c6607f414e400f892a004c66382ef02be003a01ec30705aa0de401c803d0c660c343ee81fd0a2a196c6c2403d8c3200d60d0802d94c628140168a5e80632bbc017c00114a9006600c8964805b144c2be402b90b60a2c4ad40298aaa0552012ca3f132218946b140238c4e1894504401f8012175a00cc86905162952008c64b1455002e647802b0311001e5908039058e1c5c69588a0800300045778005009d0006003866d000a008c30a8aef000206c438b84c91a920afc1e38439093a33a42d8800b018a1afc0c48079029625c41338d790381002e00289710cda) (ReplayFast.packedGroup 4 0x146c307840306fe05da006c11302d6003200bc003000e005400781e1001218dc30981c7131a098c005801905860044009c6e30856040c3c2843f0a9200a43d740118a2e16cc00e400b8002000c0b2800e800f000401980070002002c02080110065002e00084c70cda000c00480330c3a16dc0ad80170362004c189800b039618241428207041204b200bc0010066001c01980010023162c008400f8c6e005a006c2590331001e2c5847b0c6a158a001c0010cda0034216847d000e004c00d847b02ca162c01380a5006a01cc5ae84f30342171c1a080cb01ea2fb400f8089000623540d0802100f625d40a7800e804320340bf812f0261007e0d08a33145e244410d898a80370004006847d005d004e33681b11a92027c02084df027203f4599401198960042007c93d12ea270c47d89c7049610ea006c001001e059400681b300fd00362c581650cda006400984c9037600340d340198b161874018401395de032c07a858b002224a446a89cd00f608ca008c3ed04b616dc181803b188d003e0008033036609cc249806f052e006a006c61d02b616cc1bc4001802600b40008013006a18d466680110b160064007800d0012184c577802b09f20084678842b004a15540e487a702a20a2c0aa885c80270044000858b0032003c00980de8033)) (q (ReplayFast.packedGroup 2 0x40038003052e06cc139806909260472003c0010cda001c00481b10082352409c40098002003406c8003000e002c0078015001218dc30981c704c60064161801119e2004a008c015038e0784008400d8006001c00a8001001e18740f481e1002e18d401f82e901ea11ec01a800d0cb614e429a8bbb0142) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24268 : (runProg 6 (evenMask 217) (s24268,get4 s24268 0) p24268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h63 h64 h69 h79 h84 h88 h91 h94 h96 h100 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24268 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4775 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5791,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u121 Z2121 121),Z7288,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z291,(R Z4927 u86 86),Z291,Z291⟩,⟨(R (R u91 Z1389 91) u92 92),Z6028,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,(R u100 Z2276 100),Z3351⟩,⟨⟨Z515,(R Z5270 u86 86),Z515,Z515⟩,⟨(R u100 Z1749 100),Z6404,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2501,Z3663⟩,⟨⟨Z683,Z5552,Z683,Z683⟩,⟨(R Z1922 u69 69),Z6790,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u100 Z2695 100),Z3874⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R (R (R Z5815 u63 63) u120 120) u127 127),Z1046,Z1046⟩,⟨Z2177,Z7816,Z2177,Z2177⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z335 7),Z4950,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1469,Z6104,Z1469,Z1469⟩,(R Z2318 u46 46),Z3425⟩,⟨⟨(R u28 Z556 28),(R Z5308 u86 86),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1793 100),Z6492,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2548 121),Z3713⟩,⟨⟨(R u7 Z725 7),(R (R Z5583 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1962,Z6886,Z1962,Z1962⟩,Z2757,Z4098⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4865 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R (R Z5849 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2212,(R Z3119 u92 92)⟩,⟨⟨(R u65 Z431 65),Z5032,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1574 u27 27) u32 32),Z6208,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u126 Z2382 126),Z3501⟩,⟨⟨(R Z593 u92 92),Z5373,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1855 100),Z6672,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2611,Z3775⟩,⟨⟨(R u1 Z830 1),(R Z5744 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1995 7),Z6915,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2850 u63 63),Z4570⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4887,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u28 Z1290 28),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2245,(R u126 Z3201 126)⟩,⟨⟨Z479,(R Z5202 u86 86),Z479,Z479⟩,⟨(R u65 Z1694 65),Z6296,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2438,Z3585⟩,⟨⟨Z632,Z5401,Z632,Z632⟩,⟨Z1879,Z6736,Z1879,Z1879⟩,Z2658,Z3825⟩,⟨⟨(R u84 Z894 84),Z5769,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z2052 u36 36),Z7078,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2939 57),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4780 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5797,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u121 Z2128 121),Z7483,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2960 121)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R Z4933 u86 86),(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R u91 Z1393 91),Z6032,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2281,Z3359⟩,⟨⟨Z523,(R Z5278 u86 86),Z523,Z523⟩,⟨(R u100 Z1753 100),Z6432,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2505,Z3671⟩,⟨⟨(R Z701 u94 94),Z5562,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1928,Z6858,Z1928,Z1928⟩,(R u100 Z2706 100),Z3878⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4822,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R Z5822 u63 63) u127 127),(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨Z2187,Z7852,Z2187,Z2187⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z341 7),Z4975,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1485,Z6124,Z1485,Z1485⟩,Z2323,Z3443⟩,⟨⟨(R u28 Z562 28),(R (R (R Z5312 u63 63) u86 86) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1799 100),Z6592,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2560,Z3733⟩,⟨⟨(R Z779 u32 32),Z5710,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1973,Z6892,Z1973,Z1973⟩,Z2766,(R Z4218 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4869,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,Z5855,Z1235,Z1235⟩,Z2224,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z452,Z5049,Z452,Z452⟩,⟨(R u96 (R u88 Z1640 88) 96),Z6224,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,(R u126 Z2390 126),Z3519⟩,⟨⟨(R Z598 u92 92),(R Z5379 u120 120),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1860 100),Z6688,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2619,Z3782⟩,⟨⟨(R u65 Z849 65),(R (R Z5749 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2010 71),Z7032,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2874 u87 87) u120 120),Z4594⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4893 u63 63) u127 127),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1313,Z5894,Z1313,Z1313⟩,Z2252,(R u126 Z3302 126)⟩,⟨⟨Z483,(R (R (R Z5207 u63 63) u86 86) u127 127),Z483,Z483⟩,⟨(R u65 Z1701 65),Z6324,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2453 u79 79) u127 127),Z3594⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5411 u63 63) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1899,Z6746,Z1899,Z1899⟩,Z2663,Z3833⟩,⟨⟨(R u84 Z906 84),Z5775,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2058,Z7167,Z2058,Z2058⟩,(R u57 Z2943 57),(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4785,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5802,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2157 u46 46),Z7566,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z306 7),Z4938,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1447,Z6068,Z1447,Z1447⟩,(R u100 Z2285 100),Z3382⟩,⟨⟨Z546,(R Z5290 u86 86),Z546,Z546⟩,⟨Z1758,Z6460,Z1758,Z1758⟩,(R u57 Z2512 57),Z3689⟩,⟨⟨(R u7 Z707 7),(R (R Z5571 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6872,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2731,Z3986⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4853,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5831 u63 63) u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2196,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5011 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u94 94),Z6152,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2336,Z3454⟩,⟨⟨(R u28 Z566 28),Z5335,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1845 100),Z6632,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2585 u54 54),Z3739⟩,⟨⟨(R u96 Z800 96),Z5730,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1977,Z6896,Z1977,Z1977⟩,Z2771,(R (R Z4309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5860 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2236,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z467,(R Z5054 u120 120),Z467,Z467⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6244,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,Z2401,Z3527⟩,⟨⟨Z612,Z5388,Z612,Z612⟩,⟨(R u100 Z1864 100),Z6714,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2625,Z3801⟩,⟨⟨(R u65 Z856 65),Z5756,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),Z7039,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2884,Z4614⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4897 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1339 u94 94),Z5964,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2261,Z3318⟩,⟨⟨Z487,(R Z5230 u86 86),Z487,Z487⟩,⟨Z1712,Z6340,Z1712,Z1712⟩,Z2472,Z3613⟩,⟨⟨Z652,(R (R Z5417 u63 63) u127 127),Z652,Z652⟩,⟨Z1905,Z6750,Z1905,Z1905⟩,Z2667,Z3859⟩,⟨⟨(R Z940 u20 20),Z5781,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,Z7173,Z2083,Z2083⟩,(R u57 Z2947 57),Z4735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,(R (R Z5810 u63 63) u127 127),Z1027,Z1027⟩,⟨Z2164,Z7685,Z2164,Z2164⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z316 7),Z4945,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1458,Z6087,Z1458,Z1458⟩,Z2308,Z3388⟩,⟨⟨(R u28 Z552 28),(R Z5299 u86 86),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1788 u36 36),Z6476,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2541 121),Z3707⟩,⟨⟨(R u7 Z719 7),Z5577,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1955,Z6882,Z1955,Z1955⟩,(R Z2741 u54 54),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1101 u54 54),(R (R (R Z5836 u63 63) u120 120) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2206,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z424 65),(R (R Z5020 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1518 62),Z6172,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2346,Z3471⟩,⟨⟨Z577,Z5366,Z577,Z577⟩,⟨(R u100 Z1850 100),Z6656,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2605,Z3759⟩,⟨⟨(R u1 Z814 1),(R Z5740 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),Z6900,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2821 u86 86) u120 120),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4882 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5865 u63 63) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2240,(R u126 Z3195 126)⟩,⟨⟨Z473,(R Z5197 u86 86),Z473,Z473⟩,⟨(R u1 Z1672 1),Z6272,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2427 u63 63),Z3568⟩,⟨⟨Z621,(R (R Z5396 u63 63) u127 127),Z621,Z621⟩,⟨(R u100 Z1868 100),Z6728,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2633,Z3818⟩,⟨⟨Z882,(R (R Z5760 u63 63) u127 127),Z882,Z882⟩,⟨(R u71 Z2023 71),Z7049,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2933 57),(R (R Z4645 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4902 u63 63) u120 120) u127 127),Z247,Z247⟩,⟨(R u91 Z1385 91),Z6008,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2272,Z3326⟩,⟨⟨Z491,(R (R (R Z5234 u63 63) u86 86) u127 127),Z491,Z491⟩,⟨(R u100 Z1740 100),Z6384,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2485,Z3645⟩,⟨⟨(R Z675 u46 46),Z5542,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1914,Z6760,Z1914,Z1914⟩,(R (R Z2689 u20 20) u36 36),Z3863⟩,⟨⟨(R u91 (R u84 Z945 84) 91),(R Z5786 u120 120),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u121 Z2112 121),Z7266,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2951 121),(R (R Z4750 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4777 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),Z5792,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2123 121),Z7392,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R Z4930 u86 86),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨(R (R u91 Z1390 91) u92 92),Z6029,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,(R u100 Z2277 100),Z3353⟩,⟨⟨(R Z518 u27 27),(R Z5271 u86 86),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u100 Z1750 100),Z6416,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2502,Z3665⟩,⟨⟨Z685,Z5557,Z685,Z685⟩,⟨(R Z1923 u69 69),Z6791,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u84 Z2696 84),Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1047,(R (R Z5816 u63 63) u127 127),Z1047,Z1047⟩,⟨Z2183,Z7840,Z2183,Z2183⟩,Z3018⟩,⟨⟨(R u7 Z336 7),(R (R Z4951 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1470,Z6112,Z1470,Z1470⟩,(R Z2319 u46 46),Z3427⟩,⟨⟨Z557,(R (R (R Z5309 u63 63) u86 86) u127 127),Z557,Z557⟩,⟨(R u100 Z1794 100),Z6576,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2550 121),Z3715⟩,⟨⟨Z758,(R Z5584 u120 120),Z758,Z758⟩,⟨Z1969,Z6887,Z1969,Z1969⟩,Z2758,Z4102⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R Z5850 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2219,(R Z3120 u92 92)⟩,⟨⟨Z436,(R (R Z5035 u63 63) u127 127),Z436,Z436⟩,⟨(R (R Z1577 u32 32) u63 63),Z6212,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R u126 Z2384 126),Z3503⟩,⟨⟨Z594,Z5374,Z594,Z594⟩,⟨(R u100 Z1856 100),Z6676,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2612,Z3776⟩,⟨⟨(R u65 Z843 65),Z5745,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1996 7),Z6957,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2851 u63 63),(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4888 u63 63) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z1291 28),(R (R Z5871 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2246,(R u126 Z3202 126)⟩,⟨⟨Z480,(R Z5203 u86 86),Z480,Z480⟩,⟨(R u65 Z1695 65),Z6300,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2450 u79 79) u127 127),Z3586⟩,⟨⟨Z635,(R (R Z5402 u63 63) u127 127),Z635,Z635⟩,⟨Z1888,Z6739,Z1888,Z1888⟩,Z2660,Z3827⟩,⟨⟨Z899,(R Z5771 u120 120),Z899,Z899⟩,⟨(R Z2053 u36 36),Z7093,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2940 57),(R Z4682 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4781 u86 86) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5799 u120 120),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2138,Z7484,Z2138,Z2138⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R (R Z4934 u86 86) u120 120),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u28 Z1410 28),Z6044,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u100 Z2282 100),Z3373⟩,⟨⟨(R u91 Z529 91),(R Z5283 u86 86),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u100 Z1754 100),Z6436,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2506,Z3672⟩,⟨⟨(R Z702 u94 94),Z5564,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1931,Z6866,Z1931,Z1931⟩,(R u100 (R u84 Z2708 84) 100),Z3879⟩⟩,⟨⟨⟨Z35,Z4824,Z35,Z35⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R Z5827 u63 63) u127 127),(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,Z2188,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z343 7),(R Z4976 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1487,Z6136,Z1487,Z1487⟩,Z2325,Z3445⟩,⟨⟨(R u28 Z563 28),Z5330,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1805,Z6596,Z1805,Z1805⟩,Z2576,Z3735⟩,⟨⟨(R Z782 u32 32),(R (R Z5716 u63 63) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1974,Z6893,Z1974,Z1974⟩,Z2767,Z4274⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4871,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1242 57),(R (R Z5856 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2225,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z453,(R (R Z5050 u63 63) u127 127),Z453,Z453⟩,⟨(R u96 (R u88 Z1641 88) 96),Z6232,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,(R u126 Z2391 126),Z3521⟩,⟨⟨Z599,Z5380,Z599,Z599⟩,⟨(R u100 Z1861 100),Z6700,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2620,Z3783⟩,⟨⟨(R u65 Z851 65),(R Z5750 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2012 71),Z7034,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z2875 u87 87) u120 120) u127 127),Z4598⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4894,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1322,Z5902,Z1322,Z1322⟩,Z2254,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z484,(R Z5226 u86 86),Z484,Z484⟩,⟨(R u65 Z1703 65),Z6328,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2454,Z3609⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5414 u63 63) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1900,Z6747,Z1900,Z1900⟩,Z2664,Z3837⟩,⟨⟨Z910,Z5777,Z910,Z910⟩,⟨(R u100 Z2061 100),Z7168,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z2944 57),(R (R (R Z4726 u63 63) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5806 u63 63) u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z2159 u46 46),Z7628,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z309 7),Z4941,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1449,Z6080,Z1449,Z1449⟩,(R u100 Z2286 100),Z3384⟩,⟨⟨Z548,(R (R (R Z5291 u63 63) u86 86) u127 127),Z548,Z548⟩,⟨Z1763,Z6464,Z1763,Z1763⟩,(R u57 Z2518 57),Z3690⟩,⟨⟨(R u7 Z710 7),Z5573,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6878,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2732,Z4010⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4857,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1081,Z5833,Z1081,Z1081⟩,Z2198,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u65 Z418 65),Z5015,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1507 62),Z6155,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2342,Z3456⟩,⟨⟨Z573,Z5338,Z573,Z573⟩,⟨(R u100 Z1846 100),Z6636,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2586 u54 54),Z3754⟩,⟨⟨(R u96 Z803 96),Z5736,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u7 Z1981 7),Z6897,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2803 126),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4875 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5861 u63 63) u120 120) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2237,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z469,(R (R (R Z5055 u63 63) u120 120) u127 127),Z469,Z469⟩,⟨Z1659,Z6248,Z1659,Z1659⟩,Z2402,Z3534⟩,⟨⟨Z615,(R (R Z5389 u63 63) u127 127),Z615,Z615⟩,⟨(R u100 Z1865 100),Z6723,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2629,Z3803⟩,⟨⟨Z859,Z5757,Z859,Z859⟩,⟨(R u71 Z2019 71),Z7041,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4898 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5968,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2269,Z3319⟩,⟨⟨Z488,(R Z5231 u86 86),Z488,Z488⟩,⟨Z1720,Z6348,Z1720,Z1720⟩,(R (R Z2475 u46 46) u64 64),Z3620⟩,⟨⟨Z653,Z5538,Z653,Z653⟩,⟨Z1908,Z6752,Z1908,Z1908⟩,Z2668,Z3860⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R (R Z5782 u63 63) u127 127),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u57 Z2086 57),Z7198,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2948 57),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4796 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z5812,Z1032,Z1032⟩,⟨Z2166,Z7686,Z2166,Z2166⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z317 7),Z4946,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1459,Z6092,Z1459,Z1459⟩,Z2310,Z3390⟩,⟨⟨Z553,(R (R (R Z5302 u63 63) u86 86) u127 127),Z553,Z553⟩,⟨(R Z1790 u36 36),Z6480,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2542 121),Z3708⟩,⟨⟨(R u7 Z720 7),Z5579,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1956,Z6883,Z1956,Z1956⟩,(R Z2744 u54 54),Z4058⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5837 u63 63) u127 127),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,Z2207,(R u28 Z3091 28)⟩,⟨⟨(R u65 Z427 65),Z5024,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1519 62),Z6176,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2347,Z3472⟩,⟨⟨Z579,(R Z5370 u120 120),Z579,Z579⟩,⟨(R u100 Z1851 100),Z6660,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2607,Z3760⟩,⟨⟨(R u1 Z817 1),Z5741,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z6909,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2825,Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5866 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2241,(R u126 Z3197 126)⟩,⟨⟨Z476,(R Z5198 u86 86),Z476,Z476⟩,⟨(R u1 Z1675 1),Z6276,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2428,Z3570⟩,⟨⟨Z623,Z5398,Z623,Z623⟩,⟨(R u100 Z1869 100),Z6731,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2645,Z3822⟩,⟨⟨Z883,Z5764,Z883,Z883⟩,⟨Z2024,Z7051,Z2024,Z2024⟩,(R u57 Z2935 57),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z4903 u63 63) u127 127),Z267,Z267⟩,⟨(R u91 Z1386 91),Z6016,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u100 Z2273 100),Z3328⟩,⟨⟨Z492,(R Z5266 u86 86),Z492,Z492⟩,⟨(R u100 Z1741 100),Z6392,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2487,Z3647⟩,⟨⟨(R Z678 u46 46),Z5544,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1919 u69 69),Z6761,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R Z2690 u20 20) u36 36),Z3866⟩,⟨⟨(R u84 Z947 84),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2115 121),Z7267,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2953 121),(R Z4768 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4778 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1000 84),Z5794,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2125 121),Z7393,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2958 121)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4931 u86 86),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R u91 Z1391 91) u92 92),Z6030,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,Z2278,Z3355⟩,⟨⟨(R Z519 u27 27),(R Z5275 u86 86),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u100 Z1751 100),Z6424,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2503,Z3666⟩,⟨⟨Z689,(R (R Z5558 u63 63) u127 127),Z689,Z689⟩,⟨Z1924,Z6827,Z1924,Z1924⟩,(R u100 Z2700 100),Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,Z5818,Z1049,Z1049⟩,⟨Z2185,Z7849,Z2185,Z2185⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z338 7),Z4973,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1471,Z6115,Z1471,Z1471⟩,(R Z2320 u46 46),Z3428⟩,⟨⟨(R u28 Z558 28),(R (R Z5310 u86 86) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1796 100),Z6580,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2551 121),Z3716⟩,⟨⟨Z771,(R (R (R Z5585 u63 63) u120 120) u127 127),Z771,Z771⟩,⟨Z1971,Z6888,Z1971,Z1971⟩,Z2761,(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4867 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5851 u63 63) u120 120) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2220,(R Z3123 u92 92)⟩,⟨⟨Z440,(R (R Z5041 u63 63) u127 127),Z440,Z440⟩,⟨(R (R (R Z1578 u27 27) u32 32) u63 63),Z6216,(R (R (R Z1578 u27 27) u32 32) u63 63),(R (R (R Z1578 u27 27) u32 32) u63 63)⟩,(R u126 Z2386 126),Z3505⟩,⟨⟨(R Z596 u92 92),Z5375,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1857 100),Z6680,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2613,Z3778⟩,⟨⟨(R u65 Z845 65),(R (R Z5746 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),Z7027,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2863,Z4582⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4891 u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u28 Z1300 28),(R (R (R Z5872 u63 63) u120 120) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2248,(R u126 Z3207 126)⟩,⟨⟨Z481,(R (R Z5205 u86 86) u120 120),Z481,Z481⟩,⟨(R u65 Z1698 65),Z6304,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2451 u79 79) u127 127),Z3589⟩,⟨⟨Z644,(R (R Z5407 u63 63) u127 127),Z644,Z644⟩,⟨Z1893,Z6743,Z1893,Z1893⟩,Z2661,Z3829⟩,⟨⟨(R u84 Z904 84),Z5772,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z2055 u36 36),Z7114,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2941 57),(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4782 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5800,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2145,Z7486,Z2145,Z2145⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z304 7),(R Z4935 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z6047,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,(R u100 Z2283 100),Z3375⟩,⟨⟨(R u91 Z535 91),(R (R (R Z5284 u63 63) u86 86) u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1755,Z6440,Z1755,Z1755⟩,Z2507,Z3675⟩,⟨⟨(R Z703 u94 94),(R (R Z5565 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1937,Z6869,Z1937,Z1937⟩,(R u100 (R u84 Z2712 84) 100),Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4825 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u87 87),Z5828,(R (R (R Z1073 u69 69) u86 86) u87 87),(R (R (R Z1073 u69 69) u86 86) u87 87)⟩,Z2189,(R u121 Z3047 121)⟩,⟨⟨Z387,Z4977,Z387,Z387⟩,⟨(R Z1495 u94 94),Z6144,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2332,Z3446⟩,⟨⟨Z564,Z5332,Z564,Z564⟩,⟨Z1808,Z6600,Z1808,Z1808⟩,(R Z2581 u54 54),Z3737⟩,⟨⟨(R Z783 u32 32),Z5723,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1975,Z6894,Z1975,Z1975⟩,Z2769,Z4294⟩⟩,⟨⟨⟨Z87,Z4872,Z87,Z87⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5858,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2226,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z456,Z5052,Z456,Z456⟩,⟨(R u96 Z1642 96),Z6236,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R u126 Z2393 126),Z3522⟩,⟨⟨Z602,(R (R Z5381 u63 63) u127 127),Z602,Z602⟩,⟨(R u100 Z1862 100),Z6708,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2621,Z3799⟩,⟨⟨(R u65 Z853 65),(R (R Z5752 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),Z7035,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),Z4602⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4895 u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5906,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2255,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z485,(R Z5228 u86 86),Z485,Z485⟩,⟨(R u65 Z1704 65),Z6332,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2459,Z3610⟩,⟨⟨(R Z650 u69 69),(R Z5415 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1902,Z6748,Z1902,Z1902⟩,Z2665,Z3840⟩,⟨⟨(R Z915 u86 86),(R (R Z5778 u63 63) u127 127),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u100 Z2067 100),Z7169,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2945 57),(R (R Z4730 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4790,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5807,Z1023,Z1023⟩,⟨(R Z2161 u46 46),Z7631,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z312 7),Z4942,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1450,Z6083,Z1450,Z1450⟩,Z2291,Z3385⟩,⟨⟨(R u28 Z549 28),(R Z5296 u86 86),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1765,Z6468,Z1765,Z1765⟩,(R u121 Z2535 121),Z3691⟩,⟨⟨(R u7 Z714 7),Z5575,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1951,Z6879,Z1951,Z1951⟩,Z2735,Z4014⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4858 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5834 u63 63) u127 127),Z1082,Z1082⟩,Z2200,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u65 Z421 65),(R Z5018 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1509 62),Z6163,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2344,Z3458⟩,⟨⟨Z574,(R (R Z5339 u63 63) u127 127),Z574,Z574⟩,⟨(R u100 Z1847 100),Z6644,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2593,Z3756⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R (R Z5737 u63 63) u127 127),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u7 Z1984 7),Z6898,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2806 126),(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5862 u63 63) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2238,(R u62 Z3183 62)⟩,⟨⟨Z470,(R (R Z5056 u63 63) u127 127),Z470,Z470⟩,⟨(R u1 Z1663 1),Z6260,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2425 u63 63),Z3564⟩,⟨⟨Z618,Z5390,Z618,Z618⟩,⟨(R u100 Z1866 100),Z6725,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2630,Z3805⟩,⟨⟨Z864,(R Z5758 u120 120),Z864,Z864⟩,⟨(R u71 Z2021 71),Z7044,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4900 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1379 91),Z5972,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u100 Z2270 100),Z3321⟩,⟨⟨Z489,(R (R Z5232 u86 86) u120 120),Z489,Z489⟩,⟨Z1729,Z6380,Z1729,Z1729⟩,(R (R Z2477 u46 46) u64 64),Z3642⟩,⟨⟨Z654,Z5540,Z654,Z654⟩,⟨Z1909,Z6755,Z1909,Z1909⟩,Z2671,Z3861⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5784,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u57 Z2089 57),Z7199,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2949 121),(R Z4748 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,(R (R Z5813 u63 63) u127 127),Z1038,Z1038⟩,⟨Z2171,Z7687,Z2171,Z2171⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z329 71),Z4947,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1461,Z6095,Z1461,Z1461⟩,Z2313,Z3422⟩,⟨⟨(R u28 Z554 28),(R Z5305 u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1791,Z6484,Z1791,Z1791⟩,(R u121 Z2544 121),Z3710⟩,⟨⟨(R u7 Z722 7),(R (R Z5580 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1957,Z6884,Z1957,Z1957⟩,Z2751,Z4082⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2208,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z428 65),Z5027,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1520 62),Z6188,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2377 126),Z3491⟩,⟨⟨Z581,Z5371,Z581,Z581⟩,⟨(R u100 Z1852 100),Z6664,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2608,Z3762⟩,⟨⟨(R u1 Z823 1),(R (R Z5742 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z6911,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2826,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2242,(R u126 Z3198 126)⟩,⟨⟨Z477,(R Z5199 u86 86),Z477,Z477⟩,⟨(R u65 Z1689 65),Z6284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2429,Z3582⟩,⟨⟨Z625,Z5399,Z625,Z625⟩,⟨(R u100 Z1870 100),Z6733,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2646,Z3823⟩,⟨⟨(R Z885 u20 20),Z5766,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2030,Z7052,Z2030,Z2030⟩,(R u57 Z2936 57),Z4666⟩⟩,⟨⟨⟨Z268,(R Z4921 u86 86),Z268,Z268⟩,⟨(R u91 Z1387 91),Z6020,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2274,Z3335⟩,⟨⟨Z493,(R (R (R Z5267 u63 63) u86 86) u127 127),Z493,Z493⟩,⟨Z1743,Z6395,Z1743,Z1743⟩,Z2489,Z3649⟩,⟨⟨Z679,Z5547,Z679,Z679⟩,⟨(R Z1920 u69 69),Z6762,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z2691 u20 20) u36 36),Z3868⟩,⟨⟨(R u91 (R u84 Z952 84) 91),(R (R Z5788 u63 63) u127 127),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u121 Z2117 121),Z7278,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2954 121),(R Z4770 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4779 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5795 u63 63) u127 127),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u121 Z2126 121),Z7395,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2959 121)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z4932 u86 86),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R (R u91 Z1392 91) u92 92),Z6031,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,(R u100 Z2279 100),Z3357⟩,⟨⟨(R u91 Z522 91),(R (R (R Z5276 u63 63) u86 86) u127 127),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u100 Z1752 100),Z6428,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2504,Z3670⟩,⟨⟨(R Z699 u94 94),Z5559,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1925,Z6857,Z1925,Z1925⟩,(R u100 (R u84 Z2702 84) 100),Z3877⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4819,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,Z5819,Z1067,Z1067⟩,⟨Z2186,Z7850,Z2186,Z2186⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z339 7),Z4974,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1472,Z6120,Z1472,Z1472⟩,Z2321,Z3441⟩,⟨⟨(R u28 Z560 28),(R (R (R (R Z5311 u63 63) u86 86) u120 120) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1797 100),Z6584,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2556,Z3719⟩,⟨⟨Z773,(R (R Z5586 u63 63) u127 127),Z773,Z773⟩,⟨Z1972,Z6889,Z1972,Z1972⟩,Z2764,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2222,Z3124⟩,⟨⟨Z447,(R (R Z5046 u63 63) u127 127),Z447,Z447⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6220,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,(R u126 Z2388 126),Z3506⟩,⟨⟨(R Z597 u92 92),Z5376,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1859 100),Z6684,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2616,Z3780⟩,⟨⟨(R u65 Z847 65),Z5748,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),Z7031,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4892,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u28 Z1302 28),Z5890,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2249,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z482,(R Z5206 u86 86),Z482,Z482⟩,⟨(R u65 Z1700 65),Z6316,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2452 u79 79) u127 127),Z3593⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5410,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1897,Z6744,Z1897,Z1897⟩,Z2662,Z3830⟩,⟨⟨(R u84 Z905 84),(R (R Z5773 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z2057 100),Z7158,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z2942 57),(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4783 u63 63) u86 86) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1012 84),(R (R Z5801 u63 63) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2151,Z7562,Z2151,Z2151⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4936 u63 63) u86 86) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z6056,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,Z2284,Z3378⟩,⟨⟨(R Z541 u79 79),(R Z5285 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1756,Z6448,Z1756,Z1756⟩,(R u57 Z2509 57),Z3677⟩,⟨⟨(R Z704 u94 94),Z5570,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6871,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2719,Z3974⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4850,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1074 u69 69) u86 86),Z5830,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,Z2194,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u1 Z398 1),Z5010,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u94 94),Z6148,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2334,Z3449⟩,⟨⟨(R u28 Z565 28),Z5333,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1817,Z6628,Z1817,Z1817⟩,(R Z2582 u54 54),Z3738⟩,⟨⟨(R u96 Z796 96),(R (R Z5724 u63 63) u127 127),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1976,Z6895,Z1976,Z1976⟩,Z2770,(R Z4302 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4873 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1268 121),(R (R Z5859 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2233,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z459,(R (R Z5053 u63 63) u127 127),Z459,Z459⟩,⟨(R u96 (R u88 Z1652 88) 96),Z6240,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,(R u126 Z2394 126),Z3524⟩,⟨⟨Z609,Z5383,Z609,Z609⟩,⟨(R u100 Z1863 100),Z6713,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2623,Z3800⟩,⟨⟨(R u65 Z854 65),Z5754,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),Z7038,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2877 u87 87) u127 127),(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4896,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5918,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2258,Z3317⟩,⟨⟨Z486,(R Z5229 u86 86),Z486,Z486⟩,⟨Z1706,Z6336,Z1706,Z1706⟩,Z2463,Z3611⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5416 u63 63) u120 120) u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1903,Z6749,Z1903,Z1903⟩,Z2666,Z3854⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5779,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R Z2080 u72 72) u120 120),Z7172,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,(R u57 Z2946 57),(R Z4734 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z5809,Z1025,Z1025⟩,⟨(R Z2162 u46 46),Z7683,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z314 7),Z4943,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1455,Z6084,Z1455,Z1455⟩,Z2295,Z3386⟩,⟨⟨Z551,(R (R (R Z5297 u63 63) u86 86) u127 127),Z551,Z551⟩,⟨(R Z1787 u36 36),Z6472,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2538 121),Z3696⟩,⟨⟨(R u7 Z716 7),(R (R Z5576 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1954,Z6881,Z1954,Z1954⟩,(R Z2740 u54 54),Z4030⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5835 u120 120),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,Z2202,Z3071⟩,⟨⟨(R u65 Z422 65),Z5019,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1510 62),Z6168,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2345,Z3469⟩,⟨⟨Z576,Z5364,Z576,Z576⟩,⟨(R u100 Z1848 100),Z6652,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2596,Z3758⟩,⟨⟨Z811,Z5738,Z811,Z811⟩,⟨(R u7 Z1986 7),Z6899,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2815 126),Z4382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5864,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2239,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z472,(R Z5194 u86 86),Z472,Z472⟩,⟨(R u1 Z1666 1),Z6268,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2426 u63 63),Z3566⟩,⟨⟨Z620,Z5395,Z620,Z620⟩,⟨(R u100 Z1867 100),Z6726,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2632,Z3806⟩,⟨⟨Z871,Z5759,Z871,Z871⟩,⟨(R u71 Z2022 71),Z7048,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z2904 u24 24) u54 54) u64 64),Z4634⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4901 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1384 91),Z5984,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2271,Z3322⟩,⟨⟨Z490,(R Z5233 u86 86),Z490,Z490⟩,⟨(R u100 Z1739 100),Z6383,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2480 u46 46) u64 64),Z3644⟩,⟨⟨Z657,(R (R Z5541 u63 63) u127 127),Z657,Z657⟩,⟨Z1911,Z6759,Z1911,Z1911⟩,Z2677,Z3862⟩,⟨⟨(R Z943 u27 27),(R (R Z5785 u63 63) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u57 Z2095 57),Z7200,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2950 121),Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4798 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R Z5814 u120 120),Z1044,Z1044⟩,⟨Z2175,Z7792,Z2175,Z2175⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87),(R Z4949 u120 120),(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87),(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87)⟩,⟨Z1464,Z6100,Z1464,Z1464⟩,(R Z2316 u46 46),Z3424⟩,⟨⟨Z555,(R (R (R Z5306 u63 63) u86 86) u127 127),Z555,Z555⟩,⟨(R u100 Z1792 100),Z6488,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2547 121),Z3712⟩,⟨⟨(R u7 Z723 7),Z5582,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1961,Z6885,Z1961,Z1961⟩,Z2755,Z4086⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2210,Z3118⟩,⟨⟨(R u65 Z430 65),Z5031,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z6200,Z1553,Z1553⟩,(R u126 Z2380 126),Z3498⟩,⟨⟨Z585,(R (R Z5372 u63 63) u127 127),Z585,Z585⟩,⟨(R u100 Z1853 100),Z6668,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2610,Z3763⟩,⟨⟨(R u1 Z828 1),Z5743,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1993 7),Z6912,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2846 u63 63),Z4566⟩⟩,⟨⟨⟨Z141,(R Z4886 u120 120),Z141,Z141⟩,⟨Z1288,(R (R Z5868 u63 63) u127 127),Z1288,Z1288⟩,Z2243,(R u126 Z3200 126)⟩,⟨⟨Z478,(R Z5201 u86 86),Z478,Z478⟩,⟨(R u65 Z1692 65),Z6292,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2432,Z3583⟩,⟨⟨Z631,(R Z5400 u120 120),Z631,Z631⟩,⟨Z1871,Z6734,Z1871,Z1871⟩,Z2655,Z3824⟩,⟨⟨(R u84 Z892 84),(R (R Z5767 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2044,Z7066,Z2044,Z2044⟩,(R u57 Z2938 57),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z4926 u86 86),Z269,Z269⟩,⟨(R (R u91 Z1388 91) u92 92),Z6024,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,Z2275,Z3337⟩,⟨⟨(R Z514 u27 27),(R Z5268 u86 86),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1746,Z6400,Z1746,Z1746⟩,Z2493,Z3651⟩,⟨⟨Z680,Z5549,Z680,Z680⟩,⟨(R Z1921 u69 69),Z6789,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2694,Z3873⟩,⟨⟨(R u91 Z958 91),Z5789,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2119 121),Z7287,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2955 121),(R Z4774 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24268 ok24268)
