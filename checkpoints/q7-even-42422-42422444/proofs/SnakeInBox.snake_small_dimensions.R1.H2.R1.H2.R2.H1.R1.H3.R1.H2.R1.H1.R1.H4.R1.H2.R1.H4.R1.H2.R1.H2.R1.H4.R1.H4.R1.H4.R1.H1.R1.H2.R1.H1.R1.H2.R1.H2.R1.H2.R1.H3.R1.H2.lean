import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s29727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125353386082328) (lf 7969930296323065118788) (lf 155653)) (node (lf 1351717) (lf 8633886960198017777692) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 1144019866924679232) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545428901930) (lf 7010456379322219577356) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 92368641532036) (lf 954868683179196480) (lf 92368641532036) (lf 92368641532036)) (node (lf 128104984289445) (lf 8633886966795087544360) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 1008918473562914892) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 8560181044298291658772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 918820090991050776) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 7822284272944942678060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530437) (lf 7231754255613330292744) (lf 119311307530437) (lf 119311307530437)) (node (lf 3309863) (lf 6272613645666841002010) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 1026926274868150296) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 9371864822732938641460) (lf 105015911276715) (lf 105015911276715)) (node (lf 2089167) (lf 7231889363602151653384) (lf 2089167) (lf 2089167)) (node (lf 3473761) (lf 8560054953404329705510) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597575) (lf 963856091493089308) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 9371810766343270563868) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 8855446067257749012544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974477) (lf 7453250294686092181516) (lf 1974477) (lf 1974477))) (node (node (lf 112710479093893) (lf 9328967752) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 918826688061177896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 8412724220483030745172) (lf 7449731147) (lf 7449731147)) (node (lf 2023639) (lf 8560009908611962896406) (lf 2023639) (lf 2023639))) (node (node (lf 117108525670547) (lf 963862685005709336) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607913) (lf 8855392013067104190508) (lf 132504104607913) (lf 132504104607913)) (node (lf 12618104419007622332438) (lf 8781316786604770230280) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3391797) (lf 7010555469509138186272) (lf 3391797) (lf 3391797))) (node (node (lf 4228112411) (lf 1008918473160097816) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405487) (lf 8634085131775761973300) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 8781505937789120135176) (lf 7181492323) (lf 7181492323)) (node (lf 3391851) (lf 7969876236634862157862) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630814725) (lf 92368037265448) (lf 4630814725) (lf 4630814725)) (node (lf 783718705347707014) (lf 8265096193911231774748) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 48933166964745) (lf 1080976068271767624) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361574202983892762670) (lf 6272568606372032331796) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695883) (lf 1008923973604081750) (lf 1695883) (lf 1695883)) (node (lf 11611234469) (lf 8265096200508301541416) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192781) (lf 1026938369630568534) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 7010528442413815775254) (lf 3187075) (lf 3187075))) (node (node (lf 117657878806662) (lf 94564845453336) (lf 117657878806662) (lf 117657878806662)) (node (lf 12550824083) (lf 7896044232040197341236) (lf 12550824083) (lf 12550824083)) (node (lf 48934106505241) (lf 6125039683181291503624) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227973) (lf 8560181050895361425440) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293657) (lf 123152148201496) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 8265006138411358617658) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474179749) (lf 8781587002582412951560) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424627) (lf 7674701315354766327856) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1237127) (lf 864790093561856052) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 1053928081826037788) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175202411205714526218) (lf 1053967664244621384) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1657386792661942320) (lf 7231844334202947633172) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288604689) (lf 128649974824971) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 1080956277062680616) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1080989262411513956) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 7969876227838769135638) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233353) (lf 864793387331960856) (lf 48930482233353) (lf 48930482233353)) (node (lf 974887) (lf 918833285130944564) (lf 974887) (lf 974887)) (node (lf 794653) (lf 7674584199774221926408) (lf 794653) (lf 794653)) (node (lf 3293515) (lf 7969786163542802956324) (lf 3293515) (lf 3293515))) (node (node (lf 1008911880453079184) (lf 7822176177757792567324) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235326147) (lf 9371909862027747311674) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243881) (lf 7969660049559096819724) (lf 62129454243881) (lf 62129454243881)) (node (lf 85771235328024) (lf 7674737351848366751806) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 548875) (lf 131950455947288) (lf 8781695121958818873412) (lf 548875)) (node (lf 55528894308389) (lf 837755297430192156) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747289221) (lf 7896161332227578953792) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442827) (lf 6051252709085342334988) (lf 15772442827) (lf 15772442827))) (node (node (lf 352267) (lf 105559961894923) (lf 352267) (lf 352267)) (node (lf 1044931881915957412) (lf 837761894499958824) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724082829) (lf 1026932872072429644) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 8781695095570539806740) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1026906483658555416) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526761) (lf 954857684640268332) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761551708356) (lf 8781280757807751200776) (lf 118761551708356) (lf 118761551708356)) (node (lf 3244331) (lf 7305658335394219212826) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 1144019866924613656) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155454618) (lf 954862083894837300) (lf 104466155454618) (lf 104466155454618)) (node (lf 1144037465017401502) (lf 7231916385199915925512) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3391845) (lf 7969786164642314584102) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 1053928084040663068) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 1008892084880998428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 113263053914246) (lf 8855464081656258527296) (lf 113263053914246) (lf 113263053914246)) (node (lf 1679533) (lf 7231979437793722482700) (lf 1679533) (lf 1679533))) (node (node (lf 7527046286980775231620) (lf 131950724382792) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695749628042) (lf 1026913080728682536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712335) (lf 9371954912317672259668) (lf 1712335) (lf 1712335)) (node (lf 2015448) (lf 6493992586751244533782) (lf 2015448) (lf 2015448))) (node (node (lf 117110136348821) (lf 1053934678895296536) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855234388183685070992) (lf 8412724198492798189612) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415303) (lf 6272568599774962565128) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227961) (lf 8781442900588476366880) (lf 3227961) (lf 3227961))) (node (node (lf 12819112095) (lf 963886874261880856) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117023) (lf 8634103146174271488052) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772442787) (lf 7969876220142187741192) (lf 15772442787) (lf 15772442787)) (node (lf 3162479) (lf 7969930279830390702118) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221568645) (lf 1080956278606266408) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 8855392004271011168284) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 1026937269984591944) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144046262788374702) (lf 7674521155976508391444) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1433759) (lf 1080981567373705302) (lf 1433759) (lf 1433759)) (node (lf 11611185293) (lf 8855392010868080934952) (lf 11611185293) (lf 11611185293)) (node (lf 101553901283135817486237712) (lf 1144031961552830550) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211529) (lf 7969786155846221561878) (lf 3211529) (lf 3211529))) (node (node (lf 1677910037) (lf 837768490630152216) (lf 1677910037) (lf 1677910037)) (node (lf 3557072917) (lf 8855274923874838855732) (lf 3557072917) (lf 3557072917)) (node (lf 53332287234073) (lf 7231844327605877866504) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211591) (lf 8781695102167609573408) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972785569808) (lf 125351171489816) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115624206496) (lf 1008908577555415098) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3187075) (lf 7305793455477668479024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 963869285364187188) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 7527046293573482151976) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 1080992560946430024) (lf 13893214411) (lf 13893214411)) (node (lf 132507192074449) (lf 7305658332095684329492) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805715085) (lf 139647037456486) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 9372026945722454507560) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 9372026978707803340900) (lf 14295916739) (lf 14295916739)) (node (lf 3277083) (lf 7969885235038023893014) (lf 3277083) (lf 3277083))) (node (node (lf 10404224882845061103626) (lf 963872580610506776) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 434201) (lf 1026919677798449204) (lf 434201) (lf 434201)) (node (lf 1567305452520833052) (lf 6272640657369000624136) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 3244369) (lf 7674701308757696561188) (lf 3244369) (lf 3244369))) (node (node (lf 2885984291) (lf 774704902646890524) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 9371954898024021098554) (lf 14161633475) (lf 14161633475)) (node (lf 62129453998121) (lf 5903633720499123699724) (lf 62129453998121) (lf 62129453998121)) (node (lf 98965106622488) (lf 8560199081786545356862) (lf 98965106622488) (lf 98965106622488))))) (node (node (node (node (lf 1106053) (lf 774704907143184412) (lf 8781587036667273412678) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 864776895194464284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 8634031095177303195712) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407411962027) (lf 7231844329804901122060) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1400971) (lf 112159514787912) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 864783492264230952) (lf 1400875) (lf 1400875)) (node (lf 14027432077) (lf 8855491109851092566092) (lf 14027432077) (lf 14027432077)) (node (lf 2023543) (lf 6125039690877872898070) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1144000075715018776) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849705) (lf 7822338316140471222316) (lf 132503030849705) (lf 132503030849705)) (node (lf 118761551593620) (lf 6124985639985762959368) (lf 118761551593620) (lf 118761551593620)) (node (lf 3440941) (lf 7010501426313609642016) (lf 3440941) (lf 3440941))) (node (node (lf 87971467575436) (lf 123151745351704) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564735) (lf 8265105214304626065460) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 8560081958509419560968) (lf 15101272273) (lf 15101272273)) (node (lf 3539301) (lf 7305766428382346068006) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1089541) (lf 92368037019688) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1080949679992668188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1144019866924924992) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574827) (lf 8781505939988143390732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81605370723245044590002182) (lf 1080976070084001868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1144006672785145896) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 9371972926716181774420) (lf 16040714443) (lf 16040714443)) (node (lf 210015244697710) (lf 7010510428015306260502) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 954862087519248530) (lf 837764092583575576) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466419) (lf 9371954890327439704108) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 7305586267904576503816) (lf 14430036119) (lf 14430036119)) (node (lf 3440955) (lf 7969849211738563002400) (lf 3440955) (lf 3440955))) (node (node (lf 1302683) (lf 1080980466318344216) (lf 1302683) (lf 1302683)) (node (lf 1144019871287689390) (lf 1080962874132447284) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1603338648727339076) (lf 7674737322161552801800) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375473) (lf 7231979454286396899370) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074183301) (lf 864785690750451719) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 8412724189696705167388) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 1144030862041055304) (lf 57730333810761) (lf 57730333810761)) (node (lf 1144045712696787118) (lf 6125012668180596998164) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1187857) (lf 123154362843232) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8412724196293774934056) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 9371972933313251541088) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326217) (lf 7453340372176197894166) (lf 3326217) (lf 3326217))) (node (node (lf 1677910025) (lf 954862082686615576) (lf 1677910025) (lf 1677910025)) (node (lf 12148162708) (lf 7822284277342989189172) (lf 12148162708) (lf 12148162708)) (node (lf 15101272277) (lf 8560009900915381501960) (lf 15101272277) (lf 15101272277)) (node (lf 3342663) (lf 7305658340891777351716) (lf 3342663) (lf 3342663))) (node (node (lf 106113677893777) (lf 131948912361496) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953452704) (lf 1144016568389795898) (lf 12953452704) (lf 12953452704)) (node (lf 108203214782563847118798886) (lf 6124985642184786214924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3383707) (lf 7969885249331675054128) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869319544422404) (lf 98965375467572) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046766601) (lf 7084360464600666636328) (lf 7046766601) (lf 7046766601)) (node (lf 15772246211) (lf 8265096220299510841420) (lf 15772246211) (lf 15772246211)) (node (lf 16175145137) (lf 8781505944386189901844) (lf 16175145137) (lf 16175145137))) (node (node (lf 11879456905) (lf 1144042957541720170) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 8264952087519248678956) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 5534653800828964536328) (lf 14430134419) (lf 14430134419)) (node (lf 3277089) (lf 7969930271034297679894) (lf 3277089) (lf 3277089))) (node (node (lf 12550643867) (lf 1053944574500093976) (lf 12550643867) (lf 12550643867)) (node (lf 4362510361) (lf 1144013269854912564) (lf 4362510361) (lf 4362510361)) (node (lf 1843359) (lf 7305658325498614562824) (lf 1843359) (lf 1843359)) (node (lf 3408215) (lf 7674728330355460833316) (lf 3408215) (lf 3408215))) (node (node (lf 12013838499) (lf 7084360458003596869660) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 1144016568390041658) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145189) (lf 7231799293808627335180) (lf 16175145189) (lf 16175145189)) (node (lf 9060286488) (lf 8781587032269226901566) (lf 9060286488) (lf 9060286488))))) (node (node (node (node (lf 1597573) (lf 85770967253020) (lf 8560262142076933308496) (lf 1597573)) (node (lf 125906229436579) (lf 8412580074508629049372) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 9371909865326282195008) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 7453223273088327909388) (lf 1925349) (lf 1925349))) (node (node (lf 80999653353768227677749252) (lf 123154362794056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8412580081105698816040) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 963886875335639124) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 7305631311597431685142) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 864783491727163416) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 8265096202707324796972) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419557713788998) (lf 7231790284410349322248) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3244337) (lf 8560036935707285307424) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 131948912115736) (lf 2214846491) (lf 2214846491)) (node (lf 8523358271) (lf 8855401024664405458996) (lf 8523358271) (lf 8523358271)) (node (lf 123709555343520) (lf 7453340364479616499720) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457383) (lf 8560145025396877279270) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 963862688294420520) (lf 4630585349) (lf 4630585349)) (node (lf 6912598055) (lf 8412634117704157593628) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852103) (lf 1008918473160097864) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 8560181039900245147660) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 1053958870366240852) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 8412634124301227360296) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 8855491114249139077204) (lf 1712209) (lf 1712209)) (node (lf 140204310388927) (lf 7674593214670058078230) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5838675991) (lf 954857684640038936) (lf 5838675991) (lf 5838675991)) (node (lf 12550840499) (lf 7084387492795500675124) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603593) (lf 8559964864919107715080) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522881) (lf 7674728328156437577760) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 117654589980696) (lf 1318945) (lf 1318945)) (node (lf 1144019321196232862) (lf 9372026952319524274228) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1603338648727093284) (lf 7674755336560062316552) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3482023) (lf 7305793452179133595690) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 94564845453323) (lf 188423) (lf 188423)) (node (lf 2751782921) (lf 9371954881531346681884) (lf 2751782921) (lf 2751782921)) (node (lf 99135754527527676485877828) (lf 1026943867054456904) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856716849) (lf 7305604288900155785236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 1053967666190827620) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 9371954888128416448552) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 8855491120846208843872) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3162383) (lf 8781505945485701529622) (lf 3162383) (lf 3162383))) (node (node (lf 2214797333) (lf 98962892029976) (lf 2214797333) (lf 2214797333)) (node (lf 417815) (lf 864790091347263540) (lf 417815) (lf 417815)) (node (lf 1663131) (lf 6493992579054663139336) (lf 1663131) (lf 1663131)) (node (lf 3490121) (lf 8781397866791225835556) (lf 3490121) (lf 3490121))) (node (node (lf 864779649745649808) (lf 1144046255204073496) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033746499) (lf 8412670162993851039802) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 7231790286609372577804) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506559) (lf 7674728344649111994430) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79174032212100) (lf 954865384912748602) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318121824393) (lf 7896017203845363302440) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436448843) (lf 8855392030659290234956) (lf 5436448843) (lf 5436448843)) (node (lf 974947) (lf 8560172037099036901396) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 774704900767711256) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 837764093523214380) (lf 1450033) (lf 1450033)) (node (lf 5704933445) (lf 6124949611188743929864) (lf 5704933445) (lf 5704933445)) (node (lf 3162407) (lf 8781623039076013375510) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236565) (lf 918839882200645656) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8412634130898297126964) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114603727) (lf 8560036922513145774088) (lf 17114603727) (lf 17114603727)) (node (lf 3178845) (lf 8560181053094384680996) (lf 3178845) (lf 3178845))) (node (node (lf 15235080355) (lf 7896017197248293535772) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 1008911876090298432) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925227) (lf 8781325796003048243212) (lf 1925227) (lf 1925227)) (node (lf 116557292929048) (lf 7674737355146901635140) (lf 116557292929048) (lf 116557292929048)))))) (node (node (node (node (node (lf 286725) (lf 125353654517784) (lf 8560226106682844512324) (lf 286725)) (node (lf 55528894275619) (lf 8855247889082935050268) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 7822338327135587500096) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630361895557480490) (lf 7231817308207136849932) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1138699) (lf 963875882433953856) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 8855247895680004816936) (lf 128104447385737) (lf 128104447385737)) (node (lf 12248998395249496195084) (lf 8634085144969901506636) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023651) (lf 7674755343157132083220) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 954848888546885656) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 8265006130714777223212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530389) (lf 7305541231908302716936) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326247) (lf 7010483408616565243930) (lf 3326247) (lf 3326247))) (node (node (lf 2214830093) (lf 105559961894936) (lf 2214830093) (lf 2214830093)) (node (lf 105015911276699) (lf 7896161325630509187124) (lf 105015911276699) (lf 105015911276699)) (node (lf 2089119) (lf 7305676339897124077576) (lf 2089119) (lf 2089119)) (node (lf 3490145) (lf 8781415882289246978086) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 1008892087766876188) (lf 1204363) (lf 1204363)) (node (lf 125905424130181) (lf 918820090991411228) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768226848774) (lf 9371954901322555981888) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974445) (lf 8560054939110678544396) (lf 1974445) (lf 1974445))) (node (node (lf 6346382602072256233604) (lf 128651921014856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 954855485617012776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731143) (lf 1008922871609426004) (lf 7449731143) (lf 7449731143)) (node (lf 17114783959) (lf 8781370837496880168982) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136283283) (lf 1008898681950502936) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607889) (lf 9371900847131911159852) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384967) (lf 5682272789415183171592) (lf 14564384967) (lf 14564384967)) (node (lf 3424565) (lf 7305703374689027883040) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 1026932871938015256) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405471) (lf 8855446060660679245876) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 7305793433487435923464) (lf 15369789635) (lf 15369789635)) (node (lf 3441003) (lf 7674737338654227218470) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 92365822165003) (lf 9463472261) (lf 9463472261)) (node (lf 92370185240710) (lf 8412670146501176623132) (lf 92370185240710) (lf 92370185240710)) (node (lf 57729259986953) (lf 1144026463994478664) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735759) (lf 7010438369321756573716) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302663) (lf 1026938371845161046) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8412670153098246389800) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 8855464093750886432854) (lf 62128917192777) (lf 62128917192777)) (node (lf 3318163) (lf 7305676347593705472022) (lf 3318163) (lf 3318163))) (node (node (lf 117658348609670) (lf 1053936877918584856) (lf 117658348609670) (lf 117658348609670)) (node (lf 837768498751226002) (lf 8264979113515059462196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287332425) (lf 6272613635771236352008) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293509) (lf 8781541979780278698016) (lf 3293509) (lf 3293509))) (node (node (lf 87045020344130017658339344) (lf 1053965465221333016) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362477601) (lf 8412580091001303466042) (lf 4362477601) (lf 4362477601)) (node (lf 15369543845) (lf 8560262102494514708488) (lf 15369543845) (lf 15369543845)) (node (lf 3539315) (lf 7969849220534656024624) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1368199) (lf 98965106786356) (lf 1368199) (lf 1368199)) (node (lf 57727649128485) (lf 6641602578033813061672) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 128649974825032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577312605488242360368) (lf 7305631310497920057364) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5436088337) (lf 131950455947366) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 1144006672785391656) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 1144039658134224996) (lf 5839151123) (lf 5839151123)) (node (lf 3227927) (lf 8560172038198548529174) (lf 3227927) (lf 3227927))) (node (node (lf 5972959257) (lf 102259413696536) (lf 5972959257) (lf 5972959257)) (node (lf 4228177943) (lf 954862082686779444) (lf 4228177943) (lf 4228177943)) (node (lf 696397) (lf 7969732104954111623176) (lf 696397) (lf 696397)) (node (lf 3375437) (lf 8560081973902582349860) (lf 3375437) (lf 3375437))) (node (node (lf 1008911880453062800) (lf 8264898035527627112476) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624729795) (lf 8412724206189379584058) (lf 13624729795) (lf 13624729795)) (node (lf 57731273269289) (lf 8559955859918876213260) (lf 57731273269289) (lf 57731273269289)) (node (lf 92368036757528) (lf 7969885257028256448574) (lf 92368036757528) (lf 92368036757528))))) (node (node (node (node (lf 548883) (lf 131950724382744) (lf 8781560015069509140550) (lf 548883)) (node (lf 55528894341157) (lf 7822257242551085383708) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 8265096213702441074752) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442795) (lf 6125039685380314759180) (lf 15772442795) (lf 15772442795))) (node (node (lf 614411) (lf 1053947874981527616) (lf 614411) (lf 614411)) (node (lf 1044928033423917192) (lf 7822257249148155150376) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980293) (lf 8634103159368411021388) (lf 13758980293) (lf 13758980293)) (node (lf 1859763) (lf 5903651740395191353366) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 85768752300056) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 1008900880974020652) (lf 106114751783085) (lf 106114751783085)) (node (lf 118761551708308) (lf 5534689829625983565832) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309867) (lf 8560036932408750424090) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 112155286896664) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155389082) (lf 8634031088580233429044) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843297) (lf 7305703361494888349704) (lf 1843297) (lf 1843297)) (node (lf 3424613) (lf 8560081975002093977638) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 1144000076588236828) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 1026906483658915868) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117661100425350) (lf 9371972915721065496640) (lf 117661100425350) (lf 117661100425350)) (node (lf 1080992568731861164) (lf 7674701295563557027852) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 253969) (lf 139647037456456) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 92365822427176) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 1026937270118940756) (lf 16040730831) (lf 16040730831)) (node (lf 16510681304) (lf 7010501420816051503126) (lf 16510681304) (lf 16510681304))) (node (node (lf 117110136283269) (lf 1080956277062172696) (lf 117110136283269) (lf 117110136283269)) (node (lf 8855301943827497320592) (lf 1008900881376870444) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441649815) (lf 6493929528659879837704) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277113) (lf 7305766425083811184672) (lf 3277113) (lf 3277113))) (node (node (lf 1319071) (lf 1008922871206674456) (lf 1319071) (lf 1319071)) (node (lf 140200551866543) (lf 8855464075059188760628) (lf 140200551866543) (lf 140200551866543)) (node (lf 1053967672365564066) (lf 8560172030501967134728) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3285391) (lf 8781623047872106397734) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 1080956277062172683) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 9371900838335818137628) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 116555078336584) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080995317913600174) (lf 7969669061156398088212) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695903) (lf 1144031962157006934) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 9371900844932887904296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298487312) (lf 1026943867188707424) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227913) (lf 8560081966206000955414) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768329) (lf 864790088797028376) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 9371783757939645825076) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 7305631303900850290696) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227975) (lf 6272640672762163413028) (lf 3227975) (lf 3227975))) (node (node (lf 106113677910173) (lf 1053967664244621336) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953567408) (lf 1026922976333332538) (lf 12953567408) (lf 12953567408)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903)) (node (lf 3219847) (lf 7674728336952530599984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 963869285632622644) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670217) (lf 7822194198753371848744) (lf 3288670217) (lf 3288670217)) (node (lf 13758980291) (lf 1144042956669141064) (lf 13758980291) (lf 13758980291)) (node (lf 132507192074417) (lf 7231916391796985692180) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456909) (lf 139646433280011) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 810742495758942252) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1080992560946430054) (lf 14295916691) (lf 14295916691)) (node (lf 3178785) (lf 8560181045397803286550) (lf 3178785) (lf 3178785))) (node (node (lf 87421711769747) (lf 1008908577555300376) (lf 87421711769747) (lf 87421711769747)) (node (lf 532521) (lf 98962892193844) (lf 532521) (lf 532521)) (node (lf 1843415) (lf 6494001586253917896712) (lf 1843415) (lf 1843415)) (node (lf 3342673) (lf 7969849213937586257956) (lf 3342673) (lf 3342673))) (node (node (lf 2886000675) (lf 7822194192156302082076) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 8855464078357723643962) (lf 15235375299) (lf 15235375299)) (node (lf 108807456308923179341512744) (lf 6051207673089068548108) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 98965375057944) (lf 8781560010671462629438) (lf 98965375057944) (lf 98965375057944))))) (node (node (node (node (lf 1138821) (lf 810733703893778460) (lf 8560262136579375169606) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 7822284264148849655836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276495052932) (lf 8855392024062220468288) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411765419) (lf 7305631306099873546252) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1663115) (lf 116557292929096) (lf 1663115) (lf 1663115)) (node (lf 58827831877675) (lf 7822284270745919422504) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758931085) (lf 9371999943915899535436) (lf 13758931085) (lf 13758931085)) (node (lf 8523800679) (lf 6272613643467817746454) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 774711497837576216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 8265060173910305767468) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 6272559592575707807752) (lf 1761367) (lf 1761367)) (node (lf 3522861) (lf 7231862355198526914592) (lf 3522861) (lf 3522861))) (node (node (lf 86321998758028) (lf 125351037042712) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592315) (lf 8412679166894570913844) (lf 4362592315) (lf 4362592315)) (node (lf 15101272225) (lf 8781442887394336833544) (lf 15101272225) (lf 15101272225)) (node (lf 3359079) (lf 7453340380972290916390) (lf 3359079) (lf 3359079)))) (node (node (node (lf 872488965) (lf 92368305455144) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855876) (lf 1144000075715379228) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 48933166964805) (lf 8855491103254022799424) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929871) (lf 7674728317161321299980) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187979) (lf 963886877818667092) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 7822338313941447966760) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 1053958868151615572) (lf 1695943) (lf 1695943)) (node (lf 1720444884563640382) (lf 7231871356900223533078) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087049461892) (lf 864785690750451736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 434227) (lf 1053936877919060012) (lf 434227) (lf 434227)) (node (lf 9076770979996205891734) (lf 7453160220494521352200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3473723) (lf 8560145022098342395936) (lf 3473723) (lf 3473723))) (node (node (lf 12819095703) (lf 1144030862041055256) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287689374) (lf 1144013269855158324) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1603338648727339044) (lf 7969885227341442498568) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408241) (lf 7969849217236121141290) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221666949) (lf 864785695515344940) (lf 13221666949) (lf 13221666949)) (node (lf 3288670247) (lf 1008892085283848220) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852041) (lf 1008923970718318664) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974385) (lf 6272586620770541846548) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 123152148201483) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 1008898682353614888) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 1053965465221382240) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195149) (lf 7674701301061115166742) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 963869282075574296) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517749035156) (lf 7896071253637961613364) (lf 99517749035156) (lf 99517749035156)) (node (lf 123159866687700) (lf 8781370829800298774536) (lf 123159866687700) (lf 123159866687700)) (node (lf 3408201) (lf 7453232293481722200100) (lf 3408201) (lf 3408201))) (node (node (lf 123705863938193) (lf 139646433280024) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 7822338323837052616762) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 6272559594774731063308) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408255) (lf 8560181059691454447664) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79791760605869320014209030) (lf 1053941277911760948) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318121824421) (lf 810740296735686696) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634004080183119200394) (lf 8412670172889455689804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16174948529) (lf 7305793440084505690132) (lf 16174948529) (lf 16174948529))) (node (node (lf 14026940553) (lf 1144046255808168048) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 8633886968994110799916) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 5682227753418909384712) (lf 1728707) (lf 1728707)) (node (lf 3227941) (lf 8560226081394077073430) (lf 3227941) (lf 3227941))) (node (node (lf 12550660251) (lf 1080966172666970136) (lf 12550660251) (lf 12550660251)) (node (lf 4362412057) (lf 7822338320538517733428) (lf 4362412057) (lf 4362412057)) (node (lf 15101255887) (lf 7453232278088559411208) (lf 15101255887) (lf 15101255887)) (node (lf 3424599) (lf 7969876235535350530084) (lf 3424599) (lf 3424599))) (node (node (lf 15235063971) (lf 810733699665920028) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 918839882200711232) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241449) (lf 7453160222693544607756) (lf 15638241449) (lf 15638241449)) (node (lf 4832034827) (lf 8560262132181328658494) (lf 4832034827) (lf 4832034827))))) (node (node (node (node (lf 1138823) (lf 85771235688476) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 864776897207730204) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 8412724209487914467392) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925325) (lf 8560027917512914272268) (lf 1925325) (lf 1925325))) (node (node (lf 81000833945388945089052676) (lf 125353386082376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 864783494277496872) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 8634040113371674230868) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 7453205264187376533526) (lf 974951) (lf 974951))) (node (node (lf 46732801155093) (lf 92363808899096) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 8412670155297269645356) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104419557713788950) (lf 7305577260705321746440) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3309873) (lf 6494019613846566944800) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 139646433034264) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956063) (lf 9371909858729212428340) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 7674701293364533772296) (lf 1859683) (lf 1859683)) (node (lf 3228009) (lf 8781505954281794551846) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1409392645) (lf 1008898684568207400) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 918820092736274460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 1026932871938015304) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076833871) (lf 5682272796012252938260) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695889) (lf 1080980467862077524) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 918826689806041128) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843434569) (lf 9371999948313946046548) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718399) (lf 7969741119849947774998) (lf 17114718399) (lf 17114718399))) (node (node (lf 84023517438318590189256710) (lf 963864884028997656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 837768491569725492) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603545) (lf 8781325793804024987656) (lf 48934106603545) (lf 48934106603545)) (node (lf 3547567) (lf 8560172043696106668064) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732825) (lf 1080981565829988376) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 864793387868880954) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 8560199052099731406856) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506545) (lf 7969876238833885413418) (lf 3506545) (lf 3506545)))) (node (node (node (lf 319495) (lf 94567328956460) (lf 319495) (lf 319495)) (node (lf 7046766631) (lf 1026906483793362972) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527523827993837576) (lf 123152148201544) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454063665) (lf 6051252713483388846100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731785) (lf 1080989263955099748) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 1026913080863129640) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 9371999954911015813216) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3211535) (lf 7305793441184017317910) (lf 3211535) (lf 3211535))) (node (node (lf 1677893641) (lf 1053941275965161496) (lf 1677893641) (lf 1677893641)) (node (lf 516135) (lf 8633941016587685855284) (lf 516135) (lf 516135)) (node (lf 14094516378) (lf 7010501413119470108680) (lf 14094516378) (lf 14094516378)) (node (lf 3162443) (lf 8560054952304818077732) (lf 3162443) (lf 3162443))) (node (node (lf 1008894837821505680) (lf 6641584557038233780252) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13356277955) (lf 954865382429720634) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 7305577262904345001996) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539327) (lf 7969876249829001691198) (lf 3539327) (lf 3539327)))) (node (node (node (lf 756683911430455428) (lf 1008908580441292858) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104984289447) (lf 8264952085320225423400) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921869) (lf 9371900864724097204300) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 8781532965983954173972) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 810733698323546136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605737) (lf 7822257251347178405932) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933397) (lf 6272523563778688778248) (lf 5704933397) (lf 5704933397)) (node (lf 3211559) (lf 8781695096670051434518) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236557) (lf 954868679756480536) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629418) (lf 918833286875807796) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1761487) (lf 8781397851398063046664) (lf 1761487) (lf 1761487)) (node (lf 3318163) (lf 7969930278730879074340) (lf 3318163) (lf 3318163))) (node (node (lf 12013887651) (lf 8264952078723155656732) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 1026926274868215872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 6051225687487578062860) (lf 61030076604459) (lf 61030076604459)) (node (lf 117656804573208) (lf 7969885260326791331908) (lf 117656804573208) (lf 117656804573208)))))) (node (node (node (node (node (lf 548869) (lf 9060532248) (lf 8560262135479863541828) (lf 548869)) (node (lf 29140078370853) (lf 9371756723147742019612) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182403) (lf 8265060184905422045248) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040943843) (lf 7305604284502109274124) (lf 16040943843) (lf 16040943843))) (node (node (lf 106507) (lf 1026926277217255488) (lf 106507) (lf 106507)) (node (lf 128104984289417) (lf 9371756729744811786280) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724082885) (lf 8855446073854818779212) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 7969930269934786052116) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 963856087935844376) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 864785693300752428) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 7453115184498247565320) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162411) (lf 7231844337501482516506) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397525) (lf 1053947873035026456) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 8265096207105371308084) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114521807) (lf 7674611221371986198536) (lf 17114521807) (lf 17114521807)) (node (lf 3514795) (lf 7305703377987562766374) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 1026906486276390940) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 954848888547246108) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151171) (lf 1026926275002662976) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876173) (lf 7674638245168773726220) (lf 1876173) (lf 1876173))) (node (node (lf 7526974222789667537028) (lf 128652189450312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695816810634) (lf 963862685005971496) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 8634085149367948017748) (lf 14027448523) (lf 14027448523)) (node (lf 16577798361) (lf 6125057705276382412822) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516339626117) (lf 1026913080728420376) (lf 99516339626117) (lf 99516339626117)) (node (lf 7084346957107568115856) (lf 963864885103083564) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16577667287) (lf 5903633718300100444168) (lf 16577667287) (lf 16577667287)) (node (lf 3473717) (lf 7453277327278972731424) (lf 3473717) (lf 3473717))) (node (node (lf 10805829787) (lf 112157031759896) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117051) (lf 9371954894725486215220) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789603) (lf 7453367386077380771848) (lf 15369789603) (lf 15369789603)) (node (lf 3457387) (lf 7969885243834116915238) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 92368305700904) (lf 10000343173) (lf 10000343173)) (node (lf 95668787273862) (lf 954848889755303964) (lf 95668787273862) (lf 95668787273862)) (node (lf 48933703852101) (lf 963886874261880904) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735727) (lf 7231799298206673846292) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433735) (lf 117656804704342) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 954855486825070632) (lf 11879686309) (lf 11879686309)) (node (lf 62128917192721) (lf 1053959967663243350) (lf 62128917192721) (lf 62128917192721)) (node (lf 3482023) (lf 8781415873493153955862) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768341) (lf 1080958476085461016) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 837768493582991412) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 6493974564656153624584) (lf 53332287332377) (lf 53332287332377)) (node (lf 3342661) (lf 8560226086891635212320) (lf 3342661) (lf 3342661))) (node (node (lf 87046200935750735069642768) (lf 1080987063388209176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1441187619047604256) (lf 864793389882146874) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1044961022799544484) (lf 8781623031379431981064) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3252619) (lf 8560145030894435418160) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 98960878764043) (lf 1630343) (lf 1630343)) (node (lf 2751766537) (lf 7084324435803647606824) (lf 2751766537) (lf 2751766537)) (node (lf 12175328513094792527882) (lf 131948912361544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792259289136) (lf 7969732111551181389844) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5436219409) (lf 131948912361483) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 8855491090059883266088) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 8855491123045232099428) (lf 14430150867) (lf 14430150867)) (node (lf 3277079) (lf 8781532967083465801750) (lf 3277079) (lf 3277079))) (node (node (lf 5972893705) (lf 918836583665713176) (lf 5972893705) (lf 5972893705)) (node (lf 532533) (lf 963869282075738164) (lf 532533) (lf 532533)) (node (lf 696349) (lf 8560027915313891016712) (lf 696349) (lf 696349)) (node (lf 3178833) (lf 7231979450987862016036) (lf 3178833) (lf 3178833))) (node (node (lf 1335331) (lf 756690506150641692) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1008908577958264890) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 8781316788803793485836) (lf 62129454227529) (lf 62129454227529)) (node (lf 92368305192984) (lf 8560181067388035842110) (lf 92368305192984) (lf 92368305192984))))) (node (node (node (node (lf 548899) (lf 139647037456408) (lf 7969930297422576746566) (lf 548899)) (node (lf 55528357404677) (lf 8264979100320919928860) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026937276964839618) (lf 8412670166292385923136) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772246187) (lf 6272613637970259607564) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155211) (lf 1080969472745799744) (lf 1155211) (lf 1155211)) (node (lf 1044931881915957384) (lf 8264979106917989695528) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13758980237) (lf 1053954470105104460) (lf 13758980237) (lf 13758980237)) (node (lf 1728691) (lf 6125012669280108625942) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1053928081825431576) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 94564845682732) (lf 132503030849709) (lf 132503030849709)) (node (lf 972894631594852500) (lf 5682263782215928414216) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326251) (lf 7969849208440028119066) (lf 3326251) (lf 3326251))) (node (node (lf 720662262378037388) (lf 116553870278680) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816283967642) (lf 8855392017465150701620) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287299617) (lf 7674638242969750470664) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457381) (lf 8781442903887011250214) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 810740300963545128) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 85768752660508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117661570228358) (lf 1053947873035337792) (lf 117661570228358) (lf 117661570228358)) (node (lf 1957999) (lf 7969849200743446724620) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 963882479772155980) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 1053934678895558696) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 8634103163766457532500) (lf 13893198023) (lf 13893198023)) (node (lf 1900760) (lf 8560027923010472411158) (lf 1900760) (lf 1900760))) (node (node (lf 810733704834072708) (lf 1144006672784883736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855301943827497287824) (lf 8634085127377715462188) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430134471) (lf 7010438362724686807048) (lf 14430134471) (lf 14430134471)) (node (lf 3359035) (lf 7453340377673756033056) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 1026937269984591896) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866527) (lf 9371972909123995729972) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 8781532959386884407304) (lf 1876069) (lf 1876069)) (node (lf 3309935) (lf 8781695105466144456742) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074117765) (lf 1080956278874701864) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 963856089010061340) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 1053958868151468104) (lf 48933166948361) (lf 48933166948361)) (node (lf 9372026984762365821102) (lf 8781325800401094754324) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695919) (lf 1144031962425442390) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 8412679160297501147176) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 8634103170363527299168) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260681) (lf 7231979443291280621590) (lf 3260681) (lf 3260681))) (node (node (lf 2214797335) (lf 98960878764056) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 864790089333997620) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384981) (lf 7674566185375712411656) (lf 14564384981) (lf 14564384981)) (node (lf 3260743) (lf 6494001601647080685604) (lf 3260743) (lf 3260743))) (node (node (lf 123705863954589) (lf 1080989262411497496) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953567392) (lf 102261427077178) (lf 12953567392) (lf 12953567392)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231)) (node (lf 3416479) (lf 7969876242132420296752) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760533807327459983364) (lf 98965107032116) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046832169) (lf 8264916056523206393896) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 1144046255204073544) (lf 13893198019) (lf 13893198019)) (node (lf 132507191877809) (lf 7969786154746709934100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 1080992562758418538) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 7822230229749414133804) (lf 12819226795) (lf 12819226795)) (node (lf 1761491) (lf 1144046255204073574) (lf 1761491) (lf 1761491)) (node (lf 3211553) (lf 8781541974282720559126) (lf 3211553) (lf 3211553))) (node (node (lf 10671595675) (lf 1026922976333217816) (lf 10671595675) (lf 10671595675)) (node (lf 532505) (lf 1053941275965325364) (lf 532505) (lf 532505)) (node (lf 1843407) (lf 7010510420318724866056) (lf 1843407) (lf 1843407)) (node (lf 3391829) (lf 8781505953182282924068) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 8264916049926136627228) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 9371972912422530613306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282128667113555558440) (lf 6272568601973985820684) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 105562176487448) (lf 7969930293024530235454) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 1204357) (lf 837755301926486044) (lf 8781623065464292442182) (lf 1204357)) (node (lf 99517145063587) (lf 7896071240443822080028) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670172895966150788) (lf 9371900858127027437632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071985919098699946) (lf 7674566187574735667212) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155085) (lf 117656804573256) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 7896071247040891846696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 8265105231896812109908) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800663) (lf 7010483406417541988374) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 810740295393411096) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 918828888829296684) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106587159) (lf 6493920521460625080328) (lf 48934106587159) (lf 48934106587159)) (node (lf 3178801) (lf 8781388857392947822624) (lf 3178801) (lf 3178801))) (node (node (lf 87971467526284) (lf 6845693976) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738356244511) (lf 963869283149594676) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101206689) (lf 7231979435594699227144) (lf 15101206689) (lf 15101206689)) (node (lf 3408231) (lf 7674701309857208188966) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409359877) (lf 918826692020633640) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 9371999937318829768768) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574823) (lf 7969876222341210996748) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187975) (lf 1008922873824018516) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458404) (lf 7896125290236420390952) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 1080980466318491732) (lf 16040714439) (lf 16040714439)) (node (lf 210015244697662) (lf 7305658333195195957270) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 7822230220957683957892) (lf 94562832187416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959857203) (lf 1080958476085936172) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 7674521149379438624776) (lf 1777753) (lf 1777753)) (node (lf 3522875) (lf 8781505950983259668512) (lf 3522875) (lf 3522875))) (node (node (lf 1302679) (lf 1008923970718318616) (lf 1302679) (lf 1302679)) (node (lf 9371810785588751483038) (lf 8855491096656953032756) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134550210374361710628) (lf 8560181037701221892104) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3441009) (lf 8560145027595900534826) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221798021) (lf 954857688331354156) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 8634085118581622439964) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 1026938369496236104) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913489) (lf 7010456383720266088468) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731789) (lf 125353386098788) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 8634085125178692206632) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 1080987063388258400) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3244301) (lf 7969849206241004863510) (lf 3244301) (lf 3244301))) (node (node (lf 5972893719) (lf 1008905279020367896) (lf 5972893719) (lf 5972893719)) (node (lf 12148048020) (lf 8265006135112823734324) (lf 12148048020) (lf 12148048020)) (node (lf 1728715) (lf 6125057697579801018376) (lf 1728715) (lf 1728715)) (node (lf 3424585) (lf 7674593222366639472676) (lf 3424585) (lf 3424585))) (node (node (lf 123708011454621) (lf 1080992560946429976) (lf 123708011454621) (lf 123708011454621)) (node (lf 4765294659) (lf 8265060181606887161914) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118569510) (lf 6493920523659648335884) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3441023) (lf 7305793463174249873470) (lf 3441023) (lf 3441023)))) (node (node (node (lf 92918464454789) (lf 1053941278180196404) (lf 92918464454789) (lf 92918464454789)) (node (lf 92919941079177) (lf 7527082322370501181480) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 954875278034370636) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 7674728321559367811092) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879587985) (lf 1144046256076603504) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 8855247897879028072492) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 5903588682303826657288) (lf 1728659) (lf 1728659)) (node (lf 3309861) (lf 8781587010278994346006) (lf 3309861) (lf 3309861))) (node (node (lf 6862900449933387776138) (lf 1144016568389681176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1405158271601672216) (lf 7896125296833490157620) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 17114603735) (lf 7674593206973476683784) (lf 17114603735) (lf 17114603735)) (node (lf 3473751) (lf 7674737337554715590692) (lf 3473751) (lf 3473751))) (node (node (lf 11476983971) (lf 7527082315773431414812) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 954868679756546112) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175145129) (lf 7674521151578461880332) (lf 16175145129) (lf 16175145129)) (node (lf 9328721944) (lf 8781623061066245931070) (lf 9328721944) (lf 9328721944))))) (node (node (node (node (lf 1204359) (lf 954848891969896476) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 8633941003393546321948) (lf 95119098552453) (lf 95119098552453)) (node (lf 56630687883331) (lf 1008911876493148224) (lf 56630687883331) (lf 56630687883331)) (node (lf 1925293) (lf 7231871351402665394188) (lf 1925293) (lf 1925293))) (node (node (lf 81000834017446539126980612) (lf 9060532296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 8855301938875533361192) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 8855401042256591503444) (lf 7449747535) (lf 7449747535)) (node (lf 974935) (lf 7674566193072293806102) (lf 974935) (lf 974935))) (node (node (lf 46732801187861) (lf 918826688060915736) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 954857685848326188) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511405016791359471638) (lf 7674512142180183867400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326257) (lf 7010528447911373914144) (lf 3326257) (lf 3326257))) (node (node (lf 4228128799) (lf 954875276826345496) (lf 4228128799) (lf 4228128799)) (node (lf 8523341883) (lf 8412724202890844700724) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 7969849198544423469064) (lf 6913040483) (lf 6913040483)) (node (lf 3309929) (lf 7305793449980110340134) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483134469) (lf 1026913083077722152) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196643) (lf 8855355975473992138780) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535120453641) (lf 112157031759944) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 5903633724897170210836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302667) (lf 1144030862913814612) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 8855355982071061905448) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 9372026969911710318676) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204243271870) (lf 8560036930209727168534) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 86871553228934) (lf 1008900880973791256) (lf 86871553228934) (lf 86871553228934)) (node (lf 12148170899) (lf 7527109350565335220276) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 5903651732698609958920) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178821) (lf 8781532972581023940640) (lf 3178821) (lf 3178821))) (node (node (lf 53328528777241) (lf 1144031961552699416) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592305) (lf 7822284280641524072506) (lf 4362592305) (lf 4362592305)) (node (lf 15638241477) (lf 7969930263337716285448) (lf 15638241477) (lf 15638241477)) (node (lf 3359091) (lf 7969885246033140170794) (lf 3359091) (lf 3359091)))) (node (node (node (lf 581639) (lf 1053936880133685292) (lf 581639) (lf 581639)) (node (lf 57727112241161) (lf 8634103132980131954716) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 1053965465221333064) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1657386792662138960) (lf 6272613642368306118676) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3288473609) (lf 1080989264223535204) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 9371972902526925963304) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898653840) (lf 9372026976508780085344) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3244303) (lf 7453367393773962166294) (lf 3244303) (lf 3244303))) (node (node (lf 5972893717) (lf 1080962874132037656) (lf 5972893717) (lf 5972893717)) (node (lf 516119) (lf 8855301945472603127860) (lf 516119) (lf 516119)) (node (lf 794709) (lf 7231862342004387381256) (lf 794709) (lf 794709)) (node (lf 3195211) (lf 7305703376888051138596) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453079196) (lf 7084306414808068325404) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13624713411) (lf 8855392020763685584954) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 7453151215494289850380) (lf 57731273498665) (lf 57731273498665)) (node (lf 9060532235) (lf 8560172060188781084734) (lf 9060532235) (lf 9060532235)))) (node (node (node (lf 92368171745412) (lf 105562176553024) (lf 92368171745412) (lf 92368171745412)) (node (lf 128104447402121) (lf 8412526037910170271784) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 8265105227498765598796) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 7674737328758622568468) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 837755296490422296) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 8264979109117012951084) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704818709) (lf 6493884492663606050824) (lf 5704818709) (lf 5704818709)) (node (lf 3227943) (lf 6051252716781923729434) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 963875879145439256) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 8633995059783214399540) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 2089175) (lf 6494019600652427411464) (lf 2089175) (lf 2089175)) (node (lf 3375457) (lf 7010528451209908797478) (lf 3375457) (lf 3375457))) (node (node (lf 15235113123) (lf 8412526031313100505116) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 105559961960512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098570) (lf 6125012663782550487052) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 117657073008664) (lf 8560181070686570725444) (lf 117657073008664) (lf 117657073008664)))))) (node (node (node (node (node (lf 286731) (lf 9328967704) (lf 8781623064364780814404) (lf 286731)) (node (lf 55528357437477) (lf 7084387479601361141788) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377247941) (lf 8855355995265201438784) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943787) (lf 7453178237092054122508) (lf 16040943787) (lf 16040943787))) (node (node (lf 221195) (lf 105562176798784) (lf 221195) (lf 221195)) (node (lf 792726454291169416) (lf 7084387486198430908456) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027432139) (lf 9371954907919625748556) (lf 14027432139) (lf 14027432139)) (node (lf 2023603) (lf 8560226080294565445652) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1008892084880637976) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491159056) (lf 8633941012189639344172) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307415701) (lf 7674476113383164837896) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195179) (lf 7305631313796454940698) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397517) (lf 1080969471201902616) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454634) (lf 8412670159695316156468) (lf 104466155454634) (lf 104466155454634)) (node (lf 17114521759) (lf 8560054936911655288840) (lf 17114521759) (lf 17114521759)) (node (lf 3375461) (lf 7674638259462424887334) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597579) (lf 85768752300043) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 963856087936204828) (lf 125906229436549) (lf 125906229436549)) (node (lf 963883583311200390) (lf 8634103152771341254720) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876141) (lf 8560081960708442816524) (lf 1876141) (lf 1876141))) (node (node (lf 7527046280383705464964) (lf 131950455947336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 1008898681950765096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 8855446078252865290324) (lf 14027448519) (lf 14027448519)) (node (lf 2015464) (lf 6272631657866327261206) (lf 2015464) (lf 2015464))) (node (node (lf 117108525670533) (lf 92365822165016) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855301943827497320616) (lf 9371909854331165917228) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14564384919) (lf 6124994647185017716744) (lf 14564384919) (lf 14564384919)) (node (lf 3522869) (lf 7969786161343779700768) (lf 3522869) (lf 3522869))) (node (node (lf 10805829783) (lf 1080976068271767576) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117039) (lf 1026919677932896308) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772442819) (lf 7674728314962298044424) (lf 15772442819) (lf 15772442819)) (node (lf 3539307) (lf 8560199068592405823526) (lf 3539307) (lf 3539307)))) (node (node (node (lf 11074084997) (lf 1080956277062172679) (lf 11074084997) (lf 11074084997)) (node (lf 95668720124038) (lf 8634031075386093895708) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729796874309) (lf 1008922871206674504) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144046262788374734) (lf 7305586274501646270484) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1695879) (lf 1053959969877868630) (lf 1695879) (lf 1695879)) (node (lf 11879686285) (lf 8634031081983163662376) (lf 11879686285) (lf 11879686285)) (node (lf 101553310987325458780586000) (lf 1080981565830119510) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178761) (lf 7010555464011580047382) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1144008871808172056) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187605) (lf 8633913994989921583156) (lf 3557187605) (lf 3557187605)) (node (lf 48933972287513) (lf 7010483398720960593928) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162439) (lf 8560262115688654241824) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919787536) (lf 1144037459110920216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691323553) (lf 954865381221662778) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 8781695088973470040072) (lf 61029942616135) (lf 61029942616135)) (node (lf 3449251) (lf 8781505959779352690736) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 954862086109429812) (lf 1122313) (lf 1122313)) (node (lf 7046766629) (lf 774711499716657192) (lf 7046766629) (lf 7046766629)) (node (lf 113813212455107) (lf 139646433280072) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175194289) (lf 8781388850795878055956) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731940489) (lf 131950724382822) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 9371999924124690235432) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 9371999957110039068772) (lf 1745107) (lf 1745107)) (node (lf 3244315) (lf 7674737329858134196246) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 954865381221548056) (lf 1269787) (lf 1269787)) (node (lf 434217) (lf 1008905279020531764) (lf 434217) (lf 434217)) (node (lf 630813) (lf 8781388844198808289288) (lf 630813) (lf 630813)) (node (lf 3211601) (lf 7305766427282834440228) (lf 3211601) (lf 3211601))) (node (node (lf 2617548835) (lf 9371702679952213475356) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 8855446063959214129210) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227497) (lf 5682272791614206427148) (lf 62129454227497) (lf 62129454227497)) (node (lf 94567060045848) (lf 8781541996272953114686) (lf 94567060045848) (lf 94567060045848))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647305891864) (lf 8560226107782356140102) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 9371783744745506291740) (lf 55528894275589) (lf 55528894275589)) (node (lf 954875284410613892) (lf 954868680964603968) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411962059) (lf 7010483400919983849484) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269899) (lf 112159246352456) (lf 1269899) (lf 1269899)) (node (lf 1044931881915941000) (lf 9371783751342576058408) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027432133) (lf 1080976068271980620) (lf 14027432133) (lf 14027432133)) (node (lf 135255098540210) (lf 7969687076654419230742) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161207443) (lf 1080949679992307736) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783081) (lf 1144008871808401452) (lf 106114751783081) (lf 106114751783081)) (node (lf 117112082825364) (lf 5903624711100845686792) (lf 117112082825364) (lf 117112082825364)) (node (lf 3375405) (lf 6125057710773940551712) (lf 3375405) (lf 3375405))) (node (node (lf 87971467575444) (lf 117653516124184) (lf 87971467575444) (lf 87971467575444)) (node (lf 855786745484361882) (lf 9371900851529957670964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401054597152) (lf 7969786148149640167432) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506533) (lf 7231979452087373643814) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7158066364012550996100) (lf 864783496492089384) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1053928081825792028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963883583311200390) (lf 1080969471202213952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856929895) (lf 8560145011103226118156) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 112157031759883) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 1080956277062434856) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 8855464092651374805076) (lf 1695947) (lf 1695947)) (node (lf 2089087) (lf 8781388851895389683734) (lf 2089087) (lf 2089087))) (node (node (lf 954848892909928580) (lf 810742494416699416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855301943827363070096) (lf 8855446056262632734764) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16577650887) (lf 7231799291609604079624) (lf 16577650887) (lf 16577650887)) (node (lf 3391803) (lf 7674701306558673305632) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 116555078336536) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299262110) (lf 1053941275965571124) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139018789) (lf 7453376393276635529224) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342703) (lf 8560081977201117233194) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221601413) (lf 1144006673658003496) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 8855401011470265925660) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1080980466318344264) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144046262788145326) (lf 6051225691885624573972) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7600842271574581133446) (lf 1026943869403299936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 963862686079828008) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 8855464099248444571744) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293449) (lf 7305766419586253045782) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233367) (lf 918833285130780696) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148162724) (lf 7527136372163099492404) (lf 12148162724) (lf 12148162724)) (node (lf 15101272279) (lf 7969714090555602108424) (lf 15101272279) (lf 15101272279)) (node (lf 3293511) (lf 7010510435711887654948) (lf 3293511) (lf 3293511))) (node (node (lf 123708011454623) (lf 1144039658134208536) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624206496) (lf 1080966172667084858) (lf 106115624206496) (lf 106115624206496)) (node (lf 108203214782563847118798918) (lf 6051198665889813790732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359103) (lf 7674737344151785357360) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605864921497911300) (lf 98962892029963) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 774711501729923112) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 7896161338824648720460) (lf 15772278987) (lf 15772278987)) (node (lf 16175145169) (lf 7231979442191768993812) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805715081) (lf 1144042957273284714) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 7896017206044386557996) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 5460866824533992112136) (lf 14430134467) (lf 14430134467)) (node (lf 3244321) (lf 7674755344256643710998) (lf 3244321) (lf 3244321))) (node (node (lf 102814874558611) (lf 102261426962456) (lf 102814874558611) (lf 102814874558611)) (node (lf 335897) (lf 1080962874132201524) (lf 335897) (lf 335897)) (node (lf 2089185) (lf 7231871349203642138632) (lf 2089185) (lf 2089185)) (node (lf 3490133) (lf 7305793448880598712356) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 774704904660156444) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1080966172667330618) (lf 1613893) (lf 1613893)) (node (lf 13282160193960348811304) (lf 6493929530858903093260) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 4832034823) (lf 8560226103384309628990) (lf 4832034823) (lf 4832034823))))) (node (node (node (node (lf 1335429) (lf 864776899422322716) (lf 8781695123058330501190) (lf 1335429)) (node (lf 125905424130211) (lf 8265006121918684200988) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276964839556) (lf 8265105220901695832128) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1974507) (lf 8560009903114404757516) (lf 1974507) (lf 1974507))) (node (node (lf 42334217805837) (lf 117657073008712) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 8265006128515753967656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 8412679184486756958292) (lf 1695823) (lf 1695823)) (node (lf 1040503) (lf 7231844335302459260950) (lf 1040503) (lf 1040503))) (node (node (lf 29139004497941) (lf 837761893560287256) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390276241) (lf 7896161321232462676012) (lf 97318390276241) (lf 97318390276241)) (node (lf 48934106488855) (lf 7010429355525432049672) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211569) (lf 6272640670563140157472) (lf 3211569) (lf 3211569))) (node (node (lf 1302559) (lf 128649974579224) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 8634040095779488186420) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709622460577) (lf 7305766411889671651336) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424615) (lf 7969849215037097885734) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483101701) (lf 954855489039663144) (lf 2483101701) (lf 2483101701)) (node (lf 6912548903) (lf 8265060165114212745244) (lf 6912548903) (lf 6912548903)) (node (lf 40136939708425) (lf 954875276826345544) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897071) (lf 7674737324360576057356) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302673) (lf 116555078336523) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458380) (lf 8265060171711282511912) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1958095) (lf 1144030862041202772) (lf 1958095) (lf 1958095)) (node (lf 210015244632126) (lf 7453232285785140805654) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 954862087519248516) (lf 918828887084204056) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 483379) (lf 1144008871808647212) (lf 483379) (lf 483379)) (node (lf 53332287348821) (lf 7969669054559328321544) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935))) (node (node (lf 1564831) (lf 1026938369496236056) (lf 1564831) (lf 1564831)) (node (lf 1144019871287591070) (lf 9371999930721760002100) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1603336999258325028) (lf 8781541966586139164680) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457393) (lf 8781505956480817807402) (lf 3457393) (lf 3457393)))) (node (node (node (lf 73735) (lf 963864887586111532) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 8855446047466539712540) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 1144031961552699464) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913457) (lf 7231817312605183361044) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 125351171489803) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 8855446054063609479208) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1144037459110969440) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293453) (lf 8560145016600784257046) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 1026919677798285336) (lf 18143619751945) (lf 18143619751945)) (node (lf 516147) (lf 8412580087702768582708) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 6272631650169745866760) (lf 1728667) (lf 1728667)) (node (lf 3457353) (lf 8560036937906308562980) (lf 3457353) (lf 3457353))) (node (node (lf 123708011454609) (lf 1144042956669141016) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 8265096210403906191418) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841)) (node (lf 3473791) (lf 7453367415764194721854) (lf 3473791) (lf 3473791)))) (node (node (node (lf 756683911430455428) (lf 864793392096739386) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447402149) (lf 7822230227550390878248) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 8634031101774372962380) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085498367650955440) (lf 7969876226739257507860) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14027071633) (lf 756690501989793816) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 9371756731943835041836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 6051162634893771505672) (lf 1744981) (lf 1744981)) (node (lf 3326245) (lf 8560262110191096102934) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 105557948629016) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 8265060178308352278580) (lf 1531963) (lf 1531963)) (node (lf 15101255839) (lf 7969741112153366380552) (lf 15101255839) (lf 15101255839)) (node (lf 3490135) (lf 7969885242734605287460) (lf 3490135) (lf 3490135))) (node (node (lf 12013854883) (lf 7822230220953321111580) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715013) (lf 963875879145504832) (lf 55530236715013) (lf 55530236715013)) (node (lf 131957033566376) (lf 7969669056758351577100) (lf 131957033566376) (lf 131957033566376)) (node (lf 112159246352408) (lf 8781695118660283990078) (lf 112159246352408) (lf 112159246352408))))) (node (node (node (node (lf 1335431) (lf 954848892238331932) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 8855301932278463594524) (lf 99517145063557) (lf 99517145063557)) (node (lf 98530627489893313900199942) (lf 8634085138372831739968) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974501) (lf 7674593209172499939340) (lf 1974501) (lf 1974501))) (node (node (lf 112710479126669) (lf 6845693963) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167022243) (lf 9371810772940340330536) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 9371909876321398472788) (lf 5302214727) (lf 5302214727)) (node (lf 2089207) (lf 7969714098252183502870) (lf 2089207) (lf 2089207))) (node (node (lf 99516339626131) (lf 954855485616750616) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751733905) (lf 8634031084182186917932) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104419557713690646) (lf 7969660047360073564168) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3375413) (lf 7231889376796291186720) (lf 3375413) (lf 3375413))) (node (node (lf 2080595991) (lf 963882476215304216) (lf 2080595991) (lf 2080595991)) (node (lf 8523341855) (lf 1008905279423381556) (lf 8523341855) (lf 8523341855)) (node (lf 7181475939) (lf 8560145008904202862600) (lf 7181475939) (lf 7181475939)) (node (lf 3359083) (lf 7674728331454972461094) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 1026913083346157608) (lf 4630618117) (lf 4630618117)) (node (lf 783718705347707014) (lf 9371864809538799108124) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57730333745223) (lf 1053954470104891464) (lf 57730333745223) (lf 57730333745223)) (node (lf 110621361578709332567638062) (lf 6124994653782087483412) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433739) (lf 1008923973335646294) (lf 1433739) (lf 1433739)) (node (lf 11879686315) (lf 7896161319033439420456) (lf 11879686315) (lf 11879686315)) (node (lf 62127843418185) (lf 9371954913417183887446) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162371) (lf 6494019608349008805910) (lf 3162371) (lf 3162371))) (node (node (lf 963857191810515078) (lf 1026915279751708696) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824099) (lf 7822257255745224917044) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348761) (lf 7969687068957837836296) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195205) (lf 7674737335355692335136) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293661) (lf 1026943867054456856) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592289) (lf 7896071256936496496698) (lf 4362592289) (lf 4362592289)) (node (lf 15638241445) (lf 8560226073697495678984) (lf 15638241445) (lf 15638241445)) (node (lf 3391859) (lf 7231979457584931782704) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122439) (lf 1144008872681259052) (lf 1122439) (lf 1122439)) (node (lf 3288670245) (lf 9371972895929856196636) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1080987063388209224) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138928) (lf 7010483405318030360596) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5435957257) (lf 128651921014886) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 1053934678895804456) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1053967664244637796) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 7674728322658879438870) (lf 3260687) (lf 3260687))) (node (node (lf 2214797321) (lf 1144013269854748696) (lf 2214797321) (lf 2214797321)) (node (lf 319511) (lf 9371810779537410097204) (lf 319511) (lf 319511)) (node (lf 794701) (lf 7305649318299359805448) (lf 794701) (lf 794701)) (node (lf 3244363) (lf 7674638258362913259556) (lf 3244363) (lf 3244363))) (node (node (lf 8265006124671624773776) (lf 7527028272577902870556) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161584323) (lf 9371900854828492554298) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 7674512144379207122956) (lf 62129454243913) (lf 62129454243913)) (node (lf 85770966892568) (lf 8781532989073698357310) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 92368641532038) (lf 918839886160166976) (lf 92368641532038) (lf 92368641532038)) (node (lf 97318121808009) (lf 810740298748952616) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436448837) (lf 8412724216084984234060) (lf 5436448837) (lf 5436448837)) (node (lf 811059) (lf 7969885233938512265236) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 85766739034136) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 864785691287486508) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544182333624451366932) (lf 7010393326728413020168) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260711) (lf 6125039693076896153626) (lf 3260711) (lf 3260711))) (node (node (lf 1946378253) (lf 1008911876090232856) (lf 1946378253) (lf 1946378253)) (node (lf 1414162721943142426) (lf 8855355988668131672116) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1761439) (lf 7010528434717234380808) (lf 1761439) (lf 1761439)) (node (lf 3408225) (lf 7674611237864660615206) (lf 3408225) (lf 3408225))) (node (node (lf 8338730055520019054755) (lf 810733701679185948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943859833552900) (lf 1080969471201968192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1630363545429098538) (lf 6272586616372495335436) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 123154362794008) (lf 8781541999571487998020) (lf 123154362794008) (lf 123154362794008)))))))
set_option maxRecDepth 524288 in
private def p29727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1439446f38f8a1bca36cc7c90db1003e3e4800e8eb71f243d4473b8f921d6a39cc73b0e711cd639d87348e4f1cec39347138e761c4a3c1c7850f051dde3c287768edf1e143b747598f0a1d623cfc7b90f491e663dc87988eaf1ee43ab478d8f721e3235fc7d10d7d1e763e8879e8f271f443c947378e6e1eba3b5c7370ed51d1639b87448ef71dec3d647798ef61e7237ac77b0de91cae3d5872a8de31eac378473f8f961cfa340c7c30d011afe3de86808ad31de42b4400f8d7e003a0e1c0db00ae070a11fc063047d420e3509082a0cb024483250678122419a818c065206140de0799036a08703dc82140a9811a02a2053c08d014d11ce0498472848f018c123424380c6090a120c0630481091603182448553024415442a181220a82151c09105450a9604882a4854f0244153442980ca10a209ec0610279050e030814280ff017c03f40a5811a0292051c08d014505060308140827f018409f4175811e05d2215c065085510b6032842c884f0f8c213512181e640f288fc049209140860319020a233062c88c47058e0a0a5a0e1c1c300d544760d3909980c2426288dc5a7005d4466074808d014a18a405150b380c2069c09e4707a1661c1a88bc047209144560d5859303b510be032842ea2271624888c4ed0ab5443e07b84d89d6f0d6c1ae8eb6a21b023c0d89102a07f011c81f510b83da08b284ed09d053140ae048902aa213012481951078bbe1f3a36fc047206502c636f80b0a20b03e425380cea20703e425480ce940f0e64503407b850a01ea040c049050a0202880c659099143fe3a386c6a1fb173c87dc7bf0f2943e626690f78abe1322875c3d921d542ae3a4875d8f961d72574c09105c6033a18ec31d019d2b9607a81da827702c4855813a95c32b84572863915d143d603182e5019d43ce2c584cca1e318bc63550ef8932015c1ec843d08411b7605886dd0d9601ba876c057029604ea875c5fb08c91b6636c80b0a12302c436c87c90e2a0f0c18347cda12208ea3dfc7cd0f7e1a02874c057049e00dc03550e78d961c62872c3c1060d1b9e33a83288dc71b8c373470b8ef61c2a871c061036a149c09f47418f8a1d023a8c7370ea11b6e36d80b0838743240e150df80ae034c86f50e1816e0c9286fc09900da437636586d4852b0de414a50db81120a52397c7cd0e5d1b5e385877b0dad42e604680eb058642e211fc2e5047d436605b80c300ed1b8637080b0a0ab1ddc3c287d88edb1f343b647058e0a415418050d78d2a1ad286ac1af0771434e02180e7208d422e074908aa1a3011c03e50cf8956033a866c04500f94276058909d0e0d432e3e48704a0bb011c82e46fd8f8a1bf2864c6ef0d971f14365472d8fa21cb2863c0f70b2e0782862c0cb0771430e38390b306051b4e3e586d2a183423c18150bfa0521e1a84bc681212e1e1a85cc04d014542a63e5870693df07541e8470180b642e237cc0d705660c0a361c9ef13fe082c52d46c18df21c0436086c30d8e1d3c85450bd8dba02c2854d0a900dd1d2e3e2874aa1771c043bd874ea17307ac11d4bef85262fba4eac65913a2276431c89d4a16f0114824503d808e40f285ac6d321671f2c38b4077808a01da858c04501de0202857c093094a033a371c7c50dc542b64958631125942ae37187c50db91c6e361871aa1530014210508b811a062c84550a780b200dc06d814b211b01ac058908d0d8d1ba63d586e8a14b0f0c18050a38f921be2850c05f00ed427e07483d08e8f1f243a3509d8f961b6a375c6eb0389426e04482cf078603840e180b1211a1baa84cc1030279425e3e887bc8467024411950958d861c02849c7d30f431f343d050918e0202c436186e084670bb4152422b8456005c119508f81621c54846c7c90db1422e02580a2a11302dc843c0b90771421603182f103da08fa26ec4dd0d6501f602f807c8f6f1f5c32f86c58d8a1eda81ac04920690ece110834e87630ecc06483b0a107153435441f983ee07e43475077a0ee2ca2390c7cd0e41146634c841b0a3142060668588a0ff07cc017507b89ca153483d507d8d2e1ad283dc1290a1541e631a841b202141de2ae8b1a8f831f0434050758d3e1af2034c0690a8234da839c38907160cfc1515071a0da1a3a391c7c70e4541be1918313019d41b6014802b0b5541ae04f81d3032141a60e8809f0321419e17682a0a0cb0bac151506387f6003c39e87c90d7d1f3e35884dd8cba1f3c3e887b089ab135405d84dca0c30054015840e83e307c40f7838ca0bf0e241c6809103de0bb4151505d80be0a0c03e505ba0b636f421d8db2a0b741446df843f1b61416618190578df241563e48714a0a702ec06581daa0a3114421c8db48dcb1eac372504f86720d3a826c0c1018e00ba0f9c1f103e61a3a213c065095a109a03cc05f01ee01e2825c4b7019d132e24c84caa09303bc823c05f00f1078e081812e83bb078c05b81dca08b1a7c35450438b2a410625484daa07f017c078827f00f540f602f828300f540ee174864ea07301941ed8428a06f129c26d503580be03cc03d503380be03cc03c5031894e109a817c4ef09e21a341a7902d844e0864017502b85de0a923c4c7cd0f1140a63e887cea04f13a4275802ea04b0bfc3325023866e0e4c1bd502183ea0bac123501f8a7a12f480d501d85fe0ad280dc41b08b1) (ReplayFast.packedGroup 6 0x236446f88a30bb616e28e8c0552289473e23d84771bb145f68be841ea39b37840a98dc8a39703dc0748ddea38f17ec86151c588a6112477051c380a204ca86ec0b903c1026686e80988c7f17ec31f410181220bb406740ff81fe04046e54d339a7617ec699413b80b204ea8dfc055005d46ee05d80b90d761932383c2cf06021c1c86d51ab859e07a41568296a343128c2e38420a33f033405d919d8482465e00b90a0a32b19641835191835a463e085813e91d7148c472c4b308591f7625687dc91c306bc1c282ed075d235e1c2906691a70b1c197c0eb014d0c9e19780b9064d22de14986311f6d22be17383b890df21bc1e8489f8c6a222626187ce90df45342cc485986ba3aea421c59d0b65209e2e887a78f261e1a300c68706a104de0828174826304dc00a8130856f18c43594083856e209c2b285610105141617683b6856f463c47291a111d60214044850511ae189c300861910b21e9c3cf88e10e261f5c31882b7234223ac17c82ff05fa222442185f307961a9c1c886910d6514162828629115e46542b1808391a622dc2a880828a0b216444f81152322465c45791950ac6234c45b855109ce04a4284886f07de14128c8d18f11ca021404487a70e260adc8cf919505f222244f788d2a31f227c04280890c46187c8c8862110b2235c3d388af0e26158c15c91cb116d227e44f919511a5227e70c88b72386227a70cc55123791f761f184288107227c04191c50e2346fc28444838f161e8a041c483233a120c8e3889f238a014c1f781150fba020c203840111ae14144378123005e0cec388808501120ae43b1c201069d1c46387879d232d1416042808904160ae438887230f160d2c33f85b689070fbc8e3889f0116021445791bb0a0a159c4138129231e38648d58763090612fc30f88e4a3571e743004e1990b221bc029808b010a235c208820b005a0f74118855b031238628c7c08b010a189c311861d11ae239447084bf231e46ac24151cb841604a443744178c5210362068019082d472607680a6a38f227c8de91c5916e470e2b188af0c42186c8cb862511ca23843d188d70b3e1e2c2f283f50b61470635086a8a37f1a1435451bd89ce142a8ddc8b70ac622ba8dcc339071946de273850ea33f0214044919e8c034684475808b0112187c30c860111c946d619c8350a36708841aa51b189ca142a8d7c79d0e1d180647086310c0146b60ea83cca3571e743b151a986420f4239fc73f0ecd469e093850e863b16942d1802e861b0c3418e51a58c8a033a8d1c12906a546868ca856f11a5467e17f82b6a33b18a442c431b86360f428cdc339070d46660f782a2a32f186c31288e111ae463e0458089231d465604580850112157c2b0855d115e209c45b86290c36189442c88e111ae167c30187a70e260ae4100820b10de45e609483549f270c541e54eb7a2f23adc1af8f92a32712a426980cea323022c044861f0c2e235c470918f8b3e180a86ac2ed070a4352003c05b0e9e1d2c84a90bd000e08ea8c6c08b09421b628c5d069019e02340c850fba1f617428c4c04f0149077e07b81dea30f1b4c3a44e2581be034c06e8e24a30b0f6422191838842460687f806ea2ff00e406e826f089e01ba8bed0ff00d93f468be8fd1089a3f228bec43708823f328bdc2e90cda12ac32551799d6e3b428bbc1ad021605d28bac6550b8e18f2351c6a30d791b9e14086e6a2e7044419c8174810303c40405171820a06940c28174a2df08ac116833b06a11b5e16b81eb0dad430e15681e9218545b619480cd09b1446e2d4911aa2d716ac34751698a6204fa8b3c3e707ca1a3a84ec08905b20de484e516581e21f028b1c4a7085145862728508a2bf12d4214515d836a04f28adc0152141456600990a0a2af0ba43358328a2ab092485051538b3a16da2cac0cd09ad077e2ca81dea2a306dc1d7514f8746033a8a6c2e7036e440a89ec1b72279452e0978137020e0d3a8a4c0f1208d451e081813ea28b0f7c20950b3a166450e00a9046a28308ec0068420a27312dc89c513f87b610ba89ec2f5209544ee86481c4a2731aec894505b8562416a89bc33506f544d632985f6a267189420951318a6210ba897c3db0a4610ba896c02d082144ae0f9822ca0b30b442e4865720b208ea375c6d90dd544a617a864ea24f00a41185125823e0854017512383e608c288cc6cb00dd44161ea8420a1db06cc84c50eb896a033a861c2cf21860a5a872c6bb05ea0eda86fc029021a0d4411850bb8b82104a853c37707760eba82dc03d03d21b5e04c86d7052d1c1604482ad03d21c12828c04721411f460ad806a87bf0f841ef868e8f9b03dc26b47cb808e411a3e4c04b22311f1e124807c8f8b42ec2104705859e1c123e1c05b0f991f0602290468d83017436047bd8336429a14ac08905290b4e16990e48f73022c87547af810a437a3d6c5d720b501ee032807a8f57019488247a9833643b23d2c45320a101be02b806e80d7015c035407180ae01c2036c05700d901ce02b8072813b021404e429781120a5a0b4c08702d1108602e84208133021404c44638116118a20fc05d083d108e02e84228477016c11d44618116118204dc08501350a66044829888cb022c232407780c201da3cdc7c70f811e5e3e387968ee71f1c3b947558f8e1d523c5c7c70f151e163e2879a8e53)) (q (ReplayFast.packedGroup 6 0x18c030889d1e1604e435d8eb90b9a3bd27cac8050fe2106c3fd4f7f8fc604e441c4e1f846e22723d7d2050d3e1a9c06380c3016a3e542f884db0f5e078482687e306d61fb23d7c69f018e02d435385f109b6031406180210022007c312840f0c4e0ca405383cb07a20e940ed82a102ee1ebc30c864b1e9d1ebe032806300be35d47d18f871f3e3dfc70f9119055e00e421b87ae9f2b481434f86a71f2a19bc907482d905a1f8c1b387e8905b0da41b7882ca41f1a7c35380210022104c031920d22321f8c40087f10ff209641fa8f9ea41b018c030805f23393e5634f86a7018e02d4031806100be3e52902c69f0d4e031c05a806300c2017c2fa8f9589b63e5488c919d9a6a0d7c6ba511980c601840a88eb91e9e1aec785504d80c2017c8268d35029a3532826c15f02a23a727cac7ff1f0715743fc4f7d9126157444c4f4f80ca018402f802100220d7c69a8ee71dea09642e68f4f08263b7c21b889c9e9f17cc4204f0b80c63c2c1ae835f1f293c2e03180611e133ae41ad8ed28bdb1d3c3bc85ec9e070a1403f4e8d84f24672720c01704811d36366874d087a107c002806c9c3b1b0411d48f58a5604fa478c1e711db0b7c11d48e78a1204ca46ec4c7119b44643b448c7809201f2460c49908ee11841fd87418e821d7a45cd04d085122ce06580bb03c122c627788a987d61a3a450c0b501660f74029802e912f014c208460f8962183c1f58472903b207443389090236290a433c117023a26b240ec95713fa04645c347df8fbe1fe408e87e89027219c409811b1039219e08c811710cd21ee031887984820094067485f87ea216e2cf85b0909f17f484986b0909b06440c7804b014d20fe19e812306a5209602780a890232094408878d23ee030405f80bd109a216c422883f0d3e22f41dc8651109e217c1ce863506be3b6241fc6a710b61e3431188790c4e20fa43cc5ad0bed21761e582f90cbd216e42d836f100d216e3c68627046e1e3442d885d10bf1e3431180c1017e192c4088825109a009412091f7017a009c04886a10d3e10bc1dc885f0d4a21ec47888790c5e3e0a43dceb11f363e447cb862f0a2e231a43cc08f073a0de442c88cd1d1a145c784485f8122023c7c08f0b06f23e6242ec62310a9216e311885a909b188c313884d10b722f442a484d8c46237447388ed0b4221343c385b10c5222c41f988a8909b239c47685a10d36213411b87930ba218e447a869f10ab17dc353482b8f161ed2414c4df0ab520963c68623104a213447385e31151209641288450bbe20ca412c5e90bc22282410c5d70d4d207e0468091062a205610d82ca8f1b1e34408c81f10f63a2c40a85651021207e2ae88119bfa21e23fec35d1e9d1e363fe8e8b241a1e3440886a9117a207c42e4811902215442b28854903f17e48fb80c1017e02f434f885b0ca20ee442f8639073a3b6440dc35f1f351e3690691fd1d1647dc05f80bd01221e34410881b10520a4c40f86a90d3e0ee4415839d112d207e0598023002602442a8812f0fc2411c09c8e4102b634a240dd1fd104202cc01380230026186445e88250d52154440f812f0fc2206c823841302720fd4722815b1a5d22b6049808d004e004c89984948f1b483474588b3115a0a4c45c88bd0d5215443c648bd818202fc04980910d061a7c6ff478d8046004c09791f7017e02f42b783b90b261e3245ccdfd0aca22e2459c39d1bfa15bc2b288bc915b48348fb80bf017a024442b88979efa0d7c76048578ade0ee23fed1110ff9208e7cf835f1dbd1ff690788230ffa23042ae88b28ffb02340479083032604a43fe836910d5208e6fe88571e06208a42bd20f241a47dc046802700264444902885711661a9c44b920b115a025c1f8840f1be20d7c70e5211897e19726fad2111bea11dc6f8521188f611f476f520f8a26483c34f86a91bfa154a907c513018202f42c4520d817e0094123520b818202cc049808d004e004c3128413092a482633784daa40f0ca41e85205818202f4901c69f0b1148062a986a8a3ff05446d351fd8a9e47028d8c39d116d3c0e2ae881e9bff185430b864e9bcf18b41c886bc8f1b37fc78183791bcd1c963c687249d1702340478e8a9dff152c8d84e5d9cb605ec6e74de7811a023c6f38f029c1b167c2d94dff812237fc706817b02fa3972706cdff011a02446e981791c193a2e0ea81909c77167c14985fe9bfb024c04784e70ab5379e6fe83631c763a2c0c08de69ca300cc0354dfd811a023c77f8e51030237f2780c29306fe17fc729c79f0e6537fe0468091011e37fc78081811ca523c61ce88f0a30b127c8c251fb8d8a1982781c08d011e38067818e00a3ef008c05e813c9e0747dc72f817d1c1d38067008f02a3f340fc1e84f0d9e1a3cc40bd8e2ca223024c04791109cab023404781909c0339540c08e00a3ef05e40bd8dd6a3eb0bac0fa824095870b940f6827304812a8e02780a683fb2b0c55983f3154507ee0fd81fd0d1d47ce34781fd071947c625b86bb0c9d47be0f68277048147b62c98588801f016c0f3800e8847173421151eb849e079c10851e9835e0e140ba51e78d261aca8f2c0f523c706a406751e181ea477e0d580cea3bb12d421651db8cea129c26c51d783520b9c1e383ae9b23475c6c882591f1547660779050a3af09b4129826b1af147562cf85b6a3a7) (ReplayFast.packedGroup 6 0x49160d3813ea4871764421524185e6091a91fc39920f943960db90e483bf06ac0ef407b81e201ea90ac54d242948f62088508a4771734685512f896644ba15cc20b057148e62a886a8a46f154438852358bba081c421523385ca0912918c1ed048548be19c83889c3b12c417786130c95342e0018e1c82bb0574685522d887a4832878cd1921e2319a68cc6350c62318a3d6cd190f593ce61c682bd20bd1e9668c8dbf0f4a370a68ccf391a3148ae1fc83f5154102660198098a45320ac32f522783de08b2912c1b1026d488e1eb847708c141961c683b89ebb07d4832409981a602640354f519ea209547ae522182be036c035521d8082111c2d783fc864b0c94311832c9c9706cc1db464983da091a323c647019a1922413c59d108618d4413423f8d061a2413d81f9047d1b8e37181689a3f347c0a88e4aa43301248234f0381e23c0a476c5cd11d9484e06380c50c4248228f8c06123e210dc21e8edea41f0fd429c8ffaa41b4834224844f201d48367fc84551ff93d761278f5ca40735246a684311a9547c6030805f1a5e461e2188d349a2310ec688513b829644ec035409d856602723b6c76d09fd408e1499022a30718d42e751198c6a0e648f350bb887e112c6d14f839f063fec22b8ffc9f07113422790129efb10dc221844120093ce6220843d08864062783c1eb0f851c0616b87009c3f36d42198daa9c0b1a7c3554db99b7211f46834d3d9e6e10f479c4d199a32114c22a90129a33403422b900e9a2310d46d34d0f8b3a16c2686c19b1b9133e60108011217533ce6798f0702fa384a679c18102f23812471c0210022188430f841091a30f6423048cf919e343c677817b1a19233e4678cf502fa34f2467c18102f233ca45fc20b0b7122ee06180b503c220ea45ac6210c2e11ca451c0210022104c032806300c222ec46d88e311920fd420d88379db60d7c7ce47e386d61f8a001c00d0006460a3ffc69f0d4d1dfe41b877f0ffe1fc228cc4e10a311ffe3ff9213097a18843fb488f80ca223c44cc43d089239ca447c06500be210668d84311a3120ee030805f223120de7c1877f00ca018441b883b108210f4224815b02a2391c2838eda908320ec7c188370a9a480c3bf88950272226406380c5018602d4030815b02be48741b485f510c6227445384c1111e186c32588a30c5e3a8c726812903b520ee7c188370efe030c05a806500c6018402f883b1ae2349c0a4814d1a22350428381db1ade04a4218921890773e0c41b854d240620ec44a88410ca6461c44e483b9f0620dc2a692030efe20ec26188b5108304e442048b5919217d490648419f06153406380c300ca018402f8d310b120d6c1b78d2d0d7634ec2e688410bea238a41dc06500c2017c45f81391a62106c4684837a4061dfc030805f0042004467c883b1c3e104c41b8899116a3df44674837804200443bf883b08260dbc41b8831113a17d48c3c0c500ca018402f835b06be34b469891f10b9a34ea41bc06100be130c8c385f5106e3df441e518780c2017c45d88db1efb0fd41af8d2e9c3f1dfc9018cf91efa11248c3483b8be6387c907883aa30f3acc8c3521b8be620b28c3c151018a01940308edb087a48741ad85f51d9a22748f885cd1dc93ace0108011082618942074cf9a4061dfc03180612436144c67c918702a2487c75951878072112406f806500c601840a8836f1d6a01bc24d83d50d8e1d1c20f4cf980c6017c0328061003a00446b88d27093605240a68d111a8204bc0c5817719f2036490f8d6f08620f5401f8481083e461c04d521f804200442de8412a43b0dbc418521b8aa63e0a901d2030d4d48661b48862845f189c11752178d421a9a909c7ff09862022907c5f11062130c4244f85a4261a8490b4e1f8be2387c90784c3046e238a7a8cf5104c23e1290ac6a12429484e90c9217242a484a90cc7ff242e1fc490a85430ff1485e90b9219117e152444a52198a7e150444c52178ffe1fc429e87faa42b019403084e50a65484e90985470a8a2262909c8b50a92224a907c23711a1483641c82371189480e06380c30d42480a409c8130fc5482630d864a8eff1dfc7c1c0c701861aa48e092029d730554692477f8efe3ae47c151199c7a44640ac9205829a342a88cc0611c7a017c7a7cd250292343a71ec15f02b6054471e4eb9818e030c2c485251d72031c05a86a72412413275cc0c7018616242a68525016a008400881db22321a9c9079205030a444c9098413241a031c062806500c601840a88eb91dbe3b9c12c8437106217d43278f4ea427031c01086250c3211ca907c06100be056c0a48d34a40b018402f8d1d02a2392288cc0c7016a136c31084d69f071ffc3bf80c7018616242a68f829e17004400f86250c5208c2409c23710091f7e15e83248f5f204c3ef477f8d3e1a9c29a80c7016a1ebc3bf92090d3e1a9c4169119209a3c2a88cc0c3016a008400881db02520d541a885bf0d1a45bc287862908213c2e84187e300ca018c4028f95046e3e8a3bfd0830d3e1a9c06380b500ca018c03085f50be6136c3bf8f9510db3e8c1af8ee68eff031c05a84db0bae030c032806100be41340f081db0efe21b477381511b611dfe0dc806300be22fc46288c31e16163c1e3877f050e1e24100884290db018402f9119083604e41b48d3510da056c0948e48a233))) (q (q (ReplayFast.packedGroup 6 0x253a629c01700524b0a5c2c18f0322012c09942fba5a20bec0b88c532616227c5c2530b85f64b4498d8625261d16962d28c450a7e2632629c55d26360bec312930a91132224629853b13214c7605d8588a63705c444f53198196135a98bc10f02813d7e7af8ab2a6270e44148919a9ebf300c1b9899c992708842e24c9185fa197a646c7b10cb9227e19c905f209d222629c85471369169629e8549135111e635386ad0d42154a17dd2d1068a0bec31281712502169217dc2fb0c4a11e496885d70be205c4970855f113e32342ae9305111231ea646c55d18f1227e6498c3f191a324434b889e85f74c4c3ff92d10c4a187c23c85f30b7e1354193855f0aba4c145598c0318f22c44261820505f63d7a948d307009e064a2d2c5a525214c4e968862502e24bf4282868d0682156c257930188e60064961c133260d14161c685050711492617f865ea3f7005c01492fe88f311e48fd83a520ea1ffc25b85f10c960ba41e551fb88f21ffc31292d10be217cc961862509aa0c9c2eb93130b7e15f48fd85631632302c9808c4705fe12fc7af51fb98e22adc6408c7d066608dc34d85a10c5e492223cd2d10c4a11e464348298b424a9c3cd845f105111e696881710c4a11e496191fb0ac6328c34985a125464a9c19987d308be20a43df51fba3f6320298ac7930f6111e62f9861f0c4a4b4498992c3262a158c58c8ca315820bf423c531586ce2ada643cca90ac6321a948d05f256a103c2e251fba54e117c948855a88f318c495192a70fae11e48fd5313994e32162b18c84a5874b0c65253118c5e335a987c55d0abe2dca986cb852617158c5bb52e1874a4b82984c4af08e54b6e0f792daa60f063c0c980e9014d103e00b802d081d4c1661b855f188d4c0e19f83868b4b1a2c2d292b4a6032b041028b18a5ff04cc97752fd817a4b1297dc4af0b114b4e047802525694b4696984e702e2156c25792d0a5ab13042618b60a5a74bcc96986250c3e135496492d509ce05c42c1850f0ab6451c93c92fd25ea157c5ba8b61129e2dec261813925f54bf626a8b9116ee2e8c4aa8b67173e04e425f92fb88363b9a97cc5a10c5e17fa969c4e71bfa05c42ad92c5095e4b4a97bc55f16f94bd62af8b7ea5e70ce40948350a5e34bc44a6853f16c94bc62a4853d12a52226318869711114bbe96e83890352063a976c8d307a14bae1c4838b01224b92974c08f01220e2a973c0b3017a078472a416f82de4ad2972c33f068200ba96bc08f011a064a96ad2d509ce37f40b885810ab61894239802d256a1a1c96b83650ffe17cc971c36906ce2462970c38b0712024434392d6a5bf0e941e652dd831e064c07481e0a5b70b8c15152d986ca0da44bf52d7874a41cc1c582ef0d794b5627381710ab612bc9688dfd258a4b4e9648588a5a3101c967c3dd08e54b3619f85a50d1d0f3e0e883cea597137c28452c989ca153428452c7896a10ba962c0c9036e41ca961c5631905291e961855d0ac2291a961cca50aca2952960c5f30ffd4afe20d9182a57b130c34991078c6a441a95dc36913854ae61cc90d68cff19fc1a552b7809603ac05152b5871a0e2417682a28f171144225843f1ff11c8e391878b06964ac42db52b389ce14248de889787ba225a958c3ef022a143a51cd2b10abe158451c52b198fe159c52852afa55e321c2b38a58a55f157c2b08a3ea55b139c955c05500a2143a954c5f506420a22379c6390de6424c8f352a78de6424c95152a587f20fd461f52a38c721a4c35852a18232257a746c0f11d194a7e3bc874e96f3158c5bc529d8be21ffa94dc3330d361afa94cc5a10c72495294bc32107954a562b08b84a527158465452918d0a1a9a947c6a10d554a3606481d8a517046c47f49fb8aba27ea51bc09f146d4a2683783d0a50f17d43ff52858ace31ca941c563147120863c588210b654a0634386a691530fa4454527f8bea1a9a379c5a10c7217f2108c6f3042149f61db907294830ccc1a54a378266064a51aca3724fa28d42af8a40a4fb15842b38c70946f158c2ae8565146d1c96392834a8b570fac2d5527b87220f2a93cc3e3095a11ca93bc4850e2149d60df81bb137d49369268a18a4e7032c1db490d837e24328d3c409234d49c63d1878b10b549be0158019026549b626185e90cb949ae3ce87b0a4d31dbc3c7526781ee136a932c7b30cb9498e34986350d61497e92f8cb8a4c3130c5b6525f8c6a32ca632c6310c72319292ec6310c723352034c13900d1496e31886391969151608e811b122114de2a285368f5b18c431c8bb089e300bc1a084f10d1d120e2cf848310bd1e963d687a4a4b32ba41e5460381920782241c4830c05495e3178cb6a4ab106c2e74d199a3231a2929c79f0fae1aca928c63523cd493e4be841b130549360de8980a49707d417582a88a6f150c29b898ea493138487d5247976218e45dc513b81b644ea46ec0df11b9449610f9124a13b068484e50df8206437a413c5d9104d460e34991828e9b037c3a6522d9bfa482a460c3d7118146560729194a14b03848525175894645d282cc25720b13e0e25c922c8fa300d43e8409d807a0272746c2e51d1934462218d109efb3df47c151eb806e47aa211c4a30845476e07c91daa3cb0b9c8f251ed835647b2373c0f90dcd0a5616c829485a7038416947b9893e1ee2911c4992445) (ReplayFast.packedGroup 6 0x23c0175357811e02441c65329a66619da643d329190d4d1e0499346a6ab06dc1c44acb8aba2b2a9a9c39306f92c0e580855d16054d462548588854b0b8c152534f85c60a829a6c29306f54c6605b9318a1c30324870534b83de0a9a68fcd1f02b6052469b5349835a042c09e534787ba00ba9a2c0cd05414d0e2fd8296a68304a4287868d06a14bee97d855aa67f0bd4328416b896610a2089c16b031e069c0894fcf9526157454b4fcb9b1a3f2c21b8fcea67b10d46d95339a612156a816d02d266a4ce299dc79d0bfd2a7e1ed9334951f2a3c1c98a9e9f673f0c7b582ad1f654ce608f8350a66f047c017533586760cf40175311880a4c42999c0b901761942998c4a909ad4cbe3288676a65b0e641ce8a86a6570bcc120531182524caa96ed31125b94cae41f8353067600ba994c55d0abe31ea80dc4bf20353c9e1de83bf1e4d16961c989748a6f14dc2d25327873a2ef298dca711b233644138826d04b635aa538d2e314e20db448a4107820e0424347531383561622988c1ab031d4c065428365153d453e1d0914e98af4c0462b85470a7226f2980cc9f136615046284c0998124c042a3853912f930266048bf50a8225ea980c9770a762fda62bcc570a76266a97ec6310f9d4b863e9878910b548560119214a5a70d945c152cb89be1efa938c1710a09475676f8d2f087a3b6a0b7c16f23aa4b2c3159271014207542cc867307a14b2e96580a103aa16642478710a59715440504533a2ba14ca962cbf7027225da95dc1710ab54756938927923aa05c4962527d817202dc1db52798d0e1aa2938c0a10aa205ba932c3db0855497614687cb0511496617383b6a0d7326c1a7434189de22c41f6416f82de41ac19c83410d1a02840b8855b0ada4c0292ac56317154856009813325ad47ee3179254a0d70284343868d02e2156c24681910b261aa2629cc1506ca2e3a28dc78924c905be0b7817120be4ad41a78c5282df47540b743a38d2a146c358416f82de05c41c483a107462e1696980a102e24ad4835801f0ada033a0b7c16f014205c49938505039a2e128f9c4d1099e033a8eac56f014130362ae8c0ca22315745c5507384161c948ea506982e20e2282ac3ef25954076200850e9ebf0154208802d0459146e82a851a9937085410f802e913f49c497f4645894211821e7c33319350eb6322906f079e033a17dc3f907ea3102050c0a105f60eb40b8889f173a33761b489be875b02841d6931b25762e8265fc54d0d55326e2cf84e10d7e1e1c38f91d509fa0d2a414c369138d05be014816e875b05c41d686a10afa444427691f30af615fc889833906821dfc92c84ed02e21a848f98341067215ec2be857f2226444493e80b920e604f44148f5f242920a60f08b84875b05c42cf80a1075a4b8444f931325fa137c3468389071a0e4414887ad203a4bfc65f8ba526521e8a3d6d25d262233721d6c3ad01424b621d6c17101420eb42738dfd0ab64bf42c1869f20e61dfc0a191f30252049c5c8895525ca04e423583dd07c62ddc5b38b9f07e6106c76d43ad82e2167c05083ad26362e448fd89550d3a04e4270853b06621efc3b8851a875b302c1b689aa8143028493c87ad26360eb417d817125fa1a3427383890722326c34b855d0d6a2e1c6568cab0faa0ccc4144c9b8aba32c23d6d0690f5a0d141d6817125fa137c34684e707120e442ae93132656326c34a90d706661f543cd859d19654c4e0b892fd0d1a4ad42739312a65705c41c6829107120e4492d901ca6530ccc34e879aa0d31eb41a280a1075a0bec0b892fd09be1a3427384f5256a41a4989c62118a541a60b892b5003e0e341c483a30c5641a408084b726264c7e2ae8cbaa6270e241d1813f20be167c2ae8c9f164632f465b820b06661a742ec862f21f60d7c75747ada6264c6c1d6817125fa1a342738389071a1eb4310930e8f5b0a441c8855d17161eb480e5313875a4c6c97e84e7259315745c752c38eb21e3a93cd31b0d4205c488884ed0af615fc2ad91f30efe0d0492cc13d242a41a406783a124b20e2a90ac6a124f211cc29980190a9a4b0a849d0bf1c19407697f90930d6d3d7e35084e5259248540938f5f23e50f1617f83c526264c7c80e5073831e4b7406481a920e5494e92992fea5c70d9497152ff8b3e17fa86ec7ad0c5e2eca050c3ad02e2028486e86a109da15ec2ad91f308e60ce41a0801907ba4c1c9648132a1bb4bf434684e7265502860b883ad25fe1a8488884ed0afe156c3bf846b23e64b94050927d21ba06428f9d1f325694bfe0b883ad26521a3495a801720be13d4273904f25fd31262ae8c48a5fb05c42ad92fd25f54cae0b8905f209e47ea994c1710ab611a497e8588a64f05c419c92c5a5a64b1428243ada5a20eb28d3c20712293d7e20092e4875b3d7c34f8171264a139c6fe855b234e160c235877f25ba4b9409483aca64b15f4900c69f24014c8e2d0869b0c5e4c8611b85d0946f12dc83a43ad8b024b4c95a838d0712005c00f802905da07ec1d680cf09ce28da8fdd1fb256943ae03290ea87570eac83a82ef23353d7e7af92d182e24b827afc55f1ebe4c8c990837125a14c8e2af8f5f169e0db44a7532186d225e27afc2fb261615742af8f5ea5df1e3c3ac845c9ebf0ce47af812902e24bba985d30b0ffd4c7e100904ea61717d431552d186ca)) (q (ReplayFast.packedGroup 6 0x11f6a1c8e8308fa377aa1cc48108ee3772466c0df119a1322a1bc49b0b1a10e42665435803210a2a19c477099217ec3b3875d08c5132623b84c8a8630124850463f85b618fa7abd4311eae09c46aa543184ca099c6bc542f871a06bc1c352a19216291408d89fe8a8b15149508a04a40b50bc90246118d16184483249e18aba15844f0542fa85e07040de89dca85f2a5c0dd89e2a40b248c48c81bf11ed306672c80ce822304440ba4bdf97be0e4c60a4be197c20e4c60c4f4f961215944f44e3d9c7a48147a7542d887a10c46d5542b9fde0d747795429888e40329b6c017005a104a99dc5650ace31d2906c12925ad3bf6346855a9cbb03943834e5ba6ae1e3200dcdfd00360234013802300260094097935902653966060936c903f355c40f470f856a0a4c99d870e9c9f175c221920c9c1339747274cfd9c123bf40be8e5a99e733cc72c4cfb99f650a467b82ad19f950a615782b11ab1509e2eb91590d4d50961d283150f19508e05f80bd0f1a0eba300c6010d4d46e66e785af1bb14566049808f0d0a156a6ffc0b322b134ce6998d289af7030405f8093012237fa6b4cd690bf635ea6c9c507082535f69748f930f19207e40f878c9aaf024404791b899f733ec6ab82b31af934266848d930566359a20ac027002637f420a4a0d829a352a505d423141a157450554238ac215945eb5421805613cc9e5d3cb0ab5284e60585611425507e2b0855d14854ec62f293b0a193413c8da80510535072686481c8a83b434c0ca541b96a215745aa54198aca23eaa0bc951282b158c4a750ffa1fe107a244c48901da129426c5097a12e16c2a09c7470e7950460be809aa81f091c143540d827a4dd60148246a643254c482811d1351423e072908e86ff0cd4149837ea127424c15b429b85360a7c11652df8d364c8251bc3a5146e41d49ba92dea817081c70654098a46109a912d2250ab5501e1c8837aa80b35842208f74a25b005c896540386760d3a9ebc4070a114dce25b9372a6ab06c49aa51fb8bbe47ea7c6c2db05ae0b3c7c650e7a7ae09848734741a29a41d2073c3d708c61d041fe40438086039a77fceff0a9650060298508a7ff0e7419b837aa7d312dc9f453fd8bb24fee31a86930f9d4fe62e58006978b30c41ce8bc4a7ef419c15191b50c3208c29fac2f1048148ee251923aa7e712dc32553f1894e10b27c5cf8b04da099c12d8f4c9f174fc4126825f1f154fc67b182531ead4fbe1f985b09e0b17d435646ab8aa21aaa744c5cb0b9a3a22701ce0302fa05e47084e039c0606047824e599cb2376a9f6ce5702f6398272cce6302f639629f5cdd91ba2376c25181e707aa10cc3a648a58bf622929ebc03727ad01b601b806ca7d30bd432653e79a5a47a469453e5829a057c0b18d36a7c700a409653e183f60a829efc71b06014f7615782cf06014f6e2e08770a7b307ec83350e7a1ce0c02864d0c900d54f5e130806aa7ab123c33980f909b14f4e019806ca7a3043c09f52cf894a4b3a9e7c43d1c8d4f360ba93c5802a4f121bec33706f94f2e0d88174a79306d40a1520582b206e471e9204a11f0b5484791948e0f07a41568706a78f37546e787051ba54f160158410868700b4015834307bd4f0e39288bea7830b3c1834ea586b63a927c8c35f1f214efe079807ea287294c48581c11435436608190d902791f0e02281328bdb050c0a080b7228500262e585ed0841001e0038421001200343e14a15942a07040df8904942b25f40de8a14a77b4ef46118989037a28829ded3bd14b206ec4e353bd838206fc48843eb87d6156c2e283dd26114eee0818140a7730bcc12253b78366050a264c49909911dc602a82308edb1dc41f7876ca76b0884940d281069d0fae344855b07d64c229d9c1292379146e318851b1c19217631a8843217e1e241c887b310b94ec625f83f31d8b197441585b09bf33b141588df8a75f0c842fa91a9252e0a3c9d6c1a9275703bc0ed53a9a74a0ada413c82706b642fa9d3c7990fad4e961c89244a7470d6c92850bfa4a242fc92153a1a0420a22980d30106ce0dac5af539f8c520c9a880c0e522011b7602b86dca73b07e4121521d88ee48729cdc0ef0b314e6604882eb019d107e24f83d9083d4e5e079859126614e5611b85d4a7270da41b287ec90d321a41b487faa723128c0f3874ca71f188c050538d8bf2192a7c8c35d1f214e2e21b90029d63019403180611db23ac42e68ecea7131e9c2e953838c3217da922c2f90795209e3498826a32b0b548ca517d8d424e0a04ec0d701391f1608192448bdb099c2f6474d8b9a1f1447646e5889200e4036400b82961d3421e86e50f52002c000917ca70f0c6418580cea70b014c830812ea707153c355538184360d3a9bfc33d06a14df607b90cea6f708042dc51a58c8646929bcc21b209d4dde9b886bd079a4dd61e5937385d247829b8c3a9074e033a9b7c0c90196193299ecf7d1b524cf46e1536d811e024c05e911281cf039c053536ba09206527e1c1d523513c9e7938fc307863cc29b4c2b10131213e2d0884ea6cf07540ca5305a60a15742b18c38a62307441e8440b88164c429b2c1af0321180e05c8602a38706540c8810523854d8e0298132a6c313bc1f6502d844e40b29afc55f12454d7691781a90a094d660ca8191023e4d6215ac29305694d6e0b88190a6b3) (ReplayFast.packedGroup 6 0x40cc00c807b1baa00246e680e107c637741ed8dd91bbe11f424c88eb1bc2163422284c724461d9aa3bc16b07c60f6c6ec94771bbe125423e8447131551de0b580f326f951d60da82cd05aa51546ea425184a2095c6e7903f1ba951ae06f80e328d551ce12c8d0aa8e30af4373466d8cda136a154c1fb055151be06580b709b551b607080dd28d737340048ceea8d3194c26d5465a042374a852c2cf055a4292a26c2d528c909b61368dd4836b06d40db944ca8cf128c2508ddb281350246ee54658cae0c1aa31d0a119dd5186167800b1ba951160d9813ea1f309946e74e1d893600dc22a8e8d0da21dac06f84b71bca195487c4465849209f413d827719de37546e78037288a376c21e849b1d1a1b1c865873b096e3754179864b0bf246ac6e98e1d1bba0f642325445806e12e425a9039288a37642fc84491d1a1b1c865873b2356374c70e8ddd08fa12641eb8462a88b0bcc25a864aa53f37641ea929ea16709e413e8dd50f0a378a004d4450012375c077835d2165517e1ae8dd6a8bb3744a27c2f50e6d4df600c90468e6f0d6c6eb407986b63742004c0ef26fa42849be82f1035203bc02f824904ea09f46e78de3284e51740678ddb00f212ac6ef80090e6d01e6a2780791bbd4df617881a900be004c02380491b9e3764a2f824904f209f46ea8de328ba376c1ea80091bbe4df46f28657253d517e00b93f4a8bb017c07781a9284e0bc406784a71bbe12d46f28655095a37742eb945d0cee447c6ec8495239e111c620545d81de0bc41e382790649516e8b38428a8b3113ca2bc42907b63762911c75d244551160778dd106be42ce8598dc8a43b511426c50f385ca0b9c1b1cdd106c6375a3ded04719dd0b66329865909b6377a127c0570f7a487436c406d83d20b5c127823a801703e46ef80b906be37440059457048d002e1af8dd10172002c6ed873f048d002e07a8dcd01e233bc0a5819b0112015c07c8ddf01a202ec05b843d001601b428986c70da21b2c36c876b05b20b6c6eb8de522721aec32990f30b11515e24c849b1bba376c2968426a14f0b3c15690e7214e436a309c6130ab53aa612480f320a23aa2a2ac05f01e2033aa29c43d0882377c2c88de085b3022416c90bca37f17e49e351bb87be46fa386c27d0db70d7c6e844c980ba126404580e30e1a10c421c8dd91bc202046ea9451231e42f436c86db0e961d74264518f832e066c0cc8dc91b96149c8c7470d81c60f6402e84990116017c7818dd528a21c343af8769217a06740cd81991bae37246e5810b237650dc871d0e31bc146ee04784990ca619646f2913d237617e4232470d8e96107c289870d033648760cc921c8e1b1c3482e8dce8e1b514402e808b0932038c36c871505f20f640dc870d0786097c8478a91060e3794a2983c889931c544758ddb07b213246e6870d118e488c6ec44c9a87a1322386d451049209f43868dd11bca0f0c1ad83071bae514e3299138a8a30b3416782d11ba637440fa827d048148766e491911b9546e625b8de481cb375413080e505aa17bc32c91f506060ab46e95197a32e1cfe05d802d085117ae1bb83b88993107c28984c91b9216be0d381428993144c28b8de1223e164c8db855280130f54a1e849b284e513c00485af1baa039432d85eb0b96374417991b909623774264873f243946e6077805f23bd3a3606f806e8bd717ac2104009a23e37641ea943d093640fc6e791b900123a346e8544fa23e37641ea8de50f0a19546ea903f1b9e099c94f544d9bae51061ae8dc8899b039432d84cca87b10f42188cef0e6f447c6ec470da87a510467743058bf60b3c04491ab055a1c3485487370e2e1b6c31f839b06094a7e2e38dd9237210d48d085eba53e17aa783c0891e0d512e12b824b04aa378c6e78cef289244846ef400d8b9a128c3a586fd0842003447654498f0a378ca23905d19dd511e07282df04aa10f491d52cf890a4b3a326c4a900be03cc17a86bb227a509c6f1866909b2186c3265445890a376231ed4451ba61c0438187370c7a17ec2ac8ddca88b12cc0db805f020203bc6e6819b1b9214c48c85443834245d2a1fc35f1b9145d62ac8dcaa21704f46e4478584da171c21d865901ca126c3c284210e96442a3c2c65901ca10ec24d878522171da4a1f478587aa376400680050cb20b54072944306060aac2e3843b09361b2c37e878500de08ec2f58cef1ba216b4024910b1b9e0ab46e98f5d0bf245d43ad8765287d442e13a910aa88710ec16a849b0e321c5438e874b0eb61dac8d0917522020f4c1ec85f908ea4c246ee45ef9baa196412480e5087a51046f185ef0ef31d3c36791a1000a01ba2f7c5c70ef217baa20c2d501ca092421e923b1ba2196424d82771b9e00dc03786d10ed650fe880855f099950f616a86590492039413e82831ba2373c2e6939111e210c437e8dd90e32447ca1dc3070786373275cc1b3028604f429380151bc210e42208ddf206633ba754c24d1b9d3a7ea1386550cae377c6ea82e70f5530ae6158da9087a4002615c431086e36f25f8c051025d2f165e2839317e12fb6615839317d92f0e1cc839d178514be1cc8bc48a5b14b429781f88b4b16944c44defa87609126a7cdef1a9e054474f4def82ca3ae26f5cdeb05620ab46f74deb9bd60abc754543b8c920a3aa1cc54513653a0e0af81511d2d)))) (q (q (q (ReplayFast.packedGroup 6 0x47bc32585f920424f1a31fc669095618fc07e90450c9d18fe33484ab09b613646ea85971b9a0f0c31f8dd1289e482231fcdd528da06d403182f310f64e6413b864b049246fa308d3d51bb117ae6f184ab01f245ec33484238c3613621b1c27b10f502b6a13946d1baa51ac6ef81b500ce00146e483632205001667780db1b9a51b46ea946b1bbe02b40688079036a033417482e505c637946e88dd30b92097438087030ea217ac6ed84430c22108c00283d907aa144c6ee8dd9027e12148e6859709ad17ae2f58079036a45a22f5cdc928da43cc6ea44c9877a5132127c73b09920f642508747084217346e8841f0a26022c17586ff23ea47bc6ea85ef0492373ca368ddf049e17ac6e64611888646822f5c4b923961cec03181b509524e64264439b836a018c9cc8dd30d9e1c6c363875b00ae509c06790f505e60bc46ea8de51bae51b4137865709424634a26839b0c7d0e3e07c864c81ff0d8c07f8079004a004c01380931bba127c45c8dda86c7018c36d40ffa8be3734677835f1ba2125c0da83630d7618442c480ff0ab2377424f8ddb0a5a091a07fc1b50d760d8c07f8dcb0bd60e3a308c1b5232644e21c7c6bb015e125c2c485130dc61ea21b1c2f305ea0d8a16ec2f1048d01e603c8dc905ba1b6a1bcc2e5048d0b7603c8dc926ea0bc4a2f4255894e377a087c00900f6053c6e6410ba8da1b94a2b40ab819a091a03cc0790156379407ec2f328b902ae03c80ab1baa0b946e880b185ce1cda055c0ab0c22376a055c0fd0216372c03c810f1ba20bc46eb82eb1ba60de4055946d010e0b7412a8cef00ae128c05842558216372c03c810f1ba20bc46eb82eb1ba60de4086838f017200548aa8dd7001237341e0946d05f21c1c6e7827507922a1a087c07901720054087824904aa518a309c6df1bbd184603c80cd0c21068601c9456821f00ac087849d0946377c3098dda821f016ca3680ab00f2042c6e5808705ba00ac37090950e6e03341768dd303d623b48988dda815701e406680b90216372c08782dd0056007401180ab033206846e68dd7227a00248f282f11bca33bc6ea8dd104aa44c46ed923b288e10dca298ddf1bb24cc4242855a8c2714c4818407980f2376c3748611805610a203cc6111bca3a24011801d036a1ba406780d100f2375c9ba8dd10216372c16e85cd0946184c6e681991d71184e0688009239650f491d8cee8c2306d403c8dd70216043c0868ea9213a184c308868e8c2706d4085810d00f2375c84e86130d71427675486e900f24cfc6eb4eb99d72001a754c0790d76375a744c6e900563a242148dda9d13008c0da86e926ea37447548de528963754a2a8e889d531ba401193751ba205a46f180791bae1aec327866b04a6375235cc6b920c93a2612c8cee9bff12cc6ed46e98dd21ef6a358dfe8dd3125c9ba8dd10216372c16e86e90332373425b84b3095200246f28ddb1bbe33bc2e6943d28e51ba6257810b1b96021c16e849726ea374402d84b71bca42f43a580bb002a377425984a91bb6377c2e690ef0f7905a60da825704ba3754a2a8cee80f34dd403c40b181621ba40b44dff8952377a3a4c2771b9d0c6618f8748861b002413c80f31b9a37546ef814d0cb610ec4cc42dd85ba0b349ba42dd859a00740118029036a374416f82d105ae37946ea8dd31bfe0b74151830d0c950b766e882d71ba60b746eb8319070a0b7c6f2861389ea184a18ccdd105a237540da8023059a37fc16e8dd7003a033c16b8dd30052419c18c83ae9bff3744533c2df23711d9e296802d08551d261ae8dd70ffe49f2170c49d05c242f2384c2e328e11bfe2e68dd104f647d2378d4271bc50206a358dd11bb6079c47687030ed600246e693eb286e196432a8dd50102378a326c2e9219d001638190a30ea21b1c210800500e110fe172827b065212bc02e8ddd21de1d243ae843f09931ee46e9443f895e377487787510da210f4a3582bd1b9e00dc21f42d985b64d0a02ed46b036a0b64677843d00ba3744172827b158647d443d82410652373c6e984b7095e079415580371bca377416d85fb052e1c24365843f84ca01ba02ec49b28d601740da85cd1bca12dc174864b227217e46eb830715d2033c6e9808f03d642746e5430780c250fa16cc1b500120a146e68dff0992377425790f528aa374417485cd1bc9040625480f3020237842c884db0c424e5a080c0f3095201ec6ed80091b9a017c0da81011bc6509c21f80cf05b2375407083070c9a0bcc1778dd71ba2374c0ce83c104a2172c38086ff0dfa1bc438c81c72782162ca3443079baa378c0798ddb1bca195c183903520a2373c131929e860f378c6ed8de50b8e375402f80f3036a0c1c9cc82751ba60b2c6e782ad16190c1e36f828885b3017c25480f3036a378ca1380cf1bb600246e690f5229a0ba46e88dd71d120944555830f077e2ff2080c0f3095201ec6ed805f036a44846e781011baa0a140408dff1bb2033c87a83d508660ba46e88de51d524e42080d1211b9e03cc254807b1bb651445339035049209f46e88767001237341e181e701c2017c0da88ed0dfe1bf43788719214a0c1c6e982d90202162c6eb819d038d299e03d8ddb1bb210cc17c91211b9e03cc254805f036a097c911939904fa374c16582ad14cd488e6e893eb0ecf3794326873680f705ac00c94771bc6) (ReplayFast.packedGroup 6 0x50ca056c00500f6374418580ad1bbe378c057805d1bb503f637a86ce815f06d4259808180ca020406740ad836a17ac6f285cd1bb6129c3d58081804e10a203dc0051bc609ec9194005800e33bc0da9427000a01ec0568dd100c61b8c5618dcf015e376c2e38de5071e0202057c00719de002c12a40ad800a509c0da85c90b9637946ed82e921d500160028063060e3742002c00719de09c4a13800719de06d40028dd10dc60b945618dcf015a02bc6ed87ab0016377a056c00719de06d4a0680ac815f001c6778037230a377425280819c3a377a002c0811bca509c0038cef036a0b7c0578ae9019e374c002870121461b1c0808ddb094603f2080c00719de51640038cef034201ba057c2df000e33bc24b80af1bfe03f62218d0a815f001c6778079036a04f40564081a84e040203dc00719de09741348dd11586373a004c3c71b99001e3788ddb04c6378ca1380091b9a02bc6e885cb00f602e405d80d101e203cc0b48dd51bbe0d8c168849b087614c4686800680f7098c6f180af01023794a13805f036a01ec08780fd1ba9043e6e886f1010237941318de3284e017c0da8257021e033c25581a31bbd043e1318de304ae1bc46ed85cb010237940048dcd05de0bd46e98dd70e02415c169407b8de2376c1318de3015e37442e580811bca01eca1380091b9a017c0da810f1baa196c12b8ddf0956033c17a8dd707820f2454d410f810237941318de3284e017c080c1b501fb0ba482540af8102379403d93b88103098c6f180810b8e376c2e48dd100f602bc05c873f048102be1318de300f602042e38ddb0b9202bc6e840b1855a0c0a057d0a1233e50d2040c0af1bbe098c6f180811bb601ec81a8dd9086a01ec07982631bc641446e78267155502be0408ddb04c6378c3c28dd501e2195403d903f2862373c133929e810312cc1318de3010209b404082631bc6509c0da80f121ea09446e8408184c6378ca1381b5010237440578dd501e243d2057c07b010237448cb80091b9a02bc6eb819d078204046ef849d04c6378c32b82f90c5a01ec6ef86771096211c84740af80f64fd2040c2631bc6509ca3a80091b9a06d404080af033a06646eb8dcb1d3e18f2040c2631bc6509ca3a80811baa51b432b86e900b6098c6f1942700be01e438c87150dfa463411d88f11bba07946e783e3008e00ba040c2631bc6509c0da80b080f701ec6ea82791ba206d41318de3284e0204058c0b128a902063de807b1baa09e46e882631bc6509c0da80fd28aa299c1318de3284e06d403d8dd501fa51548dc82631bc6509c0da807b1baa03f4a2a849704f2374402d827f1b9e09240048dcd0b9223c437e810f217a12a48c784b31bbe02046f0410f9bc637442e4808281fb01ec6ea82791ba209241318de30012373416682e905ce0b8c6f28dd71ba617240ce8f07093a519c2c68dde80f701ec6ef80f30f96098c6f1810f1bca195ca13805f00f6377c07981b501fa129c06782cd28da0be412480091b9a373c1868dd127320bc41e48dd305960f0c36f8089055a430c42890c10c762c12186c2631bc6195c166946d001237342e481e70476416437e82ad0e32374c16982ed1bad043e1318de3284e017c03d8ddf01e606d407e84a7019e0be4179810f051103f603d8ddf01e6098c6f1942700be06d41868de5095603f4067430d9bb601ec6ef824904c6378c32b810f22124a7a087c61300f700246e6864d1b92053403d8ddb021e37440048dcd0c9a37240a683c304c6378ca13805f08761e141ae8de51bae44f418691a912ed043e1318de3049201e40da810f1b9214c41b191691bb51ba6a36800928750d8e168849b0876172c26687690e961bf48a0410f85a251b412482631bc600246e6819b021e376c24d843b27f1043e0048dcd03360b4402d82631bc6196ca36824906c6043c6f09091093250221b1c08b0fba3772131c64d1b921c341318de506c6376c8af801900f90d8e0048dcd0c9a37240a686e91baa0d8c48d82e120ba37441258dce86c704046ef8431118e3762131c6e91baa1bc46ed81011bbe0d8c6e8944b04c51bc60048dcd0c9a37240a6807a8dd303c403f41018c9a37240048dcd029a040236fc0091b9a463c2c6c10102c63782298c0091b9a01e42c690e28a5b126c218910484c7376c0048dcd06c63744a2485cd1b9e23c437e871904c50d8e85982e180fe01f405c8e408347376c6e881a31b9e079c25b8de5288e23b467786fd00121c646e68263878646520d1d4492371042e6ea865b28da12d42568de51bba091c0f681f51b9e374c13191c6801706d4259810b05ca002c37183630de1042e47584b300ae375436f842f0a6214b46e491cd02161b2c123946b05e20bac1798dd71ba637940d1808905c11b7e4758de108a651ac01683d307b60f8c6ec8ddd09321b7c12491f52656374c6f2865928651b7e1ed8dd900720f8c6ee88eb1bc2114c259946b00de233432c8de505e61b7a371c1b521ea002e5618dcf00f240846e9800b22ba372236fc6d10ed61b1c39d8499207237648e78039119a0f5c88084630ca64e346f2464b806e0b54a36923b00de37443638063219606d416a91ab2476374c9cc8dd08c7f0bcc43d45eb8bd612e46f1863f239603cc67784ab0cd2192c6e886b986be3724326c079036a04f2325cdd504d637341e180b928da)) (q (ReplayFast.packedGroup 6 0x1746ef806d1bb610f40048dcf05f217bc918406d80ba377c00282f11bae0bac6e982f31bca0b34066800328da001c677806d207237643ee80390892377403880e680db00141798de5000601746ef82f11bae0bac6e982cd28da001c6778de308aa00246e787dd00d900260448057006e098415681e900de1b1c36790cb0e3646ac86d800906020e5431986d880bb00141758dd305e63794001946d000e33bc02e8de304de195c03d8dcf218600242fc85fb0e32377436592cf22fe376203dc003000a01746f1806d000e33bc13782f11bae0bcc6f2946d0fba376c26484430e361de2036c1ed0006001c677800505d6374c1798de5059a033405f806300f237742fd839b22fe376402a802f07b60f846ed86150886171c631405d800a0bac6e982f11bae0bcc6f2800300ba376c3ee8ddd0bf601b413b923080db374ca36800719de373c13083bd0e09017600282eb1ba602241788dd705e63794166800328da001c6778057094601b402e8ddd259e0f7424285f90c321044a2180550dc2373c38591aa80bb00141788dd705d6374c1798de5000651b417c85fb00ba092413b83bd278d017600282eb1ba60bcc6f285fb09460bc46eb80cd000651b417c800719de015c02e92311b9e4f1c182864b0782194c0568dcc80db00141798de5059a000ca36800719de376401c843700da377412786c704d601ba038d46d000e33bc124827700de373c36783bd055a4f7a036c00719de376421b8039000a0bcc6f284a305d6374c04482f11bae0b34001826b28da001c67794430db90176003826b19dd00160318003000e33bc0da80051bbe42bc6ee806d1bb609ac02e406d800a377c03181b5094e033c013916280bb00146ef8063036a12a49cc80cf1ba6509c2f58de50bf60174a1385eb1bca378c2548003000e33bc26d94530c961d24419405da84e19bc6f1400580c6000c17c81b5000a378ca1380cf0216376c3c291b8800b00146ed800305f2001c67781b523de373c01b826100f61b3c38d80e500ba46e443d405d800a376c00182f923de373c0038cef04c200dc03d86cf0e3603946f2946d08ca194ca328009859e02c2002c767048d000e0038cef1baa000c0048ddf000a002c6e84005800e33bc12c8dd500ba01b4002800300ca06d41ad8dd705ce2114067406d9baa12cc00140058012377c6ea800300ca01740028de3000e33bc0da8249050209ec6e78dd100e21b1c851806d11e2374c6f284b515d101c60038cef006e51ac03c81b51d1a43a42298151015e3782004cdd50006019402e80051bc6001c67781b50bd619d42538de515d2136c6e982db033a37440f5800904920a0411d8dcf214600dc36392211b9a165c6f0816500e211343084009836a00146f18003094e06746e8800900ca2ba46e981eb0cea17ac6f2805d065a0c9c17382ab1bae024437d90a905b20a548ba8ddc8123001c0b48cee801300146f186750006129c0d185eb1bca06d40328ae91ba60b6c8ed847500ba07ac004832905ce375c243848f1bba376425085fb07ae118c3b0870b0ef60a641ce8640801307ac0038cef04920a0411d8dcf214600dc363922106b60022001c05d000a378c0038cef1bb6000c04885eb0cea37940d08dd105be13640d181e5047e1b9c1948dcf049200dc0f3810f047602b48518dcd0d8e488211fc4750946001c67782e31ba6121c2478ddd1bb217ec21b8463215610820f2c3d907aa48746ee41a38c5213620d0c0050006378c0da819d80c609ec17288788333121426c410f89461d349c881eb1b9e1c246e940ad800e33bc22084db0b2e3782048c003036a02b46e9809121ea043c6e840ad852202b46ee8ddb000e33bc6ef843d000600146f181b50332374413d823f0c7e43d430a88a51bc9066602e800719de43bc3a7909502d3096438040ad9bb6377c24d800719de10f4a35800300ba06d404990f51ba2043c0568dd2821f06d41838ae8815b0b5ca39408185c61f7a001c00500ba376c04080cd1bc6000c0568671065102b60038cef058a43e2001c00500ba376c0408de3000e33bc0878ddf0006455c2588ddd21de1d4436880ad00f5000e24b8ddb00ba001c677810f1bbe10f4a3580030d8237944768dd1000a378c338843e821f033406380c1036a440a056c037058a373a040c0cd018e03046f1800719de06d4124828104f6373c6e88037096e379447890a30d8e01ec8818dde80f710f4746405d800a378c03d8dd10102376c2e68de50bd619ac02e8dde810300146f180811bbe19d425393f123fa136a040c00719de00146f180ad0502373c01b82490102125c25684b51bba37940878dd907b615ec215410f8972112423e88cd07ae3a3431786c70e76118a040c07b1ba206d41ad8dd705ce0202004c0091bad02be47a8dc8815b01ec6e880051bc602b40578de50b9a376c0878ddf0cea4e7c8ed410f815a043c1718324821f51ac0028de3015a02bc6f2807b1ba217346ed87dd1bba001c6778dd301ce376481c8101819a0c92073c5fb0972128401c844908fa0f5c07394330b5a44d2057c66b05d20cb2056c07b1ba200146f180ad0cd60c4c6f285cd015e376a056c07b1ba200146f180ad22ae0ca46f280cd05ce0b8c2e68dd31bb640e46ec85f708521f7483a861907a637740808ddf0c4a476a080c4a1000e33bca35844921e2) (ReplayFast.packedGroup 6 0x1eec3c1858e8b93172431d85cb0baa2ed41598ba10ac228045b692f1098617fc314806d15e62d1c33687b30f761cbc3c186570b1d19b634f85d5176a21cc43a86650cba0bf43168a810d7a160432a93708caf1a7c439887503720c0c4398391074e0ea41be81670b02462a32ac31f2621172e84185ca8c7718ec5be464b8c962db2326d3ef07e64bba325c2b3174215244ad46418c6a137231fc7570f01172e2e58b8a8b9317542e48bb50a262edc1598ba116da130c5d7864711ca41e431ed041095202dc2c4463b8566157c5d0413b835604ea2e4c5c90bab0acc5d0855f0c422df22e4cb970b922ea45da82b317422edc5d792630c6a1f5c36285d50be62a049368b6c8bab4a3c1598ba10a9a44422e5c2b30aba2e822e4cbb5175e0acc5d08bb724c24ff2159c2b30b92280435485510b950ace2ea82b3176a1a4434f86a1176e2e5c5d792630c6a1f543cb8b6d0c7a106c9ca8a808bab0acc5da8baf0bbe2db22e4c56f175e2edc2ea82b3176a498c3ea87730b9212e42cc85350aa2153c5c58b970a322db22e4c2b3176a2edc34986350b922a042f087ce8b9317541598bb50b922e5c8be854f0aea17cc2cc8bb717522ebc25c93fc8b931724357851316da0acc31d8bb48c7b144c5b682b3176a1a7c5db863b8c8e2ebc47286350bbe106c29b90170be62ea22eac1d50baa256a319c5510a15184e9e891470a15184643791ac89a710c426945ff8bbe2eba2f7c19d0821084610886d48bd7167496f45d586da2d6a0f5c21703d5172e2b28b8a8b9315bc5db44d38b3a176c2e742b38c3e18843118ba916fa2bcc2e4856b172e2db41f985cb0b3219cc269866f175e23942ed841b1ffa3f4c551912d1c721dc41598f788b97154492a45c98b2615b43108b7d0ac6159c5c58a010e22139c8de81850ab60f7445a410b821640322d2c4e7255a44aa2c6c2dd20420e1a2c3c4ab0cd907b617e81ec8a6f16749318531a74e460a073c63501cd133629b8889188e26ac2a08c948993141c17144ad80a6364a16cc2d91bd637b21e0c3c115d60da449a447d8c6a49449d385d0853f178499141ff853e07fa23dc0530a0e4184099446582e24ad2210c5f525010f0621083c1161247f42ae8b0a88b70b74143443f835e0eda210c42115fe0db449a442187820f5c82785531e9e46b40ea83d107d715c41f0c56f115d0f662de85f687830f042a883d6878304a41e089e887af49e41a743c18ac22c2a1cdc5510d590c6631a8318872b15844f5438f874a0c0a1bfc3370f7d0d8e3cb9182863b082c3c487210cfe16ca127c3ef022a41ca120c24f04810bee17d8c4f07e631e218cc7b70d6d0c360b883b8838b066c0e241c38296066c0e1430b8a4e4f22183c59d0d321a02182c58723490c0e1e683cb05df4dcc35e42eb80ca2a7a172cda708f6369214ccdf51db907f614c81fd15710b8e029926f08250b6604a8deb1d4e0acc75f42d786de0dac4bb4033806600f401f8d5c85a7005c014812e859f02e494642cd833644ea15cc02d2266103a0fec1fd05320fc45544299a45607f214ad2a1052a046408e8958852b26bc08b8b8884f33c3c70582b11e2d09be1c9839d180109b60c8804b031d09a68c0841e84c70a4c97c42618bfe394c1bd425d81d2012c0524257867a050212ad1670855094630b861d0655093e12d8f5684833d5c12c824d1ac908fe016861b054d08ee0148015045907b62f38635245248d20f5c31d0b890796260865c836b102428741a18eb2116a0cec02b003204b20bec17d0232046c501417d9492045c5c64169812612bc8ef40038006389c70d82ad1c4505760ae8e4902b634d20aec14902a2347209dd0530b11043e20d85d4821730ac2248db281ff188c0d140e78bb2167476240e581f24102058d3e51a9d02be19a820b06fe0a4c15c817d069502b631785df0cb9024630c83ea80f70a4c9ff407987de4dea039c31507a101c60db858880df06ec17f8f251e5217ec78d406d8c3618a4050400b8c5e168438740099a3e05540b2815c800f0bd48f140058b4a0e641ce89608007000c7d782b11ec5000e15982af1eb5000635c8dd10c9a37240008003000a2b0c6e794611ba647d413d8318800b375400082cf1ba60b448108dd0800319346e480030002001400591ca800b0004003806d000603ec0028ddd00121f746ed40058c9a372400384a1000901b6000864d1b92000c07c8ddf00171b6c0048ddb000e002c67740098c9a372400180070936128c6ef91cb000b03fc6f240018d7237440008249000602e412240018c9a37240038cef02a219346e4806d000a000c8e5806d00de1b443b586c7219619346e4819f1b96002435c8dd100e200046ea80d10172001c6778079036a01ec6e980731b9e421413b8de30cb6115487b84cc80f747a40e888e080e707a4853406d80121ae46e88071000603440038cef00ae423401b806c80e302240438dd31b9607d41c288d70c3a492a037c0030c9a37240cd8dcd239603440038cef0dca01cc6ec943d08a6376c8978de0800319346e4800301ea37340cd80f91bbe034405d800719de015c36c908d0d8e000401c80730276376421e8513227e376a036cdcf03da000c02ec0b9048d00266eb864d288100160cd8dcc800701e40da910b0db6001c677800328da001416682f31bca0bac6e982f11bae))) (q (q (ReplayFast.packedGroup 6 0x17c826887508621124506470190ba22721fdc151029a354216fc2df0e010f561ea83fa9033159440c484990920884451489f818602d42cb81da8fc720043f18804911f216c68788de90eb0194030805f23e2475443a8ee68f731ee41a8488d8306007400889ef025d222e032805f111e39f473a84371a3920f641e806300be3e1c12c8d8c906304a441891a2911304a43dc91a290df060c06280b50022007c4374887915e0f32437c3d1058a21bc194422f818a02d400882c50652187c8b742298022007c1178228910b185c050422f8022007c117486f8c3e08b241ec06300be120e1358482906b10dc79f481380ca018c010801123fa2184310861f082220d440087f707e6204a41ac36f1072150441a8f7f00c200840088411107a0fcc4378ee090273e544098f9c90df0dbc7bf886e91072184440c011003e188c116487f8526227a43ec41b0c5e36da43ac4491a6121ce032806111aa236420d862f1dd921be032806100be21e42cb91d490c746a40c14861830602d403183210bea4972429c8d30321212e0ea812c906f238c3f687108d571aac2a886850a1520ce317924890631a34287418d814e063240dc1c10b1d1f8e85f880c8fbf0ce4834454789c21a642ce83f5212d060e0c185470fc617d43ef47e3818a030c3f183b7030620c41b680c70c9e20240c1839906da2014031881a90631f8c0c1836d1019206e31a881b1d61205e2ce841b0b621e9c8c147e38a8e1f8c2f9818306da200482285470fc617cc0c1836d0fe201940318061004200443bf91fd0aa23e5420987f907ea20da3f6c5510efd1f8e0c187df86da1f8a2a3c0c501861ffc1db818300ca018c03085470fbe20cc3f684430ffb3e4476747ed80c6018402f8d6d06be34b23efc06500c6018402f884b06ba0d6c69384431d69151e2a3889b06ca0dac431866d1061151e2a3836d0fe1151e2a3836d1009151e2ed884b1065060e0c1939310c1060e0c187de8907094c6ba42af84a635620c1c87d0ffa031406180b500c6018402f88730442086c442832b051a1fb443a818301620764094888119f2151c1fa8ee102a236a20c1c87310ea08843f6886f0ffa02d4062821b0656214c442887d00be008400884ad090621e41fa88810252205c051818310fe05446a28cf5055e350c30d919890ff0194030805f10f7349421b8e988307018402f815f029a060c678487980c2017c43bce831a5e21460a68d4889070084439822110ea12b43f6886f0ffa223443e88850bca086c42980c3016a431c0ec908b02521254440845f0c36222c0b78851090521d63f6806100be002441d8593117521ce031805f050e19b43fe80b5018a0cac3f6862910df221443e87fd111a031c05a806500c2017c010801110fe136420883f3097e47fc8ea4851852621da425c06300c2211e1ae835b1d7921162d082609067018c03087478e8e3e623fec0c501860194031806110fa1dfc8fe88830ffa1a7c1db8887083620be7c88ecf06b63ad23fec6a70bea1f7e417836f0fd91f3e317865c8f7b16742ec85b0815f1e1c3c8872d0e261c9c057438f874a4ba41c746c18d8236fc9c5900e8f773e0412c8d868f731a3428542ed85da1b6a360cf830d8236d23d5cff71fd217ec7da44f1a59a13c2182c30526e21a8a0bcce0919fa06040bc8dfa8f531274847478581de0f423c0c71305691dee04b80008a5b10d4a1443fd8c320a6a13ad005202610c480c408b84ea434201fc481007e10c41ea852d28260ff2042c0850116381a1dac0bd1aae0ed23bcc35d1fc902260448085011638821dfc3bf07863b1a27ac68f09ea13cc01742999bea0a646f984811ddd1dc676c8ecf1d821ee4768449b8936127424c900a8ed3099491047679e923d042e68f188eb706ac2cc47578b2213523a8c1510292345a3a7ce4302b634b23a6c21b06a9128e3d68cd885ab06bc1c1811080af037402b82d509464232380c0d324751bfe38086ff141d1d2e1af87fc8e93016402d8ebc8e8f0d7c76b473f8ace158c51247378ace2672390d1b507611c562d384710c291a260be890f023a2572304c6890c12156a24fc0f909b5107e24f90ab083d1c3e34684e909d6326c8d1470d8bb616749f746f98be61a9a04ec09d216a1be2384c39917a11c1e22684331a3515162a294391496045c5c74703804604b2380ca070dff0e4c1ce8a208dfb034c72846fba526292a37ad02923cd1bc6088907102e91ba650985650aba285a373c27b24960b2a372c309062e30622eac5d5183e29540dd89c28dc727144c381bf121d1b8647f8a11038228a236fcbc317d91b7607982868db71a1c34682a88db30434a2246d5a586116229bc5d90a6d1b4634a86b08d9f50946be46c1887650b235cc46b2841035e06b93dc8d6f355c51b416f8b5a05ba24fc49f11a1161e07c85868d031aec9f4467f81a64f4a12ec18b04b919d62728efe8cdb17cc9da4657802a437a074c0e92311192e028907e8c77170414085f6833312940cc410b821630ac22084390866369a085c10b0c7611342228db08c773fe42298da28217042c7fd42558d061a2c12a45ff85e209122eac5d5037a070450e45d5921a26122e4d2c3203d0ace1598ba10b924bda2e5c6a1197d17262e485d5176917261598ba10c522bcc2e48b5b12b607045b686251752192c26185e5204a) (ReplayFast.packedGroup 6 0x11de23b85670ac230e223bca290abe288a18bc309062e033a204c0bb01960762027c04f11a5030e20480c3074a4ba442b40c3818641120c1c205040e2da2061c409060e030c2a881830a0e11dc35d81910ab2125407283d08d770c1c0c185030312030c246855a88ef060c204830701861a7c28381d10f92410c6fe82ef892a12bc008418381860c1c0c18195031e124c2ab850e84bb0f1c1774183911a1022090ca7306d2246a061d045060e102444a80c31caa049c090869f0a0609740c883cd074e156435d8581030618ac9f080b50c29097618388950186049c97684088187411420481d509aa1a7c1839083112a1f1485b825d03a204a42838dfd10f2004425780c305330a640a8801d803a36e423b84811a092256204830709ce224e287888f911a065402792ec911b4b5c0e8888b8d3e220e2c0801090e7508c4244409881221cc440c97706d22d3243cc9910abe262a439c4090a230d94288434386861042288c36d1299102618381290a224b742ab840910e621d42af836d131521d61b689908a2304a42a886331112144427480550822124c2ab819290e72fcc2af8bf890df0a2c8a4828880930a2c1448049229121a602a916e90c7447ca0e44098252143c906901d081220b41a848618efe4a2a42ec2d306a50c162c283048e7f1cfc61b401180224dda27ac01109e90e3e008838e89e30044278464b8022192a387c0110e1d0bbe00882ee8dcb00443724857802228da308c0110c210c0e008830282d300440b4430580220c12425c0112375001e00880068e8300443a046b780221ada424c01126e120f60089346907700449ac4839802240b241bc011229d20b60089334881700442054819802247ca1d6c0110759204e0089288901b004464d480980224b92402c01125d5200600891e08ff7004489247f9802244f23fbc01122991fc6008910c8fdb004488147e9802241ba3f3c011205d033e00880ce805f004401747e38022409a3d7ca9106ce2d320b7c6230c2e05ba3c0c33926a91dfe08e811912991c061fc898a8c7718a430d816e875315bc90043478ac2311a18cc5650ac6288a183c56f26490b962be8552857715942ae8a28845f159451342298aca23fa0f5c36d11fd068e70687810f21060e008830307524ddc9c39310818f086c18a8355051e031685b83d081870da45b040b58022446a04ac01120d5019600881ea80c706940c281d880c31004284405f83de4fda00fc011024a4cda00ec2e51a01004600f8183003a413c06183550efe0f5c2a8888d0022452c1f091ac803b1dfc8fe877f030602d400e801100be154403280c50b22164c09986a710761fa43fd921f0ff2222c27087af06920d1c4f7936705f2025416380a70fce189415d8801100a1c4c183405f8efe007c0c18063208a1aa435686850bae017c3fd880d100a018431987f909c2031c954882c818f411402f880d0fd20ccc35488050d221ab440492630fa61efc2ce921b100101863bf8183003a0044099812d13de46b441b82f907220c64404405f8efe060c030805f003a0044004884b0161031600f806300be1a94145882c80cb1dfc2a888d4803f08040c1801f00ca1dfc8fe87fb112a204c1b788c9107219b446288c30bbe2174465869f208a15440624065803e21a48fe877e8043176442e401f8306007c03280c70d5a1aa434285090b820fbc2eb8691208a080401080110822238c30d92130c760f2c1c881a304521e1c81487930d6a23a447988df11dd08a62dc813910e6236a0d1c1831156226c38088a6818f1fb400f4065803e1fb435685d70d521a14822801f040214242e088d11e0a220200fc2010306007400880650efe007c3f880c7079a20ec1c8812f11721ffc43788ab113a3f0c33688a7217e226a063c8931032060a00fc01f0c3e220a00fc06504521a9c67c80c50a26031c05a8011003e16fc11681a310ea3dfc45c88750306007400881d5025e08bc4458629107a052440484bf0fed03160c186a7018a030c14083cb111a46d442b422980ca144c1008183018e031406180b5003a004434386830d3e0d44097888d03aa46b475982c5115e21bc45c88630722324c12488490c9e1f8c43c88a509b20d7c30d816f10e50196289888f00ca018402f801d00221dfc09988d5113e1ebc114882d10c222ec46c80091f2a39fa46cc5971d66222a45dc065117620ec35288051f2a20242ef8e80913f060c00881d513de470c78588d284531a9c67c86a90022007409980c7016a007c3d7888b113e08a443185f3034608c246ac011003a04cc3bf81830fe2224c41d881983aa2062466c4371f3d223e44785351f09223e29a8183003a004435686a90d0a1a1c45d81d5119a0d4409785090b82223c44085f6911f060c4668535003a22ec0ea80110d521a1c1a8812f0d5a1a1428485c107de1a442eb9045238208040108f05050210441e5861b0722234446c86b50fa61f543c48797111e474c44d88db11aa230c46fc5a123f5236629a9045238222ac2a088ca91a3060c402880d1002217440448cd830614d445d81d50d521a148e0806100be0074008812d0c6600243fc87fb0a721fc245dc6ad1173060c1e8828110dd22d669c815f1d4122960318061114a057c0a88e90914b018c030805f1a4e05346a0474b8e963a9475548a391a6065243cc87900ca)) (q (ReplayFast.packedGroup 6 0x15745784b6d8abe2f4a59fcb3f0aba2d0a50fc63124210ab61568b6c9437287c46f8a1a8ec70cc43b146bfa0aa1afa5d4c59f212d2e863b483509593139c99c4a1995920d42434cb9710d101e603c9178837706ec50c4b97a68248342028838971726c42b2890e95132a2419c904f236a4ad4113834690d345e4094886926811a2663b855f194905f6344817d13612df65918833196d2c065808c13181e098c5de47cf89861f3a57ccb1d20462f6a52bc4c318fd218652b8bcc8eff1dfc43089f29583030c6284a3f8aca28fa0c6c14323224eec05b81a70319295e57c8833179d102e110840a822705040a1810d02250bfe67582ff1665286650f81c114ad21ce50c9275249a306a418c42b07ca1422269c62f09a602b23b4c68d15811c3e1d288728817102c9068830870300dc3b44087a41a1c3a042c08701090bb61c082ec8393036c0e442b9802e0ae25b6c0dd21cd237e34c88de907320e45174a19943224240e08a50941f014c8a546dba7764dfc0a040a58e9a04ac9bc83150c521b6c052924b141d2d6e60f855d1821102e906840a902b012c02286e7050d029618a874d043645e409586db0dce427c05246dba702086c14390d3208e205405c86da968f40047e68659200d236e46a88db08e52c2e1fa83f31339283e10d8a0f10292c161fa83f317a50a962b3899e85130a94144407980f24d021dac0bf07692bfe35c862a95e74c7c66d4ae9996215746684ad7a5ce007a564c68d203a2b0252eca5d19992b0e2498194901b22ac406835495830cec45581b510592ae631887b30fa64ea432f44eb8d1a13ac559c4e901291a8e351858510912a9e4df8561121129762b08a5c953f26b42b289089513086442e416d816e05b2468c8d11582157c5594a87973e15745c44a8196f6158c5c44a29997232f4590807b17b920c609488310a1e089c51449f793ee0cbe161832e94cf05049dd84eb0a15294e0a193b7034e0f3251fc5631201287650e855d0aca294a50ecca30ac22912477ca3f267623ba50bca17143929265338a490ac2329a533c55d0aca295a52cc63119c529564848567134505ce0b9855a8a5f14bc5e24a4b9bde0a32521c5a11e010c162c28305016e07444094a2b981a306a46cca2b1485229645288d918fd290e9428a42947f4cec5224a3da0a64cfa324c321051e0a3432482f107950b5616a81af026f04dc1a84a3ba61e4c3200fca2f043e085400f4a379846157460a4533805613bc2994a318d1a0cf42994a2f869e0d54092882c803f20b400f8350945b28b45258563147d28b62b2856718f5277e2b0855f13bd28ae2b29282887f0ce48278a2b087e417a515c339209e46641c34a13869e0d4411d8bf090bb0cec42e489fa83e227c65049e1942627845604a2984321f8a1d9c3b3144f101419d88aa9447393c6888da3088e36c2510c82d11560d42088c4e50ab623242bf8110943b31e42b38a48942f15942b18a3c942715942ae89e2942315942ae8a58941f434c1474a0d995e15746674a098abe2d3a503c2e905192806083812e93ef01340288194917322e494a89f693f702ec05149eb862a27ba471c8e31902158c65149e993d2329c2af8c7893d3157464249dd98be157462749ab8446085c01747f7879a1fdc2cc495b816e0ca2486cad70aba2b2247ac56513b923ce48d8299154106fe8a181bb037e2702478cb2b0aba2c7204bc9091346025c49f48ef8ac628ea476c56514b523a62b28a2c91c715742af8c748b6f49a42db48e1805a006411648a7914e332a46dc4af11a923662b18ca082db072c0b6884c91ab139c91248d18aba158c55b48cb816e4c72464c4e70d1d22ae09588aa918b48f4461d4010a1522ee88b91a8917315944fd48ab824600ba453c55d195522962af855d18e5227ea0f856514a122765b1855d16cd224e51785651899223e0eb87af863e0f4239fc339069e087c82f91b5068f0414097431986321cfa15dc2bb0aca0d1a15dc2bb14491c2647f8565131918460d4908703b5152e2a59160859b26442ae898c84df06dc45741fb83aa3a2c30841eb806e0b320c1c18304de2eea0c1c3930e11030e06183070c4241140c1855108ed060e0f580c30c46185c96880c3060e07ac30b86210d3e420c311927f0f5e08ac27385831126050c1e081fb03062274103889f06ce2cec5b2888f1299227e1b382b2913b2a24539891b154a2ab4105888e83070c1c34f80c30c4607ac30b84e703f649fc31087af0456224c1e090830b06050c5e58aa91326318462a8183111f04e41498ea683f707ec15347af8252223c9a046bb8a2225da0f5c89f03d61ebc28881eb8d3e15bc18386bb113e16948bc81eb05ae227244fd287018522762b08aa69103144444041eb83d6284243ac6231109215e02a87e28d77188c061c89d0ac2030c2b78990818722742b083070186215c43a86bb0ade0da45b3489d860e030c42b8875113a1aee34f86b7208a154423b86bb0c52186c19b878d06060e4444f856118be2c2c62e82930b3e09843178c5a913f0cdc51889e9145e0a4c2cf82610c5e28b244ec9f306d223fa44dc2d902a633ea44ac31f061e033a446d3f30d7921e63c3879d25fd21d651585610ade316242bd04501860c1c2a88857060e154406181eb0ac221d242bca110ac22fe23e4c56113211aee50485611791) (q (ReplayFast.packedGroup 6 0x42c4494abb94460a0410d873f18fe154c8228c749447288c55d83d6957b2b542ae8ac69577288c55ac6ef0d59288e2a98a23209e2aec2b78ab49577288c544c34f0d0e1a9c31385f69447154c51186ef0d4e1ffc3438a1315122ad62c9895a9447154c2c982c507a1258e0068a4691bb00ac00c812e919b452c1aa47c98f9223fa457cfa1086e3e9243ec0b90192076a27acd57067213d23ddc6c106311dae88b91f88e2f0af496d403f894e127a006c00d182a00fc356847918fe1ab43538687069e11e41a88051025e041479c859308f21ffc1e68571115d127638b8c6d04b6127238bc27104b21eec7d685fb1f4d00fe006871707ae17dc01f86470db315bc2a942ed84d6099412c8f4c807f0f5c60585ad07760d3c19d800d04860f5c1aa83450db20bb431385532296189400c803100a6012c466859308564c243b5803f093a00741268abb15422af443e8ab48ed71dac67c82991d0605446508aa0919b311c2cb83d0807f357c6b38cf71aaa35846ae85cd007d20566af8d610862357238ec71d1ae91dae13282591eb23d2c2fd8f528e3b35bc2188d708e2f0034377c5bf0bed002e4cc8995126a002c4b1449784b2065e0cb8449087a3e720cbc8cd1f4503166808d070862340a006c00d0d4e1a1c1a78351032e40fc0624197832e19b400680c70d4e1a1c1a7821508f21cfc24b8278898f43c4600449d9ad235ca24bc6ad01860b562c9826f079909e614682dd079500360068229850604261aa80452295003633681970186191c124800d27e2205439f8709021205940af81510db608a41eb835510ba154c1e08c85054e165c315849104f609e2114c2490502087c13b83d1079603dc30880a30b2e37dc7748ebb05be3be2084c00d032e04241eb85910aa5042633687090186191c14083d1079603dc0d4814303b60b542cb82291a6d003633681970186191c124800d102a1cfc384816502b6057c0a8881f0db604241eb835510ba154c1e0914b190a0a9c44780190062012c187827b0856125c13cc2791d323a8c16f8de8892f162c1e381cf019e18ac24b847511ba3c22084c8150db61cfc33680c304920a0410f827707a20f2c3088bf5111e10b4051803b02121a947788ec91dd23aeca238ef8807700047268e4705be38fa006c66d032e030c3238249077600ec1eb86a9050209dc10d868707a20f2c1a887c50e7e1c245fa842d05aa317c6e28d771b66003438c42d598ae05546328d3a838f36f40aa8d34807719b40cb80c30c8e154c40a873f0e1200ec42e8c850b260fac1e640d79b020ac46ae403b902a1cfc447858b0d4a19b412483bb0502087c9a583d10796028c08481cf05aa050c0ae8c7b01ae18ac06c87170e3a11d4369876b0076131c24e8d20832f19b412483bb068a31dc2c5888f19061ffc35686a7018e191c36d86870e7e0d3c1a8821f0f964d2c09780a30056104c21586c10b2e0f341e8862b090e22bc0cb8a23038e057c0a88e83089e3a820e3c3750e521cac37786cd0dfa071c70b84431c25071e06d81c6944731b464a8435197d1b0651186c0990719b440a873f19060f5c35490450502087c141868707a20f2c1a88bf5025e10b401584132086042a67cc3750e561b3491086fd1bd20d7c7054cf59a6631660a68c58992b36046d685fb1b49320e63b888f19061f0464a4cf1995e33be0a88ca123a932be6578cef08623e446984cefa3aa0d746ca4cbf9b5e36dc2fd8d8290a321448ea4c9598ee32542c983cc996f0dd439586cd00d61bf406f8e37086e38ca657cd7506b6366a64acc7719060b4c336888f0d4a04240288c85061e004c40a873f1929328622484371dcd325664a8c9b836e0ee264ac5790021321622d83ca821304bc19e810920e1320e63b8355050231fe2c983d098ab3154366872b06ea320c0ae40d781ae31ea01dc1490076504469140d798fe052469480d71a55320e0ad8151279d3206029805506a931567128c550fa205449e7815c98ff344c06b8d1498f733c40a4800098ef154c23c83d7208a205463b4c7998be389437e806b007238d263bc73f050231d61e88c738c220f2a453c5df0bca229a636cdbb1b0e17ec6e34c5f9b7a363c8ca8dc498bb385421e8e1298b30d7c6a04c559c4a1bf43e8800098a33df470f4c4781f245b2622c507185646cc3154c398f96411c0958354986f18c426e4c2b8a0e2e862008ba0983713ac284850b0802048c60cc7690129305686690d106a9304606680bb20a6481a606c0a50cda413c8da821f042a048c283880d0c5618f423584951196028a605c3cd079603d488a4bef8d160fb2117cbef166908a66058229027208ba605c98d02723112602c5df139130066328c6c97f3127c93383d097eb03348624bf1836e01c406683b883c70d3c1a8805103c52fb665990bf19752f4e1fa84e1212d2f4666c855d19712f3e02984ad005604ba5e6d05324cd2f2e47583ec941f283c1aa4815862a1d349bc821b102a452a564cd1918d5256e1e883cd115e0b9c4ad4a05940a15945c74ab789ce2b241ee855a93c72adc2b389e28ad315a439d84609793030c5b843bd877a197a5e2d08b01462f0e268859897770bcc35e46898d12158c2ae8c82826f45cc09b4bb78b4218e496f4bb58ac60fcc5fa4baf975e300c2af8c0a975f15742b18c049627158c5894aed95da) (ReplayFast.packedGroup 6 0xcc006861b03da0d3c82783d70db61a2c19d855109aa321430e827b269e0ffc10c847687ff109c60041ed801a00cc30d80390cda086c10f821504ee0a040ed87e307a20f2c36d8a210b4e14242a886a509aa414c347842d0672184410c80c2807300cc30b8039157600ca01cc0330c2e00cc00681ed00aa00e40ed87bb07fd07c635386ad0d0e141c1a841ed890e00cc30c800d0db608041cd86a70c361ffc26a86870d060d44095861d045a489c47080a918821b040f68375053216942ac81f08b4b04ec4ad4487a70600ca1ffc61b1ebd07b64cc89931336246c4ca81ed126900e630e803380660d5400680390643141c1eb40a599ea05440af8e9b1d2617ec75140338066029419083ff051b17d414643ffa52e085416e40a5814a076c019800d007201543dd86211ebd08660cb835f04274754650848680670294006803900aa076c3dd80a503b60034019803900aa084c37e8c1b0c55084e283835103b620b461584050c5500e600680390e21076e6ab878c807300cc2a8800c8067029400681db069e413c1aa833b0f1a04ac510803307ba2352019c1db069e00cc052904f06760a9c006835502560d3c31080a90676413c36d83bb068a4ebc940861f0cde090c33883d10796239430880c30e5600e467d8a690abe29b2019c00d03b60d3c19d835502560294827878d144200cc51384010c5500ce00681db069e0cec1aa812b014a413c3c68a21006619b457f41e7a4061694428403383b60d3c346868b001a0cec1aa812b014a413c3c68a2104320f4c36d84f707760d1460886670c5602a42d6842d048600cc23b40c585da054448d4033832e00e440a80c5049a079c01982130dee1d141af91d51a6a12041ff466783b60034827834f06760d5409580a50f1a1ae451045a5829a121e8c38d30843313545fc8487094e0fb20edc1db0432125e2fa86488433076c052800d04321ab435485f10d0a1a1c470862106a204ac91e421983b6029400682190d4e1ffc34386db246218841a8812b0a0e02a430f88e1244e125c2d283d1079628f433b45a5885618843339309093b1b042d2849d11e5169661f8299132d125e33983d120a61f3210cc1db014a17c400686a50b4900e60cb8cef092e00e20edc1db0d5a411455a828102760f420edc0a5001a0864110821f042a076c14087ff103e303457f8a20844f4fc424383ec83b7003405283d1079606a40ed80b31442089c35b8afe844f00340d481db0166303430842198d9a170c3668227043200340528c11085a2fe42df86a70ffe1b0434286830d221bbc22f83ed144220466ab88108ddf131c377836f15562ab44278ab08ddf265c4cd884f13291b3600680a518222fe410085f70d9a1a9c3ff868706a204ac116802d08561b043e4836f0ddd1eee10c840514411cae0cb8253092e362c7e584311b111b3602a850722dd029600680a50d9a188c54446cd8c4600343668225014a1bf62fb839a8d9b188c36646ef95522ac45558021155d1b36112800d014a17dc16286cc898f131c56446cd87a204263ff813a80bf12f426189a6801b0034084876b0019001e41b90670c2a001c1e8400d801a185c3dd86ef00be21746424375818630f201dc15102b600ea02fc00d0dde0884605805f0c360c6216fcd7702aa349a12ac25502ca05447748ef905be37da12ac16502a23aea02fc00d0dde1eec10f821b00be2f341ba810a80bf109c215842d23ba095401580cd0c2a04bc02f83ca86eb1eec4b183d080730dd439586cd196e1bf401c4bcd8dde2f34006861b111e15b426c4c439ae210cc6b74bcd8f762f341e847bb8dde1b6c124800d07760d14190831f062a0c3c3dd885d141e0d3c82783550d164d3c8a580190062012c620824707ae154c30d875718860c646788cb7195d310e62385790e1d310621392c70c291eee377821f05021a9c3438351025e00ac2158221001a186c2068c5f0f7530f66218c41187a008461d4c5f8dde0a0400683210c361d5c3564c478ae20ee2605c61b081930068ee86148e531ca46ba844d1f3d1ca622984451add1c6656a91dd06ea1ca439587190d9a31e256ac6850b4e11c41f64ac79f4a3e842188fa88ddf003430b86ef001a2aee9c1928081fb03f48f5403980720d7c6f846ef8dde0034353868706a20144097861d0c3208ea511c8f70aca247a38ed0b706a9003638e800d250122ee7a38dc302963bda45ad005200211546d4471d801a0f5c4b1871c915f358c7bd843d1eed224e0298412801b003444988bb21a1224e4578a23001a1a9c3438649112522be457800d14463c1445a4a238c460032457c8af12c7164c2a948b58be21aa43438a12915f22bc1a886870d4e1c7638e800c915f00348d4831b069a224e30f8a1290b321646bb464b80a207cc347864b0b4608b242ccfa108923ea238ec67107a10fee1fd8d75087235c21fdc44108a63e8a16ac2d504a609646c742d59aee09ac7c44229915e35da063c0c706be0d6c76a40c790b23e5a006c00d018e288c35384790d0e223c3e5834e818f00341148a22801b00345118963018e1cfc35686a70ffe1a1c1a7821505aa09e21f5c3fb116900365118963001a413c1a7833b07ae32141f58c0a832f065c38e400d9446088410f821b05020f441e58abb14461cfc00686a9208a1a1c5fa8351085a04bc01584132086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf420cbcee308623baa01dc00706aa42dc1e8800722ca0d52008cc6118c631a485f8c6a800f001c8fe80110c46189c01d881f10210496049808d0fea0a64448403b800e004490b85f708a2007c10d8315005a3212008c03b0c3e00ec0ed84511072168c00387e70022031619c86a10d1d004601d8007242e065c0ed8451007620e400c8625024a0f440e880a7005a0f2c833800703960c6c26a9217238219b43f386a1273a168c347834d0c3216f40088bf5225203142918218818b131c1e08d09018a0b620cbc5bf06a9049601d866d03b611443128007242e47043f386a1273a2e5c09283c70b7a148c26a9305032e0d6c0194125800e15f44ad403b845a00ec31083cb03b60f4422881d1000e0c144428bf509ae41ec8e081cb07720bc418d8523081a0864982403b800e485c228803b06a20494094834f045a076c00386a107a245140e8818b20820bac3fd85f685d713bc458868f092a169c315403b800e485c2fb85d709da0cec19c8331045a076c22880070776092400f8c8504020d3413b91c107a20f2c29a81b90396074418d8391208215cc1f7840d05d6302c34084930d46064c0b386730af61694263803b1a42052469d457b8af616e450684c30b1e18fc333457b86721e1c3c7872d0eb2199c261857a8ce713a43398ccb165233345f1862f148519ce2dc878720521e7483e8b3119b62fa41318cd68ccf0d1462a845c8ae715cc8e040118d0e161400845738a4615ca2abc55707ea32946518ca90d36424a2b9c0190d164d842ac846b260d13b6228907b000d1236261858e845b001c90b8671091a1144003857306a20494333822d0d4213b40f94667800e0a0490b4573891a1a1c2b988548c972b0462691b1178d15ee2ae8a288af32f8c6668b29236233422aac2fb0aaa0fcc1fa84c302ba26722b9c68705021a9a246c34f0d0e15cc2464577995a0fc464545738ce21a9a246c34f0d0e1a9c24685f68aaf333c1fa8ca68aab0fcc1fa8c70891b114400381db209e0c7c187848d039615ec06744e9999e128c5f38b2f10fe3362246c3cd227206dc351845683cf33bc0f3445188a247f4003445188a2188400386a10d4e420c228922d0c4a186c314857b0bee1cfc2be857f08ae21f44008c7288af221c1e84451800e420c51a444b8896099412c8f54889735841268d7487c310dc7ba42eb99020baa1bac72910b10c6e88e937f02790b0e4e683f513610916283938483e3033405d832882f715dc2b987e880b7016c18d8457089611446d34147a67a3df485d8c508067051c019843708923f820a3cfd91b2a10f47ea41458426051c9018145038d055e67988cf086e380c000815702f6395a0a5c8991cea10dc73e4147828e052c0ab41c7908234720abce61086e398a0a5c1570296391421b8e46810b1a5c61b405b8636016c22684451b7d016e6d584532005003688b871c800f0034003876b06a90036003800d024a42dc86687af208d001e006805b000e067c2a981d513de46b40e391b5010a063a0e3c0070c4a0034122805b000e067c2a981c7069a46b44f782e70c3607c40c482c301d63ce419482810ffe326a0f8c00d00b6001c0cf8553024a071c4f7861b235a0b9c1a6811f1d1607540c881af103218a40f887ff170a0ee20f8c6a50502451432585550929071e8d689ef1d160754517904f069e1a3434580850322124c2468bca833f48346159340800f0034122800703aa27bc0f88125038e19b40cf8225065e06442df87ff02e2256a0cfc1f1024a067a0f8c9ef03aa0d544fb9366838f0034092811f00b6001c8d689ef05ce3a2c0ea8245033e0d341978191035e0b1431580b5038e1ffc18641c78d4a07540c885570d1d067e8d689ef03aa413c4698191010b06bc1f04007801a016c1228553241a04a49a081f122f22e5c9798351225a1a2c0f6808503a2067c3a68281188a0f2c003858117e1067e9a08b970bee07c2042c1292682320445183d080b71ab41eb85bf001a07ec82283d70d5a09142fb82810796016c0368bf080b71aa435683d7048a17dc14083d10d0e0d44006818b030a207c3fd821b04ee09240fd8129099a1b6c10083bb068a0e1426a862b0e322b5421391dd010a0a641ba885900b612740a8819f038d127677891c51a6d1056906812917410e162068415225a04a444488570a150c6e45a831b088e11246e1431b9b7a113c80c42458c3e09140068385063648340f89179185617d43118f5e870b0914006861f070a04a444484e90a150e1630f824506371884206424591ca199c30b800d2682154c0ea8e8b1f8627bc8d6831b06460c4c36d82450ce61fe40db88130af212bc5fa86210672413c8da905f070a19c40c4849c8ccf1ab447286210cde00349a081fb0c23042c98244e989d20154275c621082100e64cc898b09822642019cd970862366a006c00d006630e460a831f0f0900ce01986170071121e0b281551a6107b6640809307ba288201cc1ed007200cc00692810d4e07c410f82150d0a1a0c45e8a2108e223941f64321907a23520f6c1ed001a121c1908354890f07b464080390cda0034019861b278a105405a84eb225a20f410d828107a20f2c24390450276223c2b680068b4b26644ca89930042266a0cfc1551b1e34fc6e2819f0f51121e9e28507236a4f2a02fc05f138a12fc4d041ed8072) (ReplayFast.packedGroup 6 0x2a4a1580bd88623f72054c43b086a3f62051c617265101ee216864f00f6060c051861b098e3cd40a68ed88147060c228407b864211dc297942b0ece05340cb4061867246d41a38504805f195c09e4011808a001c12480110672413c8da9381042a088410f802f1e0a0184097810526aa1412030c6a90d0a0ce42c691b50ae6413c1008d571156048c284806107de07b41ed882500f6028c47f85671315028e31586a90d0602a420482cf221e193c3ad86150a0a0edc14880c707f6028c1af93e708823b3a054c6a90d221ab42eb8599095212e426c927d018e29542dc80a30f0e1e2481487b30d6a26244a3902513b1028e1ad835d1d6a1104693407b81621024167910f0c9e1d6c1db807b04aa0b7c063835b057501ee063848702aa059421c8d34805f01140088339236a413c10f93810aa204bc082905f0c2e004419c8007236a413c10f80450aa204bc0828505270203241c6905f0d9a292c352860b020d004600383b1002202cc05e81d901450046017801104360f5a008c02f0aaa19b40548007005e01148fe86ad1e0a0f5c0f186a90bae080413b86910022077c25c86a90d221ab42eb91fd076202c4063800518ae302435a87d717161b1426e90250c6a2502008c8dd0856224c1d8810b018e315c60481830d6a0c647a787d30fae186c39786c5002201ec430402f808a164c01740c5834e0c6a017c00701520114062835506a20854110821f0d0e0cf401791fd24fe050471e80050d72080422840c5815219b45e7804523fa4eec0548007076203140c186db0e11031602291fd2776011400385910189055e2ce85b10e1a0fd45828393180502a607287b901ca048c0b9850902ae0ecc05443b585763b540a88d9c857705540b28d2c82e71a34559415788023062072c551008903164758244808b001c0ee80450166355c1da81db0147006c8fb808d011e38f40028e010fc1011602280a30c5228d2051c04527021a3419c833b0e9a22ac051852700c202a695988d4814701143a69381067622ac10d868d06721a1c01d8007067a0774283854d02821c6437b8623012f18a426a4045818a028c39f80a3018a025c2aa80451e0a001c1d881dd03c602c4002866d0c8e0f5c10f812f20da041c35084cd1e623fd49de85d50c621b8a04bc0a3018a03941aa835102e6087c19e82150a4619b431f8553000e0ec420680a902ae025c15d415789aa001c1d881dd269214ac09e815726de060c70084c70dc23cd2072c0a301ca011602281732295039605180c501ca087c336812f0aa61a848368a0081cb001c31f81e305760b4c0ee8a0f2296012c51a843f01ca410402e8286887f001c3774311819219020f1c2d3000e078c84c834d051b032405b8640814703140518601000e0ce421f904f017230e418882150b1a0a32300c0a31e0a028c340860106a11a063408215043e1f8c05187292106188498c813725f51ca63408215043e288405180c50e52076c81f828326511ca6283802b000e07748ae86f70e311a0621080a28c031a1c93f45259e56053476743218b4608b421d84471fa908b6769814d1e5d028e0628007045a413c8da843f042a088410f88ab017203343f180a309b60c84030862a8643141c190846b0c550c8624a862a845b08b419082830d5a0c840ed80b7026e08b410a821f14420a0c3f18601016e0d34394852525f50c861168215043e288434091bd0056085410f87e306421422340c22d042a087c510802b0fc61a048db883d27951a06003822d0442085410f86810e3228843f180c503ba141c39586830a9a18ac11382450dde27ec216472b845a0d3410a821f14421ca645488d4845b0d3c343822d0d51149e3468a270a1108b61a7822d03b61a3405b9173016e153497d422d869e0cec41f880d06aa001c293822d0e330ec40ee81830db61f22116c00706aa0d3c2938507067607741168287048e153405c80cd09b610b4122422d800e1a3429385070d161c6401fc4d5007e08b424f47198a0e077437bc24507c62352293c52727751bbe24a87dd04890fe626a83b103061b6c4c5898d0072264c1fc8fd88db71b6c0af814d1a591b6e74a81511a8d00ee0ed90d301e202e401d463f8aa61a8493f40c58c36031451a4555a4f20d42276c5e50bb60db461744778a5e176c36f4245876200cc0f3800482e70a0c23c409789aa077471e800500be3f647158555012d031630b863f042a087c51087e3000e03140888339236a05cc46581da82e700ac0a085a70fc6077423881730b124d4425980cd07da186c1db824501621634063847700be0fec1ad835f1da5044601584ec818b18fc10a821f1442169c3f180c502211b3606480b7065515ce9a490ed07110446510857306a21a1c2d3847102211a8e483855f12011a06510802b22b9055e1d881570dfe00ca2b9c573144119de0df89828ce7367421b8fe28c7f18fc333c61b14691906195940e8c7f0d3c1aa904f067615cc45545a59e423cd432c8f2e8b473b5c0a68f3287ff10b49a283fe8af721241e5457388e22352291c6b91cb200ba277c63519a513b623893ca88cf0f2c1e6830f039e033a228c8d9142e23bc85f8a2c877344e438a43058d261902175c2930c720982154c5a70c290a663178a58845b119c1f641db8f96411c022835480770b2c30e82a8800f00ec003903f001a)) (q (ReplayFast.packedGroup 6 0x63405e861b006a1894003803f0305024e2ce85cf0f4e16ca01fc6df00f60fd423b803d201100d605e800d031a186c314823f000e0ec4150803f082a100c042818d017a186c006803f082a0a8400383b1007a00d42a984cd1fe900f613a855d09461eb42778af2806b0064201800707620f7435091450a260f6c314823f04923edc7f58fe7007a0a04141834d1f8e3684738803501ba09a41f785d70c3618a42018007076208fc7db803d040216e43c487b3050636841ed8fe7012610f432e8156807b11d40bb834504923db40f48493091e38c47f880d9007a026c15882108127001c1d8861b0c5208fc7db801908061a848a283310bae0bac049820104ee03941b08f9a81273db4249848f1c623fc415884c3163100fe0069341054202f40c6861b0c5208fc00383b10cda00fc042ca0d0af215745ec8cb1195a22dc58d403f810a0034049818d017a18a4150823f08ea001c1e983b1007e3f7c7d88fd70bf60b6c25084630ebe1d84365870b11ca00ac12484250d42459c04f828105060d347df8d951cde03743e8409f800e09241aa8f6503d246ac14b8fbf05620834142849f0d9a38a46ca8fd9027a062c06f8e8300d500fe04288e5000e0ec41508085031a02f430d800d005a18a43369341047e10943509167007e131c051809f069a13f4738409f800e0ec400680930c520d5403a809f21a60624188911281470aa4627403f8c3619b49a085d70c52001c1d883f507ee09d401f820105be3834051403f87ca0f9c0498177000e00fc81b90d3092900fe015802d04920a340b28da1027a00fc9338ed91e6a041c0e1427584ea496c92f42eb997232d465e8bdd1642167c1754085800e0ec40069341017a063430d8629054208fc33685d708ea00ac17d83c1069e0804140828304ee0c64350853305fe0ecc5068579189200cc261946f218e04f436d89cb010a273a17fcfdf1faa3ec47eb8fbf1f1e17ec2e682ff18590c660a0855306310ece1d8851326c2166c2d982df098e3f9c20f8fea85bf1e243d987870e5a0fd42ab8a2901461f3c16f42fb88d602f2154c64b16110a862eb800d017a186c003866d05420fbc20a81de8543001c00680bd0c36060c33686df0bae4d0403d83f503bf01ec36f852f1a1e1e1c814855d03be0e649518c1e82af157427440bd817a0f9c1ed83e3192600349a0800701260f94016818d0542055c1d983b1054e4c1415482fb114e283217dc4d50bca176c64782fb19aa12f47ec42a99fba3fdc3d58577254a497c13a4157800e060c23b8156854302f41f1800d012600b40c682a90c3a0a849a79021017249721f1c00d017a0f6c9a0800707d219b42eb841902ae321c4f488e30d1216848c193a724a1055e36f81830a5e055c3c3902907c6321a1f4c3e7005a18741ff88eb23810f8e9518688868301ec15d80050a760d0216fc0a315f2303a0f0c0b9149502f605e800d0cda078420681290e9a18aa0f0c2df07824e040f043c18d1a2fba16fc66d07d202f401682df0c560ece9c0821b0d0e00ec02242df89aa0634336800d07ba4d041f480bd000e0ec40f0938104361d34343803b05be13342a9810b0306131c7fa42df89aa0f74236857f21321b9414386e7031609141fc41e18cda18ac05ec02d031a00342d384710c320aa430e82a10192033427983ed0b1241ec20640a9817a02a47ea84471fc102f67f280bd1fdd06360c6861b0c42191a0c6c00d000e2b5c0c684b5005a49040f0861724fe17d43438351266619443e08a0683c306340169241001a191c00c84b5000e0de4327903b085a032430e86a1014e076c0f0916705be0a1a049c09307c6007a0c6c18d0c42063430d8646831b00340c683859e0a49fc3438351025218fa1a0c6df00f614bc15d84e10b3a16dc27f41df97d20e4c611418d8cda0634006864703be4e0410d832122f210320efc3790cda003400381df081a0e14551812920f60d040ca41df86f2076c26a818d001a4d040ef861086f302e405d864e868322cc8f641df8c8e4d042a98321068235ec0ef801e8683181432343218d1a1a2c1f68d7b003d0b7e1a68194831b0634311861d0c8d06360068093003e0f749a080190962001c1d882df031a154c782864f05e60c6626680c685770aec5f042df8c1e0034049801f05be0c6218dc10b0506078a18cc3dd03bd0b7e0068093003e006434382df146206341ee93410962001c1d884cd0632060c76a8f05258a193c81d86031e4d0c6618c84d509ae19a407981468633042c0f1827d018d0b7e0068093003e0f749a0863f08e2191a15dc39d07322efa13accbd24ae32ea12ac2550872114c6db42559b82110480841e384aa1e2c0f1900308723ff212ac2750a5a400421d8ffa83c71114219900e83bf1a841a041739b3e3fbc21e8fe482cb36847ef84491fe1041e79a83c31f8d03960518e0d0f0e1e24396879d0f6628a4580909316f9028e5f68cb880f72f7c1cc932680eb191c26383c11eda3edc1588e3080c31a2c3468427179610aa022c28f06f20a2a017c47109e60fb2008cdfd02222032006c045002200340ed80f30b3200440ed807501ca233410d801103b602dc003807501ca0184466808b0506088410080f3017649f405c80f1001a011401791fd0d4e10b4343835111ba12b4051807b000a1ff408389991336264c85f8994820f) (ReplayFast.packedGroup 6 0x4410a84650022036401ac00b006a0044003807904364e04311868d0d0e0cec01d8125050e0b1c184888d075e475c9b24079816600d6005857d0016017c01a920080bf15bc00540358022001c8bc81292682021c205850b0016085410d821f06a207b406184110c2e14d404286870ade0f4c3ab805f024a1c541dc862d0ffe175c0949341252246440b3835106620fbc8bc820109ee05dc01a80790f0e1e2439687b3016a037c2af8be726a6308206fc0df180d02d6908865d0976130c2b48eb6806b00d405a81e1139902d601a8beb072630a201ac0b502ba00d432e40b5897e295a008c00b002215bc51a40118022413c10f8221042a0ce49c091b526160ce46ab81230fc602d4347869f0015024e91285ab0d1d0046008800a8037106c0494011803628d48418010803715d4008c011000e04443369287208a1a7c2b781dd0aa6006c27388db11aa00b425788a9024a0d34315803b050e160c18b4111802219b4822856f0aa646dc2c193cd156d02ce336930a80230ea4059833d06761a3400840358f661ed43c487550b7200d422c40b387520444091812b0d3e02ca088c66d09ce04441a991b7043e10420a6ce0327da0002092c24705ba2eea083d02b04661af2071c3af1119017e30380e28073017c01c40b39bfa02ca07dc59d0ba1039650886fa81c74f6435e40df86da269a069c55d17c503465f3855d17b903165e0855d177903062b18bd6817f24f42b088f8816702d4464409ba40634f42248834811f0324151942e811b397432f408ba69214140d9838881130e1ca1783b680eb367c7ee84491fdd01ae0358d1702be397a035c15b02b2351a030c98d0e02264a02ec1a70c25016602c8159029a390a02cce5f02923a5201bc75b03b2166200fc16302aa3a52006c01f001a19ca01ac9b70836272200fcfd51b2a11047ed400d889a10cc6cb400b8016188401a800d001600dc110821b01ca087c2fa8f0524fe0e6c0ab86850d0610344729159003e0fb42c98559032100fe22784551fb100de210800b80160ce48278215001a4e04232800b01b20032017c87b1d2d009e79e8f43086e354a005c00d006a002c00f92d7022a0094009808d107647dc90680c1016600bc00383b10852076c33691fd082601d4013862901fe00cc0924027817e02cc01286410c56080445681650b2e0ed2005c02f006a003433691fd11ca002c3a683510c561a1c23586a90782164c561400b801a00d48fe84f311ca00ac2b8813f0cda0064016802f0c8e001c1d8858b02ee04540948075004e017435686a70402086c9a586830c56077c235855b0b260624044800b011609fc0ed80d1006e037c02c87fd098e171c01f89c8806f191c0e1822d00d6131c21d85248017191c36d80370016131c01f89cb0532273201fc5e50bb62742005c03f1fe2265c4cc865b001500de3238ff702e6131a013c007005e19b401a91fd022a0034094807509e623940158571027e0ec401b9381043618a434383d7081a00ec030802680eb1b7c29781830bb6041a013c0270782117c2368317050e1b9c24480750316091203ac997132a4a9c4cd40618db6165c03080c4806f001c017866d006a47f408a800d0252175c083802b09e615c409f83d3003200b432383b10b1605dc12482a70c5611d4235856d0ab610b40c48185011200dc142827d20660a0c0ed80d1011e016403a80d3038a026c78840d38dda1d743228eb6813716947908f1d238e3cb202cced91fe23edc79a805909363e340cd86ea811f08b424d806b00ea023c230873b0eca132c0a685a4811f053479640759da23b0474a82d90bf60efc583406b811e3cd201bd1fd085a19b431580270c8e162c0bb82490db600dc1a7828104ee0bdc40c80fb019d00de23a86470d160d340ef8075006e3da47b3843d1ab500de01f80371afe36646a38d9b19fe0b6c2fd80e320b500de01b80db01a6383a01bc03700d61b1c364873b0da61dc404d81eb18b9041e0c68763020d07863a8874e83bf123c113410780f61b7c29782bb0a8e060a062c6470066131c76c81511b41023e0a6815f1db2368486980c4805f0034017801f011e18246bd402f801a041c1a88129006a0d3c110861b081a47f410a93810b4e0ffc01741c39dae168c0a890b71b3d063603d86df03060fd41a041659016203c40390bf100503169a480c50321041e072800d0d1635ec00f833b0d1a00d4083821b04420d3430d84710c660ffc206832082af0cbc053804303c1041e072800d0d1635ec00f833b22f21874336861b07fe1034238832081cb15ac01a405d808a21bc02e81da81b3355c06c801e81bf1d247f48f331fde3ed476b8fc50336126484d4035801a00d46ab8339003e4e0405080d982e213cc238855a817b03349394035801a001c01a8ad68147321c47186390d1100d600683850069027e7fb8fe708863682042c04326d500fe7f38ff1087a368201ac18d000e003405e861b0c5208fc01a8625007e0fbc20a809f007a0ec47fb8fb7010a0ec406c80a313ba17642ae8c5a813f14bc36f81df0bb6060a01fc18d017a003401a803f000e0ec4312861b0c524d0411f80852682186c314823f000e0ec404f84c704ea0fd47ee8fb101b3176c2f2822f19d5027e00383b126823fdc7ef809f07ea176c27689ae813f27742ec8bfd06da265201fc00d2682))) (q (q (ReplayFast.packedGroup 6 0x1243e983690d4e1a841ff86910d0a26541998091073626442af898b0c4a264c31485d904fe24d2048c98d09c21efc2d08321132d012600187ff06d20d844cd400388261a9c35083ff0d061a1435687ff000e0dcc5b88b6b129a18d41b7813914e6000c5b480490122061c10bd02924c5061e10b8223000e189c3ff8b7116d618d43d8818713e6195431287cb014e2d8413c82f90cc204ac0ea839b2385061e2b0856516ce0e6c5b140918c32171432386251d5e11ec2d782ae8093104c003894d06de29cc3138aeb07fe04e41b98b7116d618d410086190b8a01243238625204211ec04891911c9a37e40ac8825030e3a8a001c007129a0dbc53987ff16e22dac31a85d908321e1c3d892430cbe080417c828f2742434c00182cb15d5104e2098880883318d434b90290f261064928441f8c6a1a5c3cd90fb0faa4e8a20cc35b01f510565b892c11791104e005841306da0dac48d441380160b5c5484225844a0f5a208c1291431100e2cf820b069641cc35f871e849f154470c824f0e210e2e1c583890c1a3bf21b9c99906d22dbc0058007155e0dcc5ff42118c7208421ffc40307fe2d92205c39d04c1100e1b4898e8803179c64843ff80162a94003836b17ed036693e80d887f722bca0284530872357a1fcc91506d6252a138c25b04e235b21fbc1b907ee433402c41bd832a064408287c28337450c0cd81bd18390fde03f807d016e005409e43f18286050405b915a82a7185c997414f829e054c6a8414780b6458c0a343dd87ba10d42278d4a846307bc118800b244d0ad614982b5235e4bfa1f6c82b28150fa6105915287cf117c2ad4075819201d2196c06326b901d605b832c807f01d401f8d9b088e36521f2d32d151d0f8e00591f501120bc48cd43dd9e6e110c6a443db88aa10ec6cb43d381120b9c8cd42ed85da2a621e2c07f01e64e6a1e0c0b90b290efe4d8853913750ef62ff93b920e90ee609c8a94876710b421580bb26f90eb64cd89d3083626f21d5c5870e810ea6255864e85134d2c144439582fa151431a8294870b24940fe887686e31a642e885d3083643c21b1c69308f90d864cc926313290d3634a92a3274e4a62175c5df05d50d0660289928677297c19d8bac867f18d4673433b823a32c2198c6230bed02160428c0e852f0a5c58c856513d90bb654983f51521055e841815685b324ac491892d12360b6449442af9e2a056473342a7854e0bb41578d54854f097c12682651ad508261538913041224ba197c56504e9024e317809285b3179416c41c787e6039a0a5c14b038d0c864c685630c36262a18ec20b00350c6642f87a711bd0bde17b87bc86232d844c5837117e50c2634c85db10be1e9c94c401b8bb6006a180c6310d66179497042ff87e6172438640af841602ba16fc7870f1240a43d982de85ef0bdc3c742fb84160082175c2eb0f9d0bde3b784fe85bf18d416f42eba62a237a16fc3bd24a101e603c8b1316310b6e7b78f71087a205216cc4c30a350aa647c856512710a9e10591a68543157c4b2416382c6255214bc55d07290a365658ad885072cc42ae8b2284ff1e2418e92b1117d09a69648ba4849723d4549424586c61ed211fd0d3059508ce2b089fe845f15745c6422d984215746094227a6aa0eda110c3d506021c6c3a1421f8592470a10dc88f0ada20dc2334215a8322542108c8430dea1e1a057c0af1c1908360289127025906fe19f81be83ff49ec89b41f38b3a4afa0f6ca3f0e6e240a0f5c9a3135a0fc44c94061961601820f4cb79170d077e07984d883b70c7c18786cf019d071628588c30bde142201dc59d0075070e2ee85ea837f16a40ff41bb80163052032c01700c9069e0569122833f190c1d6419b877606fa032c02500c9063619b8b3c831718d490840a59ea202946af416583aa2132074c0e907a1058e2af894e82af157453b415596fe158c5c6412b897e4b545b34123872244da088cb8d0aba2e8a06fc2bb0306106c29740d985ce0cb205acb2f0aba2c82059ca6d0aba29aa043c3df010d02b6005912a814b3d446b8824b1b15026e0058a12812b002c864409390f23832043c1f322d501e62af855d16210136026832e80df002c434405f8016188c434403b8d3608dc2ee9389246900be00582432462500a013c4e320c500464ef89e28017002c2be805f236a413c10f821506724e046ab866d0022001c005858d07561ffc94390450d3e1e0447280c30bae0a041418535228e00ec82f888d2332041404a884b115215bc03684f50b364394827820103ba00bc0138987014a30ca013c0270b661e1c3c787930f0601bc24685d5142a158450d406f983e01e43178c1c804f07744398c27184a18bc013402f83ba413c100806f0b661e3c3c887890f061ce438987b3010e024c2b0890f149e06ec09c802e812707744e280a519b1021e0ee808701361234049409b8baa18bc0df409381360f1425c8b2d015a2caa043c0270786197a037c1dd10e600bc013808700de158452e862f14b5021e4e68139198501be5288ccd137e01bc594405f8016004402f9045033e1b62042c55d1839017e0059045010a017c2a9408580161a7c822803b0cda37f40428503010e08541a68092810f37f4008834f0d721da2042ca19002101e660b8c1d0d32006a01dc61b002100d63178844802300d419c9381209e) (ReplayFast.packedGroup 6 0x2cfa01ac0e500f20aac0b680c11476028435b81710fbe0ce41d08619012a4192010c0e500f20aac01080350c4a186405080c0806b008401a83350c3e01e4312861913d2321c3448293024500d619a80e500420d1490a80790c4a186434482930d3e187c4f4830311c60e4401a4021868a039403c82ab004222941e980b3066a034490a80a281a3039403c82ab114a0f4c059861b01a20a4c3108a0d15d2048e1ce80d38c620dec13087350cf21f6c15b40a381ca01e415588a507a602cc30d80d105261a7c051812306050346666855d1959028e0728079114a0aac1e980b30c42283430d87330f3e33742ae8cad05264be4655403d866a082c706829303461e1c17c872d280e0f2a010c0e500f20aac0109427007a05b419980d113d2185c9c780c101460e441ce8c87033e41d2051c6890b3e01e41058293226e098439888210d3e028a068c5d911c500f603c820b055603941e9861b0c42034419a82070b3e0a4c0698391226e098439888210d3e00f2069c6210c364914069420797a2176410340d181a217645ed855d17c907fe546855d1515034e03c820b056a18b483a803c804301e410580e501a6186c30b89e9004205c41c58391074a321c85f88e28043039430d807904160aac3c6836711a2195447180211116321a069c07904160aac07280a101a61a240608e0d0526068c3c382f90e5a07fa069c0790416034c1038e0d0f221c9c11a8369135d08d62ae83330696046c4e042079966157466940d38c420a4403c820b0c42039415580a10caa034c5e8802115e61a7c3ff920b1105034e03c820b10861e1c39680d301a20cd414981a3274a0dea069c0790416210c3c887270f0e1e742ce826306664a6c1b4834b09f6259a05ac2fd040e179c0d140b381a62f6203cc0e500f202cc036823506e21954312907706c202d4478878d052e00844458282852f039403c80b300da08d414b837100162bb419a88f10c4a41dc1b080b50c360c841078363264a0a0a1b1c69b0c5e17642cf839d15721bcc3598c370f121efc3ea87d70b621e5c36284d306c50dc611a80790c4a0d84148436389f22302148c5f708f108d63148079816601e49928c87046a23441b3823f800e28ea11ac62313d2187434486310d2e189c452859f077609247c9831511c60e442ec821106c602341d18201046a0a4411f8286816702cc1b8800b15da0d9458140b386e22c0c1b580b287a7186c050437186e218a41e988d106d62eba060c3d501822f521eac55d16d90e661ce839901890f4e31483d50016189c1e943d58c3a002c314857d0d1227a451d88e30c4e0ccc34d862f0b4222942ec80c327620f542ae82eb18dd0f566388bd318f90f4e45289e91476321c4718697066616742ec93fd24c61f4c3c487bf1a1e13e423f836518050e8e2cf92530cf609821b8c62306c3188403c4321965a157458f429795f6157457e40e5946a03943108a4881cb0a5c19080e5146a18c430d8a46852f0dc444f8a350cce291c31482970c4229241b089e10802179c1f64361946a0dc444f83610dd20c840728629052e1884524800b11720bec50e43718c4a28d21b0c36106e10c861d188b906420dac00386e887470d9c190ca350642189444f432193c2002c45c8321149228d434f861b148e18a42cf829704160e8c3748821143a0e3c3d1826314150e8e4f0800b06e30d9445c436180160dac4f043218c4228d208bc77f131a289408b8b628337066c33b42cd8a721462046c2b70fae1b149299093011a30da115c22306da0dbc0038a94833312140cc84d5225a10349e288a11c31087e10f822a85971324206849326cd0abe4db89b9133e26a44dd828f87ea12fc0734279a3b21c7211ec33907a508e64ae8365130d088e111836706de254a111ca7906d22482110c50726c5065e1108223032e3bca111c43508763b7a110ceeb1dce111c76d42038766499421593f10056050424e41f7974617645ce41e5847a07dc04441c183822dac2ec8b68838317942ef8ba6830f2e245c685df16c503ee5ac895903822e7a020c01727c5009e4238746801f186411840038826001c013800306e6003c539836f1299003e00385d70be6030c5b48007082a2dac31a84190f62197c17c87870f7a0fbc921894d01f60ffc09c800f16ce27bc4f98565246e2d8a007c041000e2dac31a865d0b3a219429f81e525aa1574931853707aa0e8c3ea841d0c361cf42718797001e0dc207dd1fd21062272013c02707fe47f48418369059901261b483671235009e1b9841300060da42eb833306ce009c0248995123626442f985510186264c4c6899b0b3a138420f404986d226541b383690776012407d85f3123503ee061899a80930d9c2eb8049123617cc4c940498b3a1a741b3833324c618d420c8537083e4ff43ea87870f62138426084c50f2e1ef4921865f01f6082c10782390441009e024904506e6000c1b3833306d2175c3f7899513361fcc48d863506c217cc3e987d713261e24362859d0a6e1ef492181e5083e1074101820f09c2009a024c6a90d0a41141b9800306ce0da42eb8049132a266c48d85f30a12264c1f7809188321e1c3de404986d22634209804918b607ec474404986e6000c1b4833306ce4114270899b0ac6175c20f859d0b4201242f98aa10c362ab2024cc3b0c363182001c3730006)) (q (ReplayFast.packedGroup 6 0x4bf201fc0a9007e048c353890b013e24242ce88ff0bb645f4482841b0d220e6c4818bd3279223941ac8eea813f189409180a9073607b201fc12301520e6c0f686290736048c01f86210aca26c201fc03f0246027c1cd86a70d2245f40b9816f0aca26ba0b9c565135105be32980030ffe159449c89b30c6a0c7431289ac813f0e6c09180a9042900fe3538687073645f43ff81230152002c003861b0c42000c0b783b1000a05cc0dd803f013d05ce9df93f1013d05be82791b520be0414049409f8c8e0cbc04f416d855e26f2091d17d024505265338df6824702a41cd8123000e04c41b4836f0292000c08b8a7313e6188c324862115d6434c3bd8b6082930da4054839b0246001c0a489f90aca2e0a0a4c39b0246001c1b4813902922e2420d8123000e0e6c5c480a9026223949e48e471dd6176c0c3861f103905261b480a90246001c0a4841b02b315944ff4149827202a41cd8123000e1ab409888e52792391c2c981591d31048e054839b023e002c1b6836f0495047e1b4836d13e215945a840a981521ab42c88122812b064413680ed012904060db83b6815312a405d80cd0ffe05bc35391ad0d0e02a404490210202411c03f801724ba0afc12882a282031a9c0b791ad0ffe033434380a90112408405d810104a20c9438b828a82030404353816f235a1ffc066868701520224810917d017649746c8811111ca1b02080c6a702de46b43ff80cd0d0e02a40449021073602ec0a4925d023e0d3c64082c10b86489a054c16f235a032c8be81430ffe02ec0668101015237bc5258d9107ca04440b6803fa4ca00fa088ca9106da246a054c6a70d0646b41cd917d0ffe0ecc3e08863037602a4088411f9bde292c98d40a9a35a1b0408f87cb0f8217140544149817603340a4832b0c4e105a0a4c6210c3e1032088c0030c42187c2068110820305bc8d686ad0a6a032c8be814307361ffc2c984b30202002c0c18149000a05b435d4101817604020b7c7ff22fa1ab41cd80bd17ea4edc4f781d5000e23940c181730c9218840b7861f2466103410f82410709060e86981bc82e7000c00389ef0d820b2c31286270b86103c02281f082471ffc0918173076209bc4f7417382461a9c34387ff26ae05cc4f781d5106e03ac9ad4173844e032493841238d4e1a1c83491ad024645f421693c90ffe05cc002816d05ae246c4bb800b0a2105ce3ff917d07361ab429a842d024647b40a4416d82e60f6c7f084431b3505268d68e3d0db6045415d852f00f6060c27082cd0eda1b02091c39b21a6048c85b90cd001606f2097c36513050446288831103064b145fd8bb51d9902a60cb80a9029214bc36f85db0221048e869917d0d5a1ffc8f68194823f0ec400280a882233a1c740843110c639e207ec04b020a062409640e58c422572069c293074503464a780a38abe15bc4aa409981a60344051904502da0f947cb819f208a034c0b683e501a2048c6ce80a31e62057c04c811f025e031a04cc0d101464114069816d07ca02640888d9c81330344051904501a605b41f28f970132067c79389188133034405180e502da411406983e501a20d140518f971e6203f4063904507ca034471691771e1a02648e082ab21c2451a07ed0b9256e3dac15580fd0701067e88e835f1da905b609180a305aa05b419382c507ad05b633886ac825f47040a0412381a2028c088d0d9018d039688e80c681a746d4068922f01a6034405180c681a706b48e0914681a3411493e83b101a2413c04091b500a20ce405e83910146428419690ed01620b5449680e5022224ac4969129124e18d4069411184021ab449385d70be2249414d82111251039606890450762413c8da805124fa42848768339065a02c4051808105aa24b404482f501a6039449589270c7203fe30b892881cb18d449340d39f560d7c77c4081810208f2068d04524fa01fc05180d105ce0b5453840d1a08a0edc72580d081474114051927d27ea0bc407283b7002e428406940a3a4620f5c918923301fe47d4822930102463ecc08893b91fea1874051862315c1048e07f904507ca090c8fa93028223298c1b28a6481ff48cc07f826b04ca48c47b040ff85c2363c12f92311ac503961d89085209d034e0d980d1835202c4062d2e307f102d62d086390169030649f8957040a249205ac293066e102a059c3d1079a0b9c19440a38c6a18c456f4095892203fc8e440438c46010a049c131025e014482740858882145c87f867e80f314a4a2d40358d3e454435e4021812a188407280790556030405080b500420d9459f81110566408c399879f04c62a1a010c0b501ca01e415580c101420084062822d014602cc01a836705261ffc7e785d70be628ac042820b012502d607280790556030405080950042002c06880c5045a02cc7e780b50c4a28aa068c00b01ca01e415580c101420dac0ff8abd121a0cdc1c9829301a64c941464035866e039403c82ab018202840108a3701660e6401a40c18c360252042c021010902ce0108b5a81470084a0d409580422ebc04a836b11a102560058a3b00420d945d740358526034a010c021047e00d41bb807905561e34310861b0042001c1598111066e025401a807905260dec399879f00424be45434095806a00841c8839d079a0f2c134869f04b900d601080e500f20aac01a83d3000e) (ReplayFast.packedGroup 6 0x1b4410587230fa900f601e892d018224742af856f1245030601e892d0ade00f449683070d3e034c051825f124a248c2b088f700da18a427389171226030430d83351252167c39187310f46081201ec0d304be249401e861d018203fc1048827124d03fe30b803d84be24944948167122e00f412580ff124d00f612f80d30d5e00f449482590182244c0518333124a093c16c425984be24942cf86290c46247410490ad276204420b3c25f124a167c34b86af073a09644898623041242b415b87d30e5e1e841bf837d0bfa137c0b383e684b302d4493403d81a6028c12f8925123e288c0108563123a18ec48b8629122629c401f861b0bae00f449440d381a6098413187e508220082069c56f04b20994003891904c6097c49282610c76245c494892d215a18a41cb80d31225099630d8263923a4d7c48e826304c1096612c82610c422474131c563123e15449d942599246188412c42619446094647b825104be158437e892284bf097c130856f12590986130862512390986130892104be067c1048695022212fc883892684c315ac12fc9230c4a09662af891c81ff188448e85630ace247c47b85510e224ecc2b783ef0146188c496891307d21e1c81492a301fd094647b85670c422472125c8750c420042070c3dd01c1090e1ad85d2847f176c17f40658052019211bcdfd004108d629a86ac845b002c54a42278fee0f42025c04b1789087e2ef901a842f054462c4209925608241b68a9c841324ac1b48007150504863298002822304440038120840f4a7406141f784e2367c12c8f98836713dc01041a38c3e000a0adc1a302b62da20d1c00b000e2aa41b58bfa82b70da44c9412b82b604ac3118ba28257056c0d1815b0256189c5ce412b8ca616b42cf8187172206cc0fb8b7701464f2409c8b67025613541f985410c9a3bc476f8067099205720fbc62902b506ce2d6865303ee2e7a0d0c59d0c6a1f4c3ea87d70f121e5c36287bd230610c432e415b840e29ec0b785f302b6061e841802082b72d9c5ce81870a6a028c5cf859d04122e8c2ef8b91083604e4472830b03660fbc26485b11c8e1e3c0ad81a0836706cc76d83f30c362dda0c3c0a3173e08245d1904523822e945c881b5083600842a0813907de080c0c38ee8842b0dbc05141b384122e8c0d98a7b173e178410a82b315e20a7c3cb87b5192108561048ba3056618bc5cf41b384122e8c15981b30042420c10a41b3841206cc5cf81f717460acc578821716aa20cc3da87970afa2e4446f8b66842f1a7c1048ba305662bc41c78b67032e098c3d187970042237c8418b90842b2e445d28b9f16ce177c1a64209841217d40b742118bba48d43d38bb6841329ec103c36f12a9081671d8de7269907fe828904e836717cc0b741978366065c5a141b380162a3400381b283e3142401041ed8f7a085c3c341b386d62f020cbc36912d501a69dd806882c7437432f40e586de29c2070cf411e7610dc6a840c593ae18bc4e940a3814a028c3128956814b02944ab80a3814602a2052c0a512ba067c0b140a581521ffc2df894f129a12fc2f980a901ca0384062857d015225644a689150fd6254c472841b036e0e9c1de8fa3277e1fb405240e1929e03944a684bf12b217cc48a85d7015241d431680e112a61a6408787970f6a198c17e8627125d0386054894f0aea0382072c5f3122a08dc4ac40a992b2257c349894d032e257407280a912a903964a681b3032e25744af855101ca255c4ac81ed0d0a1a84284895307de06d20f6d2390365070e2f2863503e64c5432e40e5836625340cb895d12be039431284bf129d06ce4a881b3282906d62f28816836706cc4a8895309c225344a9861b12b2257c0cb895d0d2a0acc0c588df0b421e541ab87be836715ac01041978c42505c310894f129a257c2af8955033e255c4ac86930b3a1c342ed855121061e1c4a9879308363c142e9823712290396072895912a61a54883894c81cb1fac35084e50a9645f433a84050b76175c278895912920e7418240a3929a028c4ac40d18c360aca051c69f0bb60344051894f07e61c34354878f0a6a1d642af901b12aa47f44a940a381ca028c49740e581a215bc30d89550556176c15981971292158405088fa8147028c314894e81a3039406841ad83861e9c68741a38c3a0aca070c55f12a902167f48ed71b3e38bc7f280851fe5036e06d8d4b01c2362a06dc0dd01b63c8a08bc117052a106c990419f8be200fa060c20901810236318808c832f098c93587ce8313412485b81b4830f4eec98b850e82274eec98b811282df00fc3ff816f25b20da41b386a7138e248c4e086871322061c1c8839d12d60e1c1c4929720424d244e285df004d061e01f816f06d21ffc4e389c1030e264435386a1136a1a440c489c303162714311893d063a187c4df418ba4a24e9c46f418982de0da401f89c113221ffc4e38617138a49442ef87d70d8a062c30d89a0830f18d431c89c50c2e270a0b7c16f007e25541b68b5506de29ec0c386490d4e1a845c88139173e2d9c2f683b308363bac2ed861f1739061e01f87ff02de2e944aa836d16aa2e7c5d186350d4e1a845c881390006106c2ef8a531dd6477477d4173835221f49d58a4a82df00fc005816f12460dac003897e82df002c01f836d06de001c54b40a98986441a04fc4c30bca)))) (q (q (q (ReplayFast.packedGroup 6 0x470482280731f260e44060801b0d0a056408d84c31d0a14f42a181168237319c08d83fe82b3331c676811b8aba435c3ec8783023646f465a411b8372046c2858c4a823714f42464119999633046708ce302b6435c29e87d90f061232060c0ad00e63e4c0d48391062a1ab42f98f0507de02742eb86a90d221a1482291c1216e18a4896861d190a080408c80c1030a4bea08cccc919820ffc6628301198d030651c85b90f0e40a486b92ae815b189c19886ac813b01a41a286a90d0a07ec04e80ad0c52189c0e240ad815a1aa4342809d0c66142402981fb00d20d1435691c1025a00a49ed81190be649940e2811b031205640608369139103060bf8369018105fe10583fb0005056604e86a90d0a1ab408c81fb00d20d142f981c5091e142208dc6a90d0a02743198069068a07ec2848053025a008c11341198d521a1404e85090d5a0f64056c6a90d0a02740fd8069068a1ab42f88621038902760fd80690d5a04642f9809d0aca02b208cc1fb00d20d1435486912382046447688ef0aca046c3148a4d14c21b0c1e7411983f601a435685d702b201a4354868726ae086c08c4159948a32ac5ed811b196602bc58e862911dd046e30d88ee80d3001c08d8b89029201a45b54149a382299a034c06902b206cc08d8b890d521a14319850900a607ec4ff91c1014604b40e281390a8204143148e8f009605fc0a440698366046c5c486a90d0a18cc0ac86ad238217cc5b58a7f078a01a405141b3800e04ac0d9855f16f5093e2af812a8367001c09590451766046c5c486a90d221a149eb8b6b174e186c31082b3013e2ec20acd1c1172a04760058acf06de26e208dc00702b207ec2ae812a815b0d9c4f2409d86ce2b1200dc09d00361aa4343811506a202b414a41178a16326200dc6a90d0e04541a886ad2382045c00d811b0bea027455f83671705046e8e0801b022e1aa4343811506a21ab434290450a162e0c64f811b0be60d9c55f411b993a0ffc2fb8c9701fe0e447c982fb162d006e08b81150d5a046c78285f30036000c354868706a241148de841b171e2e3429b8b86803704543548685049e0d241b4811b1e0a1ab400181150d521a1428581fb0be6045c34383510d22411448183950036219a08dc1170d521a1c08a83510d0a142c08c821514ed04661b48367123d045e8228117023204740d981fb02360d9c4f3411b822a045c08c811d023609440d981fb066613dc354868706a21ab42eb8691208a17cc519833b0b3a2f4a128d045238226f208cc4f702320082103c5f70d59046608b86a90d0e04541a8904509ee07ec50241178d521a1c08a83510366045c08c821503f61aa4343811506a215944ed4119822e081c0d981fb0d521a1c08a83510d5a3c142f98119140627cc4fe83f50369045e10384e1036607ec27b86a90d0e04541a886ad0bae1a4482291c10666047408d8367007a3c142f98909072a045c2ce90fc840f06cc0fd91c1040e047408d8904840f06cc0fd86a90d0e04541a891c113f2046608c80a282bb0d9c10440ad83f6008204ec115237900462b78010806b0dbc1b5898680231ffc01a800b002217da049c10522e20614049401180222e5c0104011800e1ffc00583bd006a06ec00885bf00160a9c31383268023002c312801080bf120404e4035837600d402f8021006a18843ff85f100be103405684b9040e002c8fe88e5077a044c10c403580160ef42b7869f0ffe17c4128815d208a001c005803500421404283830b03ba188c71e80d3054e01540d34251815a12e48228207001609441de830b043109461289045000e002c47285850a5610a42a7854d11ba077471e80d306d625ea01ac66b20ea0b9c01a425189ee0c1a056c0ad0cde1ffa056c1bb040e411405688eb0616002c1de821882bb0ce464083df09d502b62b7904506160b94822800b118e0ef43ff85f10d3e017c28085070c460574128844b00aa02b2127c50b00410816003819f86ce028a0cbc96f032e2594102862112e5065e0cf855f032d092e2a68020840b092c4ba819f032e4af4024419f833e189412780a3033e08144b8825912ce01244b6824b12ea15ac4b4830912dd096612589750aa21c4470c856b080e04544b4896d0d2a04841998402840b186c0cfc24f014601241258975040a25940cf825912da158c2b3896711fa1544841861d09ce25a4498869504fe1f4c0fd80050d6909660248619033f25941258975040a25c412f896d033e25cc50f82590f61097e1258975040a0fcc42d878704b340a4951896e8497092c2b78196849f002c003803d06d62582125c24b12e2186c150424b92de092c2be89688497092c4b686250541092e12580490c420bac4b9424b92ca08fc0244205840a25b4024896f0bbe187c4b9420592de176c02441f38abe158448041a3801600f20b3c16f06ce17cc01e41218c52030207fc5e503424942060c0c123fa24ea060c049018225142f280ff12720fd427085630aca24dc47c863b0ade24c44a383350d2a2ea430d894281ff012406089450bca15444a080ff0f0e343c1f7871081ff17943c981f30ade251a060c03f0bea0d9c01e404982420dcc0248617132d012606080ff000e012405140ff81820b5c01e40c18016028c00181a3040e49fc78285f502b6266c4ca86850d420ccc01f86230b3e18e41ff8553126a) (ReplayFast.packedGroup 6 0x158c2a38b4f066e18ec59c40838aa2299c1018ee8801b003430d8369025600042a8816f0d4a015c2fa80030be647f40f4815501060e3c0488b8316ea0a3c5cd4091812e2dcc0488b8e812f0fd42b181b51701020e1b4812b0aa214d402b816f0bea000c2eb91fd02aa020c5c1856316e9020e04b808316e5025e2a38563031900361b4812b000215440b780570bea000c2f985d723fa15bc15985a10d36003404b8bad17562e4c5c3818b083613841ab90fc812f025c0118b8d06122e6204bc08d17360c645c7408d81fe10641c887b107960be40b1405782de0da42fa80030be6175c09591fd06da0dbc5ac8b9517622e9c02b869d0d4a15445c483f509c202741bb838f1766025c159808d06ae2ea204bc0570aa2025a04ec16f06d22d141b68b5900ae04ac2eb91fd172a1a742f98ba70bea000c2a88b8907ea138419b8ba90566025e30d8a8081230fcc0da408387e61c34961821e80bf0b6c40a844907c1015645d814f00a9016e1e593ad07a1015669c81611d41014e2e091d08097420c5b9401b8f4a499402d400d8c5e491a000c0570d5a003400380010be2470400d8b930bea29e48228b9b0c462bbc10886170565006e356800d000e17d400080570036470402981110096028a029c00700020852006c0070002028c0008057003641148e0800d1736012c5b8400da382006c02b800d00a60154025800280ab015c31a86ad0bae1aa434891c107fe068435840538002015c00d86ad2382014c2f98b930096056a029c0030446012e09c804a801b001c006800100ae006c8e080a302720dcc025c41b0a82080c77493bb1cfd008e0038bb8801b00048e080071731000601186a90d0a1424006804b06e647040008369077d0006006804b0d5a014c1b985f300460d1400d800103f604c402a4001801a012c35680530046006c82291c10001015673b8369058500061b9824911962394820831b02160a1413e90d30f8239b456380011cee3a1473282d100bd014e029804b8d5a17d41b3804a80471ab402a85f1004617d41b4836712490156011800d0d5a014c2f983691399014e006815c80471ab41b48367004617d401e40238666015c2ce83ef00361ab42eb80230e4a16d2011c00d06ce08241b485ad0402082c4a28629062a01cc3548685081a44b464290b70a15003602b86ad0bae00341f780230122014c02a86ad238217cc1b489b680ab015c01192630faa1e5c3b986350ca61ab42eb86a90d22000c087841b012e460a029c0530d5a16f400640538ca6081a025c3690079008e8228023105247048228653001a4994011800300ae130c02583691379012e20d853d0c7a4032015c48f09a9008e01181fb238200349328345003641140258053277604b4014802b1dd20d741af8fe305ba3e92025ce7f00570da41d6402383f600341a286a90d0a1ab482291c10046170402a8c570c660714096862900524f6a011c6a90d0a1ab43298345001a00ac2fb81fb238249948228c57029218cc46181c5025a18a40258023044e07ec1a2812d020a008c014819d0bae42dc041902104f60b74402861b013a226c5938541161d02764888197128e273c05789d68107073c3298287112a133c25b861b000609541b480c4805716f4356400d8d521a14006858b03e10036354868503e20d1435686a900ae0d9c1b4802b001a006c3429045238207ec2848082812f0d7c33e852081070da43298003068a04c401e85ed02ce0ecc13e8083083626dc0b6882704160482041ce6906be391a015c00d00361aa434290452382142401081fb02620ecc62b83ad1cfd0036329800300ae006c35486850d5a41148e08097010618dc31a862f001a10ac9f8842d00d200ac00c80cb06ea04fc1af849d11ce143462b400d8006020c05580ad013a0d6c2e6800d288a040c73987071cfd02b61dd9021018209dc13d80ad075a357c6c58d831a361c143e280da815b09ec13b80ad1fa2110421b80dd1f761c147b940c18bee186457340ad84ee09ec7e880dd015a11347dc87051edd02b67de87051eed02ae00183bb0156027481083ad023203047de8ee906ba00342ff827704f602b47bb4119800634c468d835d001a0b7400b802911cd0306810844d08823ee476d835d001a17fc13b827b1ede02b61568fd081570d7c2e68ee91a62113476d409d8452310c22684411f39025e001801b0d521a1482291c123ba0de408583a909560bd417482f309b60f2400681fb0a120d741ad81310b5e38fa041c083012e405480384371b89025e04b8fff088236b204bc433089a36da041c42b27e210b4034802b01960dd409f835f1dca3be42228ef480d310ac216802d0155015e3548685013a07c403486ad012e015c2fa80ad0d5a015c2f885f507de01a400d85d701060d9c03440ad86ce29ba041c0ad15b5015e35683d9012e0fbc04e806900361ab42eb86a90d2241148e082490be6030402b8ce119c6056c261855f25fa322430d8cde80af015c45f885b1666157c30d8b1480af020c3c3878f0f1240a43ac87b3022e082c1078b35164a2cdc586853d21ae1b44261845d06d20e7c332805708b1045e3c88727148103066658b2b015b0ccc10593c2812f0fbc04e86a90d221ab482291c1015a3c142f980731f2606e41c88119012e335c66a8c5b0602187466940978d5202740568f05012e)) (q (ReplayFast.packedGroup 6 0xcc17388188297027c8f6410b93d6046a052c5390091024e0038339236a024c9ae40338b160c2c0b7854f0aa215bc0528033021610aa019c1e7007600cc01e82d3001602a42f985f502960a542a2881d028b05f41a48826821700b4019c8eb042608641ae82dd00650296475856f0426079c01d803d04320d7413d9021006627bc1d881e505b9017e1b289808033042c02440158092005400c813f0856051402f814b069202920a4c97d007608b4006413d807600f41b68a9682734aac0d3412b83aa015a090c03d07ca1b6a08fc03b07c904761b280a28237001c04e40d3801600ec069411980760db401e800b014504462ef8048821f1524024410d8bca0122083c3650255040e222804881ff110402440e5889a012206ec4530091036e224804881b310f402440d188aa0122062c4430091030e1fa8048816b02d431c862f19d1030666f829919c102d619f8ce4809300ec088800b001a012204fc09f000202d4125409f802200343ff85d7013e17cc2fa8001016a14d40618237007203044e089bf136a268420d80c4818303040f940c587e61b5438640c1839607442c081db0af502d62c9800080ff00ec01e40798352496203ac9b9023a0032033c03b1526002c006897a808f01e4217403b800600bc05a40358c362612001c36f06ce028c00380b5000600441d8904f008e16fc01d82490bed000e1b5836f0182260c124809f131200ec01a800300ce4af44bf40678076000c060806706de0dac8fe88e5249e20ba033c0b5000e02d40338249013e00ec1b7836b006a4d2409e8141245e01d48fe800512fe02dc01d8249000601fca3784c309063f02033c103021a0dbc1b383510145011e023835f049a096c1b783670492019c1208ead21b20d54051406786de0d9c05180c1008e0d7c129825b0492004403380810e42364486c8eca80cf011c1ad825304b607dc81f8fc4808f0dbc1b380a3000e011c0338d910076092403a80c50ffe4962062c04700ce3d5c6c8824900760c9c1b78367013e07dc06c80a2808f0dbc1b38047014501de05e8070808f004406080471af20dbc124807721b246d41d880051f3101de00880c1008e35e41248027076249f40ff404781a200ec1b58367018a036c06287ff04ce0924023904f1f160ec4078874b00ee0d52023c0470f8d03461248f571b22034404f81f7018a00ec1b7836b06ce092419380d901b72d742f48b4c81b30af411e800481a3364401d82490ffe0364062c03b06ce000c00385e30bd22ec201dc0b5000e02d41b5836f0c3e26044c185dd00222624024803b210625ec1fa80c50c2e261201dc983249e00ec3118932810300441d8927d0101031631c81ac81830dbc10240b5801a067a057c551000102b693b8472801f003c8cc40ab858208c204fc011013b00340cf803c812f129c03c93f08123175c01f408d8b1616fc0b740838ac205ba02bc4930322065408282208097001c006402386720f8a009c0130e0500361b48023012217d402586490c4649fc34f86a1001a162c30b83b30bda0acc041808d0272015c5d98af716e22d2c20d82931d863d74144408d972a2e6c57780b51681020e31180a123524eb494b405780ae00341b480230abe18845bd4057801a04e41b480230122185c15986230bea08d493f86910b164a8c3ea87730a3e158420d8aeb13e602d49c78b3a809702441b480230bea08d493f869f0d421a44006836d16b22d4c5af8139169a106c2af851f169e1dd43bb86250f321f645ab86b50bb6167412140238006012c006836906da008c5ae855d16a2420c5a98b5905d60342025c00d06d20db45048023812200341b480230be61be43ff86a10c4a012c0018083257a015c5bd40838156186415940578abe0032025c00d06d24bd2011c369001a012c5d58bb10006008c5bf823f0ac62e648418b8c80470da4011869f0006012c1c78b491762003430d82b300ae2e6447293c90272106c3148af5020e020a02bd083045d008e001800d06d2012c5d88023012e2e645d585db047e0d340688b7e80970da40258ba7001a000c04b88e527922e4c09c808c809700342c5818701220da4025869f11ca4f2402b8655013a21ac441409d86d2000c0068139011a02441b486550d3e21c4441408d8986162c20d82eb1dce0acc30d84d480af0da40068003011a015c4ff823f05d603444fa408d801a0da42b089f8809702740258003001a0da4261855d013e420c0468bb3173602ac11f82b30c362e02046c08d0465027e5c48b8f011b18d420c8c8c809702741b4800d00960acc001855d013e420c5c4808d171d027e0558697013d02ae5d982eb173502761b481c080970da430d800d0b16000c96a84d50aba0274055855f009502ae5ca8b9b038e2dd204ec3690c3600342c585130272044c4728ee70836093c5bd409186d20dbc048820902220034261809714f2027453f8a7d0222070c2fb87ff1509027630c8a7f05d60aca04bc00d0b16061a048c36f06d2003430f8a7d0122055c115409194fe044411f862114e9020e1498ec280af1584006c36906de003453f8369025647f41b7800d14f20394000855114ee138408885350d3a04e420d851d0eea1e642b18a750c360acc31088df041100360b785d706d204ac8fe836d0bea17cc0018057001a2d5c5a98541083604e40418b51023e) (ReplayFast.packedGroup 6 0x65c01383ad073a03140c88d9a803f000400386a5028e16f484180010d4a175c28392d70a020fbc00380af07b2195490c8a530096028c017801f062a09ec01883c704ba1d2c01d89bf139a27244e7815727f500ee1058945128207b44a34031832a015c027402f8002141c2de86a50a02001c09c821d059218743148f930686064c1c18086803f00c46424011801a000e00181870022007c01d8043001600f49dd8047005d007e005803b007a001c01d800b003e0db41dc401f8086002c00f83f704f23a5200fc0430006001c1da81e10db60774094855280230044003801e8007010c003800280a7014c02c8d9701ca3f8a02cc16d03163672029cfdb1b2a03fc7ea40038022000c00fc0230761000e001808d003d011e02c83f10b5e01aa00fc00323fa002c069801f06a2095c02c401f81a6011c8fe800b2776007c2a881bb0c52105c01d8052808f000c8fe800b04760504023807f00b307848ec8058808f00ec001800b11c247f411d8141007a007c2a884ad0376011c310805383fa36540a88ecc808f002c01e85f70245007e0058099076a42c400f402f82824eec19e83528007001c82780110016047c00580070376413c00883b123fa0f5c02393bb005e000c2c98120808f002c1a9868d0d0e0cf49ce81410006078401e40438046001c008800b023d008e00591b5219a46d419c80070102008c0ae80f700c5008e02380530046010c19c8625010a0e6c314809a810b008c01d800700164812023c053008e010c070848f020d014e029808181020212044ceeb01b23bca042c0230076011c0218339000e0044005808b0376068c0ee920507d603ec6a680c51e7d0206021803e80a7008c0218339000e0044005834f236a0144029839b05a60d1c1c6850505820ff4047405386720d3c8da8051000e004426a83c10c3e02ac04440238076068c0dd83390022001c04592f3008e010c011809307d6014c43b818902fe35c41af8d3080a70ce41a780530d424bcc6ab83df10724742029c03b034606ec19c8011000e022c9798043012602c401f8552808f010c90b8339069e46d40288007002210b406680890582003a021c043236a0ce42b94043a36a001c023809906720d3c028803b0022002c0dd81a30162043c049815d012e04f497981a500c61704030927d0462010a023c339069e46d435280530076001c01180110016022c0dd81a306da025c43b8047010a02042a885bf05d9020601d81a302be001c01181bb042e0ce4008808b069e002c90292f30101025e003801101264bcc91b81dc810300ec0038011001634d46928d2706b634b404081a71a56187c1e182ec808f1a940cf80db012e34c46939167008e0d6c05e8d2c812f1a941af835d1ae235b48b380bd008d021619c80070046021410b8d24810b036c0c581511d32025c74e40538a0e014a037c9870a6e260202ac055000a0212030c6270aa2018435485510d0a18a40e2406180161ab41128330809b139c841818503a2156c0b480c92101005600a80208093055c0b381110091010e037919b026d00ce7f0835b1f4500c60fc8286802b002c00a856f015e013401f800d0bae17cc051803300620c540218060806300cc005800d014602bc01f85f30bae01342b780150062018654f80610186045c2dc4061936226bc41389b2806300cc018800b001a028c057803f0be60134000856f002a010c30e80730c52191c2cb840d153e018473d8e7513aa39aa021ca9f04160aa2019c043006300fc2f9800b001a0134057856f04920eec2c5813124de224c0bb81d50216060c4f791ad0caa0a0413d803302b618ac86a810501fa17e40998031014e01840f540a7814e34046c08d491ade035c06a86d6814f072478f8f1326d23842026c5f5007d005602680150002075c88a404d82360054057856f0016151414a869323520f441e6839502fa0be41c886b302221eda00ac115002a01340ea80b326cd013608a804383aa063c8d681af13de0c3c2b7830c802b04540ea83d1062607540c787f103623a2c0bd832302164d9c31080431546029c0268007002902ce1e880eb058e02ca083c0fb1e7e3d140628d4c81f703ec06c81911aa103ee6a580d11e8102462eb81a90b96187c04884b9035a092400591090c9203ec006811d130103ee0608075029e03ec4e98369176503ee07d8107183903ee0b280fb0336163c3be9029247e260c1b481a081f7053c43a852f21ae1f643c1858f01f60da409741ad8bae172c0a784b9007606cc0608ad300ea2b8c0b2811b035a2a6a0d9c5cb0c3e053c5688acd15ba05940d9811b153106ce2e58acd035b4ae43ec8783103600f20d4c0910055069e93e80bd09b506865ac800b1535012622c8048833f10c40244191887601220c6c4390091062e21b8048831310d4024417f889e01220b6c4330091059e20d804882cb14f402441638a86012204cc00b013105860fa81e482bb00449ae411d801a0472040c00b010102b625280ac80470044011415b8216059208cc365023101e61e3807882a7053c0a94159801a08e2030c5ad00c1055e261804880f7012415d80df00f6483c36f40e181c201220aac1e30091006e00d8048829f1a7c0088147a4fe0272092c1f9024903062ed8048816b02d4060412b828e0122019c001009202bc0ea8e8b025646b44f781b70306))) (q (q (ReplayFast.packedGroup 6 0x4fc01d936d0332024402a403b8036000c016812b1c0a027400780910c3202b402a4015a51e002e01680070be617d4005803b012e2f0c00385f5016e02e400a869f0111005605b80070be617d400590832639002e05d802d08524db400c800b012a01b426a400b817600b4214801901da02dc05c806700a6002c04b8029002e05d409a8015208a020a04bc02d0176025c8e0842e812f03dc07780190572000c04b81d30081025e841904501764c4a044c61b0111010602091bc812b003c9b6802d002e15bc35486a102d6025c035807b00a602542cc81d3208d025600b86a90ade025c035800f26da00b40b586a100f6014c04c8f05012a077a04cc0bb208d025e3548687012e41a42b78000812f15bc354868701920a740219302812b01b42548097039a06c404a40978d0e01b4268802d22c612a401280cf012e0a740b8838c812f1a84007856f26da005c035807b208e014a036c02d22c6003c254936d28de136c05c80f300da019c02986a90d3e1a8403d400f8be6003a049c4db093e1b72000c00102010156000805480f7000403d408f8002037a03bc00100ed02360008158811700040b040898002038a043c001017900de0008036810b000420440638002018a041c0010dfd020600082ce800b0004002407f800249f203cc001116501ce00092d880e30004616406f80020522035c0010761019e00083ae80cb00041db405f8002076202dc00103b90166000898080af00044c34051800225fa027c001131101360008b5e809700044c14049800230ba023c001186901160008c308087000493883b08077139c462403580020044001809d006a17d40b7811d0abe18844bc40358006004405183650002000c0ac8011014600ec0198983006a019c06180e7060e262201ac0010022000c4c180a3007600cc0ac8035208a4ff44c440358002000c01a80111306420c0a481670d36028c01d80330b3a0ccc2eb86a500de2624472830b1dce0d7c2e98fa30f2a4b2c09240358002004400180a3007600cc0ac80010ffe05bc001811d13121a5c00089890abe25e408692fd006900ee0008003002202742f9816f023a157c31289788067000402f4031816a030c13a402fa1064994418402b8002019c1b28b8d17122e1c0b391190b3a14c200fc00100ce000c8fe92d2803b00040018c52802b0534679818b119d004e34d862f0b42059c87e40018002001a007c2b900c9001e001809c80030054000801f001e001c2498824800f0004007801f0c520b1c0744001a106007c05780010c52046c039809f027500060078001221202bc003809d092e00aa000c007013a000400f80af009602fa000c007001a0074310801d003e02bc01780330002420c057801f001e0fbc00380a3080e010c35292650a0214d4018838f0272004c484890b120a241c105816702ae3dd2009c001001e101c00380a32106499428380af007626fc4db89c902ae059c009403b8002003c28084070272141c00f820b02f206c430d86f0806300c48418aa704fe1d4c01d8045137a274c02489c6808b082c2b08827138100ee105803a80871ffc0198aa70416020c01dc90b104e2442019c90f0ac22712018c031139a03044e84031821a0d02017c01f015e420c084800f0002447c2038501003e02bc35280310356049409c8ae5050d0076000801f015e420c00e905302950076000801f2106003c9328507015e46a401c86a3002600740b382a4803b27042af89a4802739f471b81811e7d003e00780131e06007c057805a802746dc003809d008a00ec0078007003e004c02080af0be601cc106802f07560004003800d001e011403986a500760e3c00f80412106004c2f9820d005e4d3c95b831f2776140c092814f033a10ac05782ef0072208c01984af00860072019c31f00e61c3c0194045807600040078007003e140c00986a504ba027c3148625013a083409282868077420c00f80af0276001c04e803b079900ce8ce818b006500ee000800f00e6007c00380410be6083401792b7063e09ec84193bb0bea06742158503002602bc1378837001a00ec2ad904111ae125401c801d1046010e0c5886c803b1254683801d1b0a35841588936807711bc234862a805f116c1e4400f80760f4408d831f001e1f048db400f8d4e1a14287811b061e1a9c343802f1cb6007c003819d0082011410680511356003c3128619020a0e3446d403b8ffe00c600f80af210604ea017c01f015e0c5403981731f25007e017801f015e1ffc35386850a1e00c4036803b009a115a01dc1cb036e0f32018c01f005e1a9c342850f024e00c40e583cd07a206bc4294031805e1ffc01884570d4e007c342850f024e0f44469935a8063007c01786a70d0a143c3ff80af009900be08d80010d4a00bc32a8dfd110500be00f80af2106139c8db804d079a01c425792bb17e1007e8418001003e044c2838007015e1ffc353868724ca046c32a92190c9200ac017902100620f2c1398007001a028c01d8043018a034473e83491ee9010e044835d1fde03647f240318ffe0bc46f78079006100ee003800d21060e1c0cb803d075a00ec1ce8d9e807b34c41ae8d9680770eb40c8839d1b3500be05780010236007c32a92190c9200ac84192650d4e1a1c3ff81130a0e1404003925d051600c403c85c3255602ac1c3800d105e) (ReplayFast.packedGroup 5 0x46400d8f05208a011497e80710952108a009c6ad0bae000413e800f006a03cc08c806f27e2006c782904500064fec02683330026108c043882e8027191c023862f0026405428a8eec80030464037801b001e000400b90450162012c02c804f02ce167431a82450cb9006e0018f0501190066006811d00950056001808c801f000c78284b9000216640054001803a000c8228f05002e1ab42eb800f23fa001400a8001010e032c06680850286025412380c6801f00047829045210600bc00c8087003a48e4342850b216e006c0479043001d007603c80008037000400d9045010e48e434380bb00c60e2200dc50b0d0a48e403c40198d5a006400e80dd005e00048228087003620bc13e803c803b000425480348033411401780010196006400dd08300b90066774835d06be3f8c7d282f100c9001600c80050186007a00cc06f00ea00a400287bd05be006a00ac0a5001300ac00e400580de0d945c94001a38200540108015004a10b400b904500061aa42d786870eb600040e9804320d2008c1719219001e002400240018d5a10b400a8025208a00040408247002e000c02f80f501de0a1c00c841727b5005601280171e0a000c016805b010200dc00a80f501de46f40308247041a0a1a016c017005a48e40e98685237a1424031855b0916225a016d04526250096782904280370d945cd40178be61ab2000c2b90001003e00b800f01ba06346cb40179b363f8407f8fec801f367406c8fe28003000400b801902aa428481e800f04fa00940df806b0036470403d40258032055401a827d0bea0a140dd8647004a00b45a390071ff63e842e6804906ca2ec2016c647031a3f247ff865904ea02940b184a323fa00a6037836517310096323819f020600c480a4001802a02ec00080f1017203cc0a985f5002e01f2011c07b0037006c7f18fed033e3f6a00dc01b1fc205b47ec401b820606347ea4015800203cc01a80970b3206ec005c00d011a028c0ab8072800300040058023002a17d404e4015802a411403f4015805a005c012800b101200540f78386802b002c00d80010bee0054822808b050d006e000800b0be6008c04e4015800202ec016842901f2006400a85bd26d900560008671017600b421480f9003200041ec80f9012e166405d8001001602dc012828104f60c5c0df80a10016008c02040019c0a02e400a861f005a04ac00b80250016202401180290076103c841801b09aa1aac0009069025900ee3128015805a04ac7028097017602dc9b6912d21062f0c2c4400b805a002c09580150c3e188489640158016381405d8015003603b4016812b211210a404b80b70052)) (q (ReplayFast.packedGroup 3 0xd2002c009000215442b7858b0006003404e816f000a02a42f985f50a8a0a540a28032800b162c001809d02de17cc2fa85d70009002601f80030ade004c00780091c7a02a400385f30066001c2fa8015000615bc009800f001238f40548017000615bc009800f001238f405480070bae17cc2fa800506ca0d24413804e8013001c2eb85f30bea0454002c0010aa247f42b785350006003404680050152002401984e101860bdc00bc3650095004e2c98000801f00042a8800321a6164c0de4001800e47048228001001e00d4782863c800315c40a1811900de00040b3801280031ab42eb8001001e00d407986a90d22) (q (ReplayFast.packedGroup 2 0x1401080030022028c84180090d5e001c0028033001617d400c811d018201bc0b3800f00d210b40438026801f3bac03b87788017000c002908300121abc005863d0069002608c8011009e053c00280210012014402b8157006a0014003814f0d3e139c2548125012618a409c400d801600d2004c4d50072) (ReplayFast.packedGroup 0 0x10006153c0c34003a792001c002861f0c4a000c26a800c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29727 : (runProg 6 (evenMask 217) (s29727,get4 s29727 0) p29727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h27 h28 h46 h64 h76 h91 h94 h100 h109 h111 h115 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s29727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u76 76),Z7808,(R u1 Z5 1)⟩,⟨Z864,Z4948,Z864,Z864⟩,⟨Z1743,(R Z5597 u100 100),Z1743,Z1743⟩,⟨(R (R Z2743 u54 54) u61 61),Z6923,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4430,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1009,Z5084,Z1009,Z1009⟩,⟨Z1937,(R Z5733 u115 115),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7156,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4740 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,Z5237,Z1203,Z1203⟩,⟨Z2164,Z6723,Z2164,Z2164⟩,⟨Z3505,Z7295,Z3505,Z3505⟩⟩,⟨⟨Z663,(R Z4832 u76 76),Z663,Z663⟩,⟨Z1484,Z5372,Z1484,Z1484⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6821,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3761,Z7576,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z4990,Z905,Z905⟩,⟨Z1788,Z5635,Z1788,Z1788⟩,⟨(R u126 (R u118 Z2812 118) 126),Z6976,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨Z291,(R (R Z4496 u100 100) u115 115),Z291,Z291⟩,⟨Z1070,(R Z5127 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z5768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7200,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z473,(R Z4759 u76 76),Z473,Z473⟩,⟨Z1226,Z5274,Z1226,Z1226⟩,⟨(R Z2215 u47 47),Z6747,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3564,Z7435,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z719 7),(R Z4852 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1581,Z5399,Z1581,Z1581⟩,⟨(R u57 Z2518 57),Z6855,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3803,Z7608,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4170 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u115 115),Z5014,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1827,(R Z5660 u100 100),Z1827,Z1827⟩,⟨Z2851,Z7041,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z326 71),Z4596,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u118 Z1109 118),Z5150,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2044,(R Z5802 u115 115),Z2044,Z2044⟩,⟨Z3318,Z7229,Z3318,Z3318⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4779 u76 76) u115 115),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u121 Z1280 121),Z5331,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2251,Z6780,Z2251,Z2251⟩,⟨Z3635,Z7472,Z3635,Z3635⟩⟩,⟨⟨Z777,(R (R Z4884 u76 76) u115 115),Z777,Z777⟩,⟨Z1614,Z5514,Z1614,Z1614⟩,⟨Z2602,Z6877,Z2602,Z2602⟩,⟨Z3837,Z7700,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4262,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R Z5047 u115 115),Z982,Z982⟩,⟨(R Z1893 u45 45),(R Z5694 u100 100),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7074,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4695 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5184 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5854 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,Z7268,Z3388,Z3388⟩⟩,⟨⟨Z564,(R Z4813 u76 76),Z564,Z564⟩,⟨(R u28 (R u27 Z1350 27) 28),(R Z5352 u100 100),(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6801,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3668,Z7518,Z3668,Z3668⟩⟩,⟨⟨(R Z809 u76 76),Z4911,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1695 65),Z5558,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2673,Z6897,Z2673,Z2673⟩,⟨(R Z3976 u76 76),Z7777,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4038 u76 76),Z7817,(R u1 Z14 1)⟩,⟨Z879,(R Z4967 u100 100),Z879,Z879⟩,⟨Z1756,Z5608,Z1756,Z1756⟩,⟨(R u118 Z2751 118),Z6932,(R u118 Z2751 118),(R u118 Z2751 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4451 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5103 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1954,(R Z5738 u115 115),Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z7172,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4745 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1209,(R Z5248 u100 100),Z1209,Z1209⟩,⟨(R (R Z2183 u110 110) u122 122),Z6730,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3521,Z7325,Z3521,Z3521⟩⟩,⟨⟨Z683,(R Z4837 u76 76),Z683,Z683⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5377 u115 115),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u111 Z2452 111),Z6831,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3776,Z7584,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,(R Z4995 u100 100),Z911,Z911⟩,⟨(R (R Z1814 u100 100) u115 115),Z5640,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7001,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨Z298,(R Z4504 u100 100),Z298,Z298⟩,⟨Z1075,(R Z5132 u100 100),Z1075,Z1075⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5773,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7204,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z485,(R Z4764 u76 76),Z485,Z485⟩,⟨Z1231,Z5292,Z1231,Z1231⟩,⟨Z2223,Z6752,Z2223,Z2223⟩,⟨Z3583,Z7443,Z3583,Z3583⟩⟩,⟨⟨(R u71 Z739 71),(R Z4859 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1589,Z5404,Z1589,Z1589⟩,⟨(R u121 Z2551 121),Z6859,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3818,Z7623,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4178,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,Z5018,Z970,Z970⟩,⟨Z1831,(R Z5666 u100 100),Z1831,Z1831⟩,⟨(R Z2873 u115 115),Z7048,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u71 Z330 71),Z4610,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u118 Z1121 118),Z5154,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2053,(R Z5810 u115 115),Z2053,Z2053⟩,⟨Z3352,Z7244,Z3352,Z3352⟩⟩,⟨⟨(R u28 Z549 28),(R Z4785 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1302 28),Z5337,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2260,Z6785,Z2260,Z2260⟩,⟨Z3644,Z7488,Z3644,Z3644⟩⟩,⟨⟨Z784,(R (R Z4889 u76 76) u115 115),Z784,Z784⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5525 u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2620,Z6884,Z2620,Z2620⟩,⟨Z3866,Z7705,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z161,Z4278,Z161,Z161⟩,⟨Z986,Z5062,Z986,Z986⟩,⟨(R u109 Z1899 109),(R Z5702 u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2910,Z7100,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z362 71),(R Z4706 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z5191,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5861,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3446,Z7274,Z3446,Z3446⟩⟩,⟨⟨(R Z625 u45 45),(R Z4817 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 (R u27 Z1397 27) 28),(R Z5357 u100 100),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨(R u46 (R Z2370 u45 45) 46),Z6806,(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨Z3691,Z7534,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z817 1),(R Z4925 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5571,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2685,Z6902,Z2685,Z2685⟩,⟨(R Z3986 u76 76),Z7785,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,Z7826,(R u65 Z19 65)⟩,⟨Z885,(R Z4979 u100 100),Z885,Z885⟩,⟨(R Z1761 u100 100),Z5613,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2758,Z6938,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4472 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5115 u100 100),Z1023,Z1023⟩,⟨(R u118 Z1966 118),Z5747,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3018,Z7189,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4750 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1215,Z5258,Z1215,Z1215⟩,⟨(R (R Z2188 u110 110) u122 122),Z6735,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3530,Z7402,Z3530,Z3530⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4842 u76 76) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1553,Z5383,Z1553,Z1553⟩,⟨(R u111 Z2485 111),Z6837,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3783,Z7598,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z35,(R Z4142 u100 100),Z35,Z35⟩,⟨Z915,(R Z4999 u100 100),Z915,Z915⟩,⟨Z1819,(R Z5646 u115 115),Z1819,Z1819⟩,⟨Z2827,Z7008,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z317 7),Z4544,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5137 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z5778,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7218,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4770 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1235,Z5297,Z1235,Z1235⟩,⟨(R u111 Z2233 111),Z6757,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3593,Z7457,Z3593,Z3593⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4865 u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1601 u91 91),(R Z5409 u115 115),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6864,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3826,Z7652,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4201,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,Z5036,Z974,Z974⟩,⟨Z1835,(R Z5671 u100 100),Z1835,Z1835⟩,⟨(R Z2877 u115 115),Z7055,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z334,(R Z4654 u115 115),Z334,Z334⟩,⟨(R u7 Z1135 7),Z5172,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z5842,Z2071,Z2071⟩,⟨Z3359,Z7259,Z3359,Z3359⟩⟩,⟨⟨(R u28 Z554 28),(R Z4789 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5342,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u124 Z2280 124),Z6791,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3651,Z7494,Z3651,Z3651⟩⟩,⟨⟨Z798,(R (R Z4895 u76 76) u115 115),Z798,Z798⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5531 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2635,Z6888,Z2635,Z2635⟩,⟨Z3881,Z7714,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z165,(R Z4296 u115 115),Z165,Z165⟩,⟨(R u28 Z990 28),Z5075,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u109 Z1914 109),Z5710,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u118 Z2917 118),Z7144,(R u118 Z2917 118),(R u118 Z2917 118)⟩⟩,⟨⟨(R u71 Z366 71),Z4720,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),Z5201,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z6714,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3472,Z7283,Z3472,Z3472⟩⟩,⟨⟨(R u109 Z635 109),(R Z4822 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1406 28),(R Z5362 u100 100),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u111 (R u109 Z2431 109) 111),Z6811,(R u111 (R u109 Z2431 109) 111),(R u111 (R u109 Z2431 109) 111)⟩,⟨Z3718,Z7541,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z845 65),Z4939,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R Z5580 u115 115),Z1723,Z1723⟩,⟨(R u124 Z2703 124),Z6909,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7790,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4074 u100 100),Z7844,(R u65 Z23 65)⟩,⟨Z899,Z4985,Z899,Z899⟩,⟨Z1765,Z5624,Z1765,Z1765⟩,⟨(R u126 (R u118 Z2803 118) 126),Z6953,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨Z268,(R Z4486 u100 100),Z268,Z268⟩,⟨Z1049,Z5121,Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5756 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z7195,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,(R Z4755 u76 76),Z453,Z453⟩,⟨Z1222,Z5270,Z1222,Z1222⟩,⟨(R Z2210 u47 47),Z6740,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3547,Z7421,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4846 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u27 Z1560 27),Z5387,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6850,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3789,Z7603,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4154,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z935 27),Z5006,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1823,(R Z5656 u100 100),Z1823,Z1823⟩,⟨Z2836,Z7020,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),Z4576,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5142,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,Z5783,Z2030,Z2030⟩,⟨Z3255,Z7222,Z3255,Z3255⟩⟩,⟨⟨(R u27 Z503 27),(R Z4774 u76 76),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u121 Z1268 121),Z5327,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2244,Z6762,Z2244,Z2244⟩,⟨Z3619,Z7463,Z3619,Z3619⟩⟩,⟨⟨Z758,(R (R Z4871 u76 76) u115 115),Z758,Z758⟩,⟨(R Z1605 u91 91),Z5416,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6869,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3830,Z7660,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4235 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z978 28),Z5041,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1839,(R Z5687 u100 100),Z1839,Z1839⟩,⟨Z2888,Z7061,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),Z4678,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5177,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),Z5847,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3382,Z7264,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4794 u76 76) u115 115),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 (R u27 Z1344 27) 28),(R Z5347 u115 115),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6795,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3658,Z7500,Z3658,Z3658⟩⟩,⟨⟨(R Z805 u76 76),(R Z4902 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1672 1),Z5545,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,Z6893,Z2667,Z2667⟩,⟨Z3885,Z7771,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4384,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1002,Z5079,Z1002,Z1002⟩,⟨(R u46 Z1926 46),Z5714,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2939 57),Z7150,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4734 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5223 u100 100),Z1182,Z1182⟩,⟨(R u46 Z2141 46),Z6718,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3498,Z7289,Z3498,Z3498⟩⟩,⟨⟨Z653,(R Z4827 u76 76),Z653,Z653⟩,⟨Z1461,Z5367,Z1461,Z1461⟩,⟨(R u111 Z2435 111),Z6816,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3742,Z7550,Z3742,Z3742⟩⟩,⟨⟨(R u65 Z853 65),Z4943,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,(R Z5591 u100 100),Z1729,Z1729⟩,⟨Z2719,Z6916,Z2719,Z2719⟩,⟨(R Z4010 u76 76),Z7798,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4028 u76 76),Z7810,(R u1 Z6 1)⟩,⟨Z873,Z4949,Z873,Z873⟩,⟨Z1744,Z5598,Z1744,Z1744⟩,⟨(R (R Z2744 u54 54) u61 61),Z6924,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z194,Z4434,Z194,Z194⟩,⟨Z1012,Z5085,Z1012,Z1012⟩,⟨(R Z1947 u54 54),Z5734,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2955 121),Z7158,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4741 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,Z5240,Z1205,Z1205⟩,⟨Z2166,Z6724,Z2166,Z2166⟩,⟨Z3506,Z7298,Z3506,Z3506⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4833 u76 76) u115 115),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1485,Z5373,Z1485,Z1485⟩,⟨(R u111 (R u109 Z2443 109) 111),Z6822,(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨Z3762,Z7577,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,(R Z4991 u100 100),Z906,Z906⟩,⟨Z1790,Z5637,Z1790,Z1790⟩,⟨(R u126 (R u118 Z2813 118) 126),Z6980,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨Z294,(R Z4498 u100 100),Z294,Z294⟩,⟨Z1072,(R Z5128 u100 100),Z1072,Z1072⟩,⟨(R u7 Z1996 7),(R Z5769 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3056 121),Z7201,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z476,(R Z4761 u76 76),Z476,Z476⟩,⟨Z1228,Z5276,Z1228,Z1228⟩,⟨(R u111 Z2220 111),Z6748,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3566,Z7437,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),(R Z4853 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1582,Z5400,Z1582,Z1582⟩,⟨(R u121 Z2541 121),Z6856,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3805,Z7613,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4171 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z967 u91 91) u115 115),Z5015,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1828,(R Z5662 u100 100),Z1828,Z1828⟩,⟨Z2859,Z7044,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z327 71),Z4598,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5151,Z1114,Z1114⟩,⟨Z2047,Z5804,Z2047,Z2047⟩,⟨Z3326,Z7231,Z3326,Z3326⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4780 u76 76),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R Z1282 u91 91),Z5333,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2253,Z6781,Z2253,Z2253⟩,⟨Z3639,Z7473,Z3639,Z3639⟩⟩,⟨⟨Z779,(R Z4885 u76 76),Z779,Z779⟩,⟨(R u28 Z1623 28),Z5515,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u118 Z2605 118),Z6879,(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨Z3841,Z7701,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4266 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,Z5057,Z983,Z983⟩,⟨Z1894,(R (R Z5698 u100 100) u115 115),Z1894,Z1894⟩,⟨(R Z2903 u64 64),Z7075,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4698 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R Z5186 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),(R Z5856 u115 115),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3425,Z7270,Z3425,Z3425⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4814 u76 76) u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u27 Z1358 27),(R Z5353 u100 100),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6802,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3671,Z7520,Z3671,Z3671⟩⟩,⟨⟨(R Z810 u76 76),Z4914,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1698 65),Z5566,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2676,Z6899,Z2676,Z2676⟩,⟨(R Z3978 u76 76),Z7778,(R Z3978 u76 76),(R Z3978 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4040 u76 76),Z7822,(R u1 Z16 1)⟩,⟨Z882,Z4969,Z882,Z882⟩,⟨Z1758,Z5610,Z1758,Z1758⟩,⟨(R u118 Z2752 118),Z6933,(R u118 Z2752 118),(R u118 Z2752 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4454,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1020 u92 92),Z5105,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u118 Z1956 118),Z5739,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u121 Z2962 121),Z7173,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4746 u76 76) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R Z5251 u100 100),Z1210,Z1210⟩,⟨(R (R Z2185 u110 110) u122 122),Z6731,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3524,Z7330,Z3524,Z3524⟩⟩,⟨⟨Z689,(R (R Z4838 u76 76) u100 100),Z689,Z689⟩,⟨(R (R Z1497 u94 94) u125 125),Z5378,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2454,Z6832,Z2454,Z2454⟩,⟨Z3778,Z7586,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z912,(R Z4996 u100 100),Z912,Z912⟩,⟨(R (R Z1815 u100 100) u115 115),Z5642,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u118 Z2821 118),Z7004,(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4510 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R (R Z5133 u100 100) u115 115),Z1076,Z1076⟩,⟨(R u71 Z2013 71),(R Z5774 u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7206,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z486,(R Z4765 u76 76),Z486,Z486⟩,⟨Z1232,(R Z5293 u115 115),Z1232,Z1232⟩,⟨Z2224,Z6753,Z2224,Z2224⟩,⟨Z3585,Z7454,Z3585,Z3585⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4861 u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1594,Z5405,Z1594,Z1594⟩,⟨(R Z2556 u115 115),Z6861,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3823,Z7629,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4179,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,Z5020,Z971,Z971⟩,⟨Z1832,(R (R Z5667 u100 100) u115 115),Z1832,Z1832⟩,⟨(R Z2874 u115 115),Z7049,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u71 Z331 71),Z4618,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1123 u94 94),Z5156,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2054,(R Z5838 u115 115),Z2054,Z2054⟩,⟨Z3353,Z7246,Z3353,Z3353⟩⟩,⟨⟨Z551,(R Z4786 u76 76),Z551,Z551⟩,⟨(R (R Z1313 u30 30) u58 58),Z5339,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2269,Z6786,Z2269,Z2269⟩,⟨Z3645,Z7489,Z3645,Z3645⟩⟩,⟨⟨Z787,(R Z4890 u76 76),Z787,Z787⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5526 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2623,Z6885,Z2623,Z2623⟩,⟨Z3868,Z7707,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z162,Z4280,Z162,Z162⟩,⟨(R u28 Z987 28),Z5063,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1902 109),(R Z5704 u100 100),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2911,Z7120,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z363 71),(R Z4707 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5196 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z5863 u115 115),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3469,Z7276,Z3469,Z3469⟩⟩,⟨⟨Z626,(R Z4819 u76 76),Z626,Z626⟩,⟨(R u28 (R u27 Z1399 27) 28),(R (R Z5358 u100 100) u115 115),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6807,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3696,Z7535,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z823 1),Z4927,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5574,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2689,Z6903,Z2689,Z2689⟩,⟨(R Z3988 u76 76),Z7786,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4058,Z7828,(R u65 Z20 65)⟩,⟨Z888,Z4981,Z888,Z888⟩,⟨(R Z1762 u100 100),Z5614,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2761,Z6939,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z5117,Z1032,Z1032⟩,⟨(R u118 Z1969 118),Z5749,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u57 Z3029 57),Z7190,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,(R Z4751 u76 76),Z436,Z436⟩,⟨Z1217,Z5261,Z1217,Z1217⟩,⟨Z2189,Z6736,Z2189,Z2189⟩,⟨Z3534,Z7403,Z3534,Z3534⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4843 u76 76) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u27 Z1554 27),Z5384,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u111 Z2487 111),Z6838,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3784,Z7599,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4144 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z916,(R Z5001 u100 100),Z916,Z916⟩,⟨Z1820,Z5647,Z1820,Z1820⟩,⟨Z2828,Z7011,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z318 71),Z4556,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z5138,Z1088,Z1088⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5779 u115 115),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7219,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4771 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5303 u115 115),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2239,Z6758,Z2239,Z2239⟩,⟨Z3594,Z7459,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z748 71),(R Z4867 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1602 u91 91),(R Z5411 u115 115),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6865,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3827,Z7656,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4202,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z975 28),(R Z5037 u115 115),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1836,(R Z5673 u100 100),Z1836,Z1836⟩,⟨Z2878,Z7056,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),(R Z4655 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5173 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,(R Z5843 u115 115),Z2076,Z2076⟩,⟨Z3373,Z7260,Z3373,Z3373⟩⟩,⟨⟨Z555,(R Z4790 u76 76),Z555,Z555⟩,⟨(R (R Z1339 u94 94) u122 122),Z5343,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6792,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3653,Z7495,Z3653,Z3653⟩⟩,⟨⟨Z799,(R (R Z4897 u76 76) u115 115),Z799,Z799⟩,⟨Z1659,Z5532,Z1659,Z1659⟩,⟨Z2637,Z6889,Z2637,Z2637⟩,⟨Z3882,Z7716,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z166,Z4298,Z166,Z166⟩,⟨Z997,(R Z5076 u100 100),Z997,Z997⟩,⟨Z1920,Z5711,Z1920,Z1920⟩,⟨(R u118 Z2920 118),Z7145,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R u71 Z367 71),Z4726,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),Z5204,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6715,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3491,Z7285,Z3491,Z3491⟩⟩,⟨⟨(R u109 Z641 109),(R Z4823 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1411 28),Z5363,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u111 Z2432 111),Z6812,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3719,Z7542,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z847 65),(R Z4940 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R Z5587 u100 100),Z1724,Z1724⟩,⟨(R u124 Z2707 124),Z6911,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨(R (R Z4003 u76 76) u100 100),Z7792,(R (R Z4003 u76 76) u100 100),(R (R Z4003 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4076 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z901,(R Z4986 u115 115),Z901,Z901⟩,⟨Z1773,Z5632,Z1773,Z1773⟩,⟨(R u126 (R u118 Z2806 118) 126),Z6957,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨Z269,(R Z4490 u100 100),Z269,Z269⟩,⟨Z1058,(R Z5122 u115 115),Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z5757,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7196,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z456,(R (R Z4756 u76 76) u100 100),Z456,Z456⟩,⟨Z1223,Z5271,Z1223,Z1223⟩,⟨(R Z2212 u47 47),Z6741,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3550,Z7423,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4848 u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1563,Z5389,Z1563,Z1563⟩,⟨Z2507,Z6851,Z2507,Z2507⟩,⟨Z3795,Z7604,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4162,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R Z5007 u115 115),Z940,Z940⟩,⟨Z1824,(R Z5657 u100 100),Z1824,Z1824⟩,⟨Z2837,Z7037,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z322 71),Z4578,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5143 u115 115),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2036,Z5785,Z2036,Z2036⟩,⟨(R u111 Z3257 111),Z7223,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z515,(R Z4775 u76 76),Z515,Z515⟩,⟨(R u121 Z1270 121),(R Z5328 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2246,Z6763,Z2246,Z2246⟩,⟨Z3620,Z7466,Z3620,Z3620⟩⟩,⟨⟨Z770,(R Z4873 u76 76),Z770,Z770⟩,⟨Z1606,(R Z5509 u100 100),Z1606,Z1606⟩,⟨Z2589,Z6872,Z2589,Z2589⟩,⟨Z3831,Z7663,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4236 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z979 28),(R Z5042 u115 115),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1842,(R (R Z5688 u100 100) u115 115),Z1842,Z1842⟩,⟨Z2897,Z7068,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z339 7),Z4682,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5178 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),Z5849,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3384,Z7265,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z560 28),(R Z4795 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5348,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6797,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3661,Z7510,Z3661,Z3661⟩⟩,⟨⟨(R Z806 u76 76),Z4905,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5546 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z6894,Z2669,Z2669⟩,⟨Z3886,Z7772,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4396,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1003,Z5081,Z1003,Z1003⟩,⟨Z1928,Z5716,Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z7151,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,(R Z4735 u76 76),Z386,Z386⟩,⟨Z1193,Z5225,Z1193,Z1193⟩,⟨(R u46 Z2143 46),Z6719,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3500,Z7292,Z3500,Z3500⟩⟩,⟨⟨Z654,(R Z4828 u76 76),Z654,Z654⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5368 u115 115),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6817,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3756,Z7557,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z854 65),Z4945,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R Z5592 u100 100),Z1734,Z1734⟩,⟨Z2735,Z6918,Z2735,Z2735⟩,⟨(R Z4014 u76 76),Z7799,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4030 u76 76) u115 115),Z7813,(R u1 Z7 1)⟩,⟨Z875,Z4951,Z875,Z875⟩,⟨Z1746,Z5601,Z1746,Z1746⟩,⟨(R u118 Z2746 118),Z6925,(R u118 Z2746 118),(R u118 Z2746 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4446,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1015,Z5087,Z1015,Z1015⟩,⟨Z1951,Z5735,Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z7163,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4742 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,(R Z5242 u115 115),Z1206,Z1206⟩,⟨Z2171,Z6725,Z2171,Z2171⟩,⟨Z3517,Z7299,Z3517,Z3517⟩⟩,⟨⟨Z679,(R Z4834 u76 76),Z679,Z679⟩,⟨Z1487,Z5375,Z1487,Z1487⟩,⟨(R u111 Z2444 111),Z6824,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3763,Z7581,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4100,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,(R Z4992 u100 100),Z908,Z908⟩,⟨Z1802,(R Z5638 u115 115),Z1802,Z1802⟩,⟨(R u126 (R u118 Z2815 118) 126),Z6987,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨Z295,(R Z4500 u100 100),Z295,Z295⟩,⟨Z1073,(R Z5129 u100 100),Z1073,Z1073⟩,⟨(R u71 Z2007 71),Z5770,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u124 Z3105 124),Z7202,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z483,(R Z4762 u76 76),Z483,Z483⟩,⟨Z1229,(R Z5280 u115 115),Z1229,Z1229⟩,⟨(R u111 Z2221 111),Z6749,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3568,Z7438,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4854 u76 76) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1583,Z5402,Z1583,Z1583⟩,⟨(R u121 Z2542 121),Z6857,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3806,Z7614,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4172 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z5016 u115 115),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1829,(R Z5663 u100 100),Z1829,Z1829⟩,⟨Z2860,Z7045,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u118 Z1115 118),(R Z5152 u115 115),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z2050,(R Z5807 u115 115),Z2050,Z2050⟩,⟨Z3335,Z7237,Z3335,Z3335⟩⟩,⟨⟨Z547,(R Z4781 u76 76),Z547,Z547⟩,⟨Z1288,(R Z5335 u115 115),Z1288,Z1288⟩,⟨Z2255,Z6782,Z2255,Z2255⟩,⟨Z3641,Z7481,Z3641,Z3641⟩⟩,⟨⟨Z780,(R Z4886 u76 76),Z780,Z780⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5516 u115 115),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2610 u122 122),Z6880,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3854,Z7703,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4267 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z984 28),Z5060,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1897 u45 45),(R (R Z5699 u100 100) u115 115),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7091,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4699 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z5187,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),Z5857,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3427,Z7271,Z3427,Z3427⟩⟩,⟨⟨(R u28 Z566 28),(R Z4815 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5354 u100 100),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6804,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3689,Z7531,Z3689,Z3689⟩⟩,⟨⟨Z811,(R Z4916 u115 115),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z5567 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,Z6900,Z2678,Z2678⟩,⟨(R Z3980 u76 76),Z7780,(R Z3980 u76 76),(R Z3980 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4046 u76 76),Z7823,(R u1 Z17 1)⟩,⟨Z883,Z4972,Z883,Z883⟩,⟨(R Z1759 u100 100),Z5611,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u118 Z2755 118),Z6934,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4458,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1021 u92 92),Z5108,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u118 Z1960 118),(R Z5743 u115 115),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u121 Z2963 121),Z7175,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4747 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R (R Z5253 u100 100) u115 115),Z1212,Z1212⟩,⟨(R Z2186 u122 122),Z6732,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3525,Z7366,Z3525,Z3525⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4839 u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5379,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2472,Z6834,Z2472,Z2472⟩,⟨Z3780,Z7587,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4126,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,(R (R Z4997 u100 100) u115 115),Z913,Z913⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5643 u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2825,Z7005,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),Z4520,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z5134 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z5775,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z7213,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4767 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1233,Z5294,Z1233,Z1233⟩,⟨(R u111 Z2226 111),Z6755,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3589,Z7455,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),(R Z4862 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1595,Z5407,Z1595,Z1595⟩,⟨Z2560,Z6862,Z2560,Z2560⟩,⟨Z3824,Z7632,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4180,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z972 28),(R Z5024 u115 115),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1833,(R Z5668 u100 100),Z1833,Z1833⟩,⟨Z2875,Z7052,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z332 71),Z4620,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,Z5159,Z1129,Z1129⟩,⟨Z2055,Z5839,Z2055,Z2055⟩,⟨Z3355,Z7257,Z3355,Z3355⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4787 u76 76) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1322,(R Z5340 u100 100),Z1322,Z1322⟩,⟨(R u124 Z2271 124),Z6788,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3647,Z7490,Z3647,Z3647⟩⟩,⟨⟨Z788,(R Z4891 u76 76),Z788,Z788⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5527 u100 100) u115 115),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2632,Z6886,Z2632,Z2632⟩,⟨Z3875,Z7708,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z163,(R Z4294 u115 115),Z163,Z163⟩,⟨(R u28 Z988 28),Z5066,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u109 Z1908 109),(R Z5706 u100 100),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2914,Z7124,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z364 71),Z4712,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z5198,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5867 u115 115),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3470,Z7277,Z3470,Z3470⟩⟩,⟨⟨(R u109 Z629 109),(R Z4820 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 (R u27 Z1400 27) 28),(R Z5359 u100 100),(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6809,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3708,Z7538,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),Z4930,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5576,Z1706,Z1706⟩,⟨(R Z2690 u60 60),Z6905,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨(R Z3998 u76 76),Z7787,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,Z7829,(R u65 Z21 65)⟩,⟨Z892,Z4982,Z892,Z892⟩,⟨Z1763,Z5616,Z1763,Z1763⟩,⟨(R Z2771 u125 125),Z6941,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z247,(R Z4478 u100 100),Z247,Z247⟩,⟨Z1044,Z5118,Z1044,Z1044⟩,⟨(R Z1972 u110 110),Z5754,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3030 57),Z7193,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R Z4752 u76 76),Z440,Z440⟩,⟨Z1219,(R Z5263 u115 115),Z1219,Z1219⟩,⟨Z2193,Z6737,Z2193,Z2193⟩,⟨Z3545,Z7410,Z3545,Z3545⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4844 u76 76) u100 100) u115 115),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1556,(R Z5385 u115 115),Z1556,Z1556⟩,⟨(R u111 Z2489 111),Z6848,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3786,Z7600,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4146,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z5002,Z917,Z917⟩,⟨Z1821,Z5649,Z1821,Z1821⟩,⟨Z2830,Z7012,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z319 71),Z4562,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5139,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5780 u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7220,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z491,(R (R Z4772 u76 76) u100 100),Z491,Z491⟩,⟨(R u57 Z1242 57),(R Z5304 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6759,Z2242,Z2242⟩,⟨Z3596,Z7460,Z3596,Z3596⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4869 u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1603,Z5412,Z1603,Z1603⟩,⟨(R Z2584 u58 58),Z6867,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3828,Z7658,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4216,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,Z5038,Z976,Z976⟩,⟨Z1837,(R Z5674 u100 100),Z1837,Z1837⟩,⟨Z2884,Z7059,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z336 7),(R Z4674 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5174,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),(R Z5844 u115 115),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3375,Z7261,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z556 28),(R Z4792 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5345,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6793,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨Z3654,Z7496,Z3654,Z3654⟩⟩,⟨⟨Z800,(R Z4898 u76 76),Z800,Z800⟩,⟨(R u1 Z1663 1),Z5535,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2638,Z6890,Z2638,Z2638⟩,⟨Z3883,Z7769,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z179,Z4300,Z179,Z179⟩,⟨Z999,Z5077,Z999,Z999⟩,⟨Z1924,(R Z5712 u115 115),Z1924,Z1924⟩,⟨Z2923,Z7147,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z368 71),Z4728,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z5205,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6716,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3495,Z7286,Z3495,Z3495⟩⟩,⟨⟨Z646,(R Z4825 u76 76),Z646,Z646⟩,⟨(R (R u28 Z1420 28) u60 60),Z5364,(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨(R u111 Z2433 111),Z6813,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3721,Z7547,Z3721,Z3721⟩⟩,⟨⟨(R u65 Z849 65),Z4941,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5588 u100 100),Z1726,Z1726⟩,⟨(R u124 Z2710 124),Z6912,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨(R (R Z4004 u76 76) u100 100),Z7793,(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z4987,Z902,Z902⟩,⟨Z1779,(R Z5633 u115 115),Z1779,Z1779⟩,⟨(R u126 (R u118 Z2807 118) 126),Z6963,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨Z270,(R (R Z4494 u100 100) u115 115),Z270,Z270⟩,⟨Z1060,Z5124,Z1060,Z1060⟩,⟨(R u7 Z1987 7),Z5758,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7197,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z459,(R Z4757 u76 76),Z459,Z459⟩,⟨Z1224,(R Z5272 u115 115),Z1224,Z1224⟩,⟨Z2213,Z6743,Z2213,Z2213⟩,⟨Z3551,Z7425,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z713 7),(R Z4849 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u27 Z1566 27),Z5397,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2509 57),Z6852,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3799,Z7605,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4166,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z944,Z5009,Z944,Z944⟩,⟨Z1825,(R (R Z5658 u100 100) u115 115),Z1825,Z1825⟩,⟨Z2848,Z7038,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z324 71),Z4588,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,Z5145,Z1103,Z1103⟩,⟨Z2041,Z5787,Z2041,Z2041⟩,⟨(R (R Z3259 u125 125) u128 128),Z7225,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4777 u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u121 Z1271 121),Z5329,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,Z6764,Z2247,Z2247⟩,⟨Z3632,Z7467,Z3632,Z3632⟩⟩,⟨⟨Z771,(R Z4875 u76 76),Z771,Z771⟩,⟨(R u28 Z1611 28),Z5511,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u118 Z2598 118),Z6874,(R u118 Z2598 118),(R u118 Z2598 118)⟩,⟨Z3833,Z7669,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4240,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,Z5043,Z980,Z980⟩,⟨Z1844,(R Z5689 u100 100),Z1844,Z1844⟩,⟨(R (R Z2899 u54 54) u64 64),Z7070,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4684,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5182,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u100 100),Z5851,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3385,Z7266,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z562 28),(R Z4796 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z5349,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6798,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3663,Z7515,Z3663,Z3663⟩⟩,⟨⟨(R Z807 u76 76),Z4908,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1692 65),Z5548,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z6895,Z2670,Z2670⟩,⟨(R Z3955 u115 115),Z7774,(R Z3955 u115 115),(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4422 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1006,Z5082,Z1006,Z1006⟩,⟨Z1931,Z5718,Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z7153,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,(R Z4737 u76 76),Z387,Z387⟩,⟨Z1195,Z5228,Z1195,Z1195⟩,⟨(R u46 Z2154 46),Z6720,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3501,Z7293,Z3501,Z3501⟩⟩,⟨⟨Z657,(R Z4829 u76 76),Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),Z5369,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6818,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3758,Z7569,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z856 65),Z4946,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R (R Z5593 u100 100) u115 115),Z1735,Z1735⟩,⟨(R (R Z2740 u54 54) u61 61),Z6919,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4016 u76 76),Z7801,(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4032 u76 76) u115 115),Z7814,(R u1 Z13 1)⟩,⟨Z877,Z4966,Z877,Z877⟩,⟨Z1755,Z5605,Z1755,Z1755⟩,⟨(R u118 Z2749 118),Z6926,(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4450 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1017 u92 92),Z5102,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u118 Z1953 118),Z5737,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u121 Z2957 121),Z7165,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4744 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1207,Z5243,Z1207,Z1207⟩,⟨Z2177,Z6726,Z2177,Z2177⟩,⟨Z3519,Z7300,Z3519,Z3519⟩⟩,⟨⟨Z680,(R Z4835 u76 76),Z680,Z680⟩,⟨(R (R Z1495 u94 94) u125 125),Z5376,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u111 Z2446 111),Z6827,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3775,Z7583,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4103 u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z910,(R Z4993 u100 100),Z910,Z910⟩,⟨(R Z1813 u100 100),Z5639,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 (R u118 Z2816 118) 126),Z6990,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨Z296,(R Z4502 u100 100),Z296,Z296⟩,⟨Z1074,(R Z5131 u100 100),Z1074,Z1074⟩,⟨(R u71 Z2010 71),Z5771,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z7203,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4763 u76 76) u115 115),Z484,Z484⟩,⟨Z1230,Z5284,Z1230,Z1230⟩,⟨(R u111 Z2222 111),Z6751,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3570,Z7440,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z736 71),(R Z4856 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1588,(R Z5403 u115 115),Z1588,Z1588⟩,⟨(R u121 Z2550 121),Z6858,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3809,Z7621,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4177,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z969 u91 91) u115 115),Z5017,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1830,(R Z5665 u100 100),Z1830,Z1830⟩,⟨(R Z2872 u115 115),Z7046,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u71 Z329 71),Z4608,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u118 Z1118 118),Z5153,(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2052,(R Z5808 u115 115),Z2052,Z2052⟩,⟨Z3351,Z7239,Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z4783 u76 76),Z548,Z548⟩,⟨(R u28 Z1291 28),Z5336,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2257,Z6784,Z2257,Z2257⟩,⟨Z3642,Z7484,Z3642,Z3642⟩⟩,⟨⟨Z783,(R Z4888 u76 76),Z783,Z783⟩,⟨Z1640,(R Z5522 u100 100),Z1640,Z1640⟩,⟨Z2619,Z6883,Z2619,Z2619⟩,⟨Z3861,Z7704,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,Z4274,Z141,Z141⟩,⟨(R u28 Z985 28),(R Z5061 u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1898,(R (R Z5701 u100 100) u115 115),Z1898,Z1898⟩,⟨(R u118 Z2908 118),Z7094,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4700 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z5189,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5859,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3445,Z7273,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4816 u76 76),Z599,Z599⟩,⟨(R u28 (R u27 Z1396 27) 28),(R Z5356 u100 100),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6805,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3690,Z7532,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z814 1),Z4920,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z5569,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2679,Z6901,Z2679,Z2679⟩,⟨(R Z3982 u76 76),Z7781,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4048 u76 76),Z7825,(R u1 Z18 1)⟩,⟨Z884,Z4978,Z884,Z884⟩,⟨(R Z1760 u100 100),(R Z5612 u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2757,Z6937,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4470 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1022 u92 92),Z5114,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u118 Z1962 118),(R Z5744 u115 115),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7184,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4748 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1213,(R Z5257 u100 100),Z1213,Z1213⟩,⟨(R (R Z2187 u110 110) u122 122),Z6733,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3527,Z7398,Z3527,Z3527⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4840 u76 76) u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),Z5381,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6835,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3782,Z7597,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4138,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z914,(R Z4998 u100 100),Z914,Z914⟩,⟨(R Z1817 u115 115),(R Z5644 u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2826,Z7007,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),(R Z4535 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R Z5135 u100 100),Z1079,Z1079⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5776,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3211,Z7214,Z3211,Z3211⟩⟩,⟨⟨(R Z488 u76 76),(R Z4768 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1234,Z5295,Z1234,Z1234⟩,⟨(R u111 Z2232 111),Z6756,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3591,Z7456,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4863 u76 76) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1600 u91 91),(R Z5408 u115 115),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2576,Z6863,Z2576,Z2576⟩,⟨Z3825,Z7641,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4188,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,Z5026,Z973,Z973⟩,⟨Z1834,(R Z5669 u100 100),Z1834,Z1834⟩,⟨(R Z2876 u115 115),Z7054,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u71 Z333 71),Z4650,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5160 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z5840,Z2058,Z2058⟩,⟨Z3357,Z7258,Z3357,Z3357⟩⟩,⟨⟨Z553,(R Z4788 u76 76),Z553,Z553⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5341,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u124 Z2274 124),Z6789,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3649,Z7492,Z3649,Z3649⟩⟩,⟨⟨Z794,(R Z4893 u76 76),Z794,Z794⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5529 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2634,Z6887,Z2634,Z2634⟩,⟨Z3880,Z7713,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z164,(R Z4295 u115 115),Z164,Z164⟩,⟨Z989,(R Z5068 u115 115),Z989,Z989⟩,⟨(R u109 Z1911 109),Z5708,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u118 Z2916 118),Z7137,(R u118 Z2916 118),(R u118 Z2916 118)⟩⟩,⟨⟨(R u71 Z365 71),Z4718,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),Z5199,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z6713,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3471,Z7278,Z3471,Z3471⟩⟩,⟨⟨Z631,(R (R Z4821 u76 76) u115 115),Z631,Z631⟩,⟨(R u28 (R u27 Z1402 27) 28),(R Z5360 u100 100),(R u28 (R u27 Z1402 27) 28),(R u28 (R u27 Z1402 27) 28)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6810,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3713,Z7539,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R Z4932 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5578 u115 115),Z1712,Z1712⟩,⟨(R Z2691 u60 60),Z6906,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨(R (R Z4001 u76 76) u100 100),Z7789,(R (R Z4001 u76 76) u100 100),(R (R Z4001 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4070,Z7832,(R u65 Z22 65)⟩,⟨Z894,Z4984,Z894,Z894⟩,⟨(R Z1764 u100 100),Z5618,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z6944,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨Z267,(R Z4480 u100 100),Z267,Z267⟩,⟨Z1046,Z5120,Z1046,Z1046⟩,⟨Z1977,Z5755,Z1977,Z1977⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7194,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z452,(R Z4754 u76 76),Z452,Z452⟩,⟨Z1220,Z5268,Z1220,Z1220⟩,⟨Z2198,Z6739,Z2198,Z2198⟩,⟨Z3546,Z7411,Z3546,Z3546⟩⟩,⟨⟨Z705,(R (R Z4845 u76 76) u100 100),Z705,Z705⟩,⟨Z1557,Z5386,Z1557,Z1557⟩,⟨Z2498,Z6849,Z2498,Z2498⟩,⟨Z3787,Z7601,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4150,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z926 27),Z5005,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1822,(R Z5653 u100 100),Z1822,Z1822⟩,⟨Z2832,Z7017,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z320 71),(R Z4571 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5141,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5782 u115 115),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7221,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4773 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5306 u115 115),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2243,Z6760,Z2243,Z2243⟩,⟨Z3613,Z7461,Z3613,Z3613⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4870 u76 76),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1604 u91 91),Z5414,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6868,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3829,Z7659,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4220,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z5039,Z977,Z977⟩,⟨Z1838,(R Z5679 u100 100),Z1838,Z1838⟩,⟨Z2885,Z7060,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z337 7),(R Z4675 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5175,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),(R Z5846 u115 115),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3378,Z7263,Z3378,Z3378⟩⟩,⟨⟨Z557,(R Z4793 u76 76),Z557,Z557⟩,⟨(R u28 (R u27 Z1342 27) 28),Z5346,(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6794,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3656,Z7499,Z3656,Z3656⟩⟩,⟨⟨Z804,(R Z4900 u76 76),Z804,Z804⟩,⟨(R u1 Z1666 1),Z5544,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,Z6892,Z2666,Z2666⟩,⟨Z3884,Z7770,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4370,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1000,Z5078,Z1000,Z1000⟩,⟨Z1925,Z5713,Z1925,Z1925⟩,⟨(R Z2929 u128 128),Z7148,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4733 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1177,Z5207,Z1177,Z1177⟩,⟨Z2136,Z6717,Z2136,Z2136⟩,⟨Z3496,Z7288,Z3496,Z3496⟩⟩,⟨⟨Z652,(R (R Z4826 u76 76) u100 100),Z652,Z652⟩,⟨Z1447,Z5366,Z1447,Z1447⟩,⟨(R u111 Z2434 111),Z6814,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3722,Z7548,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z851 65),Z4942,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1728,(R Z5589 u100 100),Z1728,Z1728⟩,⟨(R (R Z2715 u100 100) u115 115),Z6913,(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩,⟨(R Z4006 u76 76),Z7796,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,Z4988,Z904,Z904⟩,⟨Z1787,Z5634,Z1787,Z1787⟩,⟨(R u126 (R u118 Z2809 118) 126),Z6966,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨Z288,(R (R Z4495 u100 100) u115 115),Z288,Z288⟩,⟨Z1067,Z5126,Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z5760,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7198,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨Z472,(R Z4758 u76 76),Z472,Z472⟩,⟨Z1225,Z5273,Z1225,Z1225⟩,⟨(R Z2214 u47 47),Z6744,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3563,Z7426,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z716 7),(R Z4850 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u27 Z1572 27),(R Z5398 u115 115),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2512 57),Z6854,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3801,Z7607,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u91 91),Z5011,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1826,(R Z5659 u100 100),Z1826,Z1826⟩,⟨Z2849,Z7040,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z325 71),Z4594,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u118 Z1106 118),Z5148,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨Z2042,Z5801,Z2042,Z2042⟩,⟨Z3317,Z7227,Z3317,Z3317⟩⟩,⟨⟨(R Z541 u76 76),(R Z4778 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1279 121),Z5330,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2249,Z6775,Z2249,Z2249⟩,⟨Z3633,Z7469,Z3633,Z3633⟩⟩,⟨⟨Z774,(R Z4883 u76 76),Z774,Z774⟩,⟨(R u28 Z1612 28),Z5512,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u118 Z2599 118),Z6876,(R u118 Z2599 118),(R u118 Z2599 118)⟩,⟨Z3835,Z7697,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4252,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z981 28),Z5046,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1871,(R Z5690 u100 100),Z1871,Z1871⟩,⟨(R (R Z2900 u54 54) u64 64),Z7073,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4694 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5183 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5853 u115 115),Z2083,Z2083⟩,⟨Z3386,Z7267,Z3386,Z3386⟩⟩,⟨⟨(R u28 Z563 28),(R Z4798 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5351,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6799,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3665,Z7517,Z3665,Z3665⟩⟩,⟨⟨Z808,Z4910,Z808,Z808⟩,⟨(R u65 Z1694 65),Z5550,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6896,Z2672,Z2672⟩,⟨(R Z3974 u76 76),Z7775,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4426,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1008,(R Z5083 u115 115),Z1008,Z1008⟩,⟨(R u46 Z1935 46),Z5732,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2946 57),Z7154,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4739 u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,(R Z5235 u100 100),Z1197,Z1197⟩,⟨(R Z2160 u58 58),Z6722,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3503,Z7294,Z3503,Z3503⟩⟩,⟨⟨(R u46 Z661 46),(R Z4831 u76 76),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5370,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6820,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨Z3759,Z7573,Z3759,Z3759⟩⟩,⟨⟨Z859,(R Z4947 u115 115),Z859,Z859⟩,⟨Z1737,(R Z5595 u100 100),Z1737,Z1737⟩,⟨(R (R Z2741 u54 54) u61 61),Z6920,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4022 u76 76),Z7802,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29727 ok29727)
