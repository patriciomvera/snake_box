import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s28600 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15704612970) (lf 90117) (lf 90117)) (node (lf 783718705347707014) (lf 13690830906) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1712209) (lf 1044931879700398088) (lf 1712209) (lf 1712209)) (node (lf 17114800375) (lf 7969903251635556663322) (lf 17114800375) (lf 17114800375))) (node (node (lf 1663115) (lf 116553870049304) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 8855464076158700388406) (lf 11879702699) (lf 11879702699)) (node (lf 8120901717) (lf 7305631306099873546252) (lf 8120901717) (lf 8120901717)) (node (lf 3277083) (lf 1071946878650400804) (lf 3277083) (lf 3277083))) (node (node (lf 12013707411) (lf 1026913080728420380) (lf 12013707411) (lf 12013707411)) (node (lf 11732412989545260630046) (lf 1080989262411513956) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 7231862348601457147924) (lf 15772442819) (lf 15772442819)) (node (lf 3408215) (lf 1044949475510583358) (lf 3408215) (lf 3408215))) (node (node (lf 2214846491) (lf 9150503887250951602216) (lf 2214846491) (lf 2214846491)) (node (lf 5436399685) (lf 6124985639985762959368) (lf 5436399685) (lf 5436399685)) (node (lf 69826572574799) (lf 7305658333195195957270) (lf 69826572574799) (lf 69826572574799)) (lf 119856096296967))) (node (node (node (lf 1597579) (lf 123154631229498) (lf 1597579) (lf 1597579)) (node (lf 97318121824421) (lf 136353133035596) (lf 97318121824421) (lf 97318121824421)) (node (lf 132506252353743) (lf 1044946173351772168) (lf 132506252353743) (lf 132506252353743)) (node (lf 958573) (lf 7453277327278972731424) (lf 958573) (lf 958573))) (node (node (lf 647185) (lf 15704342552) (lf 647185) (lf 647185)) (node (lf 11879702697) (lf 1117024657037197370) (lf 11879702697) (lf 11879702697)) (node (lf 136904298930389) (lf 7453376395475658784780) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260711) (lf 7453367402570055188518) (lf 3260711) (lf 3260711))) (node (node (lf 14228299922) (lf 15704342556) (lf 14228299922) (lf 14228299922)) (node (lf 12752126112) (lf 666609718516678668) (lf 12752126112) (lf 12752126112)) (node (lf 125909249589412) (lf 7969786154746709934100) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391845) (lf 936859779476357194) (lf 3391845) (lf 3391845))) (node (node (lf 1318945) (lf 16107044908) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 7305586267904576503816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317913600174) (lf 1044939577221431318) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9328967704))) (node (node (node (lf 11074084997) (lf 1053965467436007520) (lf 11074084997) (lf 11074084997)) (node (lf 32438613270563) (lf 139652607492186) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107586627) (lf 7010429357724455305228) (lf 6107586627) (lf 6107586627)) (node (lf 3227907) (lf 7969930276531855818784) (lf 3227907) (lf 3227907))) (node (node (lf 1695919) (lf 981896874993221656) (lf 1695919) (lf 1695919)) (node (lf 4228309015) (lf 9150566961834990714964) (lf 4228309015) (lf 4228309015)) (node (lf 120410617757850) (lf 7231799298206673846292) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277113) (lf 1071984265803972646) (lf 3277113) (lf 3277113))) (node (node (lf 1677910025) (lf 1080987063388209180) (lf 1677910025) (lf 1677910025)) (node (lf 46734412128323) (lf 792723702222815268) (lf 46734412128323) (lf 46734412128323)) (node (lf 136355549880488) (lf 909808494898135060) (lf 136355549880488) (lf 136355549880488)) (lf 3342703)) (node (node (lf 11208532131) (lf 1053954470104891436) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 7453205256490795139080) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124957360) (lf 1044946174291296278) (lf 132507124957360) (lf 132507124957360)) (lf 131950724382748))) (node (node (node (lf 1122313) (lf 128649974218776) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 131957099724906) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551708308) (lf 7453160222693544607756) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293453) (lf 7231916400593078714404) (lf 3293453) (lf 3293453))) (node (node (lf 14026940557) (lf 1144034160575987736) (lf 14026940557) (lf 14026940557)) (node (lf 8120623129) (lf 8855464095949909688410) (lf 8120623129) (lf 8120623129)) (node (lf 1585320401457315920) (lf 693635712783958036) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408201) (lf 7674728336952530599984) (lf 3408201) (lf 3408201))) (node (node (lf 85231410240267290920763402) (lf 100066832859176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276495052932) (lf 5460866824533992112136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071985919098699946) (lf 7453178242589612261398) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506553)) (node (node (lf 92370051022980) (lf 1144039658134208556) (lf 92370051022980) (lf 92370051022980)) (node (lf 5436465223) (lf 7305658325498614562824) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 738675007592628250) (lf 1728691) (lf 1728691)) (lf 139647305891884)))) (node (node (node (node (lf 286739) (lf 16644137080) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 15301640250) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 7305793433487435923464) (lf 6510223439) (lf 6510223439)) (node (lf 2039929) (lf 972862188216320026) (lf 2039929) (lf 2039929))) (node (node (lf 42334217805837) (lf 6845464600) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 1117004865827602490) (lf 11745452199) (lf 11745452199)) (node (lf 6510288921) (lf 7231862344203410636812) (lf 6510288921) (lf 6510288921)) (node (lf 3440925) (lf 7305703377987562766374) (lf 3440925) (lf 3440925))) (node (node (lf 14161207443) (lf 112155286667292) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 9372026978707803340900) (lf 12819292335) (lf 12819292335)) (node (lf 59930162520133) (lf 738671709057744916) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391835) (lf 1044943978355015748) (lf 3391835) (lf 3391835))) (node (node (lf 2080595991) (lf 1116985074618515496) (lf 2080595991) (lf 2080595991)) (node (lf 5436399625) (lf 7231790284410349322248) (lf 5436399625) (lf 5436399625)) (node (lf 69826438291503) (lf 1044926383081701398) (lf 69826438291503) (lf 69826438291503)) (lf 9328492568))) (node (node (node (lf 7158066364012550996100) (lf 981896878281670732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 125358553464916) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353681) (lf 972852292611670024) (lf 132506252353681) (lf 132506252353681)) (node (lf 14093884496544902529118) (lf 7453367399271520305184) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187975) (lf 918834384642424856) (lf 1187975) (lf 1187975)) (node (lf 16174686377) (lf 9150539935839179931724) (lf 16174686377) (lf 16174686377)) (node (lf 16644776148) (lf 1044946173620207628) (lf 16644776148) (lf 16644776148)) (node (lf 3162411) (lf 7674737338654227218470) (lf 3162411) (lf 3162411))) (node (node (lf 1237015) (lf 918834384642424860) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 909804098395127820) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 855765299369590804) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539301) (lf 1071971067906211920) (lf 3539301) (lf 3539301))) (node (node (lf 10625473221738958618640) (lf 954863182198259756) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129206509478091) (lf 675614717204676616) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856946257) (lf 7674728322658879438870) (lf 62129856946257) (lf 62129856946257)) (lf 136348770959384))) (node (node (node (lf 13221601413) (lf 1080989264223535204) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 131956428636256) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569923) (lf 7674512144379207122956) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935))) (node (node (lf 2214731789) (lf 1053954470104891416) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 1053958868151615572) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 7969669061156398088212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440955) (lf 7453367404769078444074) (lf 3440955) (lf 3440955))) (node (node (lf 2214797333) (lf 1117021358502264860) (lf 2214797333) (lf 2214797333)) (node (lf 6778691653) (lf 1071950177655177258) (lf 6778691653) (lf 6778691653)) (node (lf 61030076604459) (lf 972858889681436692) (lf 61030076604459) (lf 61030076604459)) (lf 3457393)) (node (node (lf 11476983971) (lf 116555078336556) (lf 11476983971) (lf 11476983971)) (node (lf 12249124496039062568972) (lf 6125057697579801018376) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007735) (lf 1044953870872805398) (lf 1007735) (lf 1007735)) (lf 819747500218302504))) (node (node (node (lf 79174032212100) (lf 11274616856) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532857727317475340) (lf 139654083887216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376071191) (lf 6125012663782550487052) (lf 6376071191) (lf 6376071191)) (node (lf 3260687) (lf 7969786163542802956324) (lf 3260687) (lf 3260687))) (node (node (lf 11879587985) (lf 125351171489816) (lf 11879587985) (lf 11879587985)) (node (lf 171531867439128) (lf 9150639022727563657306) (lf 171531867439128) (lf 171531867439128)) (node (lf 15101264080) (lf 6125039689778361270292) (lf 15101264080) (lf 15101264080)) (node (lf 3260747) (lf 1044946176036126768) (lf 3260747) (lf 3260747))) (node (node (lf 120407194820755) (lf 119858042454056) (lf 120407194820755) (lf 120407194820755)) (node (lf 5302181955) (lf 6272523563778688778248) (lf 5302181955) (lf 5302181955)) (node (lf 7315742765) (lf 7231844335302459260950) (lf 7315742765) (lf 7315742765)) (lf 3391869)) (node (node (lf 125355399856260) (lf 1144050653250650156) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 747672311242735624) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 7969741122048971030554) (lf 958549) (lf 958549)) (lf 1138746)))) (node (node (node (node (lf 1204357) (lf 981884783653765174) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 16643981370) (lf 3288670247) (lf 3288670247)) (node (lf 7583965261) (lf 882780300064096264) (lf 7583965261) (lf 7583965261)) (node (lf 16712122600) (lf 6493992592248802672672) (lf 16712122600) (lf 16712122600))) (node (node (lf 112709673787525) (lf 12214255640) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452263) (lf 1117012562409111610) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 7453232280287582666764) (lf 6510288981) (lf 6510288981)) (node (lf 3244321) (lf 1044931881713664038) (lf 3244321) (lf 3244321))) (node (node (lf 1220629) (lf 136347495268380) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 1144050653250650214) (lf 17114325151) (lf 17114325151)) (node (lf 13134604253569890156580) (lf 7231889370199221420052) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 475180) (lf 6375596055) (lf 6375596055)) (node (lf 5973254153) (lf 7969660047360073564168) (lf 5973254153) (lf 5973254153)) (node (lf 132507192090831) (lf 7453250300183650320406) (lf 132507192090831) (lf 132507192090831)) (lf 100064886702104))) (node (node (node (lf 2483101701) (lf 1026937272601968724) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289417) (lf 136353669906516) (lf 128104984289417) (lf 128104984289417)) (node (lf 8855446076609906966672) (lf 1071984263790706696) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114775790) (lf 7674737335355692335136) (lf 17114775790) (lf 17114775790))) (node (node (lf 1302667) (lf 1026920777309929496) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 1026932872072429644) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 972854491634925580) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 7969903258232626429990) (lf 3309867) (lf 3309867))) (node (node (lf 86871553228934) (lf 981896874993221660) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161584323) (lf 891795197443751958) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012120989734) (lf 7674728321559367811092) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457383) (lf 130857453863006) (lf 3457383) (lf 3457383))) (node (node (lf 10625756950164750401552) (lf 1080963973643681836) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129207314768067) (lf 6125012661583527231496) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792662171696) (lf 7453376400973216923670) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1105948))) (node (node (node (lf 73735) (lf 2953019416) (lf 73735) (lf 73735)) (node (lf 128654538793098) (lf 128658162139236) (lf 128654538793098) (lf 128654538793098)) (node (lf 12544308436063486623764) (lf 8781316788803793485836) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211529) (lf 7969741127546529169444) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 981901273039798296) (lf 3288473609) (lf 3288473609)) (node (lf 135801968320663) (lf 8855491114249139077204) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376087631) (lf 6051225691885624573972) (lf 6376087631) (lf 6376087631)) (node (lf 3162431) (lf 7969903260431649685546) (lf 3162431) (lf 3162431))) (node (node (lf 5972959257) (lf 918826688060948520) (lf 5972959257) (lf 5972959257)) (node (lf 125908377182403) (lf 909831586185822270) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288167125515646877738) (lf 5903651740395191353366) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3473779)) (node (node (lf 15235113123) (lf 1080983764853276716) (lf 15235113123) (lf 15235113123)) (node (lf 114912724033677) (lf 7305649318299359805448) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 6272613645666841002010) (lf 811091) (lf 811091)) (lf 100064886702124))) (node (node (node (lf 1138699) (lf 981877083783626776) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 918834386387435574) (lf 4228259887) (lf 4228259887)) (node (lf 7986733079) (lf 7305604284502109274124) (lf 7986733079) (lf 7986733079)) (node (lf 3227925) (lf 7453367401470543560740) (lf 3227925) (lf 3227925))) (node (node (lf 1204243) (lf 1144046255204073496) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 8634103170363527299168) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 7231844334202947633172) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 1071953475720167472) (lf 3490125) (lf 3490125))) (node (node (lf 981871590588432522) (lf 128654135607336) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 843847) (lf 7305541231908302716936) (lf 843847) (lf 843847)) (node (lf 7315693645) (lf 7969714098252183502870) (lf 7315693645) (lf 7315693645)) (lf 3506557)) (node (node (lf 88858040197222780681601030) (lf 119858981978166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 765686709752250376) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 7453277323980437848090) (lf 991351) (lf 991351)) (lf 14630871130)))) (node (node (node (node (lf 1335431) (lf 1053942377691824182) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 125358016593996) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583965201) (lf 891787499318853640) (lf 7583965201) (lf 7583965201)) (node (lf 1007723) (lf 7453232291282698944544) (lf 1007723) (lf 1007723))) (node (node (lf 112159649513604) (lf 14630469656) (lf 112159649513604) (lf 112159649513604)) (node (lf 62125695672361) (lf 1080989262411497530) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426865689) (lf 7453277316283856453644) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227941) (lf 855775194974240806) (lf 3227941) (lf 3227941))) (node (node (lf 10182981044251920580612) (lf 14630469660) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564849) (lf 666607519493423112) (lf 1564849) (lf 1564849)) (node (lf 125909316706469) (lf 8781415872393642328084) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473761) (lf 1044953874094030918) (lf 3473761) (lf 3473761))) (node (node (lf 12819112095) (lf 15033172012) (lf 12819112095) (lf 12819112095)) (node (lf 1477229061658427400) (lf 5682272789415183171592) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 140203773485263) (lf 7305766419586253045782) (lf 140203773485263) (lf 140203773485263)) (lf 119856096296984))) (node (node (node (lf 4630618117) (lf 1053962168901124186) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881915957384) (lf 14630568026) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 696403) (lf 6051198665889813790732) (lf 696403) (lf 696403)) (node (lf 140204243271870) (lf 7969903254934091546656) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1433735) (lf 1116992771199516696) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 9371972922318135263308) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 6051207677487115059220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 7969930279830390702118) (lf 3244337) (lf 3244337))) (node (node (lf 13745439023113) (lf 1117009263874179100) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235342531) (lf 909811795379175450) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803241) (lf 7969885233938512265236) (lf 136905372803241) (lf 136905372803241)) (lf 3457387)) (node (node (lf 1335331) (lf 954875276826345516) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 6125039683181291503624) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192074417) (lf 1044943975268007958) (lf 132507192074417) (lf 132507192074417)) (lf 119856096296988))) (node (node (node (lf 1122439) (lf 116553869918232) (lf 1122439) (lf 1122439)) (node (lf 59926672416811) (lf 15704342630) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311307530389) (lf 6272568601973985820684) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 7453250307880231714852) (lf 3178765) (lf 3178765))) (node (node (lf 5436219409) (lf 1008926169741606936) (lf 5436219409) (lf 5436219409)) (node (lf 1107986125593821334) (lf 1008926170144309338) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523603999) (lf 7231817312605183361044) (lf 8523603999) (lf 8523603999)) (node (lf 3309887) (lf 972870984309342250) (lf 3309887) (lf 3309887))) (node (node (lf 32437539397651) (lf 92365822197800) (lf 32437539397651) (lf 32437539397651)) (node (lf 125908377182341) (lf 127556637384774) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857656139978) (lf 6493947550754970746902) (lf 130857656139978) (lf 130857656139978)) (lf 3408249)) (node (node (lf 10773096719422698307588) (lf 1117015860944044076) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 112713499443340) (lf 738665111987978248) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 7453205266386399789082) (lf 2023635) (lf 2023635)) (lf 9328967724))) (node (node (node (lf 614411) (lf 1144006672784883736) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 9150539923744552026166) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856315682838) (lf 6125039685380314759180) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 3293463) (lf 7674755351953225105444) (lf 3293463) (lf 3293463))) (node (node (lf 3422773267) (lf 819747494782369820) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 1144037459110969440) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 7969714097152671875092) (lf 6913024067) (lf 6913024067)) (node (lf 3424597) (lf 1044943977952362558) (lf 3424597) (lf 3424597))) (node (node (lf 18143888187405) (lf 7822239234749645635624) (lf 18143888187405) (lf 18143888187405)) (node (lf 113263053914246) (lf 5534689829625983565832) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856929895) (lf 6493992586751244533782) (lf 62129856929895) (lf 62129856929895)) (lf 3408255)) (node (node (lf 100616656707747) (lf 128655075131446) (lf 100616656707747) (lf 100616656707747)) (node (lf 13893198023) (lf 7453277314084833198088) (lf 13893198023) (lf 13893198023)) (node (lf 8523800631) (lf 882790195668746266) (lf 8523800631) (lf 8523800631)) (lf 1106022))))) (node (node (node (node (node (lf 155653) (lf 16643981319) (lf 155653) (lf 155653)) (node (lf 819747502366670982) (lf 14227767354) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436465229) (lf 7453340364479616499720) (lf 5436465229) (lf 5436465229)) (node (lf 16712130743) (lf 909811793433018394) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 119852807585816) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 8855491097756464660534) (lf 11879702695) (lf 11879702695)) (node (lf 5973385241) (lf 7453205258689818394636) (lf 5973385241) (lf 5973385241)) (node (lf 3293467) (lf 7010528451209908797478) (lf 3293467) (lf 3293467))) (node (node (lf 14161191059) (lf 1116985074618007580) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719070832476190) (lf 8855491123045232099428) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15772442787) (lf 7305649324896429572116) (lf 15772442787) (lf 15772442787)) (node (lf 3424599) (lf 972881979425620030) (lf 3424599) (lf 3424599))) (node (node (lf 2214846487) (lf 9371864816135868874792) (lf 2214846487) (lf 2214846487)) (node (lf 5973270597) (lf 6272559592575707807752) (lf 5973270597) (lf 5973270597)) (node (lf 69826438324327) (lf 7453232285785140805654) (lf 69826438324327) (lf 69826438324327)) (lf 9328361496))) (node (node (node (lf 1335443) (lf 128652189450298) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 139651667968076) (lf 128104447402149) (lf 128104447402149)) (node (lf 132506252353741) (lf 7969930263337716285448) (lf 132506252353741) (lf 132506252353741)) (node (lf 208915397509228) (lf 7453340377673756033056) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 385055) (lf 16107044888) (lf 385055) (lf 385055)) (node (lf 132503030849705) (lf 1144050653250650170) (lf 132503030849705) (lf 132503030849705)) (node (lf 136354476007636) (lf 1044943974596919308) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309863) (lf 7674728331454972461094) (lf 3309863) (lf 3309863))) (node (node (lf 116558232961156) (lf 16107044892) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 666609718919331852) (lf 1597507) (lf 1597507)) (node (lf 127558718357668) (lf 792714904586289172) (lf 127558718357668) (lf 127558718357668)) (node (lf 3424613) (lf 972891875030270032) (lf 3424613) (lf 3424613))) (node (node (lf 18143888220177) (lf 16643981356) (lf 18143888220177) (lf 18143888220177)) (node (lf 99740291233317385855918090) (lf 7453160220494521352200) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1144046262788145326) (lf 8781505945485701529622) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 128652189450264))) (node (node (node (lf 13221568645) (lf 1144037459715145824) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 125359358771296) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 7231790286609372577804) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 936836689732173856) (lf 3252619) (lf 3252619))) (node (node (lf 7600842271574581133446) (lf 1008918473160097816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691307031) (lf 9150593983432754987092) (lf 3691307031) (lf 3691307031)) (node (lf 120410617757850) (lf 7305586274501646270484) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309881) (lf 7453277332776530870314) (lf 3309881) (lf 3309881))) (node (node (lf 48929945346057) (lf 1080989262411497500) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042021443) (lf 90167805984804) (lf 55531042021443) (lf 55531042021443)) (node (lf 1117024664621449384) (lf 1044946174157078548) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3375473)) (node (node (lf 11476967587) (lf 1080976068271767596) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 7674566185375712411656) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124760752) (lf 7969930271034297679894) (lf 132507124760752) (lf 132507124760752)) (lf 139647305891868))) (node (node (node (lf 2751668233) (lf 136347495137304) (lf 2751668233) (lf 2751668233)) (node (lf 59926672416805) (lf 136355146301546) (lf 59926672416805) (lf 59926672416805)) (node (lf 972894631594852500) (lf 7674521151578461880332) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162383) (lf 7305703376888051138596) (lf 3162383) (lf 3162383))) (node (node (lf 10805715081) (lf 1080987063388209176) (lf 10805715081) (lf 10805715081)) (node (lf 8120508441) (lf 9371972930014716657754) (lf 8120508441) (lf 8120508441)) (node (lf 1585320401457315872) (lf 1044919785877618708) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457353) (lf 7674737344151785357360) (lf 3457353) (lf 3457353))) (node (node (lf 85232590831888008332066826) (lf 11274764328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412670172895966150788) (lf 5682227753418909384712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584194667) (lf 7674539171474529533974) (lf 7584194667) (lf 7584194667)) (lf 3187075)) (node (node (lf 125355601207458) (lf 1080992560946429996) (lf 125355601207458) (lf 125355601207458)) (node (lf 6376005711) (lf 7453232278088559411208) (lf 6376005711) (lf 6376005711)) (node (lf 135255098540210) (lf 6272640667264605274138) (lf 135255098540210) (lf 135255098540210)) (lf 12214919222)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046757502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 835642) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965263) (lf 7453367386077380771848) (lf 7583965263) (lf 7583965263)) (node (lf 1693419988264583256) (lf 1071941381092261914) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 80999653353768227677749252) (lf 131948911886360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 1144026463994478650) (lf 12819226795) (lf 12819226795)) (node (lf 991321) (lf 7453223273088327909388) (lf 991321) (lf 991321)) (node (lf 3522845) (lf 7453277330577507614758) (lf 3522845) (lf 3522845))) (node (node (lf 12013756563) (lf 119852807585820) (lf 12013756563) (lf 12013756563)) (node (lf 12819292319) (lf 9372063007504822370404) (lf 12819292319) (lf 12819292319)) (node (lf 55531981545509) (lf 6272640663966070390804) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440987) (lf 7969930296323065118788) (lf 3440987) (lf 3440987))) (node (node (lf 4228112411) (lf 8855491090059883266088) (lf 4228112411) (lf 4228112411)) (node (lf 5973270537) (lf 7305577260705321746440) (lf 5973270537) (lf 5973270537)) (node (lf 110621361578709332567638062) (lf 6494019608349008805910) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 1105944))) (node (node (node (lf 1089541) (lf 1026932874555457612) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 14227914836) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080987069898670284) (lf 1044953869933281288) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 14093884496544902529086) (lf 7674728328156437577760) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302673) (lf 954863182198259736) (lf 1302673) (lf 1302673)) (node (lf 132503030800529) (lf 9150566957436944203852) (lf 132503030800529) (lf 132503030800529)) (node (lf 16644833497) (lf 8781559983183671934988) (lf 16644833497) (lf 16644833497)) (node (lf 3195179) (lf 891803991993270310) (lf 3195179) (lf 3195179))) (node (node (lf 3691192343) (lf 100062403674140) (lf 3691192343) (lf 3691192343)) (node (lf 97322144410151951708749891) (lf 909804098797781004) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13208400242012121219142) (lf 1044939577087213588) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359079) (lf 1071984268622544976) (lf 3359079) (lf 3359079))) (node (node (lf 87046200935750735069642768) (lf 1026920777309929516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129206375243971) (lf 1044917586049024008) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856716849) (lf 7969876227838769135638) (lf 62129856716849) (lf 62129856716849)) (lf 139647037456408))) (node (node (node (lf 11074183301) (lf 1080992562758418538) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 136354475212896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 7969660049559096819724) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 1080976068271767576) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1080980466318491732) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034719) (lf 675621314274443284) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473723) (lf 7453376411968333201450) (lf 3473723) (lf 3473723))) (node (node (lf 1677893641) (lf 1144050653250650140) (lf 1677893641) (lf 1677893641)) (node (lf 55531042086981) (lf 891809491094913072) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133265261609034) (lf 8781623037976501747732) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3482023)) (node (node (lf 12013854883) (lf 1080980466318344236) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531337228) (lf 6272631650169745866760) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974947) (lf 1071939182069006358) (lf 974947) (lf 974947)) (lf 92368037265448))) (node (node (node (lf 756683911430455428) (lf 819747494782369816) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (node (lf 5973270551) (lf 6272586616372495335436) (lf 5973270551) (lf 5973270551)) (node (lf 3293455) (lf 792723700679311396) (lf 3293455) (lf 3293455))) (node (node (lf 14027071633) (lf 1080989262411497496) (lf 14027071633) (lf 14027071633)) (node (lf 1405189058061467672) (lf 9150666044325327929434) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 15101264032) (lf 6272613642368306118676) (lf 15101264032) (lf 15101264032)) (node (lf 3342667) (lf 936845485825196080) (lf 3342667) (lf 3342667))) (node (node (lf 86871821664394) (lf 123156577386536) (lf 86871821664394) (lf 86871821664394)) (node (lf 6912794691) (lf 6493884492663606050824) (lf 6912794691) (lf 6912794691)) (node (lf 7584194661) (lf 7305631311597431685142) (lf 7584194661) (lf 7584194661)) (lf 3416479)) (node (node (lf 125355601207428) (lf 12214288438) (lf 125355601207428) (lf 125355601207428)) (node (lf 7449731147) (lf 1044926382142177288) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 747682206847385626) (lf 2023543) (lf 2023543)) (lf 14228185172)))) (node (node (node (node (lf 1335429) (lf 1008906381418037302) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 17046683706) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 1044942874816839688) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712122584) (lf 7453223284083444187168) (lf 16712122584) (lf 16712122584))) (node (node (lf 79174300680324) (lf 475160) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040583343) (lf 1144034160575987770) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 7453250294686092181516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 7305766428382346068006) (lf 3277089) (lf 3277089))) (node (node (lf 46731190542357) (lf 12214255644) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200551833775) (lf 9150666053121420951658) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134604257418382180388) (lf 7453250299084138692628) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375457) (lf 936857580453101638) (lf 3375457) (lf 3375457))) (node (node (lf 6375858207) (lf 13690830892) (lf 6375858207) (lf 6375858207)) (node (lf 5973352457) (lf 666607517949919240) (lf 5973352457) (lf 5973352457)) (node (lf 132507192090799) (lf 7453277321781414592534) (lf 132507192090799) (lf 132507192090799)) (lf 9060171800))) (node (node (node (lf 4630585349) (lf 1053958870366240852) (lf 4630585349) (lf 4630585349)) (node (lf 792726454291169416) (lf 139652204838996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080987069898670224) (lf 5534689831825006821388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140204243271870) (lf 891800693458386976) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1433739) (lf 100062403674136) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 8634103159368411021388) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 1044953870201716748) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 909818390502785062) (lf 3457325) (lf 3457325))) (node (node (lf 100065692762246) (lf 1008918473160097820) (lf 100065692762246) (lf 100065692762246)) (node (lf 15235326147) (lf 972859990736568342) (lf 15235326147) (lf 15235326147)) (node (lf 136905372803301) (lf 7969876226739257507860) (lf 136905372803301) (lf 136905372803301)) (lf 3359083)) (node (node (lf 15100813471) (lf 112155286781996) (lf 15100813471) (lf 15100813471)) (node (lf 8043708269824413548682) (lf 7453178234893030866952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792661942320) (lf 7674737329858134196246) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1138716))) (node (node (node (lf 188423) (lf 229400) (lf 188423) (lf 188423)) (node (lf 128654337392778) (lf 131956697071716) (lf 128654337392778) (lf 128654337392778)) (node (lf 12544308434414017740820) (lf 5682272791614206427148) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 747687704405524516) (lf 3227913) (lf 3227913))) (node (node (lf 5435957257) (lf 1026937269984591896) (lf 5435957257) (lf 5435957257)) (node (lf 855784546461073558) (lf 9371999948313946046548) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523604059) (lf 6125012668180596998164) (lf 8523604059) (lf 8523604059)) (node (lf 3211583) (lf 909820589526040618) (lf 3211583) (lf 3211583))) (node (node (lf 5972893705) (lf 954855485616783400) (lf 5972893705) (lf 5972893705)) (node (lf 125908377247941) (lf 909831586588475454) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411962059) (lf 6051225692985136201750) (lf 131407411962059) (lf 131407411962059)) (lf 3506547)) (node (node (lf 8338730055520019054755) (lf 1117012562409111596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968260804) (lf 7453223270889304653832) (lf 114362968260804) (lf 114362968260804)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987)) (lf 116557561364524))) (node (node (node (lf 106507) (lf 1008898681950502936) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 8855355989767643299894) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856315781190) (lf 7453178237092054122508) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3162391) (lf 7453376408669798318116) (lf 3162391) (lf 3162391))) (node (node (lf 1543675923) (lf 1144050653250650136) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 8855464099248444571744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 7305631310497920057364) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 1071984266475061296) (lf 3342673) (lf 3342673))) (node (node (lf 18143888236565) (lf 131952670539816) (lf 18143888236565) (lf 18143888236565)) (node (lf 5302181955) (lf 7453115184498247565320) (lf 5302181955) (lf 5302181955)) (node (lf 7315693613) (lf 720658410059857942) (lf 7315693613) (lf 7315693613)) (lf 3539325)) (node (node (lf 88859811084653856798556166) (lf 123157516910646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 1044928581165465608) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 7453340374375221149722) (lf 8121147447) (lf 8121147447)) (lf 15033491552)))) (node (node (node (node (lf 1597575) (lf 1116992772475125814) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 13691043916) (lf 2751766537) (lf 2751766537)) (node (lf 101553901350691461298487312) (lf 1044943974328483848) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007707) (lf 747685505382268960) (lf 1007707) (lf 1007707))) (node (node (lf 139275) (lf 15033171992) (lf 139275) (lf 139275)) (node (lf 11215841098488869093392) (lf 1144039658134208570) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120967257) (lf 1044931879968833548) (lf 8120967257) (lf 8120967257)) (node (lf 3162407) (lf 1044939578295173158) (lf 3162407) (lf 3162407))) (node (node (lf 10182981046451145187332) (lf 15033171996) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1564833) (lf 909801899371872264) (lf 1564833) (lf 1564833)) (node (lf 128108474179749) (lf 7231916391796985692180) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490145) (lf 127556637147206) (lf 3490145) (lf 3490145))) (node (node (lf 10671579287) (lf 15301640236) (lf 10671579287) (lf 10671579287)) (node (lf 1477229061658411016) (lf 5903633718300100444168) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 140203773485231) (lf 7453340372176197894166) (lf 140203773485231) (lf 140203773485231)) (lf 123154362794008))) (node (node (node (lf 2483200005) (lf 1144034160575987719) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915941000) (lf 128657491050586) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6107603027) (lf 6124985642184786214924) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 909815091967901728) (lf 3162371) (lf 3162371))) (node (node (lf 1695879) (lf 1144014369366392856) (lf 1695879) (lf 1695879)) (node (lf 4228309043) (lf 1117004865827815500) (lf 4228309043) (lf 4228309043)) (node (lf 14698561738) (lf 6272568606372032331796) (lf 14698561738) (lf 14698561738)) (node (lf 3309873) (lf 936839988267057190) (lf 3309873) (lf 3309873))) (node (node (lf 1677910037) (lf 1008926169741606940) (lf 1677910037) (lf 1677910037)) (node (lf 15235375299) (lf 84670247845914) (lf 15235375299) (lf 15235375299)) (node (lf 136355549880548) (lf 891794096388620308) (lf 136355549880548) (lf 136355549880548)) (lf 3260783)) (node (node (lf 2617548835) (lf 981896874993221676) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 6493974564656153624584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507191877809) (lf 8781541974282720559126) (lf 132507191877809) (lf 132507191877809)) (lf 123154631229468))) (node (node (node (lf 1237127) (lf 119852807454744) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 16107044966) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 6493929530858903093260) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 7674611236765148987428) (lf 3195149) (lf 3195149))) (node (node (lf 9731940489) (lf 1026940568519524376) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 8855446081551400173658) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105785658228184424664121374) (lf 7305604288900155785236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 7453340386469849055280) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 1053934678895329320) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964839618) (lf 972891876573773904) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130857656139946) (lf 7010456384819777716246) (lf 130857656139946) (lf 130857656139946)) (lf 3424633)) (node (node (lf 10773348921001831055364) (lf 1053967664244621356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114362968211596) (lf 1044925282630533128) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023603) (lf 7969714100451206758426) (lf 2023603) (lf 2023603)) (lf 128652189450284))) (node (node (node (lf 1155211) (lf 360472) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 9150593966940080570422) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 6272613637970259607564) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 936838888755429412) (lf 3162395) (lf 3162395))) (node (node (lf 5570256915) (lf 92362869375004) (lf 5570256915) (lf 5570256915)) (node (lf 69823216705591) (lf 9150639026026098540640) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772459235) (lf 720657310548230164) (lf 15772459235) (lf 15772459235)) (node (lf 3473749) (lf 7674755366246876266558) (lf 3473749) (lf 3473749))) (node (node (lf 1279039888305635348) (lf 7822338313941447966760) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13356253318) (lf 5682263782215928414216) (lf 13356253318) (lf 13356253318)) (node (lf 69826572574827) (lf 7453223278585886048278) (lf 69826572574827) (lf 69826572574827)) (lf 3441023)) (node (node (lf 100617059377319) (lf 131953610063926) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714443) (lf 7674638242969750470664) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 7453376403172240179226) (lf 974951) (lf 974951)) (lf 15704342535))))) (node (node (node (node (node (lf 286725) (lf 16644104312) (lf 286725) (lf 286725)) (node (lf 819750800968704134) (lf 14630469690) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 53331750412365) (lf 855758702299824136) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783927) (lf 1044946174559731738) (lf 17114783927) (lf 17114783927))) (node (node (lf 24740957921293) (lf 123151745122328) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819243183) (lf 981896874993221690) (lf 12819243183) (lf 12819243183)) (node (lf 794713) (lf 7969714092754625363980) (lf 794713) (lf 794713)) (node (lf 3375389) (lf 7453250308979743342630) (lf 3375389) (lf 3375389))) (node (node (lf 10403111059) (lf 1144006672784883740) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719070564040734) (lf 9150639028225121796196) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1053967672365564066) (lf 7453223277486374420500) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3490135) (lf 7674737355146901635140) (lf 3490135) (lf 3490135))) (node (node (lf 4228128799) (lf 8412670153098246389800) (lf 4228128799) (lf 4228128799)) (node (lf 4765294601) (lf 6493920521460625080328) (lf 4765294601) (lf 4765294601)) (node (lf 69826438324303) (lf 7969741119849947774998) (lf 69826438324303) (lf 69826438324303)) (lf 92368036757528))) (node (node (node (lf 1597587) (lf 131950724382778) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 119860995244116) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085556881) (lf 936823495592640520) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089087) (lf 855771896439357472) (lf 2089087) (lf 2089087))) (node (node (lf 81605370723245044590002182) (lf 16643981336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686383) (lf 954875278034370636) (lf 16174686383) (lf 16174686383)) (node (lf 15034163412) (lf 7674755338759085572108) (lf 15034163412) (lf 15034163412)) (node (lf 3326247) (lf 7969876236634862157862) (lf 3326247) (lf 3326247))) (node (node (lf 116558232961156) (lf 16643981340) (lf 116558232961156) (lf 116558232961156)) (node (lf 4765294659) (lf 720652914045222924) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 7305766418486741418004) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457381) (lf 1044953874765119568) (lf 3457381) (lf 3457381))) (node (node (lf 53328528777241) (lf 17046683692) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291233317385788735498) (lf 7674521149379438624776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1144045712696787118) (lf 7305793441184017317910) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 131950724382744))) (node (node (node (lf 10000375941) (lf 1144037459983581280) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 15033221216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 7305577262904345001996) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 1044949473497317408) (lf 3293443) (lf 3293443))) (node (node (lf 1187857) (lf 1026932871938015256) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 9150611997831264501844) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 7453160227091591118868) (lf 6510338139) (lf 6510338139)) (node (lf 3359035) (lf 1044931881982099498) (lf 3359035) (lf 3359035))) (node (node (lf 5972893719) (lf 1144039658134208540) (lf 5972893719) (lf 5972893719)) (node (lf 5704884293) (lf 909820591069544490) (lf 5704884293) (lf 5704884293)) (node (lf 1925227) (lf 7969930269934786052116) (lf 1925227) (lf 1925227)) (lf 3408241)) (node (node (lf 12013838499) (lf 1117004865827602476) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 720650713478463496) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506722107568) (lf 936831192174034966) (lf 132506722107568) (lf 132506722107568)) (lf 11275395112))) (node (node (node (lf 79790579942186610048679940) (lf 139646432673816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926672416781) (lf 139653681234026) (lf 59926672416781) (lf 59926672416781)) (node (lf 117112082825364) (lf 7969669056758351577100) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211535) (lf 7453277329477995986980) (lf 3211535) (lf 3211535))) (node (node (lf 11879456905) (lf 1117015860944044056) (lf 11879456905) (lf 11879456905)) (node (lf 171527438139416) (lf 1117012562409209946) (lf 171527438139416) (lf 171527438139416)) (node (lf 1585320401054597152) (lf 8781343814799604269076) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490121) (lf 8781541988576371720240) (lf 3490121) (lf 3490121))) (node (node (lf 85232590957989897477251082) (lf 112161460944936) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1026937276964839556) (lf 5903588682303826657288) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315742821) (lf 693636812295585814) (lf 7315742821) (lf 7315742821)) (lf 3219847)) (node (node (lf 1026913085091496068) (lf 1117021358502264876) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7449747535) (lf 7674593206973476683784) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 7231871359099246788634) (lf 991349) (lf 991349)) (lf 12214951990)))) (node (node (node (node (lf 1106053) (lf 17046790270) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 15704342586) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192783) (lf 7674728314962298044424) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905775456473) (lf 6125057710773940551712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 81000833945388945089052676) (lf 136347495268376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 1144030862041055290) (lf 16040452267) (lf 16040452267)) (node (lf 729113) (lf 7674584201973245181964) (lf 729113) (lf 729113)) (node (lf 3178785) (lf 7969786164642314584102) (lf 3178785) (lf 3178785))) (node (node (lf 14161240211) (lf 123151745122332) (lf 14161240211) (lf 14161240211)) (node (lf 17114325175) (lf 1117021358502264934) (lf 17114325175) (lf 17114325175)) (node (lf 13134604257418382426180) (lf 7453232284685629177876) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490139) (lf 1044949475913236548) (lf 3490139) (lf 3490139))) (node (node (lf 6375596059) (lf 9372026945722454507560) (lf 6375596059) (lf 6375596059)) (node (lf 5973352517) (lf 7453151213295266594824) (lf 5973352517) (lf 5973352517)) (node (lf 110621361574202983892762670) (lf 7010528442413815775254) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1138712))) (node (node (node (lf 872488965) (lf 1053954472319729740) (lf 872488965) (lf 872488965)) (node (lf 128104984289445) (lf 128657088397396) (lf 128104984289445) (lf 128104984289445)) (node (lf 1008921229322190992) (lf 127552476397576) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 14093884496544902398014) (lf 1044942876427452448) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433745) (lf 981884780365135896) (lf 1433745) (lf 1433745)) (node (lf 16174686353) (lf 8412724216084984234060) (lf 16174686353) (lf 16174686353)) (node (lf 136354476007636) (lf 7969930265536739541004) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244331) (lf 1044943976341749798) (lf 3244331) (lf 3244331))) (node (node (lf 84022336846697872777953286) (lf 1080963973643681820) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13356277955) (lf 936825696159399948) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 7305793440084505690132) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408231) (lf 127557845106776) (lf 3408231) (lf 3408231))) (node (node (lf 10625756950164884652048) (lf 100062403674156) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314784459) (lf 8781325793804024987656) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722499121) (lf 882787996645490710) (lf 62129722499121) (lf 62129722499121)) (lf 139647305891864))) (node (node (node (lf 13221666949) (lf 1144042957541720170) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 139653010145376) (lf 95668988559498) (lf 95668988559498)) (node (lf 1744981) (lf 666609716973174796) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 7453232293481722200100) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 1117004865827602456) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 1117009263874326612) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338127) (lf 1044917586854330388) (lf 6510338127) (lf 6510338127)) (node (lf 3506491) (lf 8781541985277836836906) (lf 3506491) (lf 3506491))) (node (node (lf 5972893717) (lf 11274649640) (lf 5972893717) (lf 5972893717)) (node (lf 117111747289283) (lf 909823889604427824) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133265261609002) (lf 127553281703956) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359091)) (node (node (lf 15235080355) (lf 1144030862041055276) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 6493992579054663139336) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007715) (lf 6051252716781923729434) (lf 1007715) (lf 1007715)) (lf 92368305700904))) (node (node (node (lf 92368171745412) (lf 92362869375000) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288719403) (lf 981884780365168694) (lf 3288719403) (lf 3288719403)) (node (lf 6376022087) (lf 7010456379322219577356) (lf 6376022087) (lf 6376022087)) (node (lf 3326223) (lf 1044931881579446308) (lf 3326223) (lf 3326223))) (node (node (lf 14027202705) (lf 1144039658134208536) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 9372026973210245202010) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101198496) (lf 6493974571253223391252) (lf 15101198496) (lf 15101198496)) (node (lf 3391821) (lf 972874282844225584) (lf 3391821) (lf 3391821))) (node (node (lf 119857371897994) (lf 125355600674856) (lf 119857371897994) (lf 119857371897994)) (node (lf 647239) (lf 7010393326728413020168) (lf 647239) (lf 647239)) (node (lf 7584194637) (lf 7453205264187376533526) (lf 7584194637) (lf 7584194637)) (lf 3441021)) (node (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 6494019600652427411464) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 7010528444612839030810) (lf 8523817079) (lf 8523817079)) (lf 14228217940)))) (node (node (node (node (lf 1597573) (lf 1026920779927552054) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 116561923440716) (lf 2751782921) (lf 2751782921)) (node (lf 7584096337) (lf 7674737322161552801800) (lf 7584096337) (lf 7584096337)) (node (lf 16712007896) (lf 738678306127511584) (lf 16712007896) (lf 16712007896))) (node (node (lf 918813498284261508) (lf 13690830872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 1026943867054456890) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901717) (lf 7674611223571009454092) (lf 8120901717) (lf 8120901717)) (node (lf 3293473) (lf 7453340380972290916390) (lf 3293473) (lf 3293473))) (node (node (lf 10182728842672787832836) (lf 475164) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 140200551833759) (lf 9372063010803357253738) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474425541) (lf 7674611227969055965204) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408225) (lf 1044949476047454278) (lf 3408225) (lf 3408225))) (node (node (lf 10805829787) (lf 14227767340) (lf 10805829787) (lf 10805829787)) (node (lf 1477229061658427460) (lf 1044916486537379848) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 140203907735759) (lf 7969786155846221561878) (lf 140203907735759) (lf 140203907735759)) (lf 112159514787864))) (node (node (node (lf 1409392645) (lf 1008926172627337306) (lf 1409392645) (lf 1409392645)) (node (lf 1044931881915957412) (lf 123159932829786) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1080987069898653840) (lf 5682263784414951669772) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114775742) (lf 1044943975939096608) (lf 17114775742) (lf 17114775742))) (node (node (lf 1695883) (lf 1053942375476805656) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 8855464088253328293964) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844703002698) (lf 5682272796012252938260) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178801) (lf 1044946175365038118) (lf 3178801) (lf 3178801))) (node (node (lf 100066162565254) (lf 1080976068271767580) (lf 100066162565254) (lf 100066162565254)) (node (lf 13624729795) (lf 765696606900404250) (lf 13624729795) (lf 13624729795)) (node (lf 132506789388457) (lf 7453376399873705295892) (lf 132506789388457) (lf 132506789388457)) (lf 3391851)) (node (node (lf 15100813457) (lf 125351036928044) (lf 15100813457) (lf 15100813457)) (node (lf 8634004080183119200394) (lf 693629115714191368) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792527724592) (lf 7969885235038023893014) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 100064886702108))) (node (node (node (lf 319495) (lf 100059182235672) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 136354743648356) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486509076) (lf 5903633720499123699724) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260681) (lf 1044926384021225508) (lf 3260681) (lf 3260681))) (node (node (lf 3288604689) (lf 1080980466318344216) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974220161190) (lf 9372026969911710318676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364451407) (lf 6272586620770541846548) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244351) (lf 1044946175633473578) (lf 3244351) (lf 3244351))) (node (node (lf 1269787) (lf 1008898681950535720) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 936857581996605510) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411962027) (lf 6125012669280108625942) (lf 131407411962027) (lf 131407411962027)) (lf 3252619)) (node (node (lf 1351717) (lf 1026943867054456876) (lf 1351717) (lf 1351717)) (node (lf 936861435992506508) (lf 7674584199774221926408) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 111830139851395718072385586) (lf 7231844337501482516506) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119856096297004))) (node (node (node (lf 221195) (lf 1026913080728420376) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8265096208204882935862) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856315781142) (lf 7969687071156861091852) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3227927) (lf 891802892481642532) (lf 3227927) (lf 3227927))) (node (node (lf 1812111379) (lf 92361929850908) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 9371972933313251541088) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181475939) (lf 7453205263087864905748) (lf 7181475939) (lf 7181475939)) (node (lf 3375445) (lf 7453367415764194721854) (lf 3375445) (lf 3375445))) (node (node (lf 18143888236557) (lf 136350717116456) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630151012419) (lf 7674476113383164837896) (lf 56630151012419) (lf 56630151012419)) (node (lf 7315497005) (lf 1044923084546768918) (lf 7315497005) (lf 7315497005)) (lf 3359103)) (node (node (lf 88859811120685952419553286) (lf 125356540198966) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448519) (lf 7231916385199915925512) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 855768597904474138) (lf 8523800679) (lf 8523800679)) (lf 15033524320)))) (node (node (node (node (lf 1204363) (lf 1144014370239397942) (lf 1204363) (lf 1204363)) (node (lf 3288670217) (lf 128656551526476) (lf 3288670217) (lf 3288670217)) (node (lf 123709085573325) (lf 7674755336560062316552) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007675) (lf 7453250305681208459296) (lf 1007675) (lf 1007675))) (node (node (lf 253969) (lf 15301640216) (lf 253969) (lf 253969)) (node (lf 91882494582086001678942224) (lf 136347495743546) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510288921) (lf 7453340366678639755276) (lf 6510288921) (lf 6510288921)) (node (lf 3211559) (lf 8781505954281794551846) (lf 3211559) (lf 3211559))) (node (node (lf 10000416900) (lf 15301640220) (lf 10000416900) (lf 10000416900)) (node (lf 12819243169) (lf 909801899774525448) (lf 12819243169) (lf 12819243169)) (node (lf 127558718603460) (lf 7305703368091958116372) (lf 127558718603460) (lf 127558718603460)) (node (lf 3514795) (lf 1071984267951456326) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 835628) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 6272568599774962565128) (lf 1663051) (lf 1663051)) (node (lf 1144046262788374734) (lf 7969849206241004863510) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 123154631229464))) (node (node (node (lf 9463472261) (lf 1144034161180262490) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 6272559594774731063308) (lf 5704933443) (lf 5704933443)) (node (lf 3187075) (lf 1044946174962384928) (lf 3187075) (lf 3187075))) (node (node (lf 1433759) (lf 125351036928024) (lf 1433759) (lf 1433759)) (node (lf 3691405351) (lf 8855491109851092566092) (lf 3691405351) (lf 3691405351)) (node (lf 14698561690) (lf 6493929535256949604372) (lf 14698561690) (lf 14698561690)) (node (lf 3178809) (lf 1044949473899970598) (lf 3178809) (lf 3178809))) (node (node (lf 18143619768329) (lf 119853613269020) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 909815093511405600) (lf 1613893) (lf 1613893)) (node (lf 131957033566376) (lf 1044943975133790228) (lf 131957033566376) (lf 131957033566376)) (lf 3285391)) (node (node (lf 2885984291) (lf 1008918473160097836) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 7231844327605877866504) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 7674755344256643710998) (lf 132506789224625) (lf 132506789224625)) (lf 125353654517788))) (node (node (node (lf 1368199) (lf 125351036682264) (lf 1368199) (lf 1368199)) (node (lf 59926403964965) (lf 16643981414) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307415701) (lf 7231799293808627335180) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 765702102915039268) (lf 3244301) (lf 3244301))) (node (node (lf 10805715085) (lf 119853613269016) (lf 10805715085) (lf 10805715085)) (node (lf 3691323417) (lf 9150593986731289870426) (lf 3691323417) (lf 3691323417)) (node (lf 1843297) (lf 7453178241490100633620) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567))) (node (node (lf 32437673615379) (lf 1080956277062205480) (lf 32437673615379) (lf 32437673615379)) (node (lf 954875284410613892) (lf 972891876976427088) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130857655943338) (lf 7231817313704694988822) (lf 130857655943338) (lf 130857655943338)) (lf 3449251)) (node (node (lf 125905424130211) (lf 1080989262411497516) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695823) (lf 6494001586253917896712) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 720660609083113498) (lf 1859795) (lf 1859795)) (lf 131950724382764))) (node (node (node (lf 1269899) (lf 100059182366744) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1026920777444524086) (lf 7449468967) (lf 7449468967)) (node (lf 6510288981) (lf 7010483400919983849484) (lf 6510288981) (lf 6510288981)) (node (lf 3195163) (lf 972867685774458916) (lf 3195163) (lf 3195163))) (node (node (lf 10134659219) (lf 981877083783626780) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705583) (lf 9372026976508780085344) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789635) (lf 6272631656766815633428) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 909831584642318398) (lf 3490133) (lf 3490133))) (node (node (lf 1279039888305586188) (lf 8412634124301227360296) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13826056326) (lf 5903624711100845686792) (lf 13826056326) (lf 13826056326)) (node (lf 69826572574823) (lf 7969732112650693017622) (lf 69826572574823) (lf 69826572574823)) (lf 3473791)) (node (node (lf 100617059360931) (lf 136351656640566) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040714439) (lf 7969786148149640167432) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 891797394923503642) (lf 7986798647) (lf 7986798647)) (lf 15704580202))))) (node (node (node (node (node (lf 155659) (lf 16643981323) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 15033172026) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843434573) (lf 1044939576281907208) (lf 62127843434573) (lf 62127843434573)) (node (lf 139654621749430) (lf 936833391197290522) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 24740957888517) (lf 125351036813336) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040468655) (lf 1080976068271767610) (lf 16040468655) (lf 16040468655)) (node (lf 8120967257) (lf 1044923083875680268) (lf 8120967257) (lf 8120967257)) (node (lf 3391773) (lf 1044928583178731558) (lf 3391773) (lf 3391773))) (node (node (lf 12013723795) (lf 360476) (lf 12013723795) (lf 12013723795)) (node (lf 96114251522628260181950494) (lf 9150666049822886068324) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 7969732111551181389844) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 7969885260326791331908) (lf 3359067) (lf 3359067))) (node (node (lf 6375612447) (lf 1080956277062680616) (lf 6375612447) (lf 6375612447)) (node (lf 5973352519) (lf 7010429355525432049672) (lf 5973352519) (lf 5973352519)) (node (lf 69826438291535) (lf 747680007824130070) (lf 69826438291535) (lf 69826438291535)) (lf 9060057112))) (node (node (node (lf 1597603) (lf 954875280517398604) (lf 1597603) (lf 1597603)) (node (lf 128104984289447) (lf 123159530176596) (lf 128104984289447) (lf 128104984289447)) (node (lf 132505178579089) (lf 1044949471886704648) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438225983) (lf 7305793446681575456800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 17046683672) (lf 1187979) (lf 1187979)) (node (lf 11879653521) (lf 8855392030659290234956) (lf 11879653521) (lf 11879653521)) (node (lf 136354476007636) (lf 909804096851623948) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522857) (lf 7453376409769309945894) (lf 3522857) (lf 3522857))) (node (node (lf 14228299908) (lf 17046683676) (lf 14228299908) (lf 14228299908)) (node (lf 5033730115) (lf 891789699885613068) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 7453340371076686266388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 127557308235856) (lf 3506533) (lf 3506533))) (node (node (lf 53328528777233) (lf 918834384642424876) (lf 53328528777233) (lf 53328528777233)) (node (lf 120410416455883) (lf 7969669054559328321544) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 7453367393773962166294) (lf 1974385) (lf 1974385)) (lf 136348502523928))) (node (node (node (lf 11074117765) (lf 1053967666459263076) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 128657893703776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 7453151215494289850380) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 972865486751203360) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 112157031759896) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 9371972926716181774420) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034767) (lf 7674521155976508391444) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391803) (lf 7453340383171314171946) (lf 3391803) (lf 3391803))) (node (node (lf 18143619751945) (lf 131948912361500) (lf 18143619751945) (lf 18143619751945)) (node (lf 6778626117) (lf 909820591472197674) (lf 6778626117) (lf 6778626117)) (node (lf 59930564976683) (lf 936830092662407188) (lf 59930564976683) (lf 59930564976683)) (lf 3441009)) (node (node (lf 15235063971) (lf 1144026463994478636) (lf 15235063971) (lf 15235063971)) (node (lf 12249124497688531386436) (lf 1044923083607244808) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958547) (lf 972859989193064470) (lf 958547) (lf 958547)) (lf 11275427880))) (node (node (node (lf 756683911430455428) (lf 92361929850904) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068532859376786292772) (lf 136355548954736) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 118761551593620) (lf 6051225687487578062860) (lf 118761551593620) (lf 118761551593620)) (node (lf 3244303) (lf 7674638258362913259556) (lf 3244303) (lf 3244303))) (node (node (lf 14026940553) (lf 1144037459110920216) (lf 14026940553) (lf 14026940553)) (node (lf 171531867439144) (lf 1144034160576086106) (lf 171531867439144) (lf 171531867439144)) (node (lf 123709622460577) (lf 6051252713483388846100) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195211) (lf 7674755358550294872112) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897410068490) (lf 116559507521576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1630279) (lf 6051162634893771505672) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 6272613643467817746454) (lf 7315742797) (lf 7315742797)) (lf 3375485)) (node (node (lf 1026913085091496068) (lf 1117024657037197356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302214727) (lf 7969741112153366380552) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 7453232287984164061210) (lf 958565) (lf 958565)) (lf 1105978)))) (node (node (node (node (lf 1138821) (lf 954863185889493046) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 16107044922) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223437) (lf 7969876220142187741192) (lf 6510223437) (lf 6510223437)) (node (lf 136905708339416) (lf 6272631663363885400096) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 81000834017446539126980612) (lf 139646432804888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 1080983764853276730) (lf 12819226791) (lf 12819226791)) (node (lf 8120901657) (lf 1044925282898968588) (lf 8120901657) (lf 8120901657)) (node (lf 3211553) (lf 792724800190939174) (lf 3211553) (lf 3211553))) (node (node (lf 7748434236364146507923) (lf 125351036813340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 1117024657037197414) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418382426148) (lf 6494019607249497178132) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277151) (lf 1044953873959813188) (lf 3277151) (lf 3277151))) (node (node (lf 4228112407) (lf 12214255660) (lf 4228112407) (lf 4228112407)) (node (lf 5436383241) (lf 7674512142180183867400) (lf 5436383241) (lf 5436383241)) (node (lf 140203907735787) (lf 7305676347593705472022) (lf 140203907735787) (lf 140203907735787)) (lf 100064618266648))) (node (node (node (lf 1409359877) (lf 981901276328181844) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 131955623329876) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080978823360118928) (lf 1071931485487611912) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140204310388927) (lf 7453376406470775062560) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1695889) (lf 1008906378532012056) (lf 1695889) (lf 1695889)) (node (lf 1080961229026295952) (lf 9150593979034708475980) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1794139) (lf 936825694615896076) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 7674755353052736733222) (lf 3260715) (lf 3260715))) (node (node (lf 819742003734659206) (lf 119852807700508) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624713411) (lf 972858891627593748) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 7453367392674450538516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424615) (lf 1071975465952723032) (lf 3424615) (lf 3424615))) (node (node (lf 10625756950164884619280) (lf 1053942375476805676) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129207314800843) (lf 5903651732698609958920) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171728) (lf 8781532967083465801750) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 9328492572))) (node (node (node (lf 13221798021) (lf 92361661317144) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981793255562) (lf 15301656676) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308436063486623812) (lf 1044916486805815308) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178761) (lf 7674593222366639472676) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 1144026463994478616) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322647) (lf 1144030862041202772) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523620447) (lf 8781325800401094754324) (lf 8523620447) (lf 8523620447)) (node (lf 3522875) (lf 7674755355251759988778) (lf 3522875) (lf 3522875))) (node (node (lf 2214797321) (lf 92362869407784) (lf 2214797321) (lf 2214797321)) (node (lf 125907840311491) (lf 909823890007081008) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133265261412394) (lf 1071984264596013076) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391859)) (node (node (lf 12013887651) (lf 119853613269036) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 7231862342004387381256) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007699) (lf 6125039693076896153626) (lf 1007699) (lf 1007699)) (lf 1138732))) (node (node (node (lf 92368641532038) (lf 918826688060915736) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288719399) (lf 1053942375476838454) (lf 3288719399) (lf 3288719399)) (node (lf 6375923735) (lf 7231817308207136849932) (lf 6375923735) (lf 6375923735)) (node (lf 3195157) (lf 7453340379872779288612) (lf 3195157) (lf 3195157))) (node (node (lf 7674638256168252833928) (lf 1117021358502264856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 32439015923739) (lf 9372063002007264231514) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709555343520) (lf 7010483405318030360596) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457357) (lf 1044953872617635888) (lf 3457357) (lf 3457357))) (node (node (lf 119857170497674) (lf 11275124776) (lf 119857170497674) (lf 119857170497674)) (node (lf 6912860231) (lf 7231754255613330292744) (lf 6912860231) (lf 6912860231)) (node (lf 7584194605) (lf 7674566193072293806102) (lf 7584194605) (lf 7584194605)) (lf 3473789)) (node (node (lf 56628540153895) (lf 116560447045686) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 7453250292487068925960) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495)) (lf 14630838362)))) (node (node (node (node (lf 1204359) (lf 100064618659894) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 123158993305676) (lf 3288670245) (lf 3288670245)) (node (lf 6510223377) (lf 7969885227341442498568) (lf 6510223377) (lf 6510223377)) (node (lf 1040507) (lf 6494001599448057430048) (lf 1040507) (lf 1040507))) (node (node (lf 112159850864778) (lf 14227767320) (lf 112159850864778) (lf 112159850864778)) (node (lf 1450033) (lf 1144037459110920250) (lf 1450033) (lf 1450033)) (node (lf 5973385241) (lf 1044928581433901068) (lf 5973385241) (lf 5973385241)) (node (lf 3195173) (lf 7969849215037097885734) (lf 3195173) (lf 3195173))) (node (node (lf 83418980732527781374738436) (lf 14227767324) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1144019320927797406) (lf 9372063014101892137072) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 128108474425509) (lf 7969759133148945661972) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440993) (lf 972886377472131142) (lf 3440993) (lf 3440993))) (node (node (lf 10805829783) (lf 14630469676) (lf 10805829783) (lf 10805829783)) (node (lf 1477229060987322376) (lf 8781316786604770230280) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 140203907735727) (lf 8781442895090918227990) (lf 140203907735727) (lf 140203907735727)) (lf 116557292929048))) (node (node (node (lf 2483134469) (lf 1026940571136852058) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 125358956118106) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 5903624713299868942348) (lf 1728595) (lf 1728595)) (node (lf 17114710206) (lf 7674755349754201849888) (lf 17114710206) (lf 17114710206))) (node (node (lf 1302663) (lf 1080963973643681816) (lf 1302663) (lf 1302663)) (node (lf 100067571941522) (lf 9150611993433217990732) (lf 100067571941522) (lf 100067571941522)) (node (lf 12765696389844703002650) (lf 5903633724897170210836) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211569) (lf 8781559997477323096102) (lf 3211569) (lf 3211569))) (node (node (lf 819742003734659206) (lf 1117004865827602460) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 909811794976522266) (lf 14161600707) (lf 14161600707)) (node (lf 136904835899561) (lf 7674737328758622568468) (lf 136904835899561) (lf 136904835899561)) (lf 3441003)) (node (node (lf 123156108132496) (lf 131948912001068) (lf 123156108132496) (lf 123156108132496)) (node (lf 8634058124478226456714) (lf 6051252706886319079432) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192074449) (lf 891795195900248086) (lf 132507192074449) (lf 132507192074449)) (lf 116557561364508))) (node (node (node (lf 581639) (lf 112155286536216) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 139653278580836) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 6051207673089068548108) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 7231889378995314442276) (lf 3293449) (lf 3293449))) (node (node (lf 5436088337) (lf 1117009263874179096) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220161174) (lf 8412724223781565628506) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523604047) (lf 7010456383720266088468) (lf 8523604047) (lf 8523604047)) (node (lf 3277119) (lf 936842187290312746) (lf 3277119) (lf 3277119))) (node (node (lf 32437673631771) (lf 1026913080728453160) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907840311429) (lf 972886379418288198) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411765419) (lf 6272586621870053474326) (lf 131407411765419) (lf 131407411765419)) (lf 3375481)) (node (node (lf 55528357437477) (lf 1080987063388209196) (lf 55528357437477) (lf 55528357437477)) (node (lf 114362968260748) (lf 7969732104954111623176) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023651) (lf 7305631313796454940698) (lf 2023651) (lf 2023651)) (lf 123154631229484))) (node (node (node (lf 352267) (lf 1116985074618007576) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 954863183406465078) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419557378146326) (lf 6051252709085342334988) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3277079) (lf 8781541981979301953572) (lf 3277079) (lf 3277079))) (node (node (lf 1812127763) (lf 11274616860) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 1117015860944093280) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181492323) (lf 7674566191972782178324) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 7453376422963449479230) (lf 3391829) (lf 3391829))) (node (node (lf 15944730714125) (lf 139649252048936) (lf 15944730714125) (lf 15944730714125)) (node (lf 113263053914246) (lf 630578720930889736) (lf 113263053914246) (lf 113263053914246)) (node (lf 1957999) (lf 6272631657866327261206) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 12214648886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040730831) (lf 7305703361494888349704) (lf 16040730831) (lf 16040730831)) (node (lf 1040503) (lf 7453367395972985421850) (lf 1040503) (lf 1040503)) (lf 15301959780)))) (node (node (node (node (lf 1335435) (lf 119856096297018) (lf 1335435) (lf 1335435)) (node (lf 10920688686960707141640) (lf 131955086458956) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 132505178595533) (lf 909801897828368392) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007725) (lf 765699903891783712) (lf 1007725) (lf 1007725))) (node (node (lf 385041) (lf 835608) (lf 385041) (lf 385041)) (node (lf 11216124826914795094032) (lf 1117021358502264890) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8120901657) (lf 7453367388276404027404) (lf 8120901657) (lf 8120901657)) (node (lf 3227943) (lf 7305793449980110340134) (lf 3227943) (lf 3227943))) (node (node (lf 116558232961156) (lf 835612) (lf 116558232961156) (lf 116558232961156)) (node (lf 1450145) (lf 972852294557827080) (lf 1450145) (lf 1450145)) (node (lf 127558718603428) (lf 7453277320681902964756) (lf 127558718603428) (lf 127558718603428)) (node (lf 3375461) (lf 7969930299621600002122) (lf 3375461) (lf 3375461))) (node (node (lf 12819095703) (lf 15704342572) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 7231799291609604079624) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144046262788374702) (lf 855766398881218582) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 9060532248))) (node (node (node (lf 10000343173) (lf 1144034161448697946) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 136354072559706) (lf 32438747504683) (lf 32438747504683)) (node (lf 745555) (lf 6493920523659648335884) (lf 745555) (lf 745555)) (node (lf 3195139) (lf 8781559994178788212768) (lf 3195139) (lf 3195139))) (node (node (lf 1695903) (lf 954875276826345496) (lf 1695903) (lf 1695903)) (node (lf 4228309031) (lf 9150666036628746534988) (lf 4228309031) (lf 4228309031)) (node (lf 14698496154) (lf 7010438369321756573716) (lf 14698496154) (lf 14698496154)) (node (lf 3211577) (lf 972868785286086694) (lf 3211577) (lf 3211577))) (node (node (lf 2214797335) (lf 1144034160575987740) (lf 2214797335) (lf 2214797335)) (node (lf 6778560579) (lf 909815093914058784) (lf 6778560579) (lf 6778560579)) (node (lf 136355080077480) (lf 7674755343157132083220) (lf 136355080077480) (lf 136355080077480)) (lf 3309935)) (node (node (lf 2886000675) (lf 1026932871938015276) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 7305631303900850290696) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124957392) (lf 7969903249436533407766) (lf 132507124957392) (lf 132507124957392)) (lf 128652189450268))) (node (node (node (lf 1630343) (lf 6845333528) (lf 1630343) (lf 1630343)) (node (lf 59926403964941) (lf 17046683750) (lf 59926403964941) (lf 59926403964941)) (node (lf 118761551708356) (lf 7305586270103599759372) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260685) (lf 1044928583044513828) (lf 3260685) (lf 3260685))) (node (node (lf 11879456909) (lf 1117012562409111576) (lf 11879456909) (lf 11879456909)) (node (lf 8120623145) (lf 9371954915616207143002) (lf 8120623145) (lf 8120623145)) (node (lf 53332689952801) (lf 7969687075554907602964) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457347) (lf 7453367408067613327408) (lf 3457347) (lf 3457347))) (node (node (lf 50031738740763) (lf 1144006672784916520) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026932878448541828) (lf 127557845344344) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 129207784521898) (lf 7305604289999667413014) (lf 129207784521898) (lf 129207784521898)) (lf 3473785)) (node (node (lf 125905424130181) (lf 1117018059967332396) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436465227) (lf 7231871349203642138632) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7453223280784909303834) (lf 1859763) (lf 1859763)) (lf 136348770959404))) (node (node (node (lf 1400971) (lf 112155286667288) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 8634103147273783115830) (lf 7449600047) (lf 7449600047)) (node (lf 729173) (lf 7231844329804901122060) (lf 729173) (lf 729173)) (node (lf 3244315) (lf 127554355445796) (lf 3244315) (lf 3244315))) (node (node (lf 10403094675) (lf 1008898681950502940) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705567) (lf 9372063005305799114848) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 6493992585651732906004) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 1044946176975650878) (lf 3359063) (lf 3359063))) (node (node (lf 1302559) (lf 8855355982071061905448) (lf 1302559) (lf 1302559)) (node (lf 113263053914246) (lf 6051198663690790535176) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856897103) (lf 738672808569372694) (lf 62129856897103) (lf 62129856897103)) (lf 3506559)) (node (node (lf 6715398561535624495238) (lf 139650191573046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071971074416656582) (lf 792708307516522504) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974903) (lf 7674755346455666966554) (lf 974903) (lf 974903)) (lf 15704342539))))))
set_option maxRecDepth 524288 in
private def p28600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a02858c0eb085d428685090ad0316428c8588e8b1d0a2f8c6c18271043a03440a0906f20121b6638886d8a163062c13d90a521622fe46c98c990282031c7ed50b184f6062c8578d9117de41ce0689072a15f09ec02a818b20de429c7e650a584224292856ce951db6300c6cd826f01a2084c0a090ab831242a61618fdaa14f1a7c3aa86d4a14b08545fc50a3857e0b046c150a19bce37cc5d98df11ac209ec10982c501a205040c78fda8dd71b6c3754067807e019a84fc7630cf5427607f802884570104115509b832e030a84cc1c103c940be817824a9e8b01fc7a2509780863d3284ac26101963f2a849c0d907c60292334c6690149418602a9060a12303b41fa80c280d708c4035406980b601a27bdc0511ef5423e02e837ca11b117408f508ba0a606ba844c32920f1400680080a4a10f09d47e6508586e22b9a373c7650dcd263603f828101850ede04083b69317056c3c143bb81020eea4c3c9871316160c4c65083857e3f32840c2c51fb541fe125800902c141f6016808ea0f740943564f7b84260a7c7bd8fcc9fa73f4c052504780a200c40de9047049519b633680a4a0f315241d2507784aa0a6a83ac66301493f3e7e781f2a0e705047ed5067a0ce02923a7c76b0e9e1752838c051041e00c4032506f85da0c02836d0250d7141ae09e80cf042609bc7edc05120121c4435181f1001200147ed500980a2195c33c9008a00340040fa50698c4e0c12833c6690daf1cf436b50658b7a0aba831c4df014a3f867f081aea0c303dc0c4807705da0b140b09059200619fa7f5c00b014a3fac31f505f8e221ac282ec2870b49199633280a4a04f409c0d4505b809607040f0505981ee04b2122c2ed0489415e21f84c5096d415603b82448d8f1dac3635053a0061a42828c73d0d5d413e123904d8116412e35887110cc1412603d80df202d192632486f2a08f1ac400587110c89411631187590ed61da2326c64d0df9410e3bc87098ed61c223adc75d0eb5410633580a4a07f1c1438e877e8def1dac37b4f798d523de414d462d8bee133c316503d81b63d7a81dc2b105f60bca81cc0dd1ff91dd63bb87751f6d40de26989d2a06b0fdc0615033807e01b2818c0db20213f1605580b11f8940be0528feb0d5540b63b186a89f0301047c0502b837e149c0fb50298eaa1a7a813c691204b1d54329502180aa084c81046c58eee1b12811c0bf062d40860178064a03f1d9432d4f479f920a723a6c5d50c463d1c3a6501d8c5a406e3118f470ee940660709017808e024a80ac7650d554006800869ea0270154807501180f600f40494649814a192433646678cce0292807c1bf03e540360a08ff8a01700fc7b0464381ee1aea31ec05301a208740a080a50cc6199c31e86430c9e19d4804c065000604b27adc0411eb5401e045829b0cb61ade3b286b6a00b02041f980c28d771aec05250038eaa19d2800c7550ccd1aee3348f710259191e32386ba9fff160c4ce4ffd80f63f1235ec6bd0ce71d8c3394ffb80a600c4067813d1ff301947e3c0a51f8e193a7fbc73d0d013fd67bd829a9faf3f5c34d4ff3831204b27f8c7630d353fbe02c80669fdb1d9433e4feb8eca19927f4c68d03553f9603b826d01aa3f927e9cfd30cd53f9e02a821103e206a434d87630d193f960d48fe3814a3f867e3868c82db01f40b64fdf81fa04ba7eec6770e7a1a827edc12d00ca3f663398fd78ec6193a337c7650cdd07ae03f81ea9fab00f40344fd383e23f4632386a28e6b1dac39a4fcf8d460294323866a83d70a2c12841e383c6004c0f54fcd837e07c27e5c29b1f93029435a8fc78ec6198a7e2c045012501b602c806c9f87017414781c104011d262d8864b8c961d227e0c5ed0c563cfe79f860a9f7f005401381e09ea3010c7a84fbd88020f4a0b8c07d02e1072e0e581cd0bc5193632687609f7706942714fb98bde182a0bdc15b02f53ede2f68faa9f6b0eb41eb4fb38bf60dc42394fb18c06184a7d7c1c700513eb62fc862c9f57185c3164fa9884e170a344c6890df31d7437c4fa78c0218ca7d2c063091a2e9a383c7770e0d3e8e0958db49f4311cc7cfc6f50dff1ddc37f4f9d9f32178a7cdc2ad054a030a7ccc023004a14127cbc5ff09123e5609584749f270a2c1264f918512093a7c7c35307a53e361d683d29f17185c31485af0eea1ddc3a14f8989c210d63ad875d0e2d10ae21580af08693e1e2f4847f0872113a7c2c011004a0d727c1c1c304993e0602c822f00d93dfe080811c9efb03f408e4f7b8d363de63b186b48da31d8c3684f77815e02fc0db4f75870e306a7b9c0e300d13dc639e86769edf179c2898f6d8c461c8c3ae876c838f07140e385e286ef017c1fc83769ed7017c1bf4f6980b203ac0344f679a92332c2358d3a9ecb0f7c20d4f6381c6065c0db4f6181c63d7e02c80689ebb1804309422b80b20394115806a9eb70164117806a9eb3180429d4f57850e168a7a5c081065e3d2a7aac3f51ea7017c19683789ea30164073806a9e9f01647a44f4d80b2039c0344f4b879a0fcc1d94f4987ea0dda7a3c7770ecd3d1614682509e8707241264f418eb21c863b5872084cf186c2ba82670d67188c359874b0edd3cfe3ab8f3d8eee1dd279dc445088e00a279cc1c90512081a79bc61b098a10fc25a4f35890a103c799460b8bca182a799c3710729) (ReplayFast.packedGroup 6 0x18a2178c61d05e112de30d84b685ef187417b42f58c3a0bd2179c61d05e5113e2f4844e8c57185c315424980ee0922289c5e70a2514362f3850c8a1f179c287406780b6019a397c75d0e5d1c0e3ae87028e471d74391471d8ed61d9a376c76b0dd91a1e3b5868680171d5400546998eaa1a62338c7550ce11b763b190748c771d8c31d46cf8dba1b3a353c6dd0d4d1a2e36e868a8e371c7438d470d8e3a1c32382c71d0e091bf638e86fc8de31c7437846e58e3a1b92195c74b06551ce63a587388e631d2c39846ef8e961bba371c74b0dc51c963a587248e671ddc399472b8eee1caa36dc6db0e811bce36d86f28e231c4439f46c38e221b0a387c73d0e1d1b0639e86c08d271cf4349463f8eca18fa34bc7650d2d188e3b986228ed31dc431147678ed2188a3a9c7670c451d463b786228dbf1db431145d58ea61752320c7510ba90cae36f832a80171904005463f8c7e002a31dc63b0015194e06780510ca53f36176818b04ee0c027c9c051030203440a38213005e05cc3294f9180aa421a7c1c0f700a63fca7bfc1812165036e06d803d1fdd3dce1fa908e9e93186c82b462d8c2e18b27a1c07f1f213ce603f8f928d53012c7bf469b80fe3e0a340c05f1e910ece04083b2813301ec04c41ff80ba07fa1dac08107690ee604083b8840f0174103420380ba080a100c05d0401081602e8204849b01fc126424f80fe093a128c07f04a119ee03f8f4284a701fc129413580b604d209bc05b026d01be02c806e812b01ec04a409780f6025a099c05b026504c602d813082d701f40b5416f80fa05ba1bdc05f06f50df602f837c86ef0cd41bb466381ce3d6a32dc0431ec1191602e8f38814b0a4c81a408f811e02943228e94880f084c06a8181037e01d4137805501ea051c0b9802f2042193c3b1863b0cf61a6c354800b080e42ca322c3211d8e06fc6f980751db609bc85c8d27209a32740658257006a05dc827443d822e10f43a6440782c6403c7e6824709f2110417785fd04b21d321b9c0dd00b63f52052c08f06e6416485b8271014a101c6f38bb318e637bc6ec821300e6095c0df82470cd61ada203c18b080e01543228bef192638740688213005a05d40a78653a04e0192322c07504e20bb40df824b0c8a084c7b9464584e22f047f08b72880f01d41388e8517c6386464882ed01a205d401682570c8902963408def19262fbc85c8d13029605dc7428bef0426034402a818b00ea00bc13890210c9e194432987630eca1d54331865b0d720294046829f077a0f742d3840721623b3a340c27100ee1a046f38bb318e606fc068821304ae1a8a340c077217209c40c582ed0d0206fc12586ad0eaa41fa85dcb8d02ee2dca340c0771922343412b80f502ee09243408160a173065c7efc05b1fbd42de6f88e8b0d3f3b0c03a82ed04f606fc34f50b380ea03d40b98160a15b14040145059a0b20c8234fc24b0d5a1d5434f5019830a084c06881bf00aa01dc138807b028e408432786530ec61d5433186a90d221ae40528247035e0a7c12a840d1bbe40646ff50a1828e05cc841c675035141fe138869f8d3e015415f90a51f9941be0689020a0b3023c826c197025f016c09780dd2099414e06e8092a09b0044049c07b0125405e02d8197025d1aae13d8075037e0bb412586ab0eca1b4c0c582bf20dd0dce047837306413f86065825702ea19827bcc0f101fa19f4358c6b102ea05cc62346b1990605dc67a466180ee0bb412586b10e22198433e800301151ade13886b69ee71ab43aa869f00aa09c484146b781aa0a6a351cf79048d1a0e15f90ae8cfb01dc0c582ed2166058233bc0e3202119d603b86930d1e1cf43b286af0cfa41fa335c6b70d550dce02d8197025e00441b94645a09a09221b9c05b1ee5023e33a808f1d2a3b6c6f98ec71b3609bc0c481bf06e6388c06a9031193a05d4161813f1fcd0dce0df80f7031201d4137805506e6327412b82470d5a1d5434f82c31fc10dce1378055058608447e686a10e7a19dc096813b2072349a047c08f1be23a2c7618d9300ea062c176827b037e0b1485b408f84e240c434190171bde36446498075031603dc16280cb011e39641b98e1d02ea04fc0c58fdb20a606a21b9c0411ec1023e065805500b206ec1058261006e07c4351869b0e221d8c33586450cc21ad4052800b011e0a741918373080e3b2c7a48ecea02f09c403b81bf20b2405c6b05059837e01dc02a8271058a428416281bf00ee015413882ed20b2092a850cc7304ae091c82cd0590d591a0e1388e851bce360c648807703160bb407b825704921ac4388868302c205d40bb8e192127402c68650679daa08bc0f050598eaa1a7c7f0501785da092c35687550d3e015413890a31fc308447e64fdb8316015416290588ceb19d48568df29d67009c01281e91f1e049233fd09309be3f821bcc017004a0de233ad0a11fb63a2c7428be31bce360c851813889a301dc03d824b037a405c726413981ee062c068805105da01dc138813902ce3acc26984d120ce0c1a09cc0510cfe1d5433a9059027a04e470c90b5a07234327edd0a1214609ec85a8bb31be235840688213031e41ac7ed8dd9027240e466e50b584f601d40c590b505da06fc85bc24b0d561d94369906ea16b3b0c13d818b1b222fbc839c21320e542ce340824aa0a3163c31b4681a0a2)) (q (ReplayFast.packedGroup 6 0x1ab48128b3f00c941d6032802d20024132835c32307ba0dd47b58ca0887b0c6c047412f83b2023c097843d167f052c67a81411ada2cf60cf9000887b04bc0ec80d10602023c7e78e13087a13546b6819f167e2cf271cc2b9026d2cfe0708e3701fa011c09b82b91f223f4432b806500660e4c714908d1c712cf67e78e13008e024a21ec12f03b23f3c7098047167e2cf40688301037e0154136807719ea03d4837802f0c9e19447f8902d0c7619bc0f89013048e092c27c85fd04b20bbc21e815701261b74070904f9c6e0f8c71d412f83b20c04047812f2072052c8275059838e07a2827c0d1169a3f14682504b87fa3d4a097cfc5025d4076068906f00ca00cc697412f9f9e06640df826d2072413c682906f0c9e3fc40f882b9025d3f3e068826d04aa40720ecc301037e01dc7e781d91906095c06586a283b3412c06280cb16e63fd464581d92016311a825c1bf00ee412c5b982570d45415e75986aca09f13546bd81d919890b9635086c105c9412e0718ff52095413626a8c60a09706fc81ec077169a1a8c12b8c8a9f9f3f3c0229039207a2f027e7cfcf20622f02823c4d51ad93f3e8188b8d03b23f145e944d585863e447ee8f8286030c047e784d4a057146c1b050198e0a17527e7c2171d6a3e0472644c78e0e131c25a43018602386406a901917c63f3c06a8181029e2d347268047204e343481580331d42024c0708ea71d5d40ee32786550cae1b743498647035e103414f502b80a20354136807700ca193c32a86570dba1a4c3238093035e0a7c070840d1d5d409e0c08173005e194a758c51b03c50f461e880949d4f0e4c1c48eb11d6a3a9c810c45d0a360cb41b0501d837a00c4123907b00c940661808e1901aa40c47e7cc9102ea095c13680771f9e00143514d83806e06f4045904b048d2d3603b825516990c06136808f0602324412b80cb1b06135410480e31ff634340bb8035011619648168247037a3934803c0411fdd360e64880cb04ae09b46c18d0d02ee00d47e74edb829601926c1cc9120162f8c0cc802d0196095c136829b0d72409403281412002360a5a7cfd900c92d360de86a289ab08745f1433186660cc42f1440b80ca3f647c14301a0622f8c10e83011f8a3932180d0b503b309b412a803b027306f412381d90d321ab2047c08f057204e402a830108163b6c6f88ec3169a2d3c64c827705da062c03a81bf04961ab4357901520523fdc36b81f7060e17d48038e2102ea03240b286610cca135412f8587203618a2803cedb037e3b4468f827705da0ae412586ad205207c410490a51ff7038c01f8fee9da305dc169440b88160c825a9c7690da71c6c270469f84de082c065803704c23f3a205c1390422023c09c869f1bde0c04649824901963b1c0c5807504de015415c8ffb17de00b4369869d1fa23fc480f865720821ad403283dd053e403c0a9840b011a3b4476783bd16a63f1e075842c8da73b1c649824917de065c13782b903ea401c065818b00ea09bc02a814b0da63f1c837500f832e05dc803cd13200303f40984ffb81c63fce7f98e591feb01047af4ff3819609bc0dd82611fea07c234fc13904de0c0404782b9037e1a7c63982571fe6091a34fc1bf04de1a7c7f9c6ad205208440f84eb3a0523e4234fc24b048e0bb412b8c9c860304e481883011db61a7c6f84369827a3e0a180d0310272023c1808def17de0da470e8f931d66344a7f3c0e101253ace15c875d1d6636421b4cec7031601d415c90391a2603d41b481bb1fc339647e2c04720a52d4e2738ed307c63b3a369c3dd06de0df47654369a072344c01780d1042609bc02a81f10d3a3f4482083dd0c7e0c8c1b48f6b1d950c0609c9031011e0ae418086d318062d445a98df31c461d742038d9b1d66349a369c1bf04de0ae47e2821317660bb47e6824b202a1b4a7e2c1bf04de0ae47c8869d202a092c1768bb31bb240643ae8cdd1ac23ace07e8fc502610c0615c8eb31806084c7c88fd10cae40e41808d269d670ae485281bf04de3e4434e8fd1202a195c12582ed176640e466e8301829641ba16dcfe704950b4e07a867c84930b4c2ed82da8273023c15c8de71d2a3a1474582ed04ee04e4648825704921abc36b8fcc8273379c74a818b1d0a09dc1768e8b011e0ae403d903117c6034409c8d8300b63fcc70c83011fc21b4c6869015008a03f412581b9037a00a472684d1013203847594ff39bce062c17680dd04ee13447f3c6af0dae0c0233fc0d90cfd3f860c090a09fab03547f346a384da1a8a330c2770cc13ace00a8eb29f9f01cc8034fc180e642527d6c0551f9d3dee02a90009eeb185c80e4777807e3d7a3b9c077208d1dc61378f7a8edf060c7fd467d84ee19f2122c07704891db6138829e8ed701e483c476780f242223b2c057205501ae02f806a8ec7017c848475d830641aa3aac07320f91d2e30e903a8e83185c7e0473f8c2e3eb239ec3931ee9019602880648a9f18642a745518c3215422a6c6190a99152e30c854a896b186c25a45118bce14420b0c07502c107c602a81f0848f01dc123416380ea058a0b3c07502cd022e039808a82cb01d40b241f780aa07da0f9c05503e507d602a81f4825b014c09643a180f20e821d1c07907450236039808c88ab17a422a44538bd2114a228c5e908a1092e03b824a874b01e41d246298c2e) (ReplayFast.packedGroup 6 0xbb47688c990495347e13a8d831a3e36c61158e6e9b270a1c2dc82ae9a3f09d40df82ed0cfa3b44830824b01e21ab48148cab202e08ac15c8d051f2208247fd46ab810609d40df817709aa300c85d833f85da092c19f86ae89ab1aac693803f1ff6082426a8f7d1b3532ae6628ffb0412428c7c84c998d5e2e3419fc6d7067d2cae15f8f908ee7016c84d4115822a023a329c18b0302388a268d03101262f040228173171904560348275037e0454201cc9d05b70bb40c582bf05b50456824903117a6300c1068682811f01a46f38e85022a2f8c0478c9109a2326470c818116560a14063802d00a201d432981a904121a3c349821b203e3fb475a8e4d01160234201866904f208fc75b8f7f0b723434157877301da3aba201c3bd07ba100c75780ed0b7a10ba64cc069063a1342595c175063a3862268c11517c6023c64880c71d0a379c74a827705da134434c8b2b1c312fe6060842c8ee7012c1c78ea71d411a6618f806889a3023c6f38c9100d205d418f8e18867f3f3415c90b92145076e2de8432811f04545f1808f00d2412410d8e4c811f01a408a8be31bce076c70c833f09a200c404744d18302194a19fc0df02e63ff468641db80d204547428de7057a2f8c8248e4d01be09dc17690b509a21ab434c8031037a03d43b981db067e024c0248ea08cbf09dc1768b2a857b0c7474a41159bce3a1408a8e192062324403482bd019205d40c0803704b6022c32f869303512d1e8518fcc96570604841411580d20c7408a4139806a04e234fc59101850dce0729010822b3a146f380691d2a40c46488115057b08ac7264115837a3b44849408fa0923932034c08f00d237c408a82bd17f2053c0a0814b1c42364c34f8d1e857b3a2c5958e8b057a0314761827520620dca15ecec32062326415e8e21029204fc68f8b3d1b250af67458275057a3d8208ac0691be23b0c745808f022a2fe485284d51b260c6c710819f204e400468f40a5833e016c0524b2b8412083473286a3808201b208ac069022a388476186a3018a03248088c98965300847b546a39d1637c47108275206232640ba82bd1b063994036822f1dd10c061bc8130822b01a474580e3022a082410690071cc9045607180691d863a2c13a8301022a0dce64c80cd1dce425c76f80391ebe0104732813984b604e2180c0691d863a2c6f880e304ea045464c8f5f057b00fc0208d1f1cca04be0bb8d82822b01a47618e8b1be213541b98d92807700ec08a4069811e0c040978069057a2fbc0a78141029638746c88d130d3f0664800469786620d8215ec2bd1c3a052409f8d13167a364233bc19f02610af633b8c9301c6084415e8d911fe6038c15c867fa02e101e0088f5e857b04ec8058d1280d30c0409782111bde023c0348e1d03020af45f78407192610f601681750ca5101e02a826f00ea084406a8181080e3b3c08c8fe6880f3b4c1f19062857b38746f7818101aa09bc17c840720fe36440cf81d9087a05d434f8e59057a3f540dc9066857b37bc70e80d504de0844203907f1b2206040ba81a90d1e3fb434a86470536099415c82bd1bde38740ba8181168a2d1c09b80f102c2197683e82f0880f060406a86730d1a06a40ba81d9a062324a034c301025e08446f7826f0cba031406c80cb01a23b3c6498bef007a07640348f830cf23f440f881bb080e396232ec08f060204bc6f7865d0cfe324c34b818d1da51a5e02a826f00ea08445f7802d00ca193c36e83dd215636440cc8131004a3dac76583ed1da519fe09783011bde084432e867e86570cac320467f97de0464829434389f6157a08cc07500aa00ac0228047009201946898e591d92194407a81bb0cde1a5c31f81190686076a32ec12f1bde19dc6498f61087b00ac01f80411a26396407a817704c2022c08a86710cb9101e3318ed483b300f407182c300d301a46c8412f860206fc0978257019601dc10886a2825f0c040ec8c730422101c21e812f029e40c45d9443d81ba40e466e814b20222eca203c30103b231cc203843d0aff061c701443d81aa08445a68ddf008e01dc8188bb3087a33747fe80e11bfe40741c98e0500ca380401983891bee40846fd443d81aa09bc02a906f0c9e195432b86dd0d26191c04981af053e03842068dfe880f07646398dd90602084433b8bb31f9e3f146ef41d98602023c0ec867f080e04fc0a48c61167a311a203c211037e035481e8b2b1652413421e8b73080e311c0258f7c887b084482681bf01aa40f40c081a1008210f47be86b0887b08440df80d5207a09bc02a8fe503520f7434886952052191c809829f0b4e15fc6558293087a168233fc1d90602023c818867f029e084c0c080d51f9e3e4c022903b1ffa02ac070908d072640740328033071240046bd8da71b6237048108dbea11b3df46de503b8426135280ec0d500ee09bc02a903a9f27084c7e7818101aa01dc13780551f263414023809301c234fc81d901c8cff19fc09f814917462cf45c6467f81aa08445a68bd3008e01dc0c0826f00aa024c0708c1d0cfe307a844c2e51f21421e36086a0a0ff0b0c7c14d8384b6360a180cde706023a1283ec6c50ea54076057901d07123d4c69a507b804e0d7a097c12f1bb141e614985a2887b157c27d850303d107661808211025f0c040df826d011e0764068812f087a320c12b802d048e))) (q (q (ReplayFast.packedGroup 6 0xee03b827705da40ba005c0091a1a002c0a48e18801701a41158e4d1a1a379c0de837319223b4415e400980d2023c004809f001603d45f780cf018e38746498fe1063a083c0dd8ec7057e00ea07ac00b00121a6470e80c903b1019e1e98094801700240348067019e002c18f8dd88017002403380c7019e027c04780690016320c04d80a5863a327204dc2150231002e00480c51ffa0024033808f00d2002c10a828500f6034c06781bf0136027c0628055063a33d471b80f5005e411c0cf80a50ec638fc717852720261a7431f83251c5201241e8400b8012019c06980cf011e06fc04d809f00aa01a434c8e2319ea38dc17680f5005e092c3569029001641241918e13041e404c1b586811c5d019e004808f00d2019c5d9825f1be640c463980c91639097e1158ddf057e0834844406780d20c640334157990604e470940fb84623fba033c009011e03ec0ab825f05a6019c5b980c91781097e07d808f037e002404f82db008a03147af4067837e027c06282ed04961ab435790290dae2cac1048067168d055e0ab80fb00d2023c0df8009013e097c16dc2db1805097e04f8ffb04623bfc7fd8209022206fc176906104961ab48148cab1f220ae485c415781f6044404781bf0012027c03481571a3e100c034808f001203ec04f80c5022213440abc6ab09aa2dcc12f815685a732740648e22822b33d40648c4681f7023c0df80690012027c07d8115206208ac13382e501ea19f41068e6e84cf04646938c9d027239ba08cc1bf0231045660182d3171903ee07d82670d624124172817302290b961068d0484cf03ec10481bf0d56097c5b98c9d00da0834020811684bf082482480db041a2f4a07dc25f037e046407d425f82ae1aac81886831939055e0df8c0302330bb415f9057049503ee69381731c4500ae2ca8630801300ac034808f01f600246f782150232324c18e8e1d030210f208cc2151bde037c08c8092801303ec0158def168a023c03482971d8e09ec0c58215057e42ac0d58d9102ae324c01680650c9e194484f8ff1203e07c4004825f0116058c133808c84bf05d48078e1c82af09ec10a82bf02ae06ae0dd90711fae07c207dc069063203ea0d4c5d70c2105761fe8f6a81f701a40158bef011e03ec106815c81f700ac5f780690056023c76380fb02bb08ac72c4157a092396207dc2bf04f606ec01dc2e503e100ae047806901f600ec015815718e608540168b39166e0be413a81bf00ca193c7f8902d1f22092c12382b105e6097c83e4157842a00ac0ab831d0afe37620abc0df00f60a140ae827500ee01547f886dd1f220f7416181571ac100ae015831d031a060471d402b842a00ac13a807700aa0c740d580ab01da06a4016802f194a311c83a8ca70c9e0f8c36e41a9837e09d41b7824b00ee0154032864f0caa3fc436e86932026413c21e81a902b241ac31d41ab850a09d41a0864f1fe23e4415c81ab033e015403b86dd07ba055c1b1c01d026d06ae13a904d087a06aa1a0c065068200cc0168c9f195208b47584341a0e201940168c8a80570c7410a828500f6037c13a805500ee00ac32786dd07ba055c33981ab0656409c32f432b81be3ff20d5d0ab1ad9055e02d819f018500ae10a80df005500ee07d803b00d2023c0ab8df3042a31cc01680650c9e3fc4595415d8c9e41c48248dde82af37cc10a80df057e3e447e88657005701940158092807703ec047827500ee0154034803b01be03a4076865302ae327477d802d042a019432786dd07c63bf20abc65304ea06fc176824b042a0dba01dc0fb011e085401d411799163b44682403b81f6023c13a81bf00ee01540348d7b0356062c329803b193a00b4032864f0ca23fc4816901f0cde3e4412582470572055c0ae825b2172023431d8e6f1a4e0ef41918117089a0d0477a804f06c6146c77f403b8316194c13a81bf2072349c07a802f00ca193c328902d0cde092c0ab803b1f8a39ba0d5c069011e03ec6bd8275037e01dc02a837506de092c30e82ed05de2d4464e802d00ca193c32886551fe21b7480f866f0d263e4480983dd057217f41958d272172388c0ba808d03560ef426e84051df610c42de8efe8657427c195436f84ea01dc02a86ad202a4094814866500ca404c1ee8033005a0dbc64f8f5319410dd6034808f01f635ec22083751c46409c7fe8d2686eb016c13a81bf00ee015481c8d2701ea00bc032864f1fe21b7431d901307ba0c8c1ba837f1ded110613a81bf00ee0154176824b0d5a4054824902520521994838806520260f74019836f1ce23d4c739432b81ea05dc31d8163011a045c27c837508820d041954d7b84ea06fc6f88d9b05da092c356902520e201946bd802d1b8137c613a90aa9b83412463040fb80d20c6407d4dbf8b3218c26d8d03118e53266161812c963b0c746ec4b1b8ce63fa233ac00f1fdd198627d851c8cbf41fc66244c78b1e157208ac20d1c2503ee047806901f637cc5d98275037e40c4639822b1bbe096c1068247057e415a07dc08f04ea06fc03b805500d2045464c86531a3e197c58d8b1d18062f04176867d0cc219d412580fb04be06ac35790151fee19943a984c702c9197e13a8d831b6209d46c1822b0cbe384a68fc08304ea06fc0ba86b11782388c01f82ed04961ab48018fdb1ada3de408e4c9984ea06fc3558d1f1806) (ReplayFast.packedGroup 6 0x1ec03f8e02908f20c44238dd30ad2090c41b815b16693816040807f06861fda700c35f08c934363e783631a1a124c7004e038c3a15a483e8e029c03179430e87e50fee17cc2b982e49a1b179430e8d0d0c461b3c3f2807f09ba179405880a700f63804701c2b10486197417b82c118b205d40db8d669c03020403f834310013436040807f068634326ffc36107b137ee6738175187137de0bc8d509beb020403d842307ad37ce27a850e98f7020403e84be98d701fc6358c7b02ea05dc6754c7b98d601ec03f8c3d02e631ea6c2cd850f7d20ae040807f0ad215cc4154df1887611426e9c08100fa374a6f7c7b30f1a044c3f64de78872120c2284ddf8bfe04ac241811308ea3e7c2284dd9873e39626e9c4430981374603d807d1b9e334c0bc8c689b831d446d8c64b0b5d2cd630e807f00fa0bdc59a907c8d971ce436547498e921d426d5c7510e4a1432635c07b00fe01f46358dd102f233526cdc83f05f6204219fc33f0a99364680d862a905720b41a1882a9b0b056c41c4d0d8f9e15a44004cef810201fc2634c7d98fa212c2b787da98fb158c2b487dc8cbb187432e4849909215ac2b2884a9093211c2b1884898db31b46868cef02ee31f2636cc6d1ba5206636782f2902b020403f85690ae6205440c4d8388660f5a40ac3431029193632684509af7020403d83d69ac3192c3a84d5b8a9e113a693c61b0e39347e2c785c29a27179430587590e421c742e6850e86c702c41b14c6d99ae05e46364d0d82e605d46204c8582ee3212682c2890392080267acfd90259261614181c1044208024bdc985068e25ea66ec5cb0ba211ca655c6170ad2160c38e8779193919762b482430cb932a60e781d10bc5329e384871509c532960e082230401328603c83e90db9327e13d81930ccd32762fa862a992306640614c8b87fa0df2641c5bd07ea10ba639c2810d3530066398c01042a3a42639c211043a2faa60fc56b0d611dd63ba875698070f041df8c4297df16c45f1c64b0ebd050e625814318652f4e82184b6978303ac06e8c4897670e4c1c78daa82c3062407b816097471c6c3b44b518a92162a5a3c07f0516030a5a2c0f301ee30d2335c26d053619ac82a424784da06f412a8246967f03040578b3d8402004c7f74b398b560a7a59bc19b020a04da04ac0df01292c7621784ec8d670b046c246b189e6143a357c72b0e3d1aae38d877e864b180c192412781fe05aa090c12700220482343c6870e290d96221845e86b70d6c00a83648d3301241e7867d865e0d72337c44308c1199637b87210a1a174422745038ac6140a32fc44308c9194e221835308c9194626786288c8308d427d82910b4918fe15485c084d31acc134463b875a13022bfc3530a411546228854f8dfa1da2281c57b0a9d13e637c86c889ab13ec2ac44d1875a12ea220c6f7099e10f638a84e0886313fc01444058ad21542201c4ff09fa00a21e8c44309750dfe0ce816a86eb10a427643738b2e030a1b7c31b09d90dae19e83d286830674005433f8e721d4219cc10b02d50c962998610864714d4183c4fb0a3d0b96822860a85a71d6c39b42bd80f6037406142678022078212fc7310c810766024809482af0bb41834139876e0eec19783da823304e40c48118827304e46ad81911be904e60c7818b03263592097c00b1ac904660c6818b1b3d045e14385bb07ee168208ac19b020a05aa086c22d20c903ee160812c81eb039402180fa814b178c0e3802909fa07a204dc51b06bd01a607f8067832a05aa005c16b02da043425d400980d20024005806717de0c7c0a78e1c80cf039418f8e1d02921ddc689403d80ea015413d818b1fa5002e0048069001603d401e80cf018e019c6ec8139028204646b68b3d1c45019e0338c732072052c66e4067813640e408c80a4807b03d40628067007a2ecc6ec80c9202231ca01ec06701ea002c0048069007a045415e8bc0822b03d40628776807b09d412f822b018a01bc7af8209007a045408b80c902ad019e033812f20162eca097c2d300cf002c13a806900ce2ecc66e822b025d019e07a80c5001601a4033831d04ea07641158f69007a01bc104826680cf01a418e80f500d2002c03380cd04ea076411582e51916083413342e5801640c40ec42d3801601a418e900b03b103d600480f50d320b4c0a78dd885a71a6407a800905a6002400580f50d32053c08c8e2285b7140c85642d3829e2cfa09cc14b029e33d208cc2150231026e18e82750136052c69340f58016002407a813917662f0412f82bd83b204fc59e8ba284bf2f040a48b8c827301a4072800b00121ddc09c411984ea046209cc1391bb2052466e41398456039413a90110d62045c6c18d050292384a08bcc470292320a07ac00b04ea06fc0048069022e04e407a8bb3063a076207ac0f519ba04ec0a68d611c02139c7b1411780d2002c13a81bf022e04e680581391765076613a81bf05b504e618e833f1805045e034800b037e015403381171766307c18e818d07c600ec601411780d2002c13a822b022e3374097cddf041a04e46d8411780d2002c07ac22b01ea0c7413a826705ca045c64e812f1cdd045e0df820d022d03d6074901080cf03a413a8c1d1a7e08ac73c820d0272329432d803d00cd002e004800b17c61a640a78e18811f0ce419b85e2801701a407287770015)) (q (ReplayFast.packedGroup 6 0x355609f8b789aa7016c65b80591a1b2e6c09d8b7c996f053c0a58141196d1e4e3c9805b1aa234340a0814f1ae5354605b80a9036d343602d8059175204fc5e24b35862e0c8241ccf1b0a4e3cc23c9c7f900be01743c983711d551e4e3c988390ff2330429c8d0d0b7a1e7c59a87849a1b017c1b88f12998302ec05c80a900be017421985a31d763c4c2938f28908f017402d884698c7017c02e805b1b6e0b0c755479b98ba3eaa3c9c83908f61e6c3d58c550f1e1e4c17c8c628f27017402d808505f61e4a631c73f18bb1b4c3bf4c558c0618425ccc84d1f2d1f563ea878a907331543008611017602a402f805d00b614e42198b990f3e3aa46d982c310721e3a5ccc0bb015210cc05b81b717311e7e1b8879e98ab20fc629c7e30f160b743e24b9980b601645cc8ba5027e2f0a5ccc14f028235ba59dc3711d592cd602f8059042208545fb498b8bf640647d9485588723ecc270884d8dfe1c4a423cebb0586371241fc05d00b620e61868248906708c40374831828242a2417c1bb105b09f40f9482b808601b2414c32f0765209e3028632903b12c40b3481b802604720fbc27503ed2056026835e90270d6402585208fcb06d43f2480f87f6154c19d83b48e731d4439c854a8fd704e41eb47e5884a13b23ecc89d123a044c51447d58f62044c3f547d380b604c400e80c28f870174100801f01851ef643e808910a91ede3ac87210a19088604482208f1315c43c447af86921e6627a850c8f2b181418686348f130d1c28647838886139c25e80690cdd1c360cc8b468ddf17b430546658692199233ec3ad07b1133627985710a1a0f1c37887268967147c28e804f0cf90f2e2ba80890ea21bbc1e543638af213dc2a5422182fa1a24229415980920262097c5070a7901c6391874680131fa41b1812f00e208842598009099a184c40d81590fb513363d78081003a003c03e84a1023e1f4c3c48439022604ac6ef8cb5198a12c425f87d482b315141b180b5016602c430087d90b4a0c5c3f0858305f6368c1618e9c801312cc1b180b3016201fc00481590f7e090c26686130c020c5c3e182fb0fc91336053801d001e01fc250811f0f063d7c0958cbb02962e720acc0a70102008400e800f00fe0d0c40d87bd0c2612843db811f0f063d7c1b0812b069233040a58b9e801312cc1b180b3016201f43cc84af02b60024309860110360c5c38681590486134c426415980fe01f46f182bf1bd9002603e807b1c06022400e800f00fe128408f84cd09ce1c340048d7b105a1e54121812b1aad0026053800f1ebe0204010807f00fa15141a1881900120d843ca812b02b11e66409880f0486205440d8613094220643cc481b810201fc709479986c601ec00e800f023e31ec41788290f320224089812b18652056040807d097e20e2409cc7b05f2366c408c6010c69203e25982b106c602cc058807f05e21b2437c87e5062e180463d8613094220bc3cc87f58226379a3f2ce8305863632110c22110111ee62fe84f70e991ed615882fb0cb91e060eb8512899b01f403d8e031ba20b0c6fb8cb4848310442d7423f89e6179c3a6415980f601f4043882909622e646b1838f1ab9021e0438c63077e3172043c3c1078636a2042cd9f05863a62038c0b5016231ec0978363014e0084007807d09663dac7af81b70f6a1e7409587e500e21eec26287b880e30634040807b00e201fc0ad81590faa1e0441a84cd034a359c62a8d6d1ad608fc1208085010e0ca47f547e59aa2053c5cc479d8f3213143ce47b580fa1c343da898b0f311ed60958d73029e2ea2386cd65058637aa259c0b3003e081a097c08100fa04bc259870d0f691f465d184e28e1b056c40987d1102a187403e8f49098a1c3459d8768825f088440d8363016a02c4040802100fa1ed43f2815b0fea128430986011ed62074269812f1c1211ac6fe47f5901e1ed40ad80a7003a003c03e8791023e3d7c0898b7b028232d23f2c08100fa12ce25f881084431f941b187cf0966374c3d987f10562179430e80b300f6007c03e815b0fea188c59a86cf107e0bcc12b825b057e0b046aa8d53044235623fac44d010201ec2ba8573105638141ec8353108d088611081fe89671f3c1b187b30966090c2b482b10bca01ec00e800f00fe197459a82c118b205dc08f8cba896734343fa87cf06c61ecc2f2861d010201ec03f807d096620cc1a188191062209c2b980890c461b3c41f815b097e20ba259c7cf06c61ecc2f2861d010201ec03e84b318a620b42ba80890c461b3c41f84bf1b09314e2f985e51bea31f438e8759092a182a259c7cf06c61ecc40c84b2907f0ac462982c105e512ce15885f30bca1874059808100f601fc00f807d0aba157c2bb85dd09e2130470e8207096615d40448e030b1e1d4c0ad8d9b107e20de79e862a9033020403f834300f600840078dfe89670ac42f2861d00f601f4259882d1b0a31f40448c530c460b0440c44b38be61794059808100f601fc00f807d0686157c2788207001238742ba80890dbe1d347018723096620bc41b834b0a19387641588270e9a10ec4144e0398a60b0c63445d58baa1bf42274d0d8f661f3c2f2861d1a1a380c40a880f0ea6374c38388111c33056c7a44e0386c61f3c2f2861d1c0615cc38e87590be6121c3054e138bae157a701ce05100213742f280b1014e) (ReplayFast.packedGroup 6 0x11ec23144b5887e12d237ec6fd0b7d422606f85c2a04703048115083881e1382840c47b05cb179417248158886205283ac4ff03ba147a839d03907b5205622f866f065e2052837c2bf0e6e1cbc296506b8886013c833c04b08c93e267c486eea0c715cc38e506185c2227282ec5830bea18a282bc113114d41562378c4c9fc33f84393504f8c060b52826c5d90c69411e2998d52a0871d7c398852aa07b07bc1b88e88a07715942b4899aa05f17bc4fb502d89ee160c76a44318a46147c1ab84308e0b14d42e246fda0ba1712239c71b0e0a1bf42fb8439099e11ca815c1fb0491356e2f48d5aa04f0aa42e15021884613b280ec6031ff5406e21184e89fff3ffc4d250198c0218c280bc5391aa5404e0238098a02310e4228500f8a6616fa803c15509793fee29c86109fd715947f54fe9804e00547f44ff38ad2159c4c94ab387f6030a4edc9db0ae615c44e049db93b615d45594feb8ad2159c4df46f18bb212f21e4c0890ed21bc41e44fe986760cbc290851d0a6a07827f2c35d0a413f8637e84549fb710042744edf87e63b7a266c40f09993f5e1f983b48a9f153c22a4fd5899e1f4219ac33507f20ed27e9c61909ea15947e7cf6d0a1d1ce630c84f50aca1ce27d2c48b0c150d8e1f984e885a70d8c1698fb89f3f229c17089fe9f2f0eec1f983da974706945d14e85810200a408e8e84886b138c21a860a9f27020422f8461065e42727bfc7370e461e627bec0ff02393de62f285e714a93da606083ba887b1c2421e4f63804a00540914f4385c6229a229c4531e7f1bf43934f2987f60a347944f3186760cbc28e4f29849e009c1dd4f13867a147277fc57d0e813bf607584329df713cc2b58daa983f17d42be862895a3307c2d8820b0a592b26568857d15913bde13d88309deb04ac7d24acb8af6160c5654473889e11cc1c084e09dd30b7c4f94ee7883e3b7e1fd85c29db7258c16f89ea959f15e45674ed586e214aa769c5330a3d3b461a48f869d9f1bf43b086ee9d971bf43b08fb89d9315ec3a04ec78bca17a45184c9d8afa3272761c6170e3a1d643774ebb8ac62c1a75bc1a106413ac6589856b16093abe2f685f313fd3a9e30e861914193a865318e9d92e20b7c4fc4e998c2e18645324e959d2a29442b18a529d2b15ac2b28a608137013c04d403b831600ea58dc0cf163537de06a8df69b8b17d46e24831842a20c2266c34709992ce606c8b38993f015464f415784ee055a6d1c26f20e51dc606887709acb10046b24d9f9b3e368a40ec18d10391ebe2b287ae990703b46414ddf8872377a086c0ed021903ee0c780fa828f051c813424584ee09123b6c0d50ed91dae1f5876a8ecf0f9c3b3476584f21d92731c04f1cc50e861ef83a09d23065c09843638ac60d8a035c0e500d51d5606387548cf70a2433d4e8f808e07a2745c3b7076a110c742c32f08c93a0e25086129cf30c344134e7383ae39c62b986b083eb0a0c10240f38382080a04ec56b0a1900be1618141042a03cc0178e71025a028c04e81f51fae0192738c02f042a19e47b88fd10caa07d404f8eda9cdf178416c4ded81c2025a35bc2550d6d376e0dd820d03e107de0df81f6990b32146ed856d0ad62aca6edcc85160615c455e4c858ac6159c2b28ab498eb31d46428dda9b3717ec2f885f7162105360a68b789acb0e246f6473d9aca309c39e8c2a9acb366c6b24e65837609ec0f84e63845a146c0e181e49cb3110c25e4e4d8bda3cfc31443a1864e0efc1d04e3f83923d0a6f3c27b057e3dea3c9c7930426379a71dc0e300dd2c6e0c4813d16360da271bc14f019e0192719c50107561562717c8f7120e075c48e459f8382081a2cec59d0182167a715c5d70bba089c0e58e2985060802713c0490125388e5c88141199138862418489091e2b0a70ec0431ebd20ce07288329c2700547b54e058ae21432416c527105937de0bc8df69c070e046124dff8876113a5d1cba309c931d60bc817318e937de130808a9bdb3c241c78f149bd717742ad4de7841e398a6f1c0b7002e05aa6ebc5d908c137462ee846497872ef45e18381177d19261c08ba48837192420d4dc58afa14aa6b1cd630729368e78483911e31367e1c2838b1e1d366e1c583891e4936360df8fac8357083c0d5460f8c02183a60ecc1d07862dd26c2ccdd0a5535ee71383891c5535b672183891c65359678a83931e31358e37287609abb13cc2864d5984f64202638c01b001a40aa5d7cbaf1bae05dc6404baf82f205cc6384b7d8bda18a25b2c3ad0ab12d8e5b18b7d16c205d45bd4b6396c62d940bb8bae96c705e40b98b629aaf1c843804d538c02184205dc0bb0f151e062b987809aa310e47d940bb802e003405d8123198335443e44b8980be2e24631c389185b0e3c6964b8980be016440bcb8b07022e223e4c05b00b2354a05dc7c90176205c02d805907120e045d48c11027611745c94bfd8ad61f42423c3891859205e02f805b00b230640a08db68f931f2405d805f00b230a41c48f168f9710e422747c981760e4c0ed47939c960864744446b8416083c5fe41db80be016c02c81da81771e4c02f805b00b202ec0edcc29175211ac60c40bb8f26184c3c980bb0152180c300861503b61f2429c84331982211c40b47c98f921f2c1b88c6283b702ec054805d042a087475d81db1d1d354e65b8d530292)))) (q (q (q (ReplayFast.packedGroup 6 0x67c09a436386c612ea8acc4c509c5421e148859e9f7b013c0f44ecf8872120476784509ecf179c68985cb0b923f3a6f1c5dd0979358e20883470b5e01c470242e7857e3ebc84382e694f3147488283cd14f1097e12f852a8b233b7c2c88558998316442ad4ba386160c8241ec7310ef90b4e7de82d29017358c30547f9855214d42e047f3876212ea320c2a90a6a17142e0851f07ee19023f7c04f22311f9e30e8ba28f57072c101462d81c613ba0edc07f0512030a0e8c251049a07442ac417189f6156a092c58f0b8102ee37b86e0805f00bc05d883f0fc502ee017878b0fe60b8440280bb1eba13143f78de3094900be092802f0fe6202c26781db101611ec0b841db80ba016c8ac41718c5a1dec3ad8fb90ff104968b08cc103b61fca017c7f300b60164092802f02e2076e3d3915b017505c62448e22805f016c02c805f00ba121c71187ab22b6076c78b8ebf1b8e3d9c8af802e824b005c006817102491ec6063802d081505c66f1883d01761fcc40284870f621fbc05b801702e238240ad87e6a2c3005c006811c9bc7110c6f1515985f2456412487e2a2bf149c7264e9385823a4a8aec3851e1920f63f984cf1079456e26787aa9bc7378c25e515980ba016c6c3c2c1057e361a8abc5df0bae0b628aac6af0a5d454e00b800d02491936326860a95a313cc2b587790ef61df4390872f0c962b428a8cdd10a4137de01a8df6967309cc59c41578316055a6d1c2c31b45152e2b2854aa1b7159486d4f298aae3ca23ccc5650f312a4e30b8a92a29f03f474847b98c321ee25fec5e717f91aee02986ba9f5f0afc732404180823eba831c5e720c5047e7c2811ea29b180431882931021452e2f8848f0c154526026835ca28f03ac81a5145836a45021b9c59506e5450e1d384ba8d1310ec08984510d1205ea8a0c311061e030a3bac7750ddd44fe44b82e312cd1cfe264873ea27b01ec04083d8a27701f404084c09b3f367c615513986ee1a041e951378522170289ac3530a3942d61ab90b4a26713f41a8851c9dc3177c2eb82d694f313ec2598ee094eb29d453c51318402092256ec4d3099e2b727f2c4ff1fc944be2678b52a25b164c89185c2a257012c0f051298c3a284a549c61b0c3a2a4a88ac351088a1192770cee1222944660409118a24f39f465882611dd910165098a5f14ca269427b82430809449614082509fd33fa41da512385020a1c2ad51218502093288fc24305e1434605590d0a23b440487f50d38386094a0e2c5df038a434a88dc2dd13f9388e711814b02762e9a133c02304cd44661978028a22f0cbc76f83b2a22b135427d91051fcb004c0138fe4a2273c9c4d15111821204da887c4650bb217842238f3b038219de16c867705a929d624d8a74a21b0a3c1004ee385261692770c4fb09aa157c0e1910497f72fec77083851dc52b0621f8439158143fe2e290ff0b81442e129910509a9442616c91078212178a2a7c5e90a9d3c9e508824314c5211e78d88471e4d44162af859304993aae1598eaaa207170c880c0ad015e169287fc3f708593aae15a8028907320e47554a9d85220802421ca9f0b062a7241ec843098a20f27d9c43f09a63eca53dc5e105a929e653d8a789d5f3abc30550fd89a6226287dc4111e65236626784d311b1238626288e0a1f3181c2f150f78c0643da080c1010206178a87bc2b505a900ee0df803aa1eb15b41724da988fe123446b4b9f9b522e7c1c48da49d1f070c74750f3865a0dea2a5c4f50a9543c611c8ff504693e562698f94a1df17c41724bef8af62fbc3774f95887e3e52876c06317ad3b562bc8ed4a1d70d1c50a50c7a18e1d4a874c4a909d520de21f883697a717dc269843f17a618a22d8c5790b61439e212841d0185418683089f4a1cb04442304fd3869a11922e9c5d3096d3d0e7a189769eff0b844514df38aca37ca385c43f0e1527962b9856513c916c62b985e70e3a1d4c7e987450e6616c412a90da9e833dfc86d4df38c163d046f9470b8bfe04ac38548378bfe20da385c4c50e1520de095870b8e1612da3a1c8370e85438e2fb843f09a62f4c7d550e18dca1c9a86fc48921bb329c79b50db89ea153286cc1d710d13fae0f7852c8e171c2c23a49db9fd6276a86bc08f1ed5144e79f8512a1ab10441e350d38a3a013c0f050d1817e10b2867c28d0c6d4336084813297332e642704fbd873a3ef2865c2990b610dae1ce836aa1931d0c2d750c78e0e12da220c49108823e1a862c4a50c29430e2678c1ea18315dc80c50bf8e561d0a85ec6170c322c5285dc3451f0d426e84d8be31f71427e2bb86309fe73fcc84f899ea16f004c013835ca16b14d40ef8522a16715bc17250b189fe07742904a7b892229ea53ac49514e9360e03d8081014e02d46c150ad8872356a710d0ad08fa121c71088d6a15b11fc2458ac2a157109c1eb4f498262092221ecf49098a10f2854c4f70af21532852c5f3205d3c862f982e4873f0e7c7904a41899e131452050a385f20c82850c2970641427e2ba8a1c9f2f3e5c1ec509d865e0ed24e0c9c10ace15a42b189c28c87014c3215093a12615a42b189e69e43103c790509b8afa16ba84ac49b1d850cee19d851ca1272c4c2b789e4957b133c7dd49e386e237124e0c9c1157a15d44f15091834a1f42847c32f077127062b6856f13811c2e381870aa11b) (ReplayFast.packedGroup 6 0x31d630e8619104531ae21c848108a1209621d811308a11f063e0882518d5059663a816497db0d4c89e481f8c36187440f466b81b219aa5e5c25b04ae33fa39cc5e70e712ebe2d1855c96d737ec668417798ee37340bb8ce696d305dc63c4151975e05425b3cb6917962d9c12a8b6a9797095c12d8bcc9097020403f855e904b1f74425824310492da65b48bcb04c22fb26a1c3531ba215fa2b3c6190ace1c726a0c07f01020d0a69dcd051c56156a69ac4df030e06ba695c3fb20f134a60f682329a47052c10d88689a0725ac52181d7133133a60eb899499c713cc6d54ce18046081a473c5970b81238615181fb0471236646c88e111cd337e06c8fc899b7090c17b4cd78bf2185c17d8d9099ab17f47f54cd3a2c607d42e04cc59e620ed265fc101005132f616a82d9033e44240984cb9802641ea65ac045013131fe1a9845e971b01445c64c6f933a282c1218a58971b014c02b8ba0970f03dc10c8d289703013422f4b7b8f9610e47d04b1b85f60ac41784b198bd2225a081c0ff020612f253dc57d0bea3e2a49fc42307a5216e0bc817318d1202e2ec8a7a8d2318d42ce468f851a093a338c3f506f911c68a0863486db14e430a42c989d203ac27541b18bd21c720d6c1ad02ee05cc63f41ad98de05e46ea415182a2311208dc11b187505966258cdf02ea33e20b0ccd902ea33c20a8ccf302ea336a08dccd302ea33a207cc9f503ae263a07bc0312315032609f814f02a22e9a04dc0231e710236011811c806b06848c48034811732a4126403581160524064809b011600d422684dd03621a44338811a8117460c0d0917901361374045811509d611ec2508457011a32f45bc808d019206b4348868d204a00b402b81151eaa0324039836d19721b7407b8cb51a0503de65a8ccc811b04547aa8401067a2e2c6618d3b027a218c238880a81173d548bc809b16f6022c5c58e591a763d2c42d8d348117032404d84dd22f22dec0c081ad0d1e407c3738fed01ee0be40468b191cb22e4c7a583ed171a0ca425883a502c6059400180f90cba022a046c0f70192026c26e917903422dec0c081ad0d1e407c7f6802d011a022c2758e5909423d2c0b0893f0592067c5c3813101e2058a49fcccb10b633120b0c5750716058458d813d0c3a17fc172886281ef032404d84dd22f22dec0c081ad0d1e3fb449f8b81199a03dc0b184af1e962e1a49fc0570192026c26e917916f606040d6868f1fda1a340398e5917023d2c6958b8702c605941b680f10dba04cc17e8795127d2e1e6a684b11a852e0e22381309703015c064809b09ba06040d68691204a1a348bc80731cb23d2c5c08b931a8200b41f38cb50db92e0602b80c9030206b4346807307da1b741358cbf170e09c413d8277170a2e045c181c9044e080265fc0c9030206b43489025005a32d242dc4b1029e216a65ac26b03420c8407685bd055e082471b4b7b9eaa032403984dd16f6336c0288ce319c2061c1f681ad0d1a1b7465a82c919ae09ec13b8cd30cf6335204dc1a109d6463c8c1918d1eaa32fc0ba817909ba115c04d8cdb19c2338c1648cb588de32d2164c05b033e456c09882cb05920b3c184801d0022009488490e70a2a0d7a04dc179022a026c65ec1870306332a04dc1151eaa05e465c809b19960fb4661409b805a3d540bc80c9013532e608a802d1eaa032465c809b827a06bc348902500ca340c0ce816d09760f341978319013632f2681cd4d08de34f265eccbd08de347410c8d02997b348c10c8d08997306740288ccd02da12ec1e6832f213a0c6404d8cbd197208647e08fcb04e632ec2ab8ccea31f460c8c68f5522f205d40bc8b8b16f604545bccb7908de2e4a199c33306bd46360d09188a0db146c7de4d5599523ce2694d06d053532fe0d09189197d342e80180fa997f460c0d0832101da05e40ba80c922f2020c03984dd1aaa3d5465f8b7b18da336c028802d030a338c0d785bd0d221a34670902507da019436e820904d60aba65fc1a109d606840649179022a460c7aa817502f23554190807309ba115c8c6918f197e05ac0b780bd02fe12ec0d783cd065e1a348c3835f0b7a0aa40098d2b0402342c69e805706da1b7265fc0ed019201cc26e8011004a03c41af8423079a002c05e817f055e06bc10486910d1a40948018cbf171600b471b4cbf80ae32fc1b686dd04ee03ec65d4cbf9a5211bc65f518fa30606841908457231a03248bc81151eaa05d40bc8d5500e613741a9918f0976002c0b780bd02fe461c01180f1035e16f4154868d1a5608048c8805706da1b74685c27b04ee342a8c8ccc31d26422a8c7c0ed07e6427421784fb0b76156a8c6c0ed050231cc892824d0026008c013816b02de02fc25d83ad085e0d7c2de8306a3170864032518988ba13aa75bc2f91d6d461e05580bf085d42761f9909ca30b0e246615183834213b28c0c16b22e700448b9517f85620bca6aac14f1aaa04545bd517d829235560d08cb71aa945ee1658320a2f306848bbce1d01ce13b27e4c2731f922ce2335c1bd04aa19aa8bacc3f18722d3461e5173804a0d7a8b8c027004a0adc198508b8306422c0964fcb80ee09b412a8fca9d270b0c749516f81ce01ba8b6c89b099e229a8b5c1c9051207fa203c135026602ac20351699c562614290516787e216328b2c0fd0265458e1488204a2b7)) (q (ReplayFast.packedGroup 6 0x16dc3b68c511baa1ad283bc6791866065c61b80cf033630d403a8c4d02fa30ec13d805502fe1a347add1a30db91ab68de8679a38205f461d82c504f605fc33c86ad186e033c418467982fa30ec33c8fd1042a05f461d82c5189e05fc05e8d591cca034461c810d821a30fa6fdc5bb086523ee7ad8c408caf06640cf8c37027a30ca112c3e9231105f632b817d186e00f40cb91bf16c105f632b817d034223ec5b08225027e30cc0cf832091f7053c32bc17d0cae23ea685c0bf015610ca32bc657170f03540688b3d986e00f45b04657967a1ae48128d0b16c22e1c32b8c44970f00f414b8f5b0641195e32b80bf017a37ec1034b3d8cae05f459e8b871872191461e826d20ed3d6e0cf91969a1705f46278227044630fc61c8cf581a203da601cf531889195e0be8657170f088c627465782fa30e432b88fb987e1ade1138c4e8d5b065c0ca8c331f0630d232bc65716c200c415c8b3d01a2019432786730d5a1a2c62046ad8332067c0ce8c3722fa30ca345c0d104e22e1c12a91828caf05f401e8225174509161be8c4482fb05f45b080ab00dd05f60be8197186e053c122817d032e30dc0678051189a067c6208b3d02fe02ac05e80650caa195c81286930d82191c34581ff22d6070461e8c390d6e46a461f83f107c60abc62885bb18911a2e0be8197186e313459e817f05720bac0d784cf0f2a3d0a122c0bd006230e40e4c1c1040105f60be91c2837305045b0417d8156004c7f78c3316c205f46018c3282fb05048e18c37033231040ca8b45186a2cf45908b23037207040e48c39187a0bb447d817d0d16188c12e82451a161ab2601cc0318a23d6c8e14c0396c204f4067817f231a46646018001000600c435d8c3904e609e461f8c731879300e09e8b3d2332033c0bf8c0300ca001c67a4c03a382014459e817f019e46642058ff9186a09fc0ce8c40967b300c10480ab017a2cf2601c0bd16c2313c6528c02a38702f410051c1829e30dc0cb91bf828230ca8decc33032e053c61b51bb8c4e31328d9c2270641466615c80bd040945f61b48c34a0131b641824f659fde2d827adc02702ba1b527a7c2251c5134d662486811889300e10d8c38967f03a43b946f381a61bca386c38918891bce0a78d3483e33d4c8d741bb858206ec106827b03e21a848148f710cce001c09646d5a0aa31122c0c5811e9d0c068258c44807b313c01e80e3060230ec11491b30b0300547f7430181c60c04628815d074300547af43019c760e846208231187e0afc180858118650c060718f5b187238ec10483a118823ebc81486b9046230fc59c8c4907ea065c18044cb9bb630e21d0c3a1099516060c782710daa2d8406888310282087461d90090db2191c182829f0c4a169c33d8c3d00ee18f41ee858118a20a442d146d5831e038c7fa8f5f00de313461c80150e1a1b54379470d841240a47328c3b0452313a379c271060a189c352c15d18a119fe34d8c388997132c01ecc4522fa31448cc803c89970164071870d187a3d6c61c8e3b046230fc13a81bb041207b40cc867f03e21a7480a8247237631442a4918887430e8461d8229167d0e861fc83f507ba01640718199237631441d08c3f046238ea1d0c27d01c63d6c61c81bb03da01546238079189a312410880d90b56196c6218c030cfe07c434e86a520521b9c37986670742132c7b251bb852605741fe8021018519fe15c80e318760b0c33f8c32830b060c0c2919b98660b2c6205107820e441a0dec1bd04ea083c0f9476f81da31248d280c501ca2d840748c37237630ec03b80af015a4154622919b0402081c104876f04ee310486bc2c7059a435a8ddc18304ea20c28dcc13d233946de237919ca36b151412751b3967e3daa8d8c05901ca030a84cc04f0a3642628d7c38f188546b60b58c34a35716dc07751a980ee09dc33351a78a8a45d28d0d1a70ce246828d1c3ed07d2468a8d3cc49234b0f841ef91a3a31231128d0d1991889467e135826d04de30f461d81c9045208028cec1371865466e0578dfaa3330fb4626517da0aa30cc0718197026200447a68fef189245f41188c3e807b466482a8c33032e038c0988115026a1f4c0088c3505720a1c149828d05223d347f78c3f188230f461d8c49041203640df803ca33302fc626846f186604c40088f60a32f31342378c32a32b0c74620519387120e045b0865b188545f68be919187122d828c7c3271ba2310a6c6c0771b192d1e03b8079187a311c1f98b469f03082c1098c4f18722d847c0866318913e0662783891f022d8284ec3cd213946361f88c4ca317064c626518986ee311a6d1cda31865460e33d8c3ca2fb09cc2d5820901b208a41178c3b1872149c41790290d720a7a8bcc22b041a30e2015c02b01850aae15585c501ce08ea607d179181e0e24785517987020e14611507b910e415e2ba88c49fd715cc2b889c69af315c443f4d119a02344412a8d1a98b73fac1024c5798ae096c12a8c5a98af315c12b8d789fd7167c11d4fcb90f6241c08989949f93300c6984d3f9f9234fc1e18c489f930f141df8c469f4314fc2df4dfb804e3daa6eac3f10db937460218fee96a309e45a84d879caa086c5f540859b0e02126e6d057124d343689185930b8132de65b917d1a1935361c483811825339e259835a99a3128430a4c79863e1f2263bc31f09d9) (ReplayFast.packedGroup 6 0x3b8c620418d859e007400b80d50142030c062803b1882043461d8105186a027c1f38c4d00ea06347bd82b9062d058e167801d002e035405080c3018a00ec620810d187601540828c3500ea0424083809f004a18bc2f18c4d031a058c62383e9194212c433686b50dd616142d085a71f360a7c61f42cf8142009416782ef9ed63112167c01d01aa02840868c3b1f0230fc8d881a282c7154c26d41578c5e0b3c18b40a1821a30ec0b180a107463112050c1630412043461d8157014230f41ee80af00aa041461a8075013e0fe41fe8c4d188e31440c684b10cda1bac3b5918f034708545b04163821a30ec0ab80a1187a041461a8109034631141fc83fd189a130c6238c51031a12c42a481631475068e0868c3b02ae028461e81bf07ba01540828c3500ea027c0788b211646068c62883fb189a311c0c684b1065219a43368fad1fee1bac2928529103a0e94177846d0a8e1d320d1c3dd020a30d404f8c4d0a4e06346c641578076310408681050212035c0ab8c4907e6130c0d18b6101a2033c61f831d186d068e61a80d718920fcc6238c4d0962314401e8c371876035c62483f5188a149c49e81a311b90e8e7c08c3f042a45e45b040a1820a30d40508327831a3132050c01101420fe41f98c45189202bc1c48f5f16c102860828c3500ea027c1ee810d1876015433686eb0142008c1278163988e0f7403a809f00aa19b4375854509aa058c2588c4c82c70f740128011074a0e8c19383bd06be310a050c3dd00460ff41fd8c45189a311c258832911f500ee0868c3b00aa041461a8075013e03c4011818b0142055c1f68ff700760f741fe83fb0cda31146268c470dd612c440e832905da058c1d2403b8142055c0828c3500ea027c0c5810d18760154012810903ee19b437583ed1fee03c40118c4d0076311c258881d05da30f412785858a8a0e9419481a6807730d401d84db897a0eea01dc0550a8a155c01d8c3c87db00940508105186a062c03a809f021a30ec02a81570cd207de62683ed034f05746224157802e007406a80c501ae030c1fb8c488143041461a818b021a30ec04f80f1002e007401180d518a2055c06280d7018631241fa83f3188a313462385270c4e12c4050873b0dd2459c3b381638a8a093c61e40a181ae312462683f3188e12c40508ff70e1e058c26d84dd034e3ddc61b415798a2041461a8075013e062c0868c3b00aa463482087111fa2009462681570a4e0dec62241578c4e043461d809f0046459c2a2824f187a07dc15c8105186a043461d809f0046093c61e82bf02ad0b461f283ef1a69055e0c5805500ea0bb40fb8a6f0d4240a436b86670b0a055a086c83b188a33841658c4105a2041461a8109002e007406a810d018a035c0618c4907e60fdc62384c318a2313431c84b10c4e4212086c83b188a015c0828c3519c20b2c620818b020e042416885e3057201d404f810d18a22cf462483e120821b640118fcd187a15543474b3d820a30d467082b90596310441d8c45021a314400b801d01aa451c1fb80c301da45ea086c057031601d404f802307de410436c8fcd021920ee0828c3519c20b2c620818b02120b4415c8075013e00940ae83771ed6314462383dd07ea312462684c30c72035c25886271076402482048fba36a0e9204fc02304d623ec103809f188a23ec135802304021adc61f827118820b2c8cb46a58062028e0a0840a813f23ec051809f04d603c40118b3d05721a9462082cb18662d14628827904e630f461f8c73187208047a7820916c205040188b4f02592d16012815c8d4b009413f86a4967b23ec1358ce091f730ec13d8c4104ea026c61e476d8c5e15542f146f38c62175c2ac46ad804e0dea09bc0d5026d19e61f283ef07d631246228c4701021d8a32bcc37018a30fc09e818305720a4406a8657025a3dc432a80f718723294627465781e205ac5a244cb80ee035c10a82bf1f2240a464f8c4c844b0a1c81a419b988205f606b831d186e061c7f186f281af034c06b8b3c81ab035462280bf06f9035606a8c49232205f461d805501aa312482a8c33032e30dc06b83e1033630d403a817f033e310413d86672052089415c8406844b05f461d80ab1fea01bc61c82091cc9035606a8c4e821b093461e40d5821a2d8401e8c3702fa30ec2658c3f04de035411244cb815602f41189064844b04345b08663187200f461b817d1876089409f8c33033e066c33c8c41186a313481480752346327a112c17d187631348d1865700ea001c61a819b033a30cc6208225058a3f740be8c3b021a2d8433184ca8caf04345b08663187205f461d805502fe19a48208f711fa219e432b8c328cf305f461d819f18820afc6ed4657821a2d843318c3902fa30ec02a817f044a2d140ce81bb188108960be8c3b02fe3262086c17d187619e4620819f033a195c6198c35021a3dc483f410d989e19e46208c4d0cae06740cc8c37019e1ab46228225186a01d40be8c3b00aa05fc32a9071187219a40be8c3b017a09bc08646ad91f619e6627817d187605fc05f80ab04f619e4619819b032e30d46268c3700ea033c356876d187e16f46ea868d035e13742194dd582fa30ec02a817f1eb51db635686791866065c61b80cf033630d403a8c4d189e05f461d817f017e02ac1099077035e1374219817d187609ec02a817f0b4e))) (q (q (ReplayFast.packedGroup 6 0x30ec06bc0d70c9e3fc40de882f187a31441fe898c81af00f45b080d7007603548388141035d014e61f80d5189e055c1fa81871876313c2de815707ea015462880d500be263461e82790286041402982ae820b06fc01e8b6101aa082411682a103e630e43b18ff1006201f43278c351c6e1a0c0824053850230f41428c41007a2d8401d80d502d608540294187844e0a0c3e1417d807a068a0a1c14302fa31120a1cc4f028631246418f5506ee0f620a1c03d16c20e3c0a14183807a07c45b0417d830e30ec0be82a1031a060c62441af826230ca0d5d1b9186d05f60c38c3b189e06ac2d385b90b7a0a946288c4904fa149c62280d701aa19e401e8b6100a20ddc6238c4d00f205f46208627032619b436d858b16a215148928c3c8357061c61d8c4f1b260abc62880c10a4e31147a98c4306ee06ac62483d9190506ae01e838f16c1069e02f8b290185063606a805518a2149c62283f516521d8a0c3cc4f044e0a0c0c390651891061e0868185988a060e01e9190821b0a0c086406b8396080201ec03d189d014e3418c34807b00f461b815f1866014c0c1806b1892035c0c38209046208a41178c3f187630e409f919f0586376c35090291fa23dc434986b9025a061414f8007081a41020c3c18718a20634622815d002a01b20c6c15f232d061e0358c4907ca03c461f919f01ae00f461b815f1866060c029813f189a137c0c286950d1a191c36e8b3900ee001c1088c3d211630ec15c916a81e30394037406b82be30cc6268187187e01ac078418780aa31440af8c33007a30dc073813f189a0fc43318c390306014c02c80d5170e467c0ab8187045230ec1618ddb037640a46208b470ccd061e073858082af057c0ab406b87ea384c0354185970e06ba0b3c1910326466a086c10d189d050e8798c42826f03a461b814f026e1adc0fa4137930a30e401880e9186e03b46248051018a061410d8c4f00ca089c8128d05234a30f48d4876f2335045e27d852080ab045c61f8c4f0b6e0fdc2008055015a2f040738c3716c2050c61d8187187a04dc137814f170e0ae40d5867e826f30fc61b8b611876059c619803b026d061e08b8c3f0802313c02a8bc1186e039c5b083f70b6e050c61d8167186600ec06a8e39022e30fc137821d170e15dc2008b2116463e443b890290d720a6c12c8dc082cf0b0c3ae4143987e087461b814f015a2e1c65285a1187215148ba86450cae1a2c8cd4055987e16dc1fb80d500aa312c0a181870186168c2d08f5d02cd061e625805900be2d841c58c4482872e1c1358293051a0a446208c3d18760afc1088f9120521ae414d82551872198c5b0839107160c0462140558b6e0fdc219842f187e2e1c06a84e7189a30dc8d18187028630ec02a8211031a069c149828d188230f415f8eb32351069e2d081b90185063602c805b0303368c5b04143987e2e1c06a805d05221f0c0ed82230b4208248d3411781aa313c1fb80ed050e069c61d81170b6e050c217843309ce313461b8187031a2d840c08c3300b6041c0dccd411032128429d41a7844e1f0a0c6d1b1046219d20c0c13f019e08546ac83191881050e1fb8c4f0b6e3d5c0c0805900b601745b08c33028630ec161883f0f1d06061fb85b71eae3d7408b80d5020e059e6a0853a82c741a4620415f807603540984157a32e3112086c2270d5a0802084c37f1869041e0768224820b465461b40f188de311204fc5570d1d00ee01d8c33013e1b52050c2151875027e0128f6b013e0ae401d8c330046030410382c31875027e1bc8c4d007630cc1ee819107ea312406b80f1013e0fe462380790d7602bc0088f5f037100ee012810718a2069c01d810718a20a1c61f8291187608441498c41051a30f4595803b020e31441488c3b00aa041461a829318820a3461e82ed037e0a1c61f8b870142030403a809f01e2009434e9029202a3fb4333824b02ce0f9c2a28108820f043434e803b020e30fc1418c3b050a31041408c3d02ae311415f876482af00ec0608378821b041461a803b020e30fc1428c41050230f41768283187606fc05080c1013e03c401290151fda092c0b385450a92042625783bb188d041e01d80c1004a0bbc0828c350076041c61d828f18820a2461e82ed01422e1c03a809f02122d8402883ef0cd21b5c8dd8302821300ec0838c3b051e00f48504107807602b400881070412084c7b24107804a0b4402a8b87014200ec0828c3500ea027c01290411fa2041c62080a1020a30d403a803b018200947b58c450a4e379a083c0c1051630f40df882d05dd02860828327186900ee01280a105de055c623810718a20b3c00e801701aa028406180c5007631040868c3b00aa041461a80750212027c012852707de058c61b818120823dec38884db057215142c68625062d055e0838c51059e007400b80d50142030c062810d187601540828c3500ea027c01183eb02ae18940af8c450a4e058c61b8181208236343888c3d236a16320b1d1931781055e0ab8c4502bf02841bc4157820e31440868c3b0a4e0632083c2cf003a005c06a80a10186031401d8c41021a30ec02a8105186a01d40848107013e00940b183290a8a0e8c623815703ee178c2aa8317187a0ae40df8f910d3a40a480a86e70cce092c0af858482af035401d815718810e8e2a981570bc50ca60b180a10076) (ReplayFast.packedGroup 6 0xdc62b8c5885ab12841b2411f809a117408f406b85ae0b64147806a85a305ec3439158859f1874158874e85471d1c3978cd4853f0dc478d429d830a14147cc881a853712142628b528387110c268405589f6019408b867d0386011c02a42938bf61bfc3958d84851317ec66e852e850f1de436387090ba60bca142cc0d0782302a13ec0871b4d020e13e828512f900e60268f6306c100de0418c571aee09846c5402d805a00dc01c8bce850b0d144bd428184c2095c72b427d869225ea13ac91f1456044c44f427181ba025a137c0490d2d09b630e871c84d715ec86d42698b1e39e212dc3f30765035612180d484ab1b7c2e6850c849f122c1b890431f71092e2a686cb05e1091e28e866109fa3e5a122cc87078638b2047c08f06f50896555857513a507de2648ca7096d07ce56e8afe83e3361c10a820d17b5076e013824d04a60a3471941bf875a131a0dec49305c906ee0dd81bd1776083c70b41bd8432082c5dc41bb9c222edc1098e0c8373104c2d741af946e25a44cb8e73147106ae2c78632834f0a8c47341a38b261a7a0cdc34b1c0906461aa8464831f08f4178418d8dca0e5a0c3c1130aa1061601280150239060e517811312450606512817d822624620b3c08100ba0a445594163898a437a002c0051936323c12a8c9682bf057c663814b1749057e09d8141171d055e2678ad882a72b6c2678aec829b3d2c2744143828635cc0a08bc48287053c09f8ba8827b17642f082d6826f06dc190412d86e214c2086cc0f071e305a084c4fb0a750416039826d04ae3d1a038c56b09e616bc038850c81f71354199855881ef196435a875508220a72074c5750791035e2ba808904d103562b190a88143090c58d4065875a157a02ac093015a03847c6824e80a32b74314403d8bbe175c16a403b9c4605140a9814c80670a4c6484007857e0c12002c0051d8a096c736400584c2095c72f40038b3a168c1fd855e800300f4001800100a6001461f80ef04e60152002c005020a30ea002c001007609ec620810902be30cc161800104ea30f4029826f187e001401e8b61000630dc09e80c5081600cc0188c431872398c6274005807a2d84050803d000a2d82001c05301d230fc0af8c330daa00041388c4104da30f41378c3b00a602bc86b86448003468401e8b61000230ec00180058412087410d8c3f18720704714400382be30cc01e8b610282000c0af8c33031230d4003803b06fd000e0038001187600140af8c3300a6031401e8b6100a23fe400180310d7630e415c80fa800b00ec03a8108800300f45b0815f18660504003800101aa193a000c17d00a6031401e8b6100ca035c000800481ab19cc0af8c33007641fc084400582fa014c06280af007a2d8402886671ff240a400281f306e20912003c053015e00f45b08007187e03b409b8c48800f04b401e8b61000e086410981571872070461d400780a6031401e8b6100a2057c6198c41031e001c33390030dba193c09680af01aa310c07b8c3b058a04340a140f7825a00f45b080f7006230e407dc1c100a602b410340f782be30cc620818f007a2d840288053018a001c80640d5807a2d8401980d4800f04b4620815f1866014c054803d16c200ec03b80790002001c61e8c4701ee30e40e187ef1886055c06a864f0ce6050407d415780a602b401e8b610412084c0ff8c3a81ab014c062803d16c200ec06a838f00ca2f040d540f7988200f45b0815f1866050401e8b61000e057c619818f00a6031416080f6825b055c62040f7825a3f6407b415782ae01d461a803b01aa05aa0a1c15f1866014c01e8b61007603545e0814282af057c619818f007a2d8415c81570c7a30fa0abc053018a00f45b0805102be30cc0c7866720060ae401d80d501d2050e61b8369235904de1c78c43021b0e24601410580a600f409b8b6080a7014c06bc03b01aa04c461981911899014e01d80d50262014a02ac05518a1014e02980d7187600f40c040d7807a2d840828c490e1a041462480d70182060a082cc4f020a3dcc622410581ae0a2461e8077051e31041488c5104d6014c5c3803d16c201441f7810d020a311c84e832f079a15140b8835f2316013c8208c3920be091a082c0d7051230f41488c5100a62e1c14b8549020a08241119174820b035c1448c3d052231442a4810d00a62e1c14b8105213245d2086c03d16c20e146214105807a08745b040d780ba035406b8c49200a311c08681051889043606b8c4900ba03541fa80c300421a02082cc4d01ae3124029803b01aa0154628810502ce06448ce410584e60f9c03c8b87007a2d84028803b01aa410436c846f186646dc16582b902c5035e0c28053007a2d8401d80d5189a0f8c06b8c510d5a09cc10382b902ce0ddc62380790c7a06ba06bc0d507fa069a029cc3f02ae014c0868c3a80a700f45b0821500a6312461f815700be00f45b080d501ae30e40c38c3d031a0414623808101860a1c1428c5118820f94265410581ae30e40c38c3d187e050c0c6810500a631240ab805f007a2d8406a83df0996310414287cd0185063613a807700a6312461f803d16c201441ee84cb033631320c3c053189230fc627803d16c2398c8d740d780a6312461f815700be050c01e8b6101aa035a082c053189230fc0ab805f0286313c01e8b6101aa082411682271872)) (q (ReplayFast.packedGroup 6 0x1e5417c915b13f2283409583e90d8e1c748bf8b3302aa396425243e987da298c80c857700a6291c0208a610e8a0fa21fcc415213e37021f8c921141a014c5238a3b098a3864384871511420fbe2428fba87db014c52384870be23a9c17281938082064a1f4c4150b5d01061f78a6507da27e42fc80410aee014c523892107d2133c328877f0e363eec45043ed87de29941f68a51064a298c0298a47099e126c020857707de3934532404180a6291c1f78a6507da294452c85f5008214cc531849b0c161d6437b84030802103c2e18a1d07e20fe48b4440380820fbc53283ed14a214cc5318053148e126c1fec4cf1f110fc602083ef14ca0fb45288a590bea14cc5318053148e126c30587590dee17947618ff307e20fe619e83531f0e28b21f8c04100a6291c1f78a6507da29442998a630bca126c7618ff30b7a0fc41ed8319209200f4290404187de29941f68a5107e229642fa87f900a6291c74c87fd100217042df8c55054a298c1fa83f904ce0ff428e80410bba100c0de82e50096423451643fd87da29442df899f07e2315453185e507de10040298a4714ca3a64490833d079628741a9844114590fe64b883ed14a2148c7a881f087eb08044c284ff0a3d0fc64fc83ed14a21fe44b88a5903de0fc45318533201e334c3388b3a87e30fb452887f91d390fbe1f68a5107de406473c87f91d410fbe52c85fb07d215dc645837107de298c1278fb90ba21d7c3ab87310dfe14c423b8795058627e21f7c3ed14a2296429986011ff631544b88cd3021a27e21f6c3e91d4e267c1f78a630be20fb21f7ca590bf629641f789f91d4e40744b885e7133e15cc7b68e7287df283452c84f30bce014c523899f0ae6088453286011ff625c40f78e730e3e1cac1b8852e8443133c11043ed8ae60b92178c57d05e10fae172860b0b9a1eda1f4c053090a291a1f3c053148e10541f3877f218629621f3c053148e121436941b98ada06e21e0c57d15a2307a1ccc5e90aa10dbe250846085930d241e08ed084430bec7ba41b182b6431a029c22107320b24532847b00a6298c377875b0bca3a6436f41878bd2061a029c399094228b416481b10442014a0d8c1b10e89014e0298a6106de0b2453285af0afa29621ccc3e714c63ec449088a109d606cc1cc8a2d0242044c4fc88a1026a04ac2418cc8873313ac0d984e9059229941f38a631f6227e44508399147604d409584d3091a371a1f3c2c906de22840298a6114ca088452c849f21350f8e0c2835e83633a6411081b087330d9484e83d086df0dbc516840109d211ec1648a650942298c2fb8e9904420b921b7c40109d2228423d85e900a629841648e990872248408984510df2267c2b786de85930b240298a610ffa20041cc8a63094220448a69019145a15dc1f1836f07ce287418890e687cf15b485d8db10df50dbe1cc8a6306de20421f1c39914c62044200836e87330e643ca89f887330b8445042c98ffa200416484eb09d21e5445089f907c600cc80c839887c720441ccc2e114c50886029819394c215bc4cf403387ee00ca029c22100a60e6453190190c1e16dc274405380a628b4250819280a7228423d8a5900a628741a2839914c610e485d85fb06e21bec37a86e30dfe11dc09589f9203a25c4031839684432284532839914c628340298a1d0ffa20044908221094213a416484eb06da3ec44cf84211bda01bc3c181b314b225c44fc8089076e28ec061800b03de018c17d8b6d02b60a3c6344221924228b4090811304410f761ad8d32844310e40298a1d068a24844cf8089044200040d08ded09d90bf62f384f30ae23db43c4405380a6064e1cc8a6280a71ff440083e30846406c23d902114b212843f28a6506e217ec1de85a709ba0f741bb83e707b60cf45068a2d11421fec3ff89210242044c029831b16f634dc69280cd09ae064c17e841a87cf28b44508699206240e449081131a6e30b45c543dd884624fc1eb80498092414a1ccc399093e22821ccc3dd14ca3a642f2839887bb20043fe83e314b21e544fc83e703660f7445084e9093e19c409a83711f450f9e4908a1d14b21ff440084ed084210a48a086370ce216dc4cf809706e2022465143dd89ce06d41ee43e3884640843f283dd83660dcc1e4c31f0b850e6631286ef0eb60f241cc8a1c87930ef47f986de87833cfc2864399924229941cc83c1145a3b3c08988a087834084211831f0b8615dc726874109a60be451d8443097a0f4408a8a0d05f61f944fc816704910e661ee81b309da100450e83991242179474c83c087330f2451680bf017a0cf41f18a1d036613b420088a1068e294452c85a51f720dc43af86e30732018c3fc897087c702fc810893f032a39641dd83df888a06147e943c987920d1450e83dd836640821e4ce99087206cc8108ff31ab50f061e5899e838b13cc295410d83de3ab2052c10d1e2101064cf856f14c215cc5288ff30c121ff440085230a3a07147df82670bba175c02080a5008e012c2328a2d092a0f6c89c84230946367a1d2c2c9085e13a21d1c56317dd0dfe1bf8b0f0b062c4a1bfc57b0afa2c321bccb11162e15e458a436987ee37ea199c10b00cd0ca600584be864f36fc23843058aea1c72181c4f3183e20f46e243018abe156414685a285e31d0c2d740718afa01c201cc45d00710bbe2738fc6806f) (ReplayFast.packedGroup 6 0x123c24088d28fc715b439d473fa0d6416221dc5530bc50a1e17d873f0992056c14342cf88760b3a3eac3b10ab11f36245849284e709cc7e045cb82b6172a3e4c24304d506ae0d5830f0622163c3dc802a8f8b179c6d547b9855a3ea23dbc78b06411e9e255866e8e17056c385479f854e0a84061479b820e0c823cbc6910c651e3e081840a821f043c0c88028878b065c09a43bf80b6158200bc0870282005c60e83bf078a2dca3c5c30d00121d323c3c5a10c6d1e162508f5c8edf06945fe46b5836a030a06fc0df012d003600686b488930034224427d801a09f2193c00d064d068e00681a28ed700348024763801a1fba083c00d020d00ae006802a8e9b00348a0473d801a45121b9c00d06e51c3600691188de700348874673801a439a2a9c00d1d5510c600684308a9700347c94509801a3a1215ec00d057913e60068f9a818700340614029801a00a2145c00d1e7506fe2c783ad037e2d940e885d7051606aa1b5cded2112025a1a6c033074a17641b14341895213ba16dc15b104a13e48bf42cf859e14246ff428586d6152a120c58f0de508de1ac881308c9056604c8159008a1192091c09902b2011c08b40b7875a0d0425f40a58c02110c80c88111cb20f442a985270bc5017e02d85e280bb1804250803280b7003416d4033801a31ec019863080b30eb426884bf089605aa017c34d08bd006e3058be3048100668838130802f0a145b7400d805e029400d85d9001a005c00c811d06de016c02c803b0f2e1f5402f879f08fe34e200cc0a50c06006402e80590c1a08dc629401b805e029400b800d0c22184c2508123016e003401780a5002e1284091805d00b6006c27387d50ec60d8429b831b0492314a326c41502bd006600c80a50e1a19ca00cc73d014a017c02d8059002e003409187d50032180c629864d0e9a00ec3cf8d388e9b029402e80590c1a0c7c11c464d814a017c33987c90c1a1e7c69e4019814a184400680190c9a1d323b3c3851d451d7627b8ed48e7b11ec339c0a50c2a3ec4006801918a6193629b81e8814b02940068017023a31e43c540b98b92173c32640a988720e62052c0a5017202a40068017023a02de3e4878a815302dc05484e7036d02e602d8059002e003405c811d00761e9a05cc75d017202a402e805b00b2005c006811d0e7a1f143ea803b0466024c3c387970d361254339473d802e003408e873c8ecb18bc19040a58eba02948b088050e7b016402e805b0f8a1cf411c82330eca11941c587e28ecb0064836473d85c21e2a052d1530eba017c02e805b00b212a4052803b0e7a1e1463882328ec7017c02c8b891a6e34c41c28b8e8ebb2014171878a841f39f4614820f1d7d1d5610d82151ca51d36006801903c11d161c28e308e870d242798ed11e7e027239dc61b0dbd1c462b487b88e1f13cc1b8809d0d5e3712386c4a1005d1be67498d98842308445e646eb97360e146b546e9827e2ef2160c2c1057e3622340c6811d3512be1a48439095d1b9e2b185790b5d1b765b285dd09a11b6e24087ca843308645f346d98bce3bea365c6cb184e457478a46d79d0e08545f946d58ab2157c146808a8da718747b746cb9aca353460d46bba2b62042120c56d04811ae627f81c10a3d1ade5788243152905de0bb8b6a82f328a41a28a1882ef05dc0bc817318cd1a1e52086871469190e1f28cde862f022400042458c620c5a03ccf0f1e320e04792407580ea190a03bc2451c7901ce03b807300f2324a35acf3b08c911262f1827d889611240144087810e09f463083c51b791ab610d8e368d4313ec18040338c6a13ac01984e88d3f14dc62a469d817e0eca34cc4290b851a5e30b861d15451a5657984cf16111a4e1b881508d1f2a941a48ab08d1b03b46c9468b9cb6323412b8e668d0f134c526468389a62bd2340c2c31b4100fe02c803f197d19fe4bb867983ae269233ac61705f919ce0008d1704ae34820c1c183114516ae6878d190b563452219cbcb00010dfe076843286f30dfc1bc466d884617141eb80df0cd30f5c71383d28ccf199c55b857513bd199e2b985711389198e4f289df0ad22c121cac5b902e102ee23f8f8701760e5232cc4f30f11195e63f85dd0afd1946242843f098a262a327c541060d191e29b86108c7b186c30e8a048c7310543f3460f8caa33d21f6c57107d917566e68a32851f04f4147838a8303060444c45d3914a24940898a308b9741f43a545b186723e740b5458d8bd2259a2c5d031105645bc1ed4585884617122c0ca810aca2a0a2a8d17308c9153681883da8a8f1914103829102e114a640784ba8a4f067419c4525821605ba26fcadd15dd00ce075803288e711fc23944d78bee1942265c56b14f50da60768368898f08347d744b78c4a366a258c6091b3512be2f485d4856b0ad488444938bca3b0a238c5f71f2911b630c85b088830c3c867441b891636a2206c5651e810cb6196833708c9076606e81d888170474090804d06c90e2e2ec8e6e814b0294607838b070e0e0c60640a5814a102c1c8838d1829102e7828393181102960528f0688071284274408f8bae177c04743f1851e08121f6c5e50dbe0b9439185cb0f110fa62f790f487cf438479a4193899e1e6a029c13b1ae501060c98a6500a6291c267804107ce29820c9cea700a6291c0c983ed14c60fc445084891022))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137e26f89e70ad6277a22dc45b09750e1e64586710b7d05761bb815d004e0e1a155d0130556025a450cff504562282475c5730ad6275a421c16909791bae475856b110d0b2627982c887b30f6c1ec8d0b01ce1daa22dd08f08b63a2a357c6eb1ad114ae8908232846b081c11a450f90862a8a1d5c4f30a561abc287438387062b2c56441db8a02076c1d5438d815a02bc2d143878a021c321c1cad5159e2b4a0abc15715f102e605c82e480f301e41c18f0d070e3c221c1c38d07063c5255bcc071e020e2477c4aa995522adc56243b1876209f425d4b698abe0a342ac4ab7868a0d2455b4aa9868e0d2455440b98c2e344c05c4ac78ae6415a05cc0b9158d01de043813f00ed2d865b38141006d2d462f38fce82bb3dac0ae837701820742386d1050ab103ee386910501f52d3e2cc8636960f2a3c1724a918c3618745484a8f8c3618745474ae7899e2bea028c4b700a12776126800285e317d417843ab8756157a4e1c61d153526fe4e1856f0ada15ac4df49c3938627742ba8ab4938715c42b989c282af055c2628ae695f3055c57c488b91d6222a26fc56f0ae62c1a0f9c1f3098a137a475c56f0ae623aa471c41514e5192656e864886ff238c1bf4ad19e3a2b4461843ff87fe030a47ac8f5043608547274b4796c6085408d48f597aa08345f246b391ea1aca471c0c1015e0aba0bace45071238d20a8c15116c60e140d6800111c605d466c4b4586ee057426a4b3d90520c0259dcc631a620e1469b4b39871e0e2476e4817902e2e3a599cd3f1f9234ba471ccf1070a33ca1c9c8e307260e441c68c268727304c1c98f0c9657370c5d98ba691c73c3c792838f1855232e27386ca858b2eac1628bea877f461c1df48c39196238c20888c28ac30ddc2b04b2986ee322c26a4b2399820eca4f4d16b22c605c246fd03713d11ba646f84d311e519265e186e9027e19245d04afd95fa2c42582cad90641232e20784151195239624588e492b7045c3868342877f10bc1fb876b016a0efa2b0cc8b0ac123d647a8be507223a8a47ac393071a2f7a001c0030ab5219e6088e0318310a36146824c88d7156c2ae808100b5086647a8866842708642358bd7042639a210cce8d0432394247ac95712b623d4541895286e706d41b946b397ce3a941c78eb885871acc16182bf1b391ace3598e968ecf1d9c5824b218dae2faa56cc0ad017a06da2a4c54915b11b5e10a8ead07123af22a4c2150dae3b042a48eb48d1326cc4dd890913721a2443f4b1b843a086c10a8e4896232f445ea8381179d2c165828be4961b0e247274b0597be0e045f04afd842a1d9e3b3838f07123a7a3b3c7671d512bb65fa838117ed0516611814517492b760a08add173d1ba63748b9e95bb0e3c1c28db295b7052c0a0918495b330845f9854918612b461c48f2a95032bac2698b1691cb121424688e482a72a040a94ab399164062558c22f20652a968ad863484ab090c12a425f8af2097a541c1130f5f0d247f087ae82a72bf42698152950313140a9425f86e2097a1ccc61d0731144e1a485131da129fe7bb8efc8a1b17a43a88725069214342e88d5a94fb10445374a7b868a02ea151c2a3037129be1a28371017529966a18353222a3e5c0238093015e03841dd8f8e8f3300940b542858e421cd4142879894c7250c0ad8ae0849f17c412744ef8be2121c17240e9867a03a2212d039012610942774a6185f6327207bc7590eb61c8407b42cf8dee0b3a52cc4fd0bc5093e27b824e91a70bec76446ad8486094c64b4527882a1b9a030c0611a510f062fa83c089fb176c293403180621ab219fc4fd11a50a6e2228fd284ab186419f40f78bce0952066c0cd01ed041630d829a8197032c08243f58bca425213dc28307e9001e13d800694a315c46b1475d844e34ea173c20d05cd16062fd875c8ac716042b5856314fd291e0228f9694770f441da80bf024e3962293c5e10a4e12f222dc0bf10490cc62f1833108b64522516d1250469287633984ec941b187430c8a6e888f04cc8b2844708c106c621f84d3036128168b28000935f06942724683899e1a0a4d5c5f30bde29f242dcc5b0471046e08d885b16d2373a0abc4d302ad08ee154823b047244dc2cf47bd8f7a22a2402c805135615944d748058ad215cc53f45298bae14a2281c8050a05149e293863493cb3dfc4fd48e792c20b8443442879332265c4c88287120d146628c88e68a5317742948630933f05c41a185990765209e2ef806a86270c4c2cb8826931b111c4c5c1df03ba00a24bdc309049113fe05e80ab055d067e2eb85df0bba01ac07e8131017a067c27f497185c625924aacc770b8924fe0d984ec91c3238406147b1996230a46e387b11c1124f66828a9d0ab524864af84cf12a913fe27f8201007923ee30e8a8c91cf115c2f148dd8d4620ac29148d3869e1472218c523069e10c235cc6b9221922f608a84bc883f109c20f80c2862b181418a48a18852171241fc48f117920ee42e88c50112221a18ac3150c69102e205866e905f2ac400b88e88d071a0c56b41d183a21572416c42d1f8e03b419048258cbe460472c481d913a0b8c4b6454b8886178a1e9c8130a9509be1e9826f07ad206e81d804090272e042304805873a0f4239fc4430e7d200607f816e8fff185c7ea47fd8c3a418a0c3c439030d1fee15383208fdf) (ReplayFast.packedGroup 6 0x3872317c3190faa09222edc1cf022e0c1c00d86090a82048c27d8d410c5e273c8968c770b22176c0d986b48c5f18bc327c5bd18ed18be2c885db03661e0c0da81a30b85176e5d183210612030c214882b01dd05f689f8f430dde1d6437b8dff08aa05f446841cf89f6045c6a0801b0bb60c8c0e745db80361824327812309f6045c6a083071fca24f47c2870d072a03ec76f80430aae0c2418d8f39061605c48d580c28aaf0c8412481b30261073e3ca90b716d6073c5b6452b933229340508a06898f186c30e8a6c86e70dcc4d08575143d1106774896a886f267c13689628037122c00d43e98c3a13ba00dc01b07d2253416f898e87d3006c1f4843705be27ac30e902f05c910de4b085f305ca18744b143e9933e15d416f89ec876317941368a0086e715b42b7899286bb239c16f82e311210d360d98372867306d40d143318e9a414211ad0a505c9069e5178df11479006e00d85350c820aa40d3907504690ade24d8a348037122c00d89c10be2093675382e4829b061451d409b863618da00dc4fb022e2b1419186090036181c04d814d049a38842518eaf0eb21d6c37b8f85216e10ac19e85e522e20adc1ae85e3008610dc0b2844f13721b7a126c4fb0886152c0e980bd0116000a0e9c33909790536191801b013613ec08b814d216e2db20a6c4fb0916182475787590e122cf406080030c8a02fc30385f11526408c045845722220b0c17289b307d226c204dc01b0646045c27d8d41013642dc2a3814d039f27741d882a1008608ca0a6c117013642dc00d832309f62db204dc6090036181c191811709f6026c22186d5075e05344a081ad02e234ac7ab8320835b32a46aa9121064105360e58546813713ec59e81cf1212026c0a684d481370fdc274401b8916045c00d809b216e3e140d6817100b6010c29541ad8646182408b801b013642dc2a3834d0856128c7c285f109f62b1419e859b0c161d6437b82b7049a074c021816505ca1f2c4dc409b80360c8c08b860901360d64081c7a70206047204dc44309f6350427e85e301362a1c31784ed230e1e6a04dc1710c6e026c2ab401b803626da0b2cb1f16ae0e245ae401b822e06b432285f10646179455f89470c161d643ad87090036059426a839d121606e42ba8acf0e76187449741b992623cdc49941658aee059442b82e112510596305875f0c961d6c2f28165157a2c1a0b2c1b90fc624ea00dc117035a1104126802306a2006c2f8860b0eb21bb40b785db047a13ec19e812302ca13541ce89350c36187c30e8a8f21aa2a120b2c62f0eda0cc422b8164803706b411e85f1067a2ae426a85770036131c49ac5f10c160b943ac89b30d8e1c241f48aa702b628f2263c01b0c161d643af87090dc624d4172400798da05dc08d84c7214e001a4a3c11712830c7c32d8232926b26cc1f48941128e103c49a4abf822e0d641a883230b320c6418d82331e9a13b22cccab909aa16645438321054e2c72543c1b3036a2a1a4a3cf33128d0ec685b83b106b9267e4b285751299073e59e8b6d0182073c00145db8bc2176c27d86d5133e0ecc060808a871b0eb45b28301071a0fdc33449b7822e13ec85b8f85136e166c57c824d12b52af62ba89a09213115c87c43e98ade15b41f489091c3226f2553c2f7056227ea07dd0b701f50dae04b910106d5273e2db8f4b09a91a760b7816d00461a724a8c5710ae625424bec48915790e56890839492af255c2ba897c84b70094011870d0ab6096c896824c936f05c426a824d018220a24d9c9cf136615b44db4a879a822a1a162c2c5180d082e3c98be104162fda543c59b0b32030a539c2b119b52996023809493a30b7c4d449b993722a9c2ba89ca937315bc2b689b8939f15d42b78a86938b17f40f791551ce526c64d8857514e5194e3298a6492ff2b4c4ae857512fd2216243848f110924362ba840f1219234636d88d09217243479b890a8f0f02f405f83110f0d26ee55f89c50ada279a1f4c61f139e27441f489ba95a715bc2b6895091d723ac5694aed894a3ec2474cbfb16722bb2349c85d0d2623a25b9ceb10aca3aea12fc4390562097a31cc49d0c710eae1b883aa959b0dc45664b6f8aee3642591cb230e192db64ee80c116792dae0fc81fb13b914ae322852a969f17742808e009197157c2ac859b0d3506b64cf832f068505860d681610001119e4658466953f187430c8a9e964b3d140f58632869b12a41a64af9802a004c2cd8599049a0ecc2af4af38ab6157428083b2833b05b40ce8634957f15d42b78abe8037186c30e8a8f00362a122abc443097612f42ab816b033a18da577c43319f92ae65a783b288d7003c2354a8d89620b92545c1a30ab51f5608a8e588dcf3fac55c469d8d3a1c32235c02106c244f202dc46b00fe016c3ea80288337185c30e85cf1516066c54642d385a61b9a56ac4f30a592a662b989b0936b26d42b58573136d26d64da856f15312b4e579856f13a9222e26880b720991bae375888a847f0ac42fc85e70c4608fc3678437200e45fa567c57505c9205640a83d09597440434c4ab9957215d44f04ac98c2e186c577474581122c92229c37707a10e3e5e18d7b071e1d120e9c4fb03a6256a1a5c5770db9066e1a584530335061e2418186958b0ddc82585588ac3023c2b04aa39b5a2ea41c28db693af36bc6dd83851759)) (q (ReplayFast.packedGroup 6 0x9ac16f84930c2e179c15b849b1236172c503428785be09ac1f68573050d0b7e3e6829b8ae6263a135c48b06ba110414d804104d61594377875907da179c295893484d7234c135429b88820b8416f86ef0eb21b9c1f686170012164c2f383a312520a6a220c35d0882141c2958563092511061ae86e7001217b430b83a308820b922c9d063129915362bb89308a571b9c37787590846409c2bb854c8537224c429829b11310e8e15484230b8613a42bb833908f6428c3a0426b8dde1d7c32587590e6a15ac2f68df30af60e8c13585af042e19aa1f6c3ed12521f32220c56b15310fb622083ed0bce14ac16f8edb129a1ed4020452b8a0e20143e644418a0e0fb42f384410b26010440d85ed0c4a185c31182e50d9e126c295459387da110428388050bda185c172849b13e5110615486e70c4a18242838423102624fc2bb8acb0cd20e9c0b38ee30642110420d86ef0eb2153614280408883181c39f8233128215321f6c6170b26110416f8edb07da253417d8573047d110637385930a0e182433684410bda185c4c78573037a1a74392875f09161bba34ec6e7038629dc34e89788b271b9c31282a90b2624ec4a385730bda185c30482e5038638824a3c991110a0bec1a5c34b0e8124ee37386250552164c2f686170c12263c2b982e5038629d22c9c0090846204c49f83390b262cd249acd27147924ce20a89ae925315ac4944931a04e3e82497c4d11fce17740098b68925315cc4d0490d8bce18f438e490b9d6e10d2484c93f0651204e211893f1bea1ee42e18669074e13e2336c3ad0a7e19b219cc1b306711b9e3cc86e713da17cc03081d514361ac4392875f1f491b9e2b8806103aa122c7b346d599723ef230fc61713851726221852914b10ec62f883b087db25bc16f89f68763124c89482e480c316543ca806081ef187454a4061803603dc03083b10936290a1d8c01b01ee26ac1d882e50c3a28221d8c5e50c3e182c36a875881ef122c07b85c90bde0fb450d40f78f32182c3ac80f7068e0ec22cac0610b2a204c00d86e700362bd41f48a9a9027204c00d85951431204e24580610036165424986ef0aea1d844ea871b099e420a2cac48b1026288c89483ec80c316543ca806091cf06d43fd482f8362236a030c061003626fc4738909114e288c417914a9213006c03089bf0f99241e27989e280c316543ca801b00c23d0c40e87990f99018600d82a900c21e4c473c89d14ae123c2494793943215d44cd40618f32122c258849314461e4c52f834706e21c7c39384f30e561b942978061072d1736739887a854f0a9c15080c3085e24fa0cdc5cd033516562458595003626fc83085f111ce182c07b83471129239e17089ed0c1620be1a380f6904f008c1294595905e209c1ae82a900120d342ca8320905f20bc1ae48d1841a020a417c2a9104e1fcc31b482789163e7c00d906110271e6424945958b2a00243c5873d06e90f8e230881307c6117a3f9c6990b8610843c5470b89121c2a3f1c4f31389111622187f2805f111401747a787aa20ba3cdc5b714f10a6e30e85ca821f0a6c08742218bee0882328c61b0ca106ae67781aa80eb062403a46a181821a820c9c5f703251e3e3c7866e8f3315c42b989928f27288c32c8a5e8edb065472c46f19cb2049c41246b79f9615cc3ec45438f323f5a22dcd0313aa2ab456b8af10d6e3762120c6f10c61049612081250b1e0a9415685bf0ed60c4482840058a860012081c443029a116c081475b9bda09c4276473b93aa221c4be890e8e1b25f448346d593360c1450c46b58936420a34ece7313a118be4a889568bb741ec5638d788b3316040204437875e0f421b2c4ab06c9060622a8dff0301082e3c9820b17a10e562ee8826864f270438e425589ee0952191c3d10cde0d941978a3a851b06cc5d1401b8916006a0e9c44303a6152a107c51f04f600f20e7c5210a4645a401e41b9832e0922081c14d0cbd03d612482b30401016e290819f22a1006e00d879500b6179474c84b10c161d647f9871c812b0c343cb405b8916040c00d805b06461e541b98a931519016e14683070c12045c02d8541041e0c7c22e81cf003609a427d835106b212c43058759020603d42dc8559012a1d7434e8a93073a273c38485e5086e1c7447a8b47121a06e2107c1cf00360c1c30481170a8209a4258860b02060a3407a85b90eba1d642f28687041e10da146c4fb022e0c1c304805b0a82040c88b855f1a0a273c2e1801b06a235041ac8553039e44140118cbd095604746eb41038c12045c02d8359039e040a07dc6ef1f72297a02dc11701f642dc1918d4100360a3402d82a7072a1814193439589f6448c4ee428d8646045c85b84fb136e2db202dc1171f0a42dc1ca804312b60a3402d439581f6006c08b84fb064642dc11981fb0f2a2772109c67b101503ee30481cf1c4203ea0fec1fd0005036606c8b4c81f7045c0e78f85216e13ec183801b0c12150449e826901f60e5402184ad04263d0c30b85ed133e0b921d2c44306c60e9224ac495227d073e27d81171a82006c0e7835106b2154c2ed83230b32152c3028b6b128218bc19184fb0036045c1ac8d4106a2154c2a5860517460c8418489dd004605ac72c45998646045c1a884fb0b322dac59e8b6d0d6a02fc01183191e91166618685988d6b2dac59e8233015e) (ReplayFast.packedGroup 6 0x68456c89dd1dc2453c232833d02ae24a467187d114890fbe684814b17b1055e0ab86d902a500360288603203a141c082830b05da00347bb8309004d0fa67758e7b169a3b5a1f0c42b05d6230c3608eeb1cf6183c61243cf91b22b7400b8b67138e133c4de43318856054c26388d8801b041418585070c060bb40b6830903563ec462a901d0412001415c800d1e721e244ee80af0ac2177c197846520020b64111822904ed0cbe70e814685db074c72c812702d600445a74277885607e40a1803185d6230c3608e431cf6309432a803083f3192446c4147885645cc08f8131196e230c46c8e431c0e351c0a38c2483171a940e9410598aa407408281fb044e0c847bb87e9004d041680e87e104921f5428040cd95ba219a02bc6170c3a2a5a028c057000a141c02881050f2a0aa40668309061618f2066c8e509560c8456c8f770c7a09442d2878f032a07cc7048ed91e063cbc176850e81970aa488e863e80a3015c00286230a0e2dcc54f85e706f21da438e871b0ef2014422184bb073a1ce457d88ef07d20fbc4a4405186f201445354057800a12dc0e182090a0e0ae402b830b01960aa41348ba3032e065409e82491dc207e433d8b6903e612ac472845f08c23b647048f031dda0f3c7a58fbd201609dc7e68cb1224e3c8c61486d10199032e0e187950a0e07cc29d84ab11ca3cb202bc1c304120cbc154826902ba015c184831b083e2a440f984ab11ca3c5c7238f23031615cc065418b93b222340d2891081970e04198405784d2169c0b6832115b23ddc0db82bd01d61ee48558f2903e612ac4728f171db238247818eed1e4632c402b83e10316032a197c1c31522168c17c830d0bce141c26f871d0ef207cc1978aff129623cc58b84890edd168e3ca81c31522168c28384df152220122d1c50709be0bf2280c0bf017a009e2d181d10766009c28089dc8fe3030c0d18edf03a112de00281058fe21e5428383ed02090cbe25b8faa801b41e40e883b3065e009c00a8185001920164028b6b101609248008464900b1774770900105fa11923f8c5070fe11fa63ea87e904911fc625588148fd33b845b547e1a1ee3d223eec09101dd1f6e0d990e88faf239c1d380c303f6092440588bc874f0e9c19446a58bba22f48ab40d1985e3a046e58e0b1de2034435247cf829a20923ddc4ab0f1d131e0af841515b610445b389bc883b3d7c26343a9815e0ea420e86688f6704c43f287b301850a861508319044e00f44ee47b589423ec2220c321174611023d9c30920551b560f486d50046047432f4789a03a17745b587508eeb3a4416b47518c0617742f08cbc8e9b185c28647418e5a2b521f3c34707ce1962386c70d14611cfe2bb824a8e1b0d24198469d86921a72286c56b0a191b9e30b88fa856f0d2415b46cf8c3a0fe22c4c617225d0ade1b885fb0f961bec39882b70c61034e069858910611a763368a6a8cd719ac2934691899e0c0a347c6170afa3702336c4910bea0dc42678b7a8cd742fc2c046678a0e0d1c347463d883e164c88089308b27107c0618ee70cd10bf619e8330820b179c0828ac90bce1d4c38382fd155e2a2449b8e191555142e2f387510e4a1ac452e41e5866207942f387510e4a0cc428586b0820b041457b450b8a161e24510446b94d6438c51f43ed937e4074333410595ca2aec207810487d32b9c58a43b194d6010452e8f2707d10cc62f38ce314b907961a38aba800b0cc41d88507001e007c1f681e50166029c03d807f0c12001429543ed8762003c00f850703d20fb40308df508d620642c986238c0a02522c9c3b10f9e15cc2f385658162020419482ae88d70fb41d88507001e007c0f480611bea1f3c2b980b10102007403f85e71ba604c415786051cf20c34770855f0d210abe40f880d0f661fa40d887f0800b01846fa82af00090fb61d8846b0aca15ac2b987d70fba1f6c1548cef0fc2126c1f6446b8b260ec4283800f003e07a423580608b270ec42f38dd30b261e5440f8487104220d43dd81b11089164e6e9881f0f2a124c277884487630ec42b9852b076215cc19885070f2a269449487990746206a1d8c48b0761158e30b889310a606c444c43318a0e0cc42b988850ac6269449482691035158e1988573133221ec37787610e361c322acc49314990b8e4b482e3113114ae43d82e31299131e0fd823288830c2450e440d875a3e3433e8b6900263f9a1d8c7950761012e02581e887db17b426783eb92161dd2198c48b06610fa62c1840c8663124c3ca82ce85bf03b40618421055d0b3e52683e914250ade2bb81c4853725bc171889e850f228c171897284d725c444a41e7803e003c0f3424d8d0e3c5c8af8ebe846b44ec8a180c28357008c15981f90ced00ae188830f0e9a00ac2eb85908013122c11a85f30dce0a1c00489290c161d6448681c30499002611a85f30a0e0024753881b05c90026373826b001206ac2c785d70f7215641d4833084d708d42f9826b22520a6c1724287846a0a1c02085651d4e3c82143c2350be60a1c30587590dce24a448683eb075a0cf47c6892f0cf90a1e11a82870be61b9c0df863d05ca17cc2f385730c1626544c88997059e1d6214dc57313490a1e1358a130c3a28cc4d285730a1908d624582870536131c11a428784d60a1c4fc8565141a43ba143c6e7111627fa135c28707da))) (q (q (ReplayFast.packedGroup 6 0x1dd20d8c1b1036d06ee7068215176d06de58d8211179106c610b820d04362f720bdc5e70a0e340c0b0801702f6075c4c9417b8ffe260a0b0d0d910f5055e3a881ac825f0d6c717816111a2046a081cfcb1a462d9a06cc1850659031e62a800d025d028e18c855b0eba00f2028c1e31a0638bc0d281bb19ee33b406c8cea805b08048868b04801b00140068809203a003405a80b30162029c010801d001e082428382b91f623dac7af847b00a2128408e87d306c237bc08185a11cf202cc05a85a10a0e01ec000800f00420d8400f807d03d200b402080a30f5e0e0a051cb97018e339466780a3172d040e053800f1ebe02cc00e807f10320efc0f94051801a02cc80e80b500a2168473c880d0a0e0034007801f03d24074028884918ea029c058801d0bce04740db87c102060a5c0ab857b0e91055e3d18841104618e43df4103801a029c05881b7003a003c08e80b3203a02d402885a11cf2141c4248f5f0bce0c8411982cb18f60f3a028c051061a2042028c00d203a02d4059808100fe2eba006c00d00a200140ab81b1000a0034028817b022240742e9815705520a3428388e7020607943ad822f03f638fc06184210b8a088c11488a51346052c5b3422f8492202c2a8813083cb164c211866907be3da20bdc00d00a200140ab817b03630aa41468795061240744d182a90a0e18f45108347076105ee020901d114a05ec51884970f5d05ee80e82a9064206840208a11124a1e5453588a5051a141c0818a3f14ba0dc4246817b09a6160c149868482af0aa4146815706121fc40da837482071f5c081415785520a3447381a30fe2170c0fd84230492202c01e8115026212f412d40b782b628fa028c0510f2a00142f3850709be02dc85e87530e6609ca05bc051000a1e5405b85d30222141c26f869705fa11942ec85dd0bc22dac65e40b780a200143ca80b70d2e0014518847f02ad066e4528187124902de0288795000a141c26f85e70d2e07940e18a3f14d624940d88a1080a300347d884a10f2a00142f3850700a217540c18fcb04ea1adc30b90630afa17d436f872d1b221c8c05b40519f62128423d87950a0e066c74a8e99015201420cdcfb1094211ec3ca8507045e0b9c1f6819b01510b9e30181ab18aa1e5415082e6845f180c0d58c550f2a0a843ca8fb109421b9c09086030356179c283828d05ce0fb411786df0e5e0d541758f390cf61f821aac9cb139a241c4e442eb8a0e0d6c0ea90eb1a210b9e146860303560ea43d987e50022030c0f4841c84e701045338a6b14221f244d140b78d620b9c56a4051808228bc515846d132900360068005016e014480e85070cc62a7c386422f9ede2d44279866683e72cec40b41578a0e137c1a4854e828f40c41ec40cd98aa0c8415082270566413a028c00d15da129c71080050242174c0288cf9019a1e54525869d14b9033646b8ac3034a24e205bc00d15da001425385d3024238845978aed1c42141c0664059875a134425f85d90bc2045405b82d680a300345768e21094e048400285d300a2141c02c8aa907b9016626880590636065c09e4051801a001457684a71c4204842e98050819b137c0548a3080a31e540f98d48801b141c0288603001a0334185827306aa0034028901d019a0c3474c830b0c0606ac62a8209000a141c15c8385028e20cc8188229045e13c43a8915702ae061401f415788ca0cf40ab822d845a014e175814900a50bae665813f19f508b621582eb11861afc7758e7b195e351c721901f1bed051e185816d203a141c642830d0c063ec462a8209000a179c15c814707aa08b41ff8277079e06141bd43ff826240047cc84c687ab141c80e830d061610ac642859d0612180c27883d5196a0614077837b07720ffa278c0191f3204c21c2c31b01990d56066830b00a20034301850706aa09ce22185b11cb106265c6859d01a22a8c1c2818909b605045ec8bff04e62dda26dc2eb0d7a3e0a1c2cdfd1bf20e145da4355801a01441aa80cc898f00641e743558a0e40747d8860303560c2c0b6835507be1414186830918aa006474a802907aa11740808a4702390f562f383ce8053180c80e903104520f6402182b500510f3e65b850e86ab0f7c18583091eee3bf415e83bb07aa131c1aa84570072154c08740cd801a0144301901d0f2e01440068507096e040c028901d0a0e003425b86030356094c62a8209000a0ae40668321044e08b4118904f0a4a1a1c018c031079e053c6028be917e242bc5da43cf9c4a386c6ee90af1c3d00c62158030819b407421586030356094c7d88c550412001415c8f7704e20edc1be8073079e05fc0cb81950492088c114822701990f3e30181ab04a63ddc1db827100e64074215837d1f62315410480050a0e0ae43f0816d0f3e088c11484c702320336198811f079e03341f04331971a10ac2ce833101a20f840af8adb0c862ffa263ce911f32006225bc603035631541ef8505096e1f540e982490eda46ca25bcc55203a12dc19087fb044e413c3f087510a4a342c05f84db0cd112de56c8f771dfa0eec25b80ab0cd112de15e87ea801b1e540288603035631547d8901d001a0a843c481c3152612dc184830b0636277427884c72002455c11486870bce141c0a186eb0a1f158c45344c780a24074232833d12521f1225bc1c3152606ac23d85e70642) (ReplayFast.packedGroup 6 0xa411982c70bc6024622c8027996e2272001c0910d3e08247d88c550c06182415c8aed0f1204146aa830906160c6c001856105da009c0b680af065e119480082770452455a048c0050d3e08247d8847b18aa180c30482b903562bb415081c3018a044401c80cf019a2e8c17c83092002051c07785f70d06031c5a180910dd63dd2077c94515362bd457188ed034a0b42063c683018e050c26d90e311b5033e7bb8efd20e5031657681c318aa180c0d582a10f12076c34f80050322154c06780c506163ce418d816d021e0b2c11990311e9a05dc48d890f1286105434540cf83b62bb43c481910aa6070c62a860303560a84002869f1f6211ec06282f9061605b40878129059608cc8188f4d07ae0e74063894515ea2b8c47681a501dd031e30f85f70d063eac3bc877b0efe1b1c381871b018e1cec38e89b504ba15bc53182f4818b076c57687890322154c232869f000a070c62a860303560a842a2861f04123ec423d80cd03720b5c0d08ad91eee3bf4024867b02521dcc1eb80c5073a290c0678ae301df131486e40cf8bee1a0c1f484e30e2e1c4c3818f3d0c52031c3e885a90dd6058c57040c78b8e11d2016c59d06f23bca006c1a30b7d0016016800d000a25d43ca89a314d6075c30b89a30ae6142a02fcb65075a17742eb81ad0ab901660778afc805b00b402c805f0c06184c25087ed0162007409880b30102007c00680c702f608041c584ba80bf3ec425280590a0e003401681e7014e003c7f780b5016602c400f86030fa6031c10083950fc206c4425831d00bd0166016800d0f8d00b6301802d0c22031c07a80cf0c2612840068507020206bc006850703c601641ad81c90f32048423d834900c61994370839707360d9c20081d306e209d20e9cd01102e085c4198d1a8393141c0b085db0a25016600684231026016449f85b92202162c2c98291036106be23d8ce9112e28ac4ca8e730ae6018c1b885fb07561c9c2bb86e5102643ac1cb41738c2e05ca07ac00d005a033c3018613094211ec283896711ee0d2407a85730c5e016410c40f592ce21a408984550df61c946ae896e819f031c06780f502f7141c0068101001a180c309847b087205ec1a48507089e1bec39281ae82f70d2422786fb0dea1c9437f878102f61444279899c82f719fc7d9899c81eb141c0068603005a184c25080c7019e11ec51280f50203180c18a8313061a09a4278806a81eb26545158a331ce6355c7d940cf8c0600b430984a108f600340bd8439019e0d2422786fb0e4a03d40808e7112dd033e016800d019e05ea0dbc6ff1f65033e3018613094211ec1a481810df61bd439286ff12de13cc288867f1f66033a0bdc6030c261284006896682e7356c2e887c4820304040eb8967056e25ba080c995056e267207ac959056e254a067c96903ae265a03ac6771f86072416b80bd0261014e301802304020ad2016cfb1018e00b4029800d03a6017c252406b8c0605ca02fcc550b7239e474c85bd054a3ec44199125001a141c0f1847b0c06017c0808075019e32dc22c831901ea01aa067c7d50d0e024610a8e1480eb31544198e790c06003428382b902f60e5403a854b063203d203ac8d9012238545ec8e5d1cf63a046bf8201019e09e41f2802300ea05bc6f0417b8c0613c43ea80bf11b20df411741018a0e206c0db405f854a3154419800d0c0621a402f8395196e040408e8319002644c202fc00d18aa21a47d888330a0e078c0bd85b91cf216f41568603022a13c43ea80bf06fa062c1b5805f00720e3c0a78b10842b053c5ec418b87be062a0bdcc550b7239e42de8fb1106611ec2838d031c5e05840d28215196e0614195803907b6276c0bd814d077108560b085071a0638bc0d28e790c0613c43ea80bf06fa1a1c6b68bc483a7180c56c8f77063a2cfc0b9c0f505ad014e0168fb1042a031c252800d1f620c84186829303d62e8c28381e30c0613c41ca81d302da014c0d881cb08b232dc46c816104b5014e28381e300a605cc140429380de45bc88141738a0e078c0b98101023a01140a18b6112410a0646c884f10da21c40ad8de082e732dc0b9405382c21a1c0299033028509ce29e8c5484b739ac10e8bd8836f141c6818e2f02c206940db405f8a0e078c02f817281070d6c0418e61050232220fcc1210206000421982611a1d073667f821d16fd06de2f385071a063f5433c40dda0a609c406e801503170eec33441598eda074a077c20d0ecd022e10b821b170900b60638c550c0600b415285b90eba1d4404580a281231d545ec405f82ee0fbc47f8905099223f2016c0c718aa08547d884a50c0600345d1832106121fc4057802d0ea2062c6aa805f02b22bcc2db80ef206620ac232405f818e09a410a8ba30c063ec4252802d031605b419087511aaa0c243f885a70a8a003428381e30572076c2c5841f01de02442a9805f00d603f40288161036e05ca028c1e3039a05240a7805116fd07360f181cd1c22383c5db87711c190736028814b0d0e2f120b9c50703c623640b0884f1c2a34240b98de0805b031c1348c5502ba08541908fb1094a003428381e30c06341401682c70596072c00981cd0a96116422b8deb00da32dc2db81f902c208be73d8bd9071239d210ac00d04232b6418d81f28397072c01641f38c06079410081b983721f820f2c0230566)) (q (ReplayFast.packedGroup 6 0x1042b48fff09ad01960ab84fb00ca3d0a0a3c17f1349033e0ab809f00ae000c02f84a30bca126c258860b0eb22a4c38e849b02fa1a1c0a3815307022ca478b405f8006015c04f815700be04a400d826720d612ac08e866e80bf055c24d80570962027c54982e5019e3fcc0ab801b1f7e0dec00184fb00bd033e0ab809f152612c424d82e5019e054e0bf852a819f015c1a9809f0006055c24d84fb1652045c02fc0d11e8612ac126829a80af001404f81570936000c258853f00ae128c5af80cf00be0d6c0bc8f0e80bf128c0c582e5063e206c26883ad00be17642f0836904dd033e5208f2c80af055c24d84b10c161d8438d87571e7a1d64384809f000a078c02b85e50006018430f80cf0886134440d871c819f054c34184e116fa10042a6409f80ae000c0c2853520ea0aa43fc870507ee027c0bb85a52202032e0fd90f0813f19040ef82a90e0a3f9c067853522661fe483a809f02b2032c27d8b22830b015c0ab800309620614251849b0552062e002861f0c161d8438d82e514ae04843ec873b1a42098c12c82651a0e345c7478000830b061400187ba830b055c258805709360014154860b0eb21c240a9868307d5054e4a28a9b1c322b8a02bc05702ae0a1c02b81570006054c24d85f10c161d843dd8a2f08e629a20a9c05702ae0614001849b0be2182c3b0871b02a61ad43ac86f70956287c0178435031605240d3418b91e211cc46a4185893617c430587610e361d5c37f8f3d0ebe1cc40028b0916021a548168fb71f660dc435a828916060be45708ab503da00f40324157830a055a067c129019d06163ca81850006001452a8a6b099e268c52e8189008213ec0c58ec7146205ec3368a21067a10320c5c443031506262fb8188831729741b889a3124a29ac59484d11442048c0bd8089164d062682e883d205906163ca8003147e10fc2428a6b124a200c40382b91422056c5e9843d08d607dc13f841708120bfc0d290410d860ba20bfc569008105ee2428575081e16220bbc4fb0f35027e7a28555013e442a067c53505521fe4065870521fe0fdc067882d01ce0b3411c416395d6089457482a90c8214d43fc84fb0e0a077489a879a82b30d4c123411b895600ba07bc56f134501961a584d100ca0be410940578236015c0ac409582e2010202bc5a7000603dc2f88a451332122c7dc83710ade1d7c398858100822ca4172805709462d5a02bc5a702c6025402b84b102df122c17241638bca1e540b1871d0c2e186c56f41638eb212c47d240f7800a23ac2f8848b01ee0b920acc11b02af000c52540958c0a033c04a41479e861a1c7c4412986a60d9208dc7950236105400181290ade268c4ce89a50936043a094c14707ea04a452f4147882a2974535857d0bea133c7c54129893610542f78fb905ca1d7c3b0864b0e3616bc2da84e50aee0a5c0d08321061204a20a1c4fb071904a674c8a9302e21b7434d801a805f00bc32b898d18fd046e3ca8003000a3de420a84850c3e046c2b78b53099e13bc585411b93c20ff44ef41198ade3584865410f899e03d2082c2431d99023e04790f30a3903d627086ab183d03be2be8f8a81bb185c30d8ae281a3070449e40cf888613ec2a58445046e154a063cfcb0ade060a062c31909fe1f82001c003018a407419281e2818b031c62a8003018a078c28d85171f62129430180cd1f8632f43a886a908c9033619084ff130a1f82063c211018b3154001869f04462bb430181ab0ea207a47de906681470ebc0e8402782ee083408d4015804e0052048c1bb041a086c5dc408ba16e2772039c25b0436085c5ff4051829e2e3a001c795000500560a889008007000c00a805080a7022c0e640518c060c9480e8fb1000a0844252805106160c64278829312da06c404881ca80a33ec430184a5064a407462a80050642449415682a50b7a01ac27887d5017e062c1db845b143228dc343839f0081009e5a3891c802b180c0018325203a3ec410884a5007e2e8c00a844309a20bb200ac003203a084401f8ba31f62180c2528325000a00542ee875108b2006449e801300da009a00ac003203a084401f8ba306420c243f880af1f62180c2528545064a315400282b91aaa072c028839505b2157c2ad8053056616dc28480150766162c3ee40518b4e04c48008011004a1194036835f0362107c0288874807f315430185b90eba055c05140038f2a000c01f827280b70d3c1ab8552807f3ec4252805b1f62315428a80318c060d6422b8351087500a62f48a28800f03743f540038d3e000c1048fb10c060ae40d58aed0052001c185831b063213c43e786090d0e00c40c28039053a00fc1bd8276806318240189031045900c665b88d907c1001e001869f00522bb462a8603000e1f540a682491dc2209411381591745001e7d88c5500061a7c014842b0c0606ac1298005041211ec30482b9000e04440c28039100232d414e803f01de0dec1dc868300e60c84113803080e71674304831f229e062406885870f4d001e30181ab04a61a7c1048c550c12001415c80730642089c11880df21ee1f840b7817f00621a0c003894480e7180c0d582530d3e082462a860905723ddc18f827103720edc1be822900e6031416b833302320cc2062c19709e100a6576860303561a7c7d88c55000a12dc1ef830906160c6c18c850509e2) (ReplayFast.packedGroup 6 0x1941388001063e106c254806f00763484098826104ce341a01ec1210ba6108c334841b095201bc1bb8d451a720e245c8402d80be29ac30b819b146100560018015005a012402782ad00a61d6c18c80150032025c001805b007a24fc72c85bd022a09ec124403d934603c41568053017e0df403584ed0b7616f4899827b041e0ecc01e82491016099c63984d5022a08dc08e8549168e2522035c877120626244c08371011203da02dc003012e0a9416f84ec80a7108c1a983db20923ff46a1404f851a0c841848375018610842764049805a025c00c801500920c642a088dd12ea1ae46004049864213fc2a08321041e09ec1338f48805b0c7c18d8097002a006400181b3005a06d4037803f0eb625d44d18049033e40041248d0520b62a2c5b38b61029a086c10e86e91cd5012600181b50366012421084e7018611845c1828e8093000c00a803f0eb606d404b806f003217142e183391e8a06d40d989a30092099c28d8e91027a1192024c05316ce01cc0d8814b0dd2059c484403f836a108c1a983db02a63ff4329402d8006005400c809712ea06d44d18a67053201bc2a0831f005a300427d80d1060d00663ca80030f6a048400a832518aa180c04b8019007e013c02480cd04ce1a8c28b901300b60be4184830b1f8605ac09882b3168e32dc4ee885f10c221444328b19195501263da832500d61ed4192828d064201d40d88049221a004c04c40758c0620ac0368521002204c41ca404f807e000c3da8121002a0c9404b804f019a099c351830b026232dc434404f8032000c3da8015064a025c027806b89fe0c640e787e1216e38a2027c019012e0054192897f007e000c3da812106420be418484ed080245bc6f6804f00d607ac0fc8aef03061754178827480d713ec0458116809f25744af82f112b100fe00c80031f6211ec62a8015064a1ed43018097034206cc71d827109ce0c7c01f80491f7e099c28b851b00b60dec748806706361784159806b0fc212f449e8a9d018204e402781831f96175413a82990afa365c772846f1de1013e0908b330d12287c14c88e8809304840d880531a0a060c7e580c70baa09d408182990c2e15f45a08748807f3ec4273827118aa38ec0d987b5024211ec19286030b1a25fc0248fbf04ce145c28d805b06f63a4418d82b3007e01ac3f0893d0522341402781830baa09d4347857d13ae104409d886e809f013c000825711d101261388fb11c7611ec192860306361f840f981e51a0a2a74060837d007e020c0fc81830baa09d42be83711ced00660018015064a025c02480190881016e1338074803313fc62a8603063203141418e2b003201aa027c5ab130e3462024cfb10c06139c18d804903ca07840278fc507b501267d884e703663154301831b00921f840f981e507b6341454e80c106ae016c28a817108921faa041ce3b0242180c18d87e11a0a012421981f919f9012602490530a4200447488394807f04844a98fcb12ba25644a78371087234dc68e85ad0731005604b8005002a29540808272802b025c0a3800502ae295400187b518aa180c0f180050fb204840ac801506d6000441d803f0c9e0a3201fc03f106613c465b403f852613c40b140158006056400a803f05190056001815d0f6a0014090815906b6315404182a509f216e4419875d01be028c0b680148107000c3da80050fb204840ac899b0c06078c19083090fe21a64041816b02620e540b1806d01b6004c219893d1e7204bc67e4163996e014c43a408383c6008c0088a9d1e7201b404c81b103f2020a0accfb10366139c63b831b0b861f8414881f282af025c0a3800514aa000c8108603084606cc63b831b0b861f840f28a9c82a7108c19c83c8828f001429e8c5514a904a61bb837b066e12ea067d03f183d032e21088e0812f000c04b82a9051a033c29a8705084210a406580c2819f025c80e80ce820b0474800802300a90196032888c819f001452a409780061e5404b869f019e12a420d81210ba604142a284fb165234e4566812913760ea41c6830115820e7422886f50e0e051c2b78163150212d20a3c8df096a274a094c121083612a42e98105165234e45668b2f083602a2082c3790b3a352a067c097019e1a7c4dd809f2125033e00180970d3e1e54067875b1346299c5358a5d124a28841b8841101121a3c5968671164d03de640814f16e1033e34f879506a6027c06790b106f2167412991131691033e34f879506a60f7c858869706f6027c32983790b3a094c06789e7161e2a8458983710209033e3f28ffd07b610046e0409f86a642c43ca84fb022e277402a81df017a400437940978006027c04b8795000a227452b8a29091a185c3ec80a8813f137c1f682e71d29025e00180050f6a2952032c8cd0242174c04b831710c5017e07b8a6680af182c3af864b05a501565b5897b13b9000e0ab80570f2a17c4522848b0c161d7c3988003008240b4526400382ae015c24580030f2a00145218a450be2182c02f87590eae1bdc37f8a270db6354485d833d0d0e015450b405f800a290c2f8860b0eae1bfc4cc8a4d1f6628d40948a170aea156202bc79502ae126c258860b0ec2017c02b8065013e26942ba8a22813f1c6c26784730d6a2852032c493059d015e067805702ae027c24d84b10c161d5c79e87590bca019474c871d028e)))) (q (q (q (ReplayFast.packedGroup 6 0x3fec1b68539047617642528f5f0eee064206fc003114a0d7400482a9113a14d485a8705084e3d7c06240dd8006108c06e88a506ba0024154870511390376211800301ba22742998c770b09037643d8891113e17f406e82a910d20dc43f140dd90f615cc2e185c50aee14e40b083aa819b14cc065c6110c2a175c89a84a4818f180423f82b6818b000c11d835c8183000c44840b9a01e227205accd31ca9013e27b8583009d02ce59b90cd0979013e2b482430562013a058c5c50456147a054c5e70ad61d4a032c307075a0192053c33f131610c2051c02522e6197c1d9409fa1fe039c11d40998006418204bc4cf18ba135a046c02121e60dec338802502662caa045c48308fa226a014c5e700510216009808c81070b0434040818562258203fc4d5008101f62be85f91e7a1cac64e82bf15a901ae2b790ca809f0bec1254031891a43b2006c08100623cc402783b9076602bc05f800c809f00c42e28031009e16fc40784b280a305d45e3404f80d641ac4c28a6500a2013c01880810b7e0fec407851d209608ac18f84f9055204540b4811d00f732dc43482490dae0b1445487bd115e103c5ba406b8062147c40785be80a3378c72c84b2809f2554018c07b07e601f427d8661060e20a4018842919ce34342218e590ed6065403f84eb094201aa018c07d0cc20c1c1f9882909f6020467384431cb2013c0e083d30a8e00c4255404f800601f433083f309f60c1c4148ce70886396403f842d01da039c7e3804f21a201ec59b860710b6014430a845d0105014672c8b37010a117465b8c0100a221ca042ce59088602141e94087982e11a45d04085804605aa041c085180232dc435407f8bc6071c085876280fb3f5c84e833a80f741447f483fb0c6d01d6599813b010d01ce001800880d7000c303406586861a8434d405b9a0a07f449e405583322042029c06f01ce18b2028c4cf10f1013e0568bf880930fc48b18fa680430df41bd80af0741007e06c837a803b322c318401ba1a628b2007c01b06a6148a002c5f11f49000e00180a7001e00147f780b5016202cc3e1801f0fa609243e381e1063206c2002c79500060074007811d000600146a080b5016616943fc8c7d0092178434f807d010213040288003016a01242f080208093000c00e800f0f2a047402485d9000600146a080b5016616943fc8c7d0d3e01f404084c1009e014676382ae809f000c05a80490bb2008615c8209000a1a7c028800f014e3d7c6a080b30b4a1fe45f68465085e13b418d8005000602d46a080b30b4a00847b580a701621f4c34f801d1e92013c5688847156e189c406404f8a36089c0274051801e029c7af80b3016a02c43e9808100f601f425588e50076130c3ce87b08093000c05980a7016a02c43e982d705f2007433b80051a8216943fc8c7d00423dac34f804900a23b1c2b24051801e029c7af80b3016a02c43e98bed085e13a4276831d009e088c28c8466809f01ec03f85950f522d843ef4049801e029c7af80b3016a02c43e984ab11ca00ec3d487ad0f4a3bfc3d04005800a1fdc00140478afa10e41b885fb0f962dec05d86fb0dea136420c86e30e623cf437f8397025a327477b8476807f0524028403d868a42b200ac4cf0311001e5af82e480071e5401e8015000e000c03082671e8614ac023803e807b0054003803c807f17b430b82e50aea09aa01ecf430536122c3778757036e0b8a001c005002a001c40e803d0006182401f84a9203500fe01f837500a61102023c47b0816125201ec007002a14ac143856f0f9a3d0a003c003002a00f4154828d000e165402385350e0a228421480ca808f165480981d5000a295c30f85ed0f26016c0028793008d001e001803d05520a3400a8609000a108c3828a57074618f406083090fae001c190403d8006005401e859500aa012403281df03ba09f430485e50952106c094836301f61d640278e99064d013e304841b095216540ee84fb13ba02b47fa842f02ca013a02ac003002a00f402480650b2a12c402a8e9906462704840405583be077413e84fb086e0f445b589dd00aa0a9c28480ad01fa43c428d86f280cb165480981d5000a295c4df85ed00b7016c51481210fb2000405c84991075016e83586d48093005401e8a930092013e304841b09620dcc1724049802a00f42ca8a93009207740ef828b0962013c4e0816e809f13ec2808b6d020a1192024c00514ae03744df804789261794002883f091e20bc42e403d80060054304803d008e01243ed83a70f3e050c2ce804f06420c243398340809f1e7c0da831b018607ec2ab88270529012600a803d008e00bc0e1847b096203ec1e8875f073a1cc40248a6914b640b40204049896211ec07d87590e6a101407d875f0e621d6439a80410a0640b46374047800a005452b861714a6266c2b7804714521f643f780a8808f001400a8a5314ae00f43c781c308f61bbc3af87310b32293a01ec03d002a2a4c2268481096203ec1728759018e1bdc635403d807a000c0248047145d0126001803d1526005430484b1008e106c2f2860b0eb21c742b78994808f0d4c04f83df1f2e194c1959039088100f600a800514a600144cd8a570ade1f3200ac795002900b60728dd08033024c00880470861005600c8003002a43a404b80190006005401681210ba6268c0d981b5007a) (ReplayFast.packedGroup 6 0x26001800920c100666a9800313fd005e00c80070006005c30886150bae11ec0238061007a00fc20380430a3900fe0018019002e001c30a86110bae011c030803d007e0f140af811f0a3900fe30a86110bae011c047851d023e00fc02840618c22175c007861500060e1c769851d201e1714058811f210e0aa418f8a650632099c099807a808f003c00190d10a3a04d408f9097196e3ddc17740178032001c007800301d2005c154809f0b89005e003801900c2003c001842b093a00f400b807500ca01dc6a28047009a3f7c0a780ab1ebe308a03bc14b0292308c32d8e4080eb003c330807700ea40c4255839280eb01947858cad07863c7a032c00f0955005e007842b000e018400b903100861984032807500ef0cd4255807880cb1984818800f0856001c8058777015e331403b404380863d7c0718065023e020c6b7813b19ed020e09f8149198d01966e1813f1c81005e007842b000e01840af8111002e047c0648046802f003c21580070cc21b2c19a8cb5002d018600189ec808f000c7208d452172402c6e18141028900f620788e28033001c00780cb01d2003c00c8d83014e0044003849d01fa069408d800701fa003c0018121020a12b467c8ad9063e3d8442d4019800e003c00180cd01d20aa485a85c5084e0182003c003001e22bc00c88b9090e17c401e84ab000d0066001800f115e354c45d84cf003222c402388b7082a132c45940478006354c45d800f115e133c4598387053d00660018019008e22a40d49134808f000c30a847b1aa622ec00788af099e00f42079083012e1c5438985770dda3cf402388b50cc2135419e839d078d011e001905d116500f600180471aa600f445d40478032000c45c8047001222d445884fb226a22a42ba887c807b188400c8003001e22bc01e88b1008e22d427d9135115205ec43e4047800615a443e403d800615cc43e4019801e000c01e88b1008e03dc25688b9115622bc24880650552171443e88b90f222d7c77780830aea09944548cb3084e0062041c1bd0bde22ca032c8ab115e12442f488b716be21f42b781bd092617ac1fc88ba808f003c862403d801e431400180091171003e0018001001e00f445c8d530c2a334430888bb08f622ac2ec85d70bd622cc1b8843900ca2dec7c3804709a6136437d86f5116e22b437187310dfe11dc04188b109e6071405d839701a614ba041c4bb0a3a12cc1e6914309a21bf2032c33d06921474458403d800200f40328d530c2a3344308847b0bb2175c2f58095118e233c45f85e9087221fc04c8083067a19844648cab05761c42041c00106e222fc5bd84d30106230204cc8c50bb60b2204ac0650c22175c30a847b19a2354c00088a7113e02d444b8617114614340238f13113900f61de800f000200f44468d530c2a3344308888f08f622042ec85d70bd6222485d8371068a1bec5bd872509a619644418887010712cc25d40619ebe08ea01ec0610c2e15d400080650c2a334423d803d112d01960078001114901860078001114a00046a988a6801f000c00480990c12000407b85e510a61e3444885f3001e02d405388a320ea21ec2b788930c3a0ac403080651132056c13687530e5a1b1453982f705e6010411e82bf02e2227c2bb812c80cb0044001827d2286210c3f2878b026a08d404182910c6d0186001889111260ac430e887b016a228c2b785e5114e0bec2e5889900ca1974020400f8002214c0018009013201848098893112a182407b887b011207740ea80031122187404a8f9f001e1ab4020400f90f622542f284fb0cc2003c4654095856218742ba85e505f6335c06b865d0aee08f404a40e980060d7488d800306ba25d2062c44718c9003e1ce80e88003000c0818131001217c424789f513ee00044f7800f003e263c1b88b59018a42cc4f240c591420312000c103000604c44fb848f000203f476587f48263040c000812f800627f2081c2e1000204ac52e8003091a0dc408a801f025e040c0a58db9080e306a097c00314ba0dc408a801f22ca36e2081c10314b9045625485d30242023469c40fd81fa0b8449240fd8006244a000c00301fa244c0018d5319a2048407e8105022a00044fb89ff13f60dc42be8d3d1916353a08ac00319a203f4082812113ee25841b880631a7a00845ca410b8006263a000c12100060aa411d85852062008400089a7135226b41a283711a5a196c8bb4105822627ba000c2a90b0a00040448a7102070dc469e41018dea3cf437d87310afa18ac15f853081fb334430a847b1aa604ac07e8a331456245c1b88101144a134c41b815b140504060018129016636e207ec12b19a204846a9800301fa0dc413a891f14be377c2698a390166333207ec4390256334430a847b0c2217ac2eb85d91aa611dc38086c70dee1fd449380fd123206046f88ed1067a14743ec40fd897a05543a5891481f727fc26989f081ef000c1ae88a481e3000c4f240df8c16000c2f9889081bb01147be40bd914602d6001889101ba037c066889f113a02f414b82a50552081443d816103c621a473987e303de1ca405a86a70b7a2c3410f40bd81be037400180bd0a7208ec07280e70b8902f606e80df019a227444f84f3000622442fe886903de02f43dc85770a5a1cb439085cc817b000c078820507e202f409b40f180de03340f181b081cb)) (q (ReplayFast.packedGroup 6 0xe446f4400d805e010c0388401007e003445184150806226a038c8a7007e00344518071113a01ec44d8073113d01c60178869007e003445188a7113e0f0403890fd22da0cf416a402f913e229c00688a3005e226c041c41500e71214087402f80e600fc00688a3114e1284017889d113e020c2ec845f067a1c3a041c0731d0600fa03fc56b0afa241c85f85ae805f00fc03984a1001a228c453878d00f600bc208889480e700fc453800d11462294039889d000a122c1a9889f0afa093c03f8079008100fe44f803f112a003445184110ada2c6434788a6807f229c00688a3007e227444b847f0e9900fe44b847f08722c6444f803f00ff003445188a7113243f40678fb2807f00340a1889f114e003445185f70c2e010401f858109ee1cb43a7800305762242007c869023221ea006c0b5001a229c44a807f001e020c44f40899da23cfc32c400f801e14cc862407f801a225c44a8b19114e185c4528073113a003c44d8345081e214c1e5887a801b02d444a88a7001a226c007889d00e6227c45285f509e61964250871f0e560dc43da836d0a5e22440f78868801b229c24283bd01122274207808b114a14cc04b8193113e15dc17c8583001a01fa045c6170bca182404580990e29022e84184c91132229404a85e50116027c02086ef0eb202d42b38894813f110c04a86170bca027a045c8a500e62274007808a813f227c7dc875909a2225404cc30510f50256039849b113a003c44d408b812a225c045862522da226c23987610132037c452409988e61dfc26b8577113e19b442a8349080202e204ac897011618948b6889b1146105407a889e811322541f3889e810719d444e407b8942227c2fb807b18fe110c87e887b0ade03ba03dc5f70b4e22542b680ef074a43f2015c0730056229203cc67d0886197c06e863a8057227c283802b0ad6179c300807911361b3c4494079818e01e2015c8a3017a405c015889480f31e1444b402b805622741a385710da6224a002c8950ada1794002875900ef09b444940658c0212a2005c5430015017e29a85330085003e0078535008614cc007404381d203da01bc0f912c100ae0b0889c800303a40218a55000627f40158a6b0bf2284417d80010a6a0aa438287f9003203f42008577093a26bc355862a8003284402f8a67000627f40158a6b0086295400089a314ba298403a877900821b1c3a580fd028602da000c04314aa000c4d189fd005629ac2fc8a210aea284417d800114ce10441788a5c800315d429a82a90e0a000400c90ff01fa0aac01b80eb034a1d12021c0fd14ba000c4fe802b14d6284417d89a30ae6179c30b85cb047e28fa01bc61716de1702015c065008601dc015848d00822954404800313fa444c01b80fd150628c41e2812b14ba14ec00f8371069a363c0f58636806f000c4fe8a11056200ac8898065008601dc52a804109ea268c2b980791eb22c94552812b1ace053c0a48b9d19762ac41189031006d01e6154832105f21cfc3f9406580ee292c52e8a550056010427a8003134615cc021880913fa14ec1548a1122260ac4032832105f20c44187911f04961b242bb8723204e196420f8a2080cb14ec52e89a30ae60c6c56c825100ca01e42db863680f30ac42fe84f5126215dc1258285057e1d02032cf7701fa268c5108271105a02242078c948057297403b80430056019403c807b06421fcc29d407b855214ea03cc58f0a75019650880771ef2295452580790b1e01945334079949600ac03b8a55101201e45338a4b142201dc7bc806514a901e61548d1f06420c44187841f03a228841ce84cc8057202403c8a670552347c2c780eb005618da03cc04300ee169c29d4077808601dc29a8a6700be297403c81090006268c4fe808302e2166c1e2807b025612341b882070b3e089c01b8115216215fc0ec4083808601dc29a8a6700be297403c80030c8a01ee00189fd078a2ca409583711b020afc18d86f880f3000c4d189fd0082284403ac24300e901de0218a5d0a6a017c00189a314ce27f450880770082444c03a4077800629744fe8b2902560dc403b814b02922efc2038d6a80ef000c02189fd101214d452e812b091a0dc408a8b2901fa0424508807703b6222c1a9857f147e01444c5815b198603fc6af407781fa000c4d18a21024602245028c5e80eb0ac42fe84f70af20354837824a80a3459486684648087001c1708a1100860142032c56b0c7203f2028c00705c20064001812b01fa06943858d75016628fa021c0070006006400783c5025612242558dc88033001c007801911360b84525403f993a20f42c0403d8c22175c0078003055208ec2e2859101ce03942164019801e001c44d800305ba25ac00c823b02562914203802106e236e200cc00f1136001c095861508f629146a98a4d0c2e29244cc8a070ade298400c877b144e1c0c238801f146a0dc43ea8db88033061c48d4017800627ca003c0070006003c4f94007802e00fc00385730215001e0038017003200f401f85e70c2a11ec30b80030086133c848892a808700642678007002e00f401f85e70c2a11ec30b80030086078c028909111f1014600180f91cfd010e00c84cf000e005c01e803f0bce185423d861700060dc434880430476008478d4043a12224b201fc00313e900f600b803c8033005c00c803d825e) (ReplayFast.packedGroup 6 0xdc43f189a4808b014400686151eba3ec402589ff0afa01144fa853712c2014c60f877d0c9601ac4c740539f623d744ff800d0106003c1b8896101f604a400280530166018c043404580a23d747d8804b13fe00340228f5d1f6227fc041800c80970014006802f1f62012a028c00d005e3ec44fd804d800a012e0958371091a02346da91651a7101261f8820503ea2c12012c3710202009201ac61700fa02a2012c47f2021008e30a853900a500360248a2b001a3ec4223400d801a01447d889f7009228ac30985d906de117c0268005023a0f8c095848d0046012c4ce80251afa031401a82611ae20c7c6ca400d80a2012451586130bb20dbc7d889f70c2a14dc4b78053001a0012028c6151eba297c00780511436015c52785330856296c242840f0ada2d6c2c440579f6227dc7ae8a5f00a2286c2b885e7009e003a028c00f1eba297c0248a2b1f6227dc30985d918fe293c2f3899d0ae6013e1108a0a80933ec430985d9005e3d7452f891f13ee113400281210256377c2418cc909a62cdc25e8a38805f00bc0248274805f013c0888615005e0db429b86130bb23d741b8805106de19bc231800f0d0e43cc2428f1680a328cc5178a290106011603f8fdb001d00be027804912ce00bc022404f809e3d746e6404f808a013c017805111ed013e30a836d0a6e013c028c1130009013e491891d06921c3a024c6130bb24392022c6130222176423080451f62244a022cfb1020a001201fc0d91ed500f60078489082600f42e3856d0b9e2d4a01ec489173100e629c803c806725bc2998033064a023c669847b06e2033403084cf0802025c2bb88388067411c4bb402d81e2299a015c47b000e0b8430a8000804b0114212401d892e2a0a007c00f002f000c4f98025148a00ac00b84fb0bae17744b587ab1a06078c0f7853d1ca9005e00b896b001f000c0078a4b003214dc0078a4b0032290c016860d08f6001452284f313e6009452484a506e204ac019801d0d7600fc19e8039013a330c393814b031900fe503802b1b4a0d1c50b8079123628d401dc19d02b6357a019ca4506e2290c2798025149200ac526857d0606294434381c3142d00b60028a4513e60094524800f14963d74526870f06e200b4246812b067a02340288db4805b1d0c51340178056005c10480331a06009401689e90f2a016a016c02b0412005c0198d03022e2b144cc802514920a64522803b04360dc4744802d17c100ee00b820d0065005e0128a45041200ac0f18fbf168a034401d837f0456005c3b3851b164100ee015820903c63efc5a28999004a292414c8a45000640f44f94033804a29244cc8299041200ac01d8e6d006614f400189e88077000c104802506fe291401589f303ea07bc01d8e55005a045c29e403b84120094522802b03e214f42908ac5000623d44f981ef1c960e245e44033933200945248299148a392400bc1ef002d00960078a4b003214e4012402f85ba0012015ca45005629240208999140e035439b872f0b0100ae4cc8041001e292c00189f3004a14e46a98a4d148a013c5034025800627cc0078a4b133225ac52283710fc6290c2998cd3011e0432007c00313e60b8444d400da2ca3bd2005cc7b001a002c0d9873d036a0ca406188110c6a18dc2cb859b0bb212f40348067004a0ed400784e909ba12a4329853b0031003e006800b03660ca463d873d0c6e06d4061859b0c6a176425e8067004a0ed400880690bd6165c0b388110f2a02cc2738783213a106c7af82c3007622dc45c89f900ae22ca005c00d09d613b400790190c62090431b85d906221e2c25d816b024e1f94011800b1e7205c405184a8801f00ac3f2800f09d600bc25487650b9100be3ca84ed005602cc01780ab065204a43f2852901c2039c00784fd0802180402e86470bc60484024844b097232dc01990b70ec606c44344033807e00cc0a88858807f054442f403382a20dc453d8856805f00ac055832909da04a43f2852901c2039c27e84eb08f61e5405986f1024201941ad85e3097232dc349815110b20adc42f402b801e00343db400f89da003463d85bb01da041c3c3888b085d003605f800d09da0fcc194400d817e0ca41fd809a800b0014015889d001a003c43d80bd005e2294300864710d20a6444f8371003a224c30e856f016a1e1444d841507f22d541bf8b4a805f0014449861d017a21ec2b785e50916411406f400f801e11fc44b400f963200bc019802f001a180432380051126187400780bc80674304006402f913e001405e88a51f721d6443d856f00ed0016002889d005700ac0064005800a228c02f802f00860014451802f114a179444a800d113e21ec2ba81250c7e01042bb8255112500be6a9800c800b003400288a51aa600bc44a8005114a104429b8033007e0034186804906220c3c44f88690c022acc1b882451d5245bc346820a807f225400288a50066104444f853710d200347d385770bf604b439787470b660a6443d40338a6e21a444f81ef018100be00288a50a6e00342d3851b0d46000c0798869113e22440f788950822180401f8041005e15e427b80330546226a01fc005114a14dc434889f001a169c28d86a3000622440f78517112a104430080d1005e00cc2158b290ecd00ce2508a6f112d00be449800d0d6610ac0198853113206740ad8bb11bca))) (q (q (ReplayFast.packedGroup 5 0x25944b481bf12ed003600382e10002008c00484dd0a66033427d804700c1002e008800705c20004004800312e61054018856f0e2a1c64363864b12de16bc2bb857d12ee18046a986330a7a258c17c81710102063a004c011001225bc00382e10002003c0088009004612844b3843908f617fc095837108ee1c0437b87f511ed0026006800705c2000400c85370a72003c01184a10012010474a800b145e280c03a89948017001c1708001001e006429c8537001a008c25080090082004c00e874312450026004800705c20004007802309420064306800d0bfa14e429b8003075204841be800b14a628a43ec83710256330c0128aa514ad002e00382e10002003c01184a108f600342fe80190a7213cc0058a0f145e187415884ae8017003400c800705c20004007800900460ea41be84a10c1a000c1b8812b0e86280c48b80351466002c552803b1449002600382e10002003c01184a10032003429c85370012294c5148a7d1431002600382e10002003c250847b001a006429c80170e86002450a4017945e022450f401389ee186401485fd1412294c12f8a28801b001c1708001001e006400684a1145614dc52785390692296c2b5848d1416247c0b98a5f1022002c17c82db147100261a3865921c243ea003c00313ee000c0088961000e004c00780090a7214dc01189fb13ea12843a189ee8013000c0088961000e00042f28009093e14d44c7802d0ade3ee43ac826d13d5004e001891300222584003849d0026000400485ef0a6a182c01687610e3600c2009c49d0006244c0088961000e14e429b89fb13ea15ac20a85e70fce27aa008c00304120b7400b80db1c7601b4351806f2066004c00880ad015607fc0b580271225005e10482dd0006244c00b802f196e2cdc0318b63026604d400880ab012500be00b82dd0086008c0018063005e3ddc01b402f89420f140178b9316f22e2c6459019025203ea01bc06305ba001c0218003078a00fc29989f7006e078c1b8837d17a100fe00782dd00063bf432689fa802f0b7400380430046000c042812108ba005c2508ad91eee44ac0ff803f036201642de837e802f40cc04284a12256011400182dd002e244c0d282030121011600191652066128422e89610256005c47b8963034a1c2c357845312d100c624e8932805f22440828912804718540228539001a00bc7d88023009a2582011c615008a14cc29c8fb1000a0124007802303c60b7407c80308093185402285391f621374024804b099e185402280050c2e14cc0068fb100a20b74489897d131e418c38a405193ea07bc2428ebe809718540228533001a3d747d889ff14ae) (ReplayFast.packedGroup 4 0x137400384cf00790046004800705c200040058a5b001a14dc6a98a690c8e133c09585eb004611ec50f83712106213423c400d801200445298a5b001a0f9c50f400d800e0b8400080130c0200445078a5b000600540208ab3154a04ac1b889a1164a003200ac009000e00441708001124606940098601141e0ac45298a5b09e6179c26e800302560dc43288ab3154a35ac51e8f7715b2015477e82bd1f69004e004800705c200040088a5b14d2133c09585fd004611ec1b884790e061c5c4be892280230044527801314ae020c0044013800e0b840008011149e0024001860114122acc552812b06e22cc448e86390ade266a008c00705c20004008860100062a94559800909ba008c252856b0bce004c48f891509e619ac15880410ca2029448c4013800e04ac004841509ba069431c8a0b06e236cc53f8d6a802315ac2f38009000e105400889270c72284a008c56b0bce013c2b5857d00fa4322007c66b14bd002e00888f70012002c020800f12e600c438c864b0a4e25ba007c00705c20004011800909ba0044007803312d9003e003801105c200044b7800b008223dc0048003003a259c00f812b06e200544a689770c022c945528963001b090c6c7400b802223dc4a6800b12c600344b68011000e00244a6896f0ffa1c541f3870b12fa)) (q (ReplayFast.packedGroup 2 0x2c01c8041001e267400486cd0142282a004c0090e3625f448f400f8012133c003812b05c20004006800b0072010429c802b1ff617ac82e877b0e060dc423c400d8016002426e800705c20004011800d0a6e191c6a985d7019600440238415001e020c0098a1a801f297c007837100822ca478a40138012) (ReplayFast.packedGroup 1 0x5000e0b84000800d001614e4001823b1ff6180401c8021080e0104095800914be269450983710486363c71f801a8013001c1708001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28600 : (runProg 6 (evenMask 217) (s28600,get4 s28600 0) p28600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h36 h43 h46 h52 h64 h76 h94 h96 h100 h107 h111 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s28600 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4300 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u115 115),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z2030,(R Z6837 u52 52),Z2030,Z2030⟩,⟨(R u121 Z3045 121),Z7384,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4774 u76 76) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z5496,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2245 43),Z6939,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3446,(R Z7565 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z421 65),(R Z4915 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1574 u32 32),(R Z5854 u115 115),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2550 121),Z7087,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3718,(R Z7789 u52 52),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z707 7),Z5146,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1819 36),Z6735,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2833,Z7220,Z2833,Z2833⟩,Z3942⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4396 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,(R (R Z5371 u26 26) u90 90),Z997,Z997⟩,⟨Z2064,(R Z6872 u52 52),Z2064,Z2064⟩,⟨(R u62 Z3188 62),Z7438,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4795 u26 26) u76 76) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 Z1213 96),(R Z5584 u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2280,Z7016,Z2280,Z2280⟩,⟨Z3503,Z7606,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4948 u26 26) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6029,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7124,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3776,(R Z7834 u111 111),Z3776,Z3776⟩⟩,⟨⟨Z758,(R (R (R Z5205 u26 26) u86 86) u90 90),Z758,Z758⟩,⟨Z1893,Z6757,Z1893,Z1893⟩,⟨(R Z2874 u115 115),(R Z7263 u52 52),(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R (R Z4032 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4660,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,(R (R Z5396 u26 26) u90 90),Z1028,Z1028⟩,⟨(R u57 Z2100 57),Z6892,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3321,Z7479,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z332 71),(R Z4851 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1347 28),Z5766,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7045,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3585,(R Z7632 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u28 Z554 28),(R Z5039 u78 78),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1717,Z6357,Z1717,Z1717⟩,⟨(R (R Z2717 u100 100) u115 115),(R Z7160 u111 111),(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,Z3825⟩,⟨⟨(R u65 Z840 65),(R Z5264 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z6787,Z1928,Z1928⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7281 u52 52),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,(R Z4112 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4747 u76 76) u78 78),Z141,Z141⟩,⟨Z1088,(R (R Z5412 u26 26) u90 90),Z1088,Z1088⟩,⟨(R (R Z2185 u110 110) u122 122),Z6911,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3378,Z7514,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z364 71),(R Z4882 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1404 28),Z5825,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7065 u111 111),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3653,Z7707,Z3653,Z3653⟩⟩,⟨⟨Z620,(R (R Z5073 u26 26) u90 90),Z620,Z620⟩,⟨(R Z1762 u100 100),Z6713,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2771 u125 125),Z7182,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3863⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5302 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1984 7),Z6811,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z7317 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4252 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4308 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R (R Z5334 u26 26) u90 90) u93 93),Z970,Z970⟩,⟨(R u36 Z2035 36),Z6856,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3071,(R Z7392 u111 111),Z3071,Z3071⟩⟩,⟨⟨Z267,(R (R (R Z4779 u76 76) u86 86) u115 115),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5540 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2249 43),Z6951,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3454,Z7581,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4926 u78 78) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1584 96),Z5861,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2566,(R Z7092 u111 111),Z2566,Z2566⟩,⟨Z3735,(R Z7801 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z716 7),(R Z5185 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1825 36),Z6740,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2843,(R Z7225 u52 52),Z2843,Z2843⟩,(R (R Z3984 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4524,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1006,(R (R Z5376 u26 26) u90 90),Z1006,Z1006⟩,⟨Z2076,(R Z6878 u111 111),Z2076,Z2076⟩,⟨(R Z3232 u64 64),Z7462,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4802 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1226 96),Z5715,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z7025 u52 52),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3517,Z7613,Z3517,Z3517⟩⟩,⟨⟨Z493,(R Z4955 u78 78),Z493,Z493⟩,⟨(R u1 Z1672 1),Z6077,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,(R Z7142 u111 111),Z2633,Z2633⟩,⟨Z3783,(R Z7847 u111 111),Z3783,Z3783⟩⟩,⟨⟨(R Z779 u32 32),(R Z5212 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1900,(R Z6761 u111 111),Z1900,Z1900⟩,⟨Z2881,Z7267,Z2881,Z2881⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1047,(R (R Z5400 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u121 Z2126 121),Z6896,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,Z7490,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z336 7),(R Z4855 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,(R Z5779 u115 115),Z1379,Z1379⟩,⟨Z2404,Z7049,Z2404,Z2404⟩,⟨Z3593,Z7661,Z3593,Z3593⟩⟩,⟨⟨(R u28 Z558 28),(R Z5052 u78 78),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u36 Z1726 36),Z6489,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2735,(R Z7167 u111 111),Z2735,Z2735⟩,Z3829⟩,⟨⟨(R u65 Z849 65),(R (R Z5272 u86 86) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1949 u46 46),Z6793,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2938 57),(R Z7288 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4130⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4752 u26 26) u76 76) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1101 u30 30),(R (R Z5416 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u43 Z2196 43),Z6919,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3386,Z7518,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4889 u76 76) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),Z5833,(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7069,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3666,(R Z7721 u52 52),Z3666,Z3666⟩⟩,⟨⟨Z638,(R (R Z5080 u26 26) u90 90),Z638,Z638⟩,⟨(R u36 Z1766 36),Z6719,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R u62 Z2781 62),Z7194,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3874⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5312 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6815 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7328,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4340,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z975 28),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z2042 36),(R Z6860 u111 111),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7400,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z286,(R (R (R Z4784 u26 26) u76 76) u90 90),Z286,Z286⟩,⟨(R u71 Z1174 71),(R Z5564 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2253 36),Z6965,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3471,(R Z7586 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z440,(R (R Z4935 u78 78) u86 86),Z440,Z440⟩,⟨(R u96 Z1589 96),(R Z5868 u115 115),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2584 u52 52),Z7110,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3756,Z7823,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1833 36),Z6744,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2854,Z7232,Z2854,Z2854⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1015,(R (R Z5380 u26 26) u90 90),Z1015,Z1015⟩,⟨Z2080,(R Z6883 u52 52),Z2080,Z2080⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7469,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4807 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z5738 u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z7031 u111 111),Z2310,Z2310⟩,⟨Z3524,Z7619,Z3524,Z3524⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5004 u78 78),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1694 65),Z6205,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2638 u52 52),Z7147,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3789,(R (R Z7852 u52 52) u111 111),Z3789,Z3789⟩⟩,⟨⟨(R Z784 u32 32),(R Z5219 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1914,Z6766,Z1914,Z1914⟩,⟨(R (R Z2900 u52 52) u64 64),Z7272,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R (R Z4058 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4734 u76 76) u78 78) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5404 u26 26) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2159 u46 46),Z6900,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3352,Z7497,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R Z4860 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1387,Z5783,Z1387,Z1387⟩,⟨(R u43 Z2412 43),Z7054,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3606,Z7674,Z3606,Z3606⟩⟩,⟨⟨(R u28 Z565 28),(R Z5062 u86 86),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1746,Z6577,Z1746,Z1746⟩,⟨Z2744,Z7173,Z2744,Z2744⟩,Z3839⟩,⟨⟨(R u65 Z856 65),(R Z5289 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1963,Z6799,Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z7295,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨Z194,(R Z4760 u76 76),Z194,Z194⟩,⟨(R u7 Z1137 7),(R Z5459 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2208 43),Z6925,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3415,Z7540,Z3415,Z3415⟩⟩,⟨⟨Z387,(R Z4902 u76 76),Z387,Z387⟩,⟨(R Z1469 u30 30),Z5839,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,Z7074,Z2507,Z2507⟩,⟨Z3677,(R Z7731 u111 111),Z3677,Z3677⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5084 u26 26) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z6724,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨(R u62 Z2789 62),Z7198,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3878⟩,⟨⟨Z938,(R (R Z5319 u26 26) u90 90),Z938,Z938⟩,⟨(R u7 Z1997 7),(R Z6826 u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7347,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R (R Z4284 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4356,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,(R (R Z5367 u26 26) u90 90),Z982,Z982⟩,⟨(R u36 Z2049 36),(R Z6866 u111 111),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7417,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4791 u26 26) u76 76) u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1195,(R Z5574 u93 93),Z1195,Z1195⟩,⟨Z2258,Z6986,Z2258,Z2258⟩,⟨Z3491,(R Z7602 u111 111),Z3491,Z3491⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4944 u26 26) u78 78) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5957,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2596,Z7117,Z2596,Z2596⟩,⟨Z3761,(R Z7828 u52 52),Z3761,Z3761⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5201 u26 26) u86 86) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u36 Z1843 36) u52 52),Z6748,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2865,Z7258,Z2865,Z2865⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4636,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1021 u92 92),(R (R (R Z5392 u26 26) u90 90) u115 115),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6887,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7475,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4811 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z5742,Z1341,Z1341⟩,⟨Z2339,Z7039,Z2339,Z2339⟩,⟨Z3547,Z7623,Z3547,Z3547⟩⟩,⟨⟨Z548,(R Z5019 u78 78),Z548,Z548⟩,⟨(R u65 Z1701 65),Z6271,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2710,Z7154,Z2710,Z2710⟩,Z3806⟩,⟨⟨Z811,(R Z5258 u86 86),Z811,Z811⟩,⟨Z1922,Z6780,Z1922,Z1922⟩,⟨Z2911,(R Z7276 u52 52),Z2911,Z2911⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4741 u76 76) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1080,(R (R (R Z5408 u26 26) u90 90) u115 115),Z1080,Z1080⟩,⟨Z2166,Z6905,Z2166,Z2166⟩,⟨Z3372,Z7506,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z344 7),(R Z4876 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1391 u92 92),(R Z5818 u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u43 Z2420 43),Z7060,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3611,(R Z7682 u111 111),Z3611,Z3611⟩⟩,⟨⟨Z605,(R (R Z5068 u86 86) u115 115),Z605,Z605⟩,⟨Z1758,(R Z6647 u52 52),Z1758,Z1758⟩,⟨(R (R Z2766 u118 118) u125 125),Z7177,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3859⟩,⟨⟨(R Z885 u26 26),(R Z5296 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6803 u111 111),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),Z7301,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4236 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4767 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5471,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2214 43),Z6933,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3428,Z7552,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z404 1),(R Z4906 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1553,(R Z5846 u115 115),Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z7078,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3710,(R Z7780 u52 52),Z3710,Z3710⟩⟩,⟨⟨Z663,Z5092,Z663,Z663⟩,⟨(R (R Z1814 u100 100) u115 115),Z6731,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2826,Z7204,Z2826,Z2826⟩,Z3882⟩,⟨⟨Z945,(R (R Z5323 u26 26) u90 90),Z945,Z945⟩,⟨(R u71 Z2016 71),Z6833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3031 57),(R Z7374 u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4294 u26 26) u90 90) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4305 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u115 115),(R (R (R Z5330 u26 26) u90 90) u93 93),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u36 Z2031 36),Z6850,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z3048 121),(R Z7385 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z247,(R (R Z4776 u76 76) u86 86),Z247,Z247⟩,⟨(R u71 Z1161 71),Z5503,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2246 43),Z6940,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3447,Z7569,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z422 65),(R Z4919 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1577 u32 32),Z5857,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u121 Z2551 121),Z7088,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3719,(R Z7791 u111 111),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z710 7),Z5147,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1820 36),Z6736,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2836,Z7221,Z2836,Z2836⟩,(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4408 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,(R (R Z5372 u26 26) u90 90),Z1000,Z1000⟩,⟨Z2070,Z6874,Z2070,Z2070⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7455,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1215,(R Z5586 u93 93),Z1215,Z1215⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7020 u52 52),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3505,Z7607,Z3505,Z3505⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4949 u26 26) u78 78) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,Z6031,Z1659,Z1659⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7125 u111 111),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3778,(R Z7843 u111 111),Z3778,Z3778⟩⟩,⟨⟨Z769,(R (R (R Z5206 u26 26) u86 86) u90 90),Z769,Z769⟩,⟨Z1895,Z6758,Z1895,Z1895⟩,⟨(R Z2876 u115 115),Z7264,(R Z2876 u115 115),(R Z2876 u115 115)⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R (R Z5397 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z6893,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,(R Z7480 u111 111),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z333 71),(R Z4852 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1349 28),Z5772,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7046,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3586,Z7637,Z3586,Z3586⟩⟩,⟨⟨Z555,(R Z5044 u78 78),Z555,Z555⟩,⟨Z1720,(R Z6389 u111 111),Z1720,Z1720⟩,⟨(R Z2718 u100 100),(R Z7161 u52 52),(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z3826⟩,⟨⟨(R u65 Z843 65),(R Z5265 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z6788,Z1931,Z1931⟩,⟨(R (R Z2928 u118 118) u128 128),Z7283,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4120 u78 78)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4749 u76 76) u78 78),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1089,(R (R Z5413 u26 26) u90 90),Z1089,Z1089⟩,⟨(R Z2186 u122 122),Z6912,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3382,Z7515,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z365 71),(R Z4886 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1414 28),Z5827,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7066 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3656,Z7713,Z3656,Z3656⟩⟩,⟨⟨Z621,(R (R (R Z5074 u26 26) u90 90) u93 93),Z621,Z621⟩,⟨Z1763,Z6715,Z1763,Z1763⟩,⟨(R u62 Z2774 62),Z7183,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3866⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z5307 u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u7 Z1986 7),Z6812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7320,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4254 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4310 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R (R (R (R Z5335 u26 26) u90 90) u93 93) u115 115),Z971,Z971⟩,⟨(R u36 Z2036 36),Z6857,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7396 u111 111),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4781 u76 76) u86 86),Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5541 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 (R u36 Z2250 36) 43),Z6953,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨Z3458,Z7582,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4929 u78 78) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1585 96),Z5862,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2570,Z7095,Z2570,Z2570⟩,⟨Z3737,Z7808,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z719 7),Z5187,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1827 36),Z6741,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2849,Z7227,Z2849,Z2849⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z35,Z4532,Z35,Z35⟩,⟨Z1008,(R (R (R Z5377 u26 26) u90 90) u115 115),Z1008,Z1008⟩,⟨(R Z2077 u100 100),(R Z6879 u52 52),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z3233 u64 64),Z7463,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4803 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1227,Z5730,Z1227,Z1227⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7026,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3519,(R Z7615 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u43 Z503 43),(R (R Z4961 u78 78) u115 115),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1680,Z6079,Z1680,Z1680⟩,⟨(R Z2634 u52 52),(R Z7143 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3784,(R Z7848 u52 52),Z3784,Z3784⟩⟩,⟨⟨Z780,(R Z5216 u86 86),Z780,Z780⟩,⟨Z1903,(R Z6762 u52 52),Z1903,Z1903⟩,⟨Z2888,Z7268,Z2888,Z2888⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1049,(R (R Z5401 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u121 Z2128 121),Z6897,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,Z7494,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),(R Z4856 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5780 u115 115),Z1384,Z1384⟩,⟨Z2405,(R Z7050 u111 111),Z2405,Z2405⟩,⟨Z3594,Z7667,Z3594,Z3594⟩⟩,⟨⟨(R u28 Z560 28),(R Z5056 u78 78),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1729,Z6505,Z1729,Z1729⟩,⟨Z2740,Z7169,Z2740,Z2740⟩,Z3830⟩,⟨⟨(R u65 Z851 65),(R Z5274 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1950 u46 46),Z6794,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2939 57),(R Z7291 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4170 u115 115)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4753 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1129,(R (R Z5417 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u43 Z2198 43),Z6920,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3388,(R Z7519 u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z369 71),(R Z4891 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5835,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7070,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3670,(R Z7724 u111 111),Z3670,Z3670⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5081 u26 26) u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u36 Z1768 36),Z6720,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u62 Z2783 62),Z7195,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3875⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R (R Z5313 u26 26) u90 90) u93 93),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6816 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z7329 u111 111),Z3018,Z3018⟩,(R (R Z4274 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4344,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R (R (R Z5339 u26 26) u90 90) u93 93),Z976,Z976⟩,⟨Z2044,(R Z6861 u52 52),Z2044,Z2044⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7405,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1175 71),(R Z5565 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z6976,Z2254,Z2254⟩,⟨Z3472,Z7598,Z3472,Z3472⟩⟩,⟨⟨Z453,(R (R (R Z4937 u26 26) u78 78) u90 90),Z453,Z453⟩,⟨Z1597,Z5869,Z1597,Z1597⟩,⟨(R Z2586 u52 52),Z7112,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3758,(R Z7824 u111 111),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5197 u26 26) u86 86) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1836 36),(R Z6745 u111 111),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2855,Z7242,Z2855,Z2855⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4576,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1017 u92 92),(R (R Z5381 u26 26) u90 90),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2081 u100 100),Z6884,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7471 u111 111),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4808 u76 76) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z5739,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,(R Z7032 u52 52),Z2313,Z2313⟩,⟨Z3531,(R Z7620 u111 111),Z3531,Z3531⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5005 u78 78),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1695 65),Z6217,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2703,Z7148,Z2703,Z2703⟩,Z3801⟩,⟨⟨(R u96 Z794 96),(R (R Z5224 u86 86) u93 93),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1919,Z6773,Z1919,Z1919⟩,⟨(R (R Z2903 u52 52) u64 64),Z7273,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R (R (R Z4060 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4735 u26 26) u76 76) u78 78) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5405 u26 26) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2161 u46 46),Z6901,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,(R Z7498 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z341 7),(R Z4862 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1388 u92 92),Z5785,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u43 Z2413 43),Z7055,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3608,(R Z7675 u111 111),Z3608,Z3608⟩⟩,⟨⟨(R u28 Z566 28),(R Z5063 u86 86),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1755,Z6579,Z1755,Z1755⟩,⟨Z2757,Z7174,Z2757,Z2757⟩,Z3840⟩,⟨⟨Z859,(R Z5290 u86 86),Z859,Z859⟩,⟨(R (R Z1971 u110 110) u118 118),Z6800,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4216 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4761 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5461,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2210 43),Z6926,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3422,Z7546,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z389 1),(R Z4903 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),Z5840,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),Z7075,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,(R Z7732 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z653,(R (R Z5085 u26 26) u90 90),Z653,Z653⟩,⟨(R u43 Z1776 43),Z6725,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u62 Z2790 62),(R Z7199 u111 111),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩,⟨⟨Z940,(R (R Z5320 u26 26) u90 90),Z940,Z940⟩,⟨(R u71 Z2007 71),(R Z6827 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z7364,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4286 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4364,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z984 28),(R (R (R Z5368 u26 26) u90 90) u115 115),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2054,(R Z6867 u52 52),Z2054,Z2054⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7420 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1203 u32 32),(R Z5576 u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u36 Z2259 36),(R Z6990 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3498,(R Z7603 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4945 u26 26) u78 78) u90 90),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6005,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2602,Z7120,Z2602,Z2602⟩,⟨Z3762,(R (R Z7830 u52 52) u111 111),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5202 u26 26) u86 86) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6749,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2866,Z7259,Z2866,Z2866⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1022 u92 92),(R (R Z5393 u26 26) u90 90),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u57 Z2089 57),Z6888,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R Z7476 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z329 71),(R Z4812 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1342 28),(R Z5745 u115 115),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7041,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3550,(R Z7624 u111 111),Z3550,Z3550⟩⟩,⟨⟨(R u28 Z549 28),(R Z5029 u78 78),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1704 65),(R Z6281 u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2713 u100 100) u115 115),(R Z7155 u111 111),(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩,Z3822⟩,⟨⟨(R u1 Z814 1),(R Z5260 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,Z6782,Z1923,Z1923⟩,⟨Z2914,Z7277,Z2914,Z2914⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4743 u76 76) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R (R Z5409 u26 26) u90 90) u115 115),Z1082,Z1082⟩,⟨Z2171,Z6906,Z2171,Z2171⟩,⟨Z3373,Z7507,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z361 71),(R Z4877 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1392 u92 92),Z5820,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2425,Z7061,Z2425,Z2425⟩,⟨Z3613,Z7699,Z3613,Z3613⟩⟩,⟨⟨Z609,(R Z5069 u86 86),Z609,Z609⟩,⟨(R Z1759 u100 100),Z6673,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7179,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3860⟩,⟨⟨(R Z888 u26 26),(R Z5299 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6804 u52 52),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7303,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4240 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4768 u26 26) u76 76) u86 86) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5492,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,Z6934,Z2242,Z2242⟩,⟨Z3441,(R Z7558 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4907 u78 78) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1566,Z5848,Z1566,Z1566⟩,⟨(R u121 Z2538 121),(R Z7079 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3712,Z7782,Z3712,Z3712⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5138,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6732,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z2827,Z7209,Z2827,Z2827⟩,Z3883⟩,⟨⟨Z948,(R (R Z5324 u26 26) u90 90),Z948,Z948⟩,⟨(R u71 Z2019 71),Z6834,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7377,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R (R Z4297 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4306 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u115 115),(R (R (R Z5332 u26 26) u90 90) u93 93),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z2032,(R Z6853 u111 111),Z2032,Z2032⟩,⟨(R u121 Z3057 121),(R Z7386 u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z261,(R (R Z4777 u76 76) u86 86),Z261,Z261⟩,⟨(R u71 Z1163 71),(R Z5534 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 (R u36 Z2247 36) 43),Z6942,(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨Z3451,Z7572,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z424 65),(R Z4920 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1578 u32 32),Z5858,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2556 u115 115),Z7089,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3722,Z7798,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z713 7),Z5151,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1822 36),Z6737,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2839,Z7223,Z2839,Z2839⟩,(R Z3978 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4412 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,(R (R Z5374 u26 26) u90 90),Z1002,Z1002⟩,⟨Z2071,(R Z6875 u111 111),Z2071,Z2071⟩,⟨Z3211,(R Z7458 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1217 96),(R Z5712 u115 115),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z7022,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3506,Z7608,Z3506,Z3506⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4950 u26 26) u78 78) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1663 1),Z6041,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z7138,Z2629,Z2629⟩,⟨Z3780,(R Z7844 u52 52),Z3780,Z3780⟩⟩,⟨⟨Z771,(R (R (R Z5207 u26 26) u86 86) u90 90),Z771,Z771⟩,⟨Z1897,Z6759,Z1897,Z1897⟩,⟨(R Z2877 u115 115),Z7265,(R Z2877 u115 115),(R Z2877 u115 115)⟩,(R Z4040 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4672,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R (R (R Z5398 u26 26) u90 90) u115 115),Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z6894,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,(R Z7481 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z334,(R Z4853 u76 76),Z334,Z334⟩,⟨Z1358,Z5777,Z1358,Z1358⟩,⟨(R u43 Z2402 43),Z7047,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3589,(R Z7641 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u28 Z556 28),(R Z5046 u78 78),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u36 Z1723 36),Z6469,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2719,Z7163,Z2719,Z2719⟩,Z3827⟩,⟨⟨(R u65 Z845 65),(R Z5266 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R Z6790 u111 111),Z1937,Z1937⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7284 u111 111),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,(R (R Z4126 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z4750 u76 76) u78 78),Z162,Z162⟩,⟨Z1092,(R (R Z5414 u26 26) u90 90),Z1092,Z1092⟩,⟨(R (R Z2187 u110 110) u122 122),Z6913,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3384,Z7516,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z366 71),(R Z4887 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),(R Z5830 u115 115),(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7067,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3658,Z7717,Z3658,Z3658⟩⟩,⟨⟨Z623,(R (R Z5077 u26 26) u90 90),Z623,Z623⟩,⟨(R Z1764 u100 100),Z6716,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u62 Z2777 62),(R Z7185 u111 111),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3868⟩,⟨⟨(R Z913 u86 86),(R Z5308 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u7 Z1987 7),Z6813,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7324,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4312 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z972 28),(R (R (R Z5336 u26 26) u90 90) u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2038,Z6858,Z2038,Z2038⟩,⟨Z3105,Z7398,Z3105,Z3105⟩⟩,⟨⟨Z269,(R (R Z4782 u76 76) u86 86),Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z5550 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 (R u36 Z2251 36) 43),Z6954,(R u43 (R u36 Z2251 36) 43),(R u43 (R u36 Z2251 36) 43)⟩,⟨Z3469,Z7584,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4930 u78 78) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1586 96),(R Z5864 u115 115),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2581 u52 52),Z7101,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3739,(R Z7810 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z720 7),Z5191,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1829 36),Z6742,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2851,Z7229,Z2851,Z2851⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4540,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1009,(R (R Z5378 u26 26) u90 90),Z1009,Z1009⟩,⟨(R Z2078 u100 100),(R (R Z6881 u52 52) u111 111),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3234 u64 64),(R Z7466 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4805 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1228 96),Z5732,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7027,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3521,(R Z7616 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z514,(R Z4963 u78 78),Z514,Z514⟩,⟨(R u65 Z1689 65),Z6081,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z7145,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3786,(R (R Z7849 u52 52) u111 111),Z3786,Z3786⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5217 u86 86) u115 115),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1905,Z6763,Z1905,Z1905⟩,⟨Z2894,(R Z7269 u111 111),Z2894,Z2894⟩,(R Z4048 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4720,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5402 u26 26) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2136,(R Z6898 u111 111),Z2136,Z2136⟩,⟨Z3337,Z7495,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),(R Z4857 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1385,(R Z5781 u115 115),Z1385,Z1385⟩,⟨(R u43 Z2406 43),(R Z7051 u52 52),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3595,Z7672,Z3595,Z3595⟩⟩,⟨⟨(R u28 Z562 28),(R (R (R Z5057 u26 26) u86 86) u90 90),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1743,Z6509,Z1743,Z1743⟩,⟨Z2741,(R (R Z7170 u52 52) u111 111),Z2741,Z2741⟩,Z3833⟩,⟨⟨(R u65 Z853 65),(R Z5276 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,Z6795,Z1951,Z1951⟩,⟨(R u57 Z2942 57),Z7293,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4172 u115 115)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4754 u76 76) u93 93),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u7 Z1132 7),(R Z5423 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2200 43),Z6923,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3390,(R Z7520 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z370 71),(R Z4893 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,Z5836,Z1461,Z1461⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z7071,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3672,(R Z7727 u111 111),Z3672,Z3672⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5082 u26 26) u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u43 (R u36 Z1770 36) 43),Z6722,(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩,⟨(R u62 Z2786 62),Z7196,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3876⟩,⟨⟨Z917,(R (R Z5316 u26 26) u90 90),Z917,Z917⟩,⟨(R u7 Z1995 7),Z6818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z7334,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4276 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z978 28),(R (R Z5363 u26 26) u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z2047 36),Z6864,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7408 u111 111),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4788 u26 26) u76 76) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1177,(R Z5566 u93 93),Z1177,Z1177⟩,⟨(R u36 Z2256 36),Z6977,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3473,Z7599,Z3473,Z3473⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1598,Z5871,Z1598,Z1598⟩,⟨Z2589,Z7113,Z2589,Z2589⟩,⟨Z3759,(R Z7825 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5198 u26 26) u86 86) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z6746 u52 52),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2859,Z7244,Z2859,Z2859⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4624,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1018 u92 92),(R (R Z5390 u26 26) u90 90),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2082 u100 100),Z6885,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7472 u52 52),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4809 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z5740,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2316 u46 46),Z7037,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3545,(R Z7621 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5009 u78 78),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),Z6245,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2705,Z7152,Z2705,Z2705⟩,Z3803⟩,⟨⟨(R u96 Z804 96),(R (R Z5229 u86 86) u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1920,(R Z6776 u111 111),Z1920,Z1920⟩,⟨(R (R Z2904 u52 52) u64 64),Z7274,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4736 u76 76) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5406 u26 26) u90 90),Z1077,Z1077⟩,⟨(R Z2162 u46 46),Z6902,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3355,(R Z7499 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z342 7),(R Z4865 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1389 u92 92),Z5787,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2415,Z7056,Z2415,Z2415⟩,⟨Z3609,(R Z7676 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z599,(R Z5066 u86 86),Z599,Z599⟩,⟨Z1756,Z6633,Z1756,Z1756⟩,⟨Z2758,Z7175,Z2758,Z2758⟩,Z3854⟩,⟨⟨Z864,(R Z5292 u86 86),Z864,Z864⟩,⟨(R Z1973 u118 118),Z6801,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2948 57),Z7299,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4224 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4762 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5466,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2212 43),Z6928,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3425,(R Z7549 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4904 u78 78) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u30 30),Z5842,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2512 57),Z7076,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3707,Z7770,Z3707,Z3707⟩⟩,⟨⟨Z654,(R (R Z5086 u26 26) u90 90),Z654,Z654⟩,⟨Z1777,Z6726,Z1777,Z1777⟩,⟨(R u62 Z2792 62),(R Z7200 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3880⟩,⟨⟨Z942,(R (R Z5321 u26 26) u90 90),Z942,Z942⟩,⟨(R u71 Z2010 71),Z6831,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),(R Z7367 u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4288 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4368,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z987 28),(R (R Z5369 u26 26) u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2058,Z6869,Z2058,Z2058⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7428,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1205,(R (R Z5579 u93 93) u115 115),Z1205,Z1205⟩,⟨(R u36 Z2260 36),Z7003,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3500,Z7604,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4946 u26 26) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1640 96),Z6007,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7121,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3763,(R Z7832 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5203 u26 26) u86 86) u90 90) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6752,Z1871,Z1871⟩,⟨(R Z2872 u115 115),Z7261,(R Z2872 u115 115),(R Z2872 u115 115)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4646,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5394 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u57 Z2091 57),Z6889,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3318,(R Z7477 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4820 u76 76) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1343 28),Z5747,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7042,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3581,(R Z7625 u52 52),Z3581,Z3581⟩⟩,⟨⟨Z551,(R (R Z5031 u78 78) u115 115),Z551,Z551⟩,⟨Z1712,Z6325,Z1712,Z1712⟩,⟨(R (R Z2715 u100 100) u115 115),(R Z7156 u52 52),(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩,Z3823⟩,⟨⟨(R u1 Z817 1),(R Z5261 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6785,Z1924,Z1924⟩,⟨Z2923,Z7278,Z2923,Z2923⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4745 u76 76) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1083,(R (R (R Z5410 u26 26) u90 90) u115 115),Z1083,Z1083⟩,⟨Z2177,Z6909,Z2177,Z2177⟩,⟨Z3375,(R Z7509 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4878 u76 76) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1402 28),Z5821,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2454,Z7062,Z2454,Z2454⟩,⟨Z3620,Z7705,Z3620,Z3620⟩⟩,⟨⟨Z611,(R Z5070 u86 86),Z611,Z611⟩,⟨(R Z1760 u100 100),Z6675,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7180,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3861⟩,⟨⟨Z894,(R Z5300 u86 86),Z894,Z894⟩,⟨Z1977,Z6807,Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z7304 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4244 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4769 u76 76) u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5494 u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2243 43),Z6937,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3443,(R Z7561 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z415 65),(R Z4913 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1568,Z5851,Z1568,Z1568⟩,⟨(R u121 Z2541 121),Z7083,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,(R Z7784 u111 111),Z3713,Z3713⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5142,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6733,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2830,Z7211,Z2830,Z2830⟩,Z3884⟩,⟨⟨Z954,(R (R Z5325 u26 26) u90 90),Z954,Z954⟩,⟨(R u71 Z2022 71),Z6835,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R Z7380 u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4298 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4307 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u115 115),(R (R (R Z5333 u26 26) u90 90) u93 93),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2033,(R Z6854 u52 52),Z2033,Z2033⟩,⟨(R (R Z3069 u107 107) u115 115),(R Z7389 u111 111),(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨Z264,(R (R Z4778 u76 76) u86 86),Z264,Z264⟩,⟨(R u71 Z1165 71),(R Z5539 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2248 43),(R Z6944 u52 52),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3452,(R Z7576 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1579,Z5860,Z1579,Z1579⟩,⟨Z2560,Z7091,Z2560,Z2560⟩,⟨Z3733,Z7799,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z714 7),(R Z5184 u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1823 36),Z6739,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2842,(R Z7224 u111 111),Z2842,Z2842⟩,(R (R Z3982 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4516,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,(R (R Z5375 u26 26) u90 90),Z1003,Z1003⟩,⟨Z2072,(R Z6876 u52 52),Z2072,Z2072⟩,⟨Z3231,Z7461,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 Z1225 96),Z5714,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7024 u111 111),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3515,Z7612,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z4951 u26 26) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1666 1),Z6073,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z7139,Z2632,Z2632⟩,⟨Z3782,(R (R Z7846 u52 52) u111 111),Z3782,Z3782⟩⟩,⟨⟨Z773,(R Z5211 u86 86),Z773,Z773⟩,⟨Z1899,Z6760,Z1899,Z1899⟩,⟨Z2878,Z7266,Z2878,Z2878⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4680,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R (R Z5399 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z6895,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,(R Z7483 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4854 u76 76) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,Z5778,Z1378,Z1378⟩,⟨Z2403,Z7048,Z2403,Z2403⟩,⟨Z3591,Z7654,Z3591,Z3591⟩⟩,⟨⟨Z557,(R (R Z5048 u78 78) u115 115),Z557,Z557⟩,⟨(R u36 Z1724 36),Z6471,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2729,(R Z7164 u111 111),Z2729,Z2729⟩,Z3828⟩,⟨⟨(R u65 Z847 65),(R Z5267 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1945 u46 46),(R Z6791 u52 52),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2936 57),(R Z7287 u111 111),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4128 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4751 u76 76) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1098 u30 30),(R (R Z5415 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6918,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3385,Z7517,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z367 71),(R Z4888 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u28 (R Z1416 u26 26) 28) u32 32),(R Z5831 u115 115),(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R u28 (R Z1416 u26 26) 28) u32 32)⟩,⟨Z2498,Z7068,Z2498,Z2498⟩,⟨Z3663,Z7718,Z3663,Z3663⟩⟩,⟨⟨Z625,(R (R Z5078 u26 26) u90 90),Z625,Z625⟩,⟨Z1765,Z6717,Z1765,Z1765⟩,⟨(R u62 Z2780 62),Z7190,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3873⟩,⟨⟨(R Z914 u90 90),(R Z5310 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u7 Z1990 7),Z6814,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7326,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4258 u26 26) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4332,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R (R (R Z5337 u26 26) u90 90) u93 93),Z973,Z973⟩,⟨(R u36 Z2041 36),Z6859,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7399,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4783 u76 76) u86 86),Z270,Z270⟩,⟨(R u71 Z1172 71),(R Z5563 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2252 43),(R Z6957 u52 52),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3470,(R Z7585 u111 111),Z3470,Z3470⟩⟩,⟨⟨Z436,(R (R Z4931 u78 78) u86 86),Z436,Z436⟩,⟨(R u96 Z1588 96),(R Z5866 u115 115),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2582 u52 52),Z7107,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3754,(R Z7813 u52 52),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5193 u26 26) u86 86) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1831 36),Z6743,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2853,Z7231,Z2853,Z2853⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1012,(R (R Z5379 u26 26) u90 90),Z1012,Z1012⟩,⟨(R Z2079 u100 100),(R Z6882 u111 111),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3255,Z7468,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z322 71),(R Z4806 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1231 u86 86),Z5736,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2295,(R Z7028 u111 111),Z2295,Z2295⟩,⟨Z3522,Z7618,Z3522,Z3522⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4971 u78 78) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1692 65),Z6155,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),Z7146,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3787,(R Z7850 u111 111),Z3787,Z3787⟩⟩,⟨⟨(R Z783 u32 32),(R Z5218 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1911,Z6764,Z1911,Z1911⟩,⟨(R (R Z2899 u52 52) u64 64),Z7271,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R (R Z4056 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4733 u76 76) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5403 u26 26) u90 90) u115 115),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2157 u46 46),(R Z6899 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3351,Z7496,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),(R Z4858 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1386,(R Z5782 u115 115),Z1386,Z1386⟩,⟨(R u43 Z2407 43),Z7052,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3596,Z7673,Z3596,Z3596⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z5059 u86 86) u93 93),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1744,Z6511,Z1744,Z1744⟩,⟨Z2743,(R Z7172 u52 52),Z2743,Z2743⟩,Z3835⟩,⟨⟨(R u65 Z854 65),(R (R Z5287 u86 86) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,⟨(R u57 Z2943 57),Z7294,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4192 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4757 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u7 Z1135 7),(R Z5427 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2207 43),Z6924,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3413,Z7533,Z3413,Z3413⟩⟩,⟨⟨Z386,(R Z4899 u76 76),Z386,Z386⟩,⟨Z1464,Z5837,Z1464,Z1464⟩,⟨(R (R Z2506 u110 110) u128 128),Z7073,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3675,(R Z7728 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5083 u26 26) u90 90) u115 115),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u36 Z1771 36),Z6723,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u62 Z2787 62),Z7197,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3877⟩,⟨⟨Z926,(R (R Z5317 u26 26) u90 90),Z926,Z926⟩,⟨(R u7 Z1996 7),Z6823,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4282 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4350 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z981 28),(R (R Z5366 u26 26) u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z2048 36),Z6865,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7412,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R (R Z4789 u26 26) u76 76) u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1182,(R Z5571 u93 93),Z1182,Z1182⟩,⟨(R u36 Z2257 36),(R Z6980 u52 52),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3489,Z7601,Z3489,Z3489⟩⟩,⟨⟨Z462,(R (R (R Z4942 u26 26) u78 78) u90 90),Z462,Z462⟩,⟨(R Z1605 u93 93),Z5872,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2590,Z7114,Z2590,Z2590⟩,⟨Z3760,(R Z7827 u111 111),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5200 u26 26) u86 86) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6747,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2860,Z7247,Z2860,Z2860⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4628,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1020 u92 92),(R (R Z5391 u26 26) u90 90),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2083,Z6886,Z2083,Z2083⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7474,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4810 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5741,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2318 u46 46),Z7038,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3546,Z7622,Z3546,Z3546⟩⟩,⟨⟨(R Z545 u107 107),(R Z5010 u78 78),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1700 65),Z6269,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2707,Z7153,Z2707,Z2707⟩,Z3805⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5232 u86 86) u93 93),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1921,Z6779,Z1921,Z1921⟩,⟨Z2910,(R Z7275 u111 111),Z2910,Z2910⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4740 u76 76) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z5407 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2164,Z6903,Z2164,Z2164⟩,⟨Z3357,Z7504,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z343 7),(R Z4866 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1390 u92 92),Z5817,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u43 Z2418 43),Z7059,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3610,(R Z7679 u111 111),Z3610,Z3610⟩⟩,⟨⟨Z602,(R Z5067 u86 86),Z602,Z602⟩,⟨Z1757,Z6639,Z1757,Z1757⟩,⟨Z2761,Z7176,Z2761,Z2761⟩,Z3858⟩,⟨⟨Z877,(R Z5295 u86 86),Z877,Z877⟩,⟨(R (R Z1974 u110 110) u118 118),Z6802,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z7300,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4228 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4766 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5468 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2213 43),Z6932,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3427,Z7551,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4905 u26 26) u78 78) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),(R Z5845 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2518 57),Z7077,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,Z7776,Z3708,Z3708⟩⟩,⟨⟨Z657,(R (R Z5087 u26 26) u90 90),Z657,Z657⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6728 u111 111),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2825,Z7203,Z2825,Z2825⟩,Z3881⟩,⟨⟨Z943,(R (R (R Z5322 u26 26) u90 90) u115 115),Z943,Z943⟩,⟨(R u71 Z2013 71),Z6832,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7371,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R (R Z4292 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4392 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z993 u52 52),(R (R Z5370 u26 26) u90 90),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2059,(R Z6871 u111 111),Z2059,Z2059⟩,⟨(R u62 Z3181 62),(R Z7431 u111 111),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z4794 u26 26) u76 76) u90 90) u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u32 32),(R Z5582 u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u36 Z2262 36),Z7010,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3501,Z7605,Z3501,Z3501⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R (R Z4947 u26 26) u78 78) u90 90) u115 115),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6015,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7122,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3775,Z7833,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5204 u26 26) u86 86) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z6756,Z1879,Z1879⟩,⟨(R Z2873 u115 115),(R Z7262 u111 111),(R Z2873 u115 115),(R Z2873 u115 115)⟩,(R (R Z4030 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4648,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R (R Z5395 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6890,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3319,Z7478,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z331 71),(R Z4849 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1346 28),Z5750,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7044,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3582,(R Z7627 u111 111),Z3582,Z3582⟩⟩,⟨⟨(R u28 Z552 28),(R Z5035 u78 78),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u36 Z1715 36),Z6327,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2716 u100 100) u115 115),Z7158,(R (R Z2716 u100 100) u115 115),(R (R Z2716 u100 100) u115 115)⟩,Z3824⟩,⟨⟨(R u1 Z823 1),(R Z5262 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z6786,Z1925,Z1925⟩,⟨(R (R Z2925 u118 118) u128 128),Z7279,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4746 u76 76) u78 78) u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1086,(R (R (R Z5411 u26 26) u90 90) u115 115),Z1086,Z1086⟩,⟨(R (R Z2183 u110 110) u122 122),Z6910,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3376,(R Z7510 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z363 71),(R Z4881 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1403 28),Z5822,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2463,Z7064,Z2463,Z2463⟩,⟨Z3627,Z7706,Z3627,Z3627⟩⟩,⟨⟨Z615,(R Z5072 u86 86),Z615,Z615⟩,⟨(R Z1761 u100 100),(R Z6695 u52 52),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7181,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3862⟩,⟨⟨Z906,(R Z5301 u86 86),Z906,Z906⟩,⟨(R u7 Z1981 7),Z6810,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7314,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4773 u76 76) u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5495,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 (R u36 Z2244 36) 43),Z6938,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨Z3445,(R (R Z7564 u52 52) u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z418 65),(R Z4914 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1569,Z5852,Z1569,Z1569⟩,⟨(R u121 Z2542 121),Z7084,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,(R Z7785 u52 52),Z3716,Z3716⟩⟩,⟨⟨Z705,Z5145,Z705,Z705⟩,⟨(R (R Z1817 u107 107) u115 115),Z6734,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2831,(R Z7212 u111 111),Z2831,Z2831⟩,Z3885⟩,⟨⟨Z964,(R (R Z5326 u26 26) u90 90),Z964,Z964⟩,⟨(R Z2024 u111 111),(R Z6836 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7383,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,(R (R Z4299 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28600 ok28600)
