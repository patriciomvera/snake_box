import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 7969930271034297679894) (lf 57349)) (node (lf 10805829787) (lf 1117021359777448042) (lf 10805829787) (lf 10805829787)) (node (lf 6644342851) (lf 1117009263874179126) (lf 6644342851) (lf 6644342851)) (node (lf 1603336999258325028) (lf 675614717204676616) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1138699) (lf 85770967089180) (lf 909815091967901728) (lf 1138699)) (node (lf 127005338427555) (lf 94561624227880) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979623499) (lf 8412679180088710447180) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943847) (lf 6789068428839538032652) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456909) (lf 102263641554996) (lf 7453340383171314171946) (lf 11879456909)) (node (lf 3154468903) (lf 119853210615848) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 1117018059967430756) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 991297) (lf 6051207677487115059220) (lf 991297) (lf 991297))) (node (node (lf 3825377289) (lf 1053947873035026443) (lf 3825377289) (lf 3825377289)) (node (lf 4362543159) (lf 136347495350324) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 1103489672254357546) (lf 6510288981) (lf 6510288981)) (node (lf 3162411) (lf 7969903248337021779988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335429) (lf 3277151) (lf 7453232287984164061210) (lf 1335429)) (node (lf 864779649745649808) (lf 7822194192156302082076) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14295802051) (lf 125351842578486) (lf 14295802051) (lf 14295802051)) (node (lf 16040911075) (lf 6125057697579801018376) (lf 16040911075) (lf 16040911075))) (node (node (lf 112710479126669) (lf 85769423388683) (lf 7010555471708161441828) (lf 112710479126669)) (node (lf 10920724719606218145828) (lf 117653515960360) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8634058124478159274122) (lf 981901273442500692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 7674521151578461880332) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 125351036878859) (lf 909823888060923952) (lf 10403111059)) (node (lf 1450033) (lf 94561624293420) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 134699301978120) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 7674539170375017906196) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 981901273039798283) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16644571321) (lf 963886874261880884) (lf 16644571321) (lf 16644571321)) (node (lf 120410684874907) (lf 1103500668310323256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391797) (lf 7674566193072293806102) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 6789140497428692369440) (lf 4630585349)) (node (lf 12013854883) (lf 85768349859868) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 1026922976333529146) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076604459) (lf 7453250292487068925960) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385031) (lf 116553870016523) (lf 6789167522324991524902) (lf 385031)) (node (lf 8633913991695816810634) (lf 136347495350312) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121509793800333) (lf 981902374027870294) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 7231844329804901122060) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 116557561364534) (lf 7674755366246876266558) (lf 117108525670533)) (node (lf 105564995960976) (lf 1116987273641377836) (lf 105564995960976) (lf 105564995960976)) (node (lf 9003002018649834291348) (lf 1103512760522489876) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 7231862348601457147924) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 117655261069323) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 128649974775860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909938767) (lf 5682227753418909384712) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244351) (lf 7674593214670058078230) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 7305703374689027883040) (lf 13221798021)) (node (lf 125355869642914) (lf 954848890426392604) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027382921) (lf 8412697187890150195264) (lf 14027382921) (lf 14027382921)) (node (lf 15906726117) (lf 7453376393276635529224) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695903) (lf 9329049640) (lf 7674701309857208188966) (lf 1695903)) (node (lf 130303739125925) (lf 112156629106728) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 1026940569324912730) (lf 6375989319) (lf 6375989319)) (node (lf 16712130777) (lf 6789194529629104635916) (lf 16712130777) (lf 16712130777))) (node (node (lf 963857191810515078) (lf 918836587893719098) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638441930775) (lf 1053936877919010860) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 1103496268921569316) (lf 135804250415255) (lf 135804250415255)) (node (lf 3490077) (lf 6789194534027151147028) (lf 3490077) (lf 3490077))) (node (node (lf 720662262378037388) (lf 9329049696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 963875879145439286) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 6789068426640514777096) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 7453313350578433622038) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548869) (lf 3424599) (lf 6125039693076896153626) (lf 548869)) (node (lf 12819095707) (lf 774704900767809564) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 117655261069366) (lf 13624713411) (lf 13624713411)) (node (lf 15906676933) (lf 7453178234893030866952) (lf 15906676933) (lf 15906676933))) (node (node (lf 614411) (lf 85771235541020) (lf 6494001601647080685604) (lf 614411)) (node (lf 126455515504774) (lf 963864884028997672) (lf 126455515504774) (lf 126455515504774)) (node (lf 99740291233317385788735498) (lf 1026932871938179148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 7453151215494289850380) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940553) (lf 112155286732811) (lf 7969903260431649685546) (lf 14026940553)) (node (lf 7449468967) (lf 125351037239336) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 7010438369321756573716) (lf 3162371) (lf 3162371))) (node (node (lf 5972959241) (lf 1116998268757737483) (lf 5972959241) (lf 5972959241)) (node (lf 4362543157) (lf 954868679756480564) (lf 4362543157) (lf 4362543157)) (node (lf 136903762043093) (lf 1103483075587145776) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309867) (lf 972858889681436692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3375461) (lf 7453277323980437848090) (lf 1597575)) (node (lf 105563922071696) (lf 837755296490618908) (lf 105563922071696) (lf 105563922071696)) (node (lf 15369609413) (lf 136347495825462) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 7010501413119470108680) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 9060122664) (lf 7453313358275015016484) (lf 112711552835717)) (node (lf 58827831877675) (lf 126450682724392) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1035944469373648980) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 6125012663782550487052) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 128652189450292) (lf 7674728341350577111096) (lf 14161240211)) (node (lf 35737416605737) (lf 981879282806980652) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1103473177566429196) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 6493974571253223391252) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 1035944471588290644) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 1053958868151468084) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 1103490773510832196) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522869) (lf 6272631657866327261206) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3162479) (lf 7674584212968361459744) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 1116978477548355612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 1116994970223116346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 7453277314084833198088) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187979) (lf 117657073008680) (lf 7305703377987562766374) (lf 1187979)) (node (lf 26941055131685) (lf 981886979388424232) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 1053959967663194198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986798679) (lf 7969714092754625363980) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558232961156) (lf 9060483126) (lf 7674755370644922777670) (lf 116558232961156)) (node (lf 3959857203) (lf 9150449846254446313516) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1103492969715548186) (lf 52232775721031) (lf 52232775721031)) (node (lf 3408153) (lf 7969732111551181389844) (lf 3408153) (lf 3408153))) (node (node (lf 1279038238836817932) (lf 119853210615819) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148511) (lf 125351842578484) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913148743045081579550) (lf 6272523563778688778248) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3547567) (lf 7453250300183650320406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3473785) (lf 7231952427191074488352) (lf 188423)) (node (lf 125355869642884) (lf 8412679153700431380508) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564335813) (lf 1026926274868412480) (lf 14564335813) (lf 14564335813)) (node (lf 15906676909) (lf 7969903241739952013320) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 918828887084204043) (lf 7969885243834116915238) (lf 1140957193)) (node (lf 130304007577741) (lf 1117004865827602472) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1035953265466703968) (lf 14027448519) (lf 14027448519)) (node (lf 2007277) (lf 7453313345080875483148) (lf 2007277) (lf 2007277))) (node (node (lf 1543675913) (lf 102263641866298) (lf 1543675913) (lf 1543675913)) (node (lf 93694038668630720082395158) (lf 8634103141776224976940) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108004270019068054) (lf 1103475378334548006) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195173) (lf 7305739396888977145876) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489035404) (lf 1053967664244621323) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362477601) (lf 105560632983606) (lf 4362477601) (lf 4362477601)) (node (lf 15504023779) (lf 7969660047360073564168) (lf 15504023779) (lf 15504023779)) (node (lf 3457357) (lf 7453340372176197894166) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 7453205266386399789082) (lf 548875)) (node (lf 4362346525) (lf 954848888546983964) (lf 4362346525) (lf 4362346525)) (node (lf 14161633475) (lf 1053962166686400566) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 6493974564656153624584) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 954848891969896476) (lf 7453232293481722200100) (lf 1663115)) (node (lf 22542605918217) (lf 1053936877918584872) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314784459) (lf 1117004865827766348) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211025) (lf 8781316788803793485836) (lf 7584211025) (lf 7584211025))) (node (node (lf 1204243) (lf 116557561364532) (lf 7674674293757002055728) (lf 1204243)) (node (lf 12819243183) (lf 136347495694376) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 1103473177297993736) (lf 6107586627) (lf 6107586627)) (node (lf 3252619) (lf 7969669061156398088212) (lf 3252619) (lf 3252619))) (node (node (lf 10330573028833030750228) (lf 1053954470104891403) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 4362543145) (lf 1035933474257109044) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 1103492971191943216) (lf 1794139) (lf 1794139)) (node (lf 3506477) (lf 7969687076654419230742) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3506533) (lf 7453340374375221149722) (lf 1335443)) (node (lf 2886000675) (lf 1026906483658752028) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 9150503897146556252218) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 6494001586253917896712) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046280383705464964) (lf 102263641554984) (lf 7969876235535350530084) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 116553870131240) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 1026937270790029396) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 7453178237092054122508) (lf 2023603) (lf 2023603))) (node (node (lf 5704425491) (lf 136347495333899) (lf 7969885253729721565240) (lf 5704425491)) (node (lf 91880723694654925561987088) (lf 1116987273641361452) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531270608053633044) (lf 1103496267310956556) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260685) (lf 7305631310497920057364) (lf 3260685) (lf 3260685))) (node (node (lf 6862900449933387776138) (lf 981902372551442443) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 1026938369496236084) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 1103496271203270726) (lf 14832853149) (lf 14832853149)) (node (lf 3522871) (lf 7453223278585886048278) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 6789149504627947126816) (lf 10000343173)) (node (lf 55528894308389) (lf 8412634117704157593628) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503909063) (lf 8412670166292385923136) (lf 15503909063) (lf 15503909063)) (node (lf 131407411962059) (lf 7453313342881852227592) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695889) (lf 9328918568) (lf 7231952430489609371686) (lf 1695889)) (node (lf 1351106279510458404) (lf 954868679756480552) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 8634103164865969160278) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 6789149493632830849036) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691175955) (lf 9060614198) (lf 972888576495386698) (lf 3691175955)) (node (lf 102266595197074) (lf 963864884700430380) (lf 102266595197074) (lf 102266595197074)) (node (lf 47834326425623) (lf 1103483074513403936) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 7231871355800711905300) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682651) (lf 125353386082400) (lf 121506840682651) (lf 121506840682651)) (node (lf 11732412989545260630046) (lf 136347495825460) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338129) (lf 7453115184498247565320) (lf 6510338129) (lf 6510338129)) (node (lf 3342661) (lf 7231916392896497319958) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3219847) (lf 828750298675085344) (lf 1237127)) (node (lf 56628540153895) (lf 9150566931048665137180) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564237449) (lf 1116998268757999680) (lf 14564237449) (lf 14564237449)) (node (lf 62129856929895) (lf 972852292611670024) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731785) (lf 94567328907308) (lf 7969930279830390702118) (lf 2214731785)) (node (lf 1062946280693907596) (lf 1026937269984591912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 1053968763756265568) (lf 16040714439) (lf 16040714439)) (node (lf 16577847487) (lf 7453367388276404027404) (lf 16577847487) (lf 16577847487))) (node (node (lf 3825475607) (lf 1116994970222805003) (lf 3825475607) (lf 3825475607)) (node (lf 93696104730989123407757334) (lf 105557411676212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1103489671985922086) (lf 1777753) (lf 1777753)) (node (lf 3211559) (lf 828743701605318676) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 126452897808486) (lf 4228128799) (lf 4228128799)) (node (lf 106115288670369) (lf 1035940071326974006) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 6272568599774962565128) (lf 15772475619) (lf 15772475619)) (node (lf 3244369) (lf 7674728322658879438870) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 6493992588950267789338) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 1035913683047612444) (lf 6510092321) (lf 6510092321)) (node (lf 55531042086981) (lf 126450683084854) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 7453205256490795139080) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 981870486713761803) (lf 7453250307880231714852) (lf 81000833945388945089052676)) (node (lf 31339370061861) (lf 102258474123304) (lf 31339370061861) (lf 31339370061861)) (node (lf 8043708269824413548682) (lf 8412679184486756958292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 6493929530858903093260) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 119856096297012) (lf 7453367408067613327408) (lf 10134659219)) (node (lf 16040452267) (lf 1117018059967332392) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1103490769484300296) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 6789095454835348815892) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 963886877550231636) (lf 50029725442067) (lf 50029725442067)) (node (lf 1573049) (lf 963882476215304244) (lf 1573049) (lf 1573049)) (node (lf 1558297154224275482) (lf 1103489673193881656) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 6789122477532624715798) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3457383) (lf 909811793433018394) (lf 1089541)) (node (lf 11476967587) (lf 1116978477548339228) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 8486466146488078221370) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040039) (lf 7674593206973476683784) (lf 2040039) (lf 2040039))) (node (node (lf 253969) (lf 112159246352424) (lf 909817290991157284) (lf 253969)) (node (lf 129205167038635) (lf 125351036895272) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 1117009263874408532) (lf 130305886871693) (lf 130305886871693)) (node (lf 1108019663920054450) (lf 6051252709085342334988) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5704425477) (lf 105562176487478) (lf 936849883871707192) (lf 5704425477)) (node (lf 106114751766673) (lf 963864884029079596) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 1103478675661520916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 6125057704176870785044) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 1026938371845161046) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 119854284357684) (lf 104466155454634) (lf 104466155454634)) (node (lf 995415378645057692) (lf 1103496271471706186) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3473723) (lf 6789149499130388987926) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 7969741125347505913888) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 8043735265026314502172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630405) (lf 8412679173491640680512) (lf 1630405) (lf 1630405)) (node (lf 1071986469458690218) (lf 7453340364479616499720) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302663) (lf 126453166161960) (lf 7969822193439333613606) (lf 1302663)) (node (lf 97318390292645) (lf 105560632983592) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1035945569556414550) (lf 7449747535) (lf 7449747535)) (node (lf 16577781975) (lf 6789167508031340363788) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 136347495350283) (lf 5838921751) (lf 5838921751)) (node (lf 11363446580124630417428) (lf 981879283209945132) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311441748167) (lf 1103478676735262756) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326235) (lf 7969741118750436147220) (lf 3326235) (lf 3326235))) (node (node (lf 88521223348365) (lf 128649974775819) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 102261024309302) (lf 12953575599) (lf 12953575599)) (node (lf 53332287299617) (lf 5903624711100845686792) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 7969786155846221561878) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1140924421) (lf 9060122635) (lf 7453376406470775062560) (lf 1140924421)) (node (lf 88859811084653856798556166) (lf 8486529180390187106332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712265) (lf 1116998268758130752) (lf 1712265) (lf 1712265)) (node (lf 110620845065368920025317422) (lf 6051198665889813790732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 94567329038380) (lf 7674638261661448142890) (lf 5436088337)) (node (lf 3288719403) (lf 117654187327528) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 1117021358502264928) (lf 62128917192783) (lf 62128917192783)) (node (lf 1949886) (lf 909804096851623948) (lf 1949886) (lf 1949886))) (node (node (lf 5973155863) (lf 981890277923356683) (lf 5973155863) (lf 5973155863)) (node (lf 31339772813353) (lf 6442893364) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769431) (lf 1103500667102363686) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326247) (lf 7969876226739257507860) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 1117019160754192486) (lf 6375596059) (lf 6375596059)) (node (lf 106115221553312) (lf 116554675683382) (lf 106115221553312) (lf 106115221553312)) (node (lf 8634112179769926238370) (lf 7305586267904576503816) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375445) (lf 7674755344256643710998) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 972859989193064470) (lf 90117)) (node (lf 10805829783) (lf 136348502524016) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 117654187327542) (lf 5033746499) (lf 5033746499)) (node (lf 195719848296484) (lf 5903651732698609958920) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 106507) (lf 85765396856843) (lf 8781559994178788212768) (lf 106507)) (node (lf 95668720124038) (lf 837764092583575592) (lf 95668720124038) (lf 95668720124038)) (node (lf 99739700883462732043010058) (lf 8486466156383682871372) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994831) (lf 7010429357724455305228) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940557) (lf 102263909990452) (lf 7453367404769078444074) (lf 14026940557)) (node (lf 4228243499) (lf 1026940568519524392) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 1053968764158951526) (lf 14027448525) (lf 14027448525)) (node (lf 925793) (lf 6124994653782087483412) (lf 925793) (lf 925793))) (node (node (lf 5972860937) (lf 105562176880704) (lf 5972860937) (lf 5972860937)) (node (lf 3825655849) (lf 954865381221548084) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 1103490771766001706) (lf 8120901717) (lf 8120901717)) (node (lf 3195179) (lf 909808494898135060) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597573) (lf 3318163) (lf 7969741122048971030554) (lf 1597573)) (node (lf 88521290514576) (lf 8412490002516081475612) (lf 88521290514576) (lf 88521290514576)) (node (lf 117111747289283) (lf 1117018059967332406) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007367) (lf 6272631650169745866760) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552868493) (lf 1116978478555529244) (lf 7305703376888051138596) (lf 112711552868493)) (node (lf 10920724715757726105608) (lf 119852807651368) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679437) (lf 981901274516242516) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 7969669056758351577100) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 125353654517812) (lf 972874282844225584) (lf 12013723795)) (node (lf 26941189365801) (lf 837764092583641132) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 1103512759717183496) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7969687075554907602964) (lf 3227913) (lf 3227913))) (node (node (lf 87421711769747) (lf 981901276328181844) (lf 87421711769747) (lf 87421711769747)) (node (lf 16644571321) (lf 116554675683380) (lf 16644571321) (lf 16644571321)) (node (lf 120960977617098) (lf 1103489673596534846) (lf 120960977617098) (lf 120960977617098)) (node (lf 3424565) (lf 7969714098252183502870) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 7010501426313609642016) (lf 1409392645)) (node (lf 15235080355) (lf 1026906483658768412) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 1035930175722487866) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545429098570) (lf 7969759126551875895304) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385055) (lf 116557561364520) (lf 7453250308979743342630) (lf 385055)) (node (lf 8633913990596238000266) (lf 918836583665713192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 9150566962934502342742) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 7305631306099873546252) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 117656804573238) (lf 7969903271426765963326) (lf 85771907383428)) (node (lf 105564995944592) (lf 8412553061706957799468) (lf 105564995944592) (lf 105564995944592)) (node (lf 1761367) (lf 1103478675795738646) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 7305649324896429572116) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 117657073221718) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 7516979252) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 5903588682303826657288) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277119) (lf 7969741119849947774998) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7453277327278972731424) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 9150539909450900865052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777863) (lf 8486484164185122619456) (lf 1777863) (lf 1777863)) (node (lf 15906726093) (lf 7969885227341442498568) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695919) (lf 136348502523944) (lf 7453367402570055188518) (lf 1695919)) (node (lf 130303739125901) (lf 1026932871938015272) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 9150612001129799385178) (lf 7449731143) (lf 7449731143)) (node (lf 16712130745) (lf 7453277316283856453644) (lf 16712130745) (lf 16712130745))) (node (node (lf 117657878806662) (lf 954865384644313146) (lf 117657878806662) (lf 117657878806662)) (node (lf 31339772698647) (lf 94565516967980) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1103500666968145956) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522845) (lf 7453277320681902964756) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489084564) (lf 136348502524000) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356162593) (lf 981890277923356726) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 7010429355525432049672) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 7674674279463350894614) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286727) (lf 3490135) (lf 6789122479731647971354) (lf 286727)) (node (lf 12819095703) (lf 85765396955164) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1117010363385823286) (lf 13624729795) (lf 13624729795)) (node (lf 15906676901) (lf 7969687068957837836296) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155211) (lf 837755296490422283) (lf 6789149506826970382372) (lf 1155211)) (node (lf 1035923583015338118) (lf 94564442800168) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 1035940071327137868) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 7674512144379207122956) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 112159514787892) (lf 909820589526040618) (lf 11879587985)) (node (lf 7449600047) (lf 126450683084840) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1103463281693196296) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 7305586274501646270484) (lf 3187075) (lf 3187075))) (node (node (lf 5973155873) (lf 981896878281670732) (lf 5973155873) (lf 5973155873)) (node (lf 3825639465) (lf 963875879145439284) (lf 3825639465) (lf 3825639465)) (node (lf 16711885015) (lf 1103486374122078256) (lf 16711885015) (lf 16711885015)) (node (lf 3375405) (lf 6125012669280108625942) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3391845) (lf 7453313352777456877594) (lf 1204363)) (node (lf 1335331) (lf 918820090991247388) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 864793389479493690) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 7305649318299359805448) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 9328558120) (lf 7969822192339821985828) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 7516618792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1053958868151566420) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 6272586616372495335436) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 7516618763) (lf 7969876246530466807864) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 94564442865708) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972369477) (lf 1103478675124649996) (lf 48933972369477) (lf 48933972369477)) (node (lf 3178765) (lf 6789122476433113088020) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 116555749425163) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 116555749425204) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410617757850) (lf 1103500669115629636) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359031) (lf 6493992586751244533782) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 7969732118148251156512) (lf 4630683653)) (node (lf 1351717) (lf 7896044218846057807900) (lf 1351717) (lf 1351717)) (node (lf 13893165251) (lf 1026922977138868282) (lf 13893165251) (lf 13893165251)) (node (lf 131407546245323) (lf 7969786148149640167432) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187975) (lf 119856096297000) (lf 7453277330577507614758) (lf 1187975)) (node (lf 26941055131661) (lf 102261024309288) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 117655261151318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798647) (lf 6789140486433576091660) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 6442893323) (lf 909835982688829510) (lf 954848892909928580)) (node (lf 3959873587) (lf 954857685445673004) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1103472079396962336) (lf 52232775720983) (lf 52232775720983)) (node (lf 3490073) (lf 738671709057744916) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305586188) (lf 119856096346202) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 96111964126363120197550110) (lf 1117018059967332404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018385) (lf 6493884492663606050824) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 7969759134248457289750) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3506553) (lf 7453313356075991760928) (lf 319495)) (node (lf 56627600613411) (lf 8486466129995403804700) (lf 56627600613411) (lf 56627600613411)) (node (lf 1712325) (lf 1035933474257371200) (lf 1712325) (lf 1712325)) (node (lf 15906480301) (lf 909801897828368392) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 954857688331354156) (lf 7674755353052736733222) (lf 2214731789)) (node (lf 130303739076749) (lf 963886874261880872) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1053967664244621408) (lf 16040730831) (lf 16040730831)) (node (lf 2007261) (lf 7674674273965792755724) (lf 2007261) (lf 2007261))) (node (node (lf 3825393685) (lf 102263910301754) (lf 3825393685) (lf 3825393685)) (node (lf 93696104730989123407855654) (lf 1026915280557473836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 1103478676869480486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227941) (lf 7453313349478921994260) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 125351842578443) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1116998268757737526) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772459235) (lf 5903633718300100444168) (lf 15772459235) (lf 15772459235)) (node (lf 3490125) (lf 7674701301061115166742) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 7674566195271317061658) (lf 286739)) (node (lf 6509830173) (lf 981870486713860124) (lf 6509830173) (lf 6509830173)) (node (lf 15235375299) (lf 119854284357686) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 6789122469836043321352) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1155085) (lf 954848888546885643) (lf 7969741127546529169444) (lf 1155085)) (node (lf 31339370061863) (lf 94565516541992) (lf 31339370061863) (lf 31339370061863)) (node (lf 129206509461699) (lf 1035940071998275660) (lf 129206509461699) (lf 129206509461699)) (node (lf 7584210993) (lf 6051207673089068548108) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812111379) (lf 117656804573236) (lf 7969822198936891752496) (lf 1812111379)) (node (lf 16040468655) (lf 1035953265466703912) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1103478674856214536) (lf 6107586579) (lf 6107586579)) (node (lf 3260675) (lf 5903651739295679725588) (lf 3260675) (lf 3260675))) (node (node (lf 10330573028833030750216) (lf 112157702848523) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 66524816023593) (lf 105560632983604) (lf 66524816023593) (lf 66524816023593)) (node (lf 52232909840411) (lf 1103496269726875696) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 6051252714582900473878) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3539301) (lf 7453376403172240179226) (lf 1597587)) (node (lf 6644097059) (lf 1035913683047710748) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 954865383100809274) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 6789149491433807593480) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980976582794) (lf 102263909990440) (lf 7674737337554715590692) (lf 7527046286980976582794)) (node (lf 129204361732267) (lf 117653515976744) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510062301387) (lf 9150611997831264501844) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859795) (lf 7674539165976971395084) (lf 1859795) (lf 1859795))) (node (node (lf 3557007381) (lf 136348770959412) (lf 7674755362948341383224) (lf 3557007381)) (node (lf 91882494582086001678942224) (lf 837764092583657516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531272257522401300) (lf 1103512759985618956) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293453) (lf 7453205263087864905748) (lf 3293453) (lf 3293453))) (node (node (lf 8043492070650799079562) (lf 981902375839809622) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 1035945568885194804) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 1103500669249847366) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 7674584207470803320854) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 7231871362397781671968) (lf 11074084997)) (node (lf 55528894341157) (lf 8486421093999130017820) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 8486457142587358347328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962027) (lf 7674674271766769500168) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302667) (lf 125353386082344) (lf 7305739406784581795878) (lf 1302667)) (node (lf 1351106279510458380) (lf 963875879145439272) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 1026938370301657174) (lf 5436465227) (lf 5436465227)) (node (lf 16712130775) (lf 7453232280287582666764) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 7516635147) (lf 5838659603) (lf 5838659603)) (node (lf 31339638464533) (lf 8412679162496524402732) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 1103492970118201376) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 7305658332095684329492) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 125351037239307) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 918836583665713206) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332689952801) (lf 7674476113383164837896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 7305703369191469744150) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3416479) (lf 7453340377673756033056) (lf 1368199)) (node (lf 56628540137507) (lf 1026906483659112476) (lf 56628540137507) (lf 56628540137507)) (node (lf 1613961) (lf 1026926275673751616) (lf 1613961) (lf 1613961)) (node (lf 62129856929871) (lf 5534689831825006821388) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473609) (lf 1026915279751708683) (lf 972868785286086694) (lf 3288473609)) (node (lf 1062944631225090188) (lf 1035944469373550632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071971074416656582) (lf 126451354222688) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2015470) (lf 7453376395475658784780) (lf 2015470) (lf 2015470))) (node (node (lf 5972959255) (lf 918839882200645643) (lf 5972959255) (lf 5972959255)) (node (lf 93696104730988573316399126) (lf 112155286749236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 1103490771497566246) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227943) (lf 7453340371076686266388) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 126451354222603) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272048) (lf 112157702848566) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 6493929528659879837704) (lf 15504007331) (lf 15504007331)) (node (lf 3260753) (lf 7969876227838769135638) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 7453223280784909303834) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 85769423487004) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021381) (lf 128649974775862) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012121219142) (lf 7674566185375712411656) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 981870490002604060) (lf 7969759141945038684196) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 105557411659816) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 8486466160781729382484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974899) (lf 6789077436038792790028) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 9060483124) (lf 7453376415266868084784) (lf 10403094675)) (node (lf 12819226791) (lf 126451354222632) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1103492968507588616) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 7231817312605183361044) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 963886874261880843) (lf 50031738724379) (lf 50031738724379)) (node (lf 16644571321) (lf 1026932871938015284) (lf 16644571321) (lf 16644571321)) (node (lf 1558297154224209946) (lf 1103490772705525816) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 7010483406417541988374) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3539303) (lf 8781559990880253329434) (lf 872488965)) (node (lf 12013838499) (lf 918820090991263772) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9150548933142830039098) (lf 1630279) (lf 1630279)) (node (lf 2040037) (lf 7969741112153366380552) (lf 2040037) (lf 2040037))) (node (node (lf 647185) (lf 112155286634507) (lf 7969930278730879074340) (lf 647185)) (node (lf 129205167022243) (lf 126450682740776) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 981902372954128470) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 6125039685380314759180) (lf 2040053) (lf 2040053))) (node (node (lf 5704687637) (lf 105557411676171) (lf 8781623057767711047736) (lf 5704687637)) (node (lf 864788446912544912) (lf 981879282806997036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834406036) (lf 1103483073708097556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 6493992585651732906004) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 1035945571099918422) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 1117012562409111604) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034775) (lf 1103512764549021776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506491) (lf 7231871356900223533078) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 747685505382268960) (lf 13221601413)) (node (lf 125905692565667) (lf 8412670146501176623132) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277897) (lf 963875880890449984) (lf 13356277897) (lf 13356277897)) (node (lf 1071986469458493610) (lf 7969849198544423469064) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433735) (lf 128652189450280) (lf 828753597209968678) (lf 1433735)) (node (lf 97318390292621) (lf 1116998268757737512) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1117010363386036310) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 136348770959414) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387137825643986964) (lf 981879284283686956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748119) (lf 1103483074781839396) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375389) (lf 747678908312502292) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 7516979207) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575583) (lf 102262098051126) (lf 12953575583) (lf 12953575583)) (node (lf 6510223393) (lf 6051198663690790535176) (lf 6510223393) (lf 6510223393)) (node (lf 3293511) (lf 792716004097916950) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2751602697) (lf 85764591550471) (lf 7969885240535582031904) (lf 2751602697)) (node (lf 88859811120682653817520134) (lf 9150611967044938924060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1777801) (lf 8412670172889455689804) (lf 1777801) (lf 1777801)) (node (lf 13503521126143666798638) (lf 6124985642184786214924) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 7969786166841337839658) (lf 5436219409)) (node (lf 3288719399) (lf 1035945568885194792) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 136347495825504) (lf 62128917192781) (lf 62128917192781)) (node (lf 16510730430) (lf 936825694615896076) (lf 16510730430) (lf 16510730430))) (node (node (lf 2214764553) (lf 105562176749632) (lf 2214764553) (lf 2214764553)) (node (lf 3825655861) (lf 125351036895284) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 134701315244070) (lf 6510288983) (lf 6510288983)) (node (lf 3408169) (lf 7453376399873705295892) (lf 3408169) (lf 3408169))) (node (node (lf 4228112407) (lf 128650377510923) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1026937269984591926) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7453160220494521352200) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 7969903249436533407766) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 8781623039076013375510) (lf 155653)) (node (lf 12819112095) (lf 136347495825419) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 1026938369496236086) (lf 6644359235) (lf 6644359235)) (node (lf 15369789605) (lf 6051225685288554807304) (lf 15369789605) (lf 15369789605))) (node (node (lf 221195) (lf 85771235524636) (lf 972865486751203360) (lf 221195)) (node (lf 1035923583015338118) (lf 918828887084204072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 981896876469731404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994799) (lf 7231790286609372577804) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805715081) (lf 105562176487476) (lf 7453376411968333201450) (lf 10805715081)) (node (lf 7449468971) (lf 1053962166686400552) (lf 7449468971) (lf 7449468971)) (node (lf 14027432081) (lf 1117019159479058534) (lf 14027432081) (lf 14027432081)) (node (lf 925761) (lf 6272568606372032331796) (lf 925761) (lf 925761))) (node (node (lf 5973155861) (lf 105560632983563) (lf 5973155861) (lf 5973155861)) (node (lf 66524279136297) (lf 102261024309300) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967257) (lf 1103492970789290026) (lf 8120967257) (lf 8120967257)) (node (lf 3244331) (lf 8781559987581718446100) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3342687) (lf 7453250302382673575962) (lf 1204359)) (node (lf 105563922088092) (lf 9150359765465805717532) (lf 105563922088092) (lf 105563922088092)) (node (lf 125908377182403) (lf 126451354222646) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 6493992579054663139336) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293049477) (lf 1116978477548142603) (lf 7453277329477995986980) (lf 95118293049477)) (node (lf 10920724719606218129416) (lf 6442876968) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535388921925) (lf 9150566961834990714964) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 675616916227932172) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 126452897726516) (lf 7453340390867895566392) (lf 14161207443)) (node (lf 35737416622125) (lf 954857684640104492) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 1103463281961631756) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 6051252713483388846100) (lf 3260681) (lf 3260681))) (node (node (lf 102815008792731) (lf 116554675683339) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1026937269984591924) (lf 1531963) (lf 1531963)) (node (lf 120960977617050) (lf 1103490773108179006) (lf 120960977617050) (lf 120960977617050)) (node (lf 3473717) (lf 720658410059857942) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 7231862355198526914592) (lf 2483134469)) (node (lf 12013887651) (lf 1035913683047727132) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504384708614) (lf 1053944574500405306) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1630363545429098538) (lf 6789194527430081380360) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647215) (lf 117656804573224) (lf 7969759143044550311974) (lf 647215)) (node (lf 8633913991695749628042) (lf 954865381221548072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898132676) (lf 1026938369496318038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 7453205258689818394636) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 119852807667723) (lf 909831584642318398) (lf 954848892909928580)) (node (lf 1466419) (lf 837764096207568940) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 1103483073842315286) (lf 48934106587207) (lf 48934106587207)) (node (lf 3277079) (lf 7453223277486374420500) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635348) (lf 1117010364392734806) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244511) (lf 136347495694388) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 6051162634893771505672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309887) (lf 747680007824130070) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 3408249) (lf 7674638256163890004000) (lf 1105927)) (node (lf 125355399856260) (lf 8043744272225569259548) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564253833) (lf 981890279399964736) (lf 14564253833) (lf 14564253833)) (node (lf 15906726061) (lf 891787499318853640) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600842271574581133446) (lf 136348770959400) (lf 7969876236634862157862) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 1053954470104891432) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 9150639022727563657306) (lf 7449862223) (lf 7449862223)) (node (lf 16711884985) (lf 7969786150348663422988) (lf 16711884985) (lf 16711884985))) (node (node (lf 117658348609670) (lf 954865384912748602) (lf 117658348609670) (lf 117658348609670)) (node (lf 34638307680295) (lf 1116987273641721900) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108004270019068102) (lf 134701181026340) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178785) (lf 7969786154746709934100) (lf 3178785) (lf 3178785))) (node (node (lf 990879889489084556) (lf 136347495694347) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592289) (lf 105559559241782) (lf 4362592289) (lf 4362592289)) (node (lf 6913024067) (lf 7453151213295266594824) (lf 6913024067) (lf 6913024067)) (node (lf 3260747) (lf 7969822184643240591382) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3539287) (lf 7231844337501482516506) (lf 155659)) (node (lf 855771900802187414) (lf 85765531172892) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14161600707) (lf 119853210615862) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 6051252706886319079432) (lf 15369543845) (lf 15369543845))) (node (node (lf 1269899) (lf 837755301926486044) (lf 7010510435711887654948) (lf 1269899)) (node (lf 26940786663461) (lf 1026915279751708712) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 1053954470105055308) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 7969660049559096819724) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 116557292929076) (lf 7305739412282139934768) (lf 14027071633)) (node (lf 11879702699) (lf 128649974775848) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1103469878763061256) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 7453160227091591118868) (lf 3195139) (lf 3195139))) (node (node (lf 5973155849) (lf 112159514951756) (lf 5973155849) (lf 5973155849)) (node (lf 66524279119913) (lf 981890277923356724) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885013) (lf 1103489672657010736) (lf 16711885013) (lf 16711885013)) (node (lf 3440941) (lf 6789095455934860443670) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3424613) (lf 7674674281662374150170) (lf 1335435)) (node (lf 2617548835) (lf 963856087936040988) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 7822338323837052616762) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 7453223270889304653832) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 9060139048) (lf 7453340379872779288612) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 136347495333928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 116555749523540) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 7231817308207136849932) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 9329049652) (lf 8781532985775163473976) (lf 1220629)) (node (lf 62126769446957) (lf 1035922479140732972) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522516036) (lf 1103483073171226636) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195149) (lf 7010483405318030360596) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 116557561593940) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 1117009263874179124) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 134703328510020) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 6789140491931134230550) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3260783) (lf 738678306127511584) (lf 4630814725)) (node (lf 29140078370853) (lf 837755300114546716) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036163) (lf 9150611983537613340730) (lf 14430036163) (lf 14430036163)) (node (lf 131407546245291) (lf 7231952413996934955016) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1302673) (lf 9060483112) (lf 7969786164642314584102) (lf 1302673)) (node (lf 24741897609229) (lf 102262098051112) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1117010363385905238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 7453223273088327909388) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747780) (lf 9328918582) (lf 7969930299621600002122) (lf 116558702747780)) (node (lf 12550824099) (lf 8412670155297269645356) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1103473178908606496) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522841) (lf 6494001592850987663380) (lf 3522841) (lf 3522841))) (node (node (lf 88521223397525) (lf 119854284357643) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893935505438) (lf 126451354222644) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510338137) (lf 6789032397843495747592) (lf 6510338137) (lf 6510338137)) (node (lf 3195205) (lf 765694406333644822) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3539321) (lf 7674674284960909033504) (lf 581639)) (node (lf 30239724216359) (lf 8634040082585348653084) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027366537) (lf 1053947873035288640) (lf 14027366537) (lf 14027366537)) (node (lf 1067481769849749676) (lf 8781559980984648679432) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3288473613) (lf 981879286095626284) (lf 7969903258232626429990) (lf 3288473613)) (node (lf 792728653582860428) (lf 981901273039798312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 125351842578528) (lf 13893198023) (lf 13893198023)) (node (lf 1941725) (lf 828739303558807564) (lf 1941725) (lf 1941725))) (node (node (lf 5972877333) (lf 102262098051083) (lf 5972877333) (lf 5972877333)) (node (lf 93696104730989123407855638) (lf 9150611975841031946284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270018969750) (lf 1103483074916057126) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3309861) (lf 7674674278363839266836) (lf 3309861) (lf 3309861))) (node (node (lf 2214846491) (lf 125353654616164) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 112156629106742) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 6051207670890045292552) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 7969849206241004863510) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 7969714100451206758426) (lf 548883)) (node (lf 53328528777233) (lf 85768349745180) (lf 53328528777233) (lf 53328528777233)) (node (lf 8338874188302428700867) (lf 1117012562409111606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 7010483398720960593928) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 42334217805837) (lf 954848892238331932) (lf 6789167521225479897124) (lf 42334217805837)) (node (lf 26940786663433) (lf 1116987273641295912) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 1117004865827897420) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856716849) (lf 6124994649384040972300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 117657073008692) (lf 828759094768107568) (lf 3422724115)) (node (lf 11745452199) (lf 1053967664244621352) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1103483072902791176) (lf 14430150867) (lf 14430150867)) (node (lf 3293443) (lf 6051225691885624573972) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 112159515082828) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 1116998268757737524) (lf 8120705081) (lf 8120705081)) (node (lf 50033349713947) (lf 1103500667773452336) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 6125039690877872898070) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3359079) (lf 7674755346455666966554) (lf 1597603)) (node (lf 6644129827) (lf 1053928081825628188) (lf 6644129827) (lf 6644129827)) (node (lf 125907840311429) (lf 9150539925943575281722) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711999717) (lf 7305658325498614562824) (lf 16711999717) (lf 16711999717))) (node (node (lf 7527046286980775231620) (lf 105562176487464) (lf 7969885242734605287460) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 119852807667752) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323595) (lf 1035944470044786772) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 7969687071156861091852) (lf 1859763) (lf 1859763))) (node (node (lf 5704491029) (lf 102263641554998) (lf 7969903268128231079992) (lf 5704491029)) (node (lf 91882494649641645491191824) (lf 918828887084285996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 1103472078591655956) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326221) (lf 7674566191972782178324) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539944263818) (lf 117654187327499) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 117655261069364) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 134703462727750) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 7969732112650693017622) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 7453232291282698944544) (lf 13221568645)) (node (lf 55528894275589) (lf 9150503880653881835548) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027382981) (lf 954868681635692608) (lf 14027382981) (lf 14027382981)) (node (lf 131407411765419) (lf 7969822176946659196936) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433739) (lf 125351036780555) (lf 7453313359374526644262) (lf 1433739)) (node (lf 1351104630041640972) (lf 981890277923356712) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 9150611998930776129622) (lf 5436465223) (lf 5436465223)) (node (lf 2023655) (lf 7969741114352389636108) (lf 2023655) (lf 2023655))) (node (node (lf 3691241495) (lf 9329049654) (lf 3691241495) (lf 3691241495)) (node (lf 1387139475112869924) (lf 8486466138791496826924) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511432038939215151126) (lf 1103473179177041956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277083) (lf 7453232284685629177876) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230805) (lf 126452897726560) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691405471) (lf 963872580610506806) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338081) (lf 5534689829625983565832) (lf 6510338081) (lf 6510338081)) (node (lf 3211591) (lf 7453277321781414592534) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3383707) (lf 7969849211738563002400) (lf 1630343)) (node (lf 56628540203047) (lf 85769423945756) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777873) (lf 9150611986836148224064) (lf 1777873) (lf 1777873)) (node (lf 62129856897071) (lf 5682263784414951669772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957257) (lf 1053936877918584843) (lf 6789194546121779052586) (lf 5435957257)) (node (lf 1062946280693858444) (lf 116555749425192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 1117019159478976608) (lf 1712209) (lf 1712209)) (node (lf 16510730430) (lf 7674755338759085572108) (lf 16510730430) (lf 16510730430))) (node (node (lf 3825393673) (lf 954868679756480523) (lf 3825393673) (lf 3825393673)) (node (lf 1515577) (lf 116553870131252) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1103492970520854566) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260711) (lf 7969849205141493235732) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 126453166243942) (lf 2080595991) (lf 2080595991)) (node (lf 106115624272032) (lf 1117004865827602486) (lf 106115624272032) (lf 106115624272032)) (node (lf 15772442819) (lf 6789077433839769534472) (lf 15772442819) (lf 15772442819)) (node (lf 3293521) (lf 7453376400973216923670) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 7969732114849716273178) (lf 1138821)) (node (lf 106113677910173) (lf 1116978477548240924) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953868503918561476612) (lf 7516979254) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13208400242012121219110) (lf 7969714090555602108424) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000834017453136398098442) (lf 85768349646859) (lf 765702102915039268) (lf 81000834017453136398098442)) (node (lf 31338833158153) (lf 112155286732840) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634058124478226456714) (lf 963886876006727764) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811091) (lf 7231799293808627335180) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 6442876939) (lf 7674755358550294872112) (lf 12013707411)) (node (lf 16040452263) (lf 1117021358502264872) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1103496267042521096) (lf 14698602707) (lf 14698602707)) (node (lf 3547567) (lf 7305604288900155785236) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 963886877818667092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16644571321) (lf 112157702848564) (lf 16644571321) (lf 16644571321)) (node (lf 1558295504352788506) (lf 1103492971728814136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326257) (lf 7305631311597431685142) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 6125057710773940551712) (lf 1409359877)) (node (lf 15235063971) (lf 954848888547098652) (lf 15235063971) (lf 15235063971)) (node (lf 47834057990211) (lf 8486484160886587736122) (lf 47834057990211) (lf 47834057990211)) (node (lf 16644882660) (lf 747672311242735624) (lf 16644882660) (lf 16644882660))) (node (node (lf 385035) (lf 116553870016519) (lf 936838888755429412) (lf 385035)) (node (lf 6862972516324592599178) (lf 128649974431784) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301325) (lf 8412697199984778100822) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007269) (lf 6493974566855176880140) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 116557292929078) (lf 7453367415764194721854) (lf 46732801187861)) (node (lf 105564995961004) (lf 94564442882092) (lf 105564995961004) (lf 105564995961004)) (node (lf 9002984002601856041108) (lf 1103490770289606676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 6789140490831622602772) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 1035945571368353878) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 125351037239348) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690001999) (lf 1103512765085892696) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522875) (lf 7305658333195195957270) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3506547) (lf 7453250305681208459296) (lf 11074183301)) (node (lf 125905692565637) (lf 8486457122796149047324) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335815) (lf 9150548936441364922432) (lf 14564335815) (lf 14564335815)) (node (lf 1062978719843958954) (lf 7453367386077380771848) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695879) (lf 9060614184) (lf 8781478932684030279718) (lf 1695879)) (node (lf 130304007577771) (lf 954875276826345512) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 119854284406874) (lf 6375989323) (lf 6375989323)) (node (lf 8120901689) (lf 7969759128750899150860) (lf 8120901689) (lf 8120901689))) (node (node (lf 118208171532435) (lf 864793387331960843) (lf 118208171532435) (lf 118208171532435)) (node (lf 1387139475112755220) (lf 9150566939844758159404) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135804250415303) (lf 1103489671851704356) (lf 135804250415303) (lf 135804250415303)) (node (lf 3440925) (lf 7453250299084138692628) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682637) (lf 9060614240) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 1116994970222805046) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 6124985639985762959368) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 7231952421693516349462) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061023700435124228) (lf 85764591550475) (lf 7674755349754201849888) (lf 9740061023700435124228)) (node (lf 88859811120685952419553286) (lf 1116978477548830748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 972891882010476680) (lf 8486457149184428113996) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13503521126143398363182) (lf 6272559594774731063308) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9731940489) (lf 9060139060) (lf 7453313361573549899818) (lf 9731940489)) (node (lf 4228259887) (lf 117655261069352) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 1035953266137808996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 991345) (lf 5682272796012252938260) (lf 991345) (lf 991345))) (node (node (lf 3825475605) (lf 105559559241739) (lf 3825475605) (lf 3825475605)) (node (lf 66524279136309) (lf 126450682740788) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901719) (lf 1103512761730449446) (lf 8120901719) (lf 8120901719)) (node (lf 3457321) (lf 7969885233938512265236) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 128652189499498) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1035944469373550646) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542276) (lf 7674521149379438624776) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424597) (lf 909809594409762838) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 6051252716781923729434) (lf 286725)) (node (lf 10671579287) (lf 136348770959472) (lf 10671579287) (lf 10671579287)) (node (lf 6644392003) (lf 1035945568885194806) (lf 6644392003) (lf 6644392003)) (node (lf 125909316706469) (lf 6789095448238279049224) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 85765531074571) (lf 6272640672762163413028) (lf 352267)) (node (lf 126455045701766) (lf 954857684640038952) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291233317385855918090) (lf 9150566957436944203852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040943823) (lf 7305577262904345001996) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879456905) (lf 105557411659787) (lf 7674755355251759988778) (lf 11879456905)) (node (lf 4228243495) (lf 119854284357672) (lf 4228243495) (lf 4228243495)) (node (lf 114912791199888) (lf 1117021358502314090) (lf 114912791199888) (lf 114912791199888)) (node (lf 794689) (lf 6789077440436839301140) (lf 794689) (lf 794689))) (node (node (lf 3825475593) (lf 105562445316160) (lf 3825475593) (lf 3825475593)) (node (lf 8120639543) (lf 102262098051124) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 134701583679530) (lf 14564384981) (lf 14564384981)) (node (lf 3260715) (lf 7969930269934786052116) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3514795) (lf 6789194537325686030362) (lf 1335431)) (node (lf 105563922088080) (lf 85765531271196) (lf 105563922088080) (lf 105563922088080)) (node (lf 14295867589) (lf 1117021358502264886) (lf 14295867589) (lf 14295867589)) (node (lf 16577847527) (lf 6789140484234552836104) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093893) (lf 94560953106443) (lf 7969786163542802956324) (lf 112710479093893)) (node (lf 1400875) (lf 125351036878888) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1026937269984690260) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 6051225687487578062860) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 126453166161972) (lf 7453367412465659838520) (lf 12013756563)) (node (lf 62125695688745) (lf 963864884029063212) (lf 62125695688745) (lf 62125695688745)) (node (lf 8043744303020015894674) (lf 1103472078054785036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293449) (lf 6125039689778361270292) (lf 3293449) (lf 3293449))) (node (node (lf 120407194837147) (lf 116557561462868) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115755) (lf 1035944469373550644) (lf 34638576115755) (lf 34638576115755)) (node (lf 120960977551514) (lf 1103492972131467326) (lf 120960977551514) (lf 120960977551514)) (node (lf 3506485) (lf 6125057705276382412822) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3539307) (lf 7453223284083444187168) (lf 4630618117)) (node (lf 15235113123) (lf 85769423601692) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854511622) (lf 102262098362426) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1630363545428901930) (lf 7305703361494888349704) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81605370723245044590002182) (lf 117653515862027) (lf 6789194543922755797030) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 963872580610506792) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 1035945568885276758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 7674566187574735667212) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 119856096297014) (lf 7969903274725300846660) (lf 116558702747794)) (node (lf 3691421747) (lf 864785692898099244) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 1103492969447112726) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293463) (lf 7674584206371291693076) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305635340) (lf 1117010363385823243) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576148527) (lf 1035953265466703924) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 6124949611188743929864) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3350935) (lf 6494019608349008805910) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3449251) (lf 7969786161343779700768) (lf 73735)) (node (lf 1026915284114751620) (lf 963856088607408156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630345) (lf 9150566950839874437184) (lf 1630345) (lf 1630345)) (node (lf 15906676941) (lf 7674755336560062316552) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 94567328546860) (lf 7453376409769309945894) (lf 1187857)) (node (lf 130304007577765) (lf 112157702848552) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 1117012562409291866) (lf 14027448523) (lf 14027448523)) (node (lf 1121531563521802424) (lf 7231952416195958210572) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214780949) (lf 963872584167505978) (lf 2214780949) (lf 2214780949)) (node (lf 34638307581975) (lf 8486529189186280128556) (lf 34638307581975) (lf 34638307581975)) (node (lf 972895731106496662) (lf 1103512761596231716) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277089) (lf 7231952420594004721684) (lf 3277089) (lf 3277089))) (node (node (lf 990878240020267148) (lf 136348770959456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953509409) (lf 1026926274868150326) (lf 35737953509409) (lf 35737953509409)) (node (lf 6913024035) (lf 7674512142180183867400) (lf 6913024035) (lf 6913024035)) (node (lf 3342667) (lf 828744801116946454) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 7305631313796454940698) (lf 286731)) (node (lf 1318945) (lf 837755296490520604) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1026940568519524406) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 6125039683181291503624) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1400971) (lf 864776894657298443) (lf 7305658340891777351716) (lf 1400971)) (node (lf 31338833174565) (lf 1035922479140667432) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410282221763) (lf 112157703012428) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 666609716973174796) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14027202705) (lf 116553870114827) (lf 7453313364872084783152) (lf 14027202705)) (node (lf 11879702695) (lf 7516979240) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1103472077786349576) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 7674521155976508391444) (lf 3227907) (lf 3227907))) (node (node (lf 10330428900450144256008) (lf 1026932871938015243) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 8120639541) (lf 105559559241780) (lf 8120639541) (lf 8120639541)) (node (lf 136354006221012) (lf 1103490772168654896) (lf 136354006221012) (lf 136354006221012)) (node (lf 3457325) (lf 7453178242589612261398) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3457381) (lf 828747000140202010) (lf 1597579)) (node (lf 2885984291) (lf 981870486713958428) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 7896125300132025040954) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 7969732104954111623176) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 3624206347) (lf 7969849213937586257956) (lf 7526974222789667537028)) (node (lf 90068884532267570048622602) (lf 102258474139688) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495237412451287052) (lf 1117009263874277460) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 7305604284502109274124) (lf 2023635) (lf 2023635))) (node (node (lf 3556941843) (lf 136348502523956) (lf 7453376419664914595896) (lf 3556941843)) (node (lf 62126769446953) (lf 94565516607532) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531272257522515988) (lf 1103490769752735756) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244301) (lf 7231844334202947633172) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 1117009263874179083) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 117654187327540) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 1103512763743715396) (lf 14832853197) (lf 14832853197)) (node (lf 3473719) (lf 7231862349700968775702) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 6494001599448057430048) (lf 9463472261)) (node (lf 55528357437477) (lf 9150449837458353291292) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430101703) (lf 1116994970223247418) (lf 14430101703) (lf 14430101703)) (node (lf 130307900137643) (lf 7305739390291907379208) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433745) (lf 6442778635) (lf 7010591501604692099110) (lf 1433745)) (node (lf 26941055082509) (lf 1116994970222805032) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 8486529212276024311894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2040055) (lf 7969732107153134878732) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 125353386082358) (lf 936859779476357194) (lf 1237015)) (node (lf 12550824083) (lf 954857686519414828) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 1103478676466827296) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162395) (lf 6789149498030877360148) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 1117012562409111563) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417495893667069982) (lf 128650377510964) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018337) (lf 7231754255613330292744) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227973) (lf 6789194535126662774806) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 3187075) (lf 7969822190140798730272) (lf 1122439)) (node (lf 56628003282983) (lf 963856089681149980) (lf 56628003282983) (lf 56628003282983)) (node (lf 1777861) (lf 105560633245760) (lf 1777861) (lf 1777861)) (node (lf 1957999) (lf 7969930263337716285448) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 94564442800139) (lf 909818390502785062) (lf 5435957261)) (node (lf 1062946280693907620) (lf 116554675683368) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 1117018059967332448) (lf 16040714443) (lf 16040714443)) (node (lf 16376496348) (lf 7453340366678639755276) (lf 16376496348) (lf 16376496348))) (node (node (lf 2214780937) (lf 102263910432826) (lf 2214780937) (lf 2214780937)) (node (lf 93696104703966975552176150) (lf 1116987273641852972) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108003719927611542) (lf 1103486373450989606) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162407) (lf 7969822183543728963604) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 1117018059967332363) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 1026932871938015286) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 7453367393773962166294) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 6272631660065350516762) (lf 548899)) (node (lf 53330676293661) (lf 1026906483658653724) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 125351037239350) (lf 1613893) (lf 1613893)) (node (lf 65428391780391) (lf 7231844327605877866504) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 80999653353768227677749252) (lf 963856091493089308) (lf 7010528450110397169700) (lf 80999653353768227677749252)) (node (lf 31338833174537) (lf 3624304680) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314768067) (lf 963886874932985940) (lf 129207314768067) (lf 129207314768067)) (node (lf 7583965233) (lf 6272568601973985820684) (lf 7583965233) (lf 7583965233))) (node (node (lf 1812127763) (lf 119852807651339) (lf 7453340386469849055280) (lf 1812127763)) (node (lf 12819226795) (lf 125351842578472) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 1103489669972656136) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 6125012668180596998164) (lf 3318163) (lf 3318163))) (node (node (lf 50029859676187) (lf 1117004865827602443) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639529) (lf 954875276826345524) (lf 8120639529) (lf 8120639529)) (node (lf 1558297154224275530) (lf 1103512762401538096) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 6272613643467817746454) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7969903251635556663322) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 85769423585308) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 963872581281824826) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 7453232278088559411208) (lf 1892581) (lf 1892581))) (node (node (lf 139275) (lf 105557411561483) (lf 7674755351953225105444) (lf 139275)) (node (lf 129204227498147) (lf 6442893352) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 1053958868554301524) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 8781343810401557757964) (lf 1728691) (lf 1728691))) (node (node (lf 3556941829) (lf 102263909990454) (lf 7969930289725995352120) (lf 3556941829)) (node (lf 106114751783085) (lf 954857684640120876) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 1103473178103300116) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 7969714097152671875092) (lf 3162383) (lf 3162383))) (node (node (lf 8043618171440365453450) (lf 117657073090646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 1117010363385823284) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 1103512763877933126) (lf 14832738461) (lf 14832738461)) (node (lf 3440955) (lf 6494001593950499291158) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 7674593220167616217120) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 7896161312436369653788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564253893) (lf 9150539929242110165056) (lf 14564253893) (lf 14564253893)) (node (lf 1071986469458690250) (lf 828737104535552008) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695883) (lf 126452897726504) (lf 7674674288259443916838) (lf 1695883)) (node (lf 1351106279510409228) (lf 105559559241768) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 8634112172065223917654) (lf 6376005711) (lf 6376005711)) (node (lf 2023639) (lf 747674510265991180) (lf 2023639) (lf 2023639))) (node (node (lf 5838725143) (lf 136348502523958) (lf 5838725143) (lf 5838725143)) (node (lf 1387139475112869908) (lf 9150548925446248644652) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 103367511405016791359471638) (lf 1103475378200330276) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293467) (lf 7674593213570546450452) (lf 3293467) (lf 3293467))) (node (node (lf 121506572230797) (lf 126450683084811) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575611) (lf 981886979388424246) (lf 12953575611) (lf 12953575611)) (node (lf 6510288977) (lf 5682263782215928414216) (lf 6510288977) (lf 6510288977)) (node (lf 3227975) (lf 7674638250666331865110) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 9060024331) (lf 7453367399271520305184) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 1116978477548699676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335753) (lf 1053947873438023744) (lf 14564335753) (lf 14564335753)) (node (lf 61030076833839) (lf 5903624713299868942348) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 94565516541963) (lf 7453277332776530870314) (lf 3288604689)) (node (lf 1433647) (lf 1117009263874179112) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 128650377511008) (lf 62127843434573) (lf 62127843434573)) (node (lf 2015422) (lf 7969903243938975268876) (lf 2015422) (lf 2015422))) (node (node (lf 5972877321) (lf 963875879145439243) (lf 5972877321) (lf 5972877321)) (node (lf 35737953558581) (lf 117653515976756) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 1103496269055787046) (lf 5973401685) (lf 5973401685)) (node (lf 3309863) (lf 7453367392674450538516) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 1117019160485757030) (lf 4228112411) (lf 4228112411)) (node (lf 106115624206496) (lf 963886874261880886) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772442787) (lf 7010438362724686807048) (lf 15772442787) (lf 15772442787)) (node (lf 3342673) (lf 7969885235038023893014) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 6789149501329412243482) (lf 1204357)) (node (lf 106113677893777) (lf 774704901304713244) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940561512599404548) (lf 136347495694390) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13208400238163494748198) (lf 720650713478463496) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 85771235885084) (lf 6789194542823244169252) (lf 95118293082253)) (node (lf 31339370061833) (lf 116553870114856) (lf 31339370061833) (lf 31339370061833)) (node (lf 8634058123378647646346) (lf 9150548947436481200212) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 7453160222693544607756) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 9328918580) (lf 7969903263730184568880) (lf 14161191059)) (node (lf 16040583343) (lf 136347495825448) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1103500665089097736) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 7453178241490100633620) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 981901276059746388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2031801) (lf 1117004865827602484) (lf 2031801) (lf 2031801)) (node (lf 121510733439179) (lf 1103496270263746616) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375413) (lf 7453205264187376533526) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 6493992592248802672672) (lf 2483101701)) (node (lf 11476983971) (lf 963856087936057372) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 981886980865081402) (lf 56630151012419) (lf 56630151012419)) (node (lf 1925227) (lf 6494019600652427411464) (lf 1925227) (lf 1925227))) (node (node (lf 647179) (lf 116557292929064) (lf 972867685774458916) (lf 647179)) (node (lf 8633859947400709554314) (lf 7516635176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 8486484176279750525014) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007253) (lf 6789122472035066576908) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 116553870131211) (lf 7453376422963449479230) (lf 117108525670547)) (node (lf 97318457409680) (lf 1026915279751790636) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002017000365523092) (lf 1103496267847827476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 7010501419716539875348) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 1053959969877868630) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 126450683084852) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690001951) (lf 5460866824533992112136) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211583) (lf 7453232285785140805654) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221666949) (lf 3539315) (lf 7231916398394055458848) (lf 13221666949)) (node (lf 94569074278532) (lf 8634031075386093895708) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712327) (lf 981890278326222912) (lf 1712327) (lf 1712327)) (node (lf 1071985919098699946) (lf 7674728314962298044424) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433759) (lf 7516520459) (lf 7453340380972290916390) (lf 1433759)) (node (lf 95119232770189) (lf 981896874993221672) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 1117012562409160794) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264353848) (lf 765688908775505932) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 86871553228934) (lf 918836583665713163) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638441930791) (lf 1026915279752134700) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 1103490771363348516) (lf 119311441649815) (lf 119311441649815)) (node (lf 3473693) (lf 7969759133148945661972) (lf 3473693) (lf 3473693))) (node (node (lf 121506572181645) (lf 7516979211) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144299262110) (lf 954868679756480566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 6493920521460625080328) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 7305739397988488773654) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79174032212100) (lf 85771235426332) (lf 7969903254934091546656) (lf 79174032212100)) (node (lf 88859811120685952352403462) (lf 94561490010152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 954875278705459276) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 6493920523659648335884) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715085) (lf 9328574516) (lf 7969822195638356869162) (lf 10805715085)) (node (lf 7449485359) (lf 1117010363385823272) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540220432) (lf 9150639028225121796196) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 991329) (lf 5903633724897170210836) (lf 991329) (lf 991329))) (node (node (lf 5972959253) (lf 1035933476472012864) (lf 5972959253) (lf 5972959253)) (node (lf 35737953558569) (lf 7516635188) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769429) (lf 1103478677137915946) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522857) (lf 7674755343157132083220) (lf 3522857) (lf 3522857))) (node (node (lf 6375858207) (lf 1117021358502264843) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 116555749425206) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542244) (lf 7969669054559328321544) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473749) (lf 8781559988681230073878) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p34307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21843e052e3a21e0a5472852e18b561abc37b52dfa5ba3efc1b090d4a5bb0d9c1af8fe08fcf1f1c3f352db8e561d3e437874ea5b301cc96bc20302bd4aee03992baa5ab080c07252d388a215aa8f5c10723d548d691a82b0a2bb023c8ae52d181f6135c063473d8e7a031a967c04f22e14b36027806f23e54b2e0299170a59306ec0ce518f80a6463a963c04f231d4b16013802100fd481e903809aa5834b040af52c380e20584960c01f23a54afe1898340a57b1a5427f52bb8c560a1295cc7d30e3d1c5e03380890e2e4a5295bd1fb0fa94ad60dd8220a567216441b52b1880649fa957c30123cd4ab608792a8a5571f543f0c8710fc14aa6047830d01c91276048849ca54f042c11152a58ba21712951c1012541128604884a0a54301cc18780e4a53707dc042929aa53f034494ec0e3067d4a6e08b836724114a3e94784a0a53300ec04d5297a45a1e1294ac4d300ce100c221529380ce110a39dc73b018d4a463f684fea51f00a4072473b8e764a36916807c8e831d04063528b858e0cfa944c0cd250f037c19f527f8c8212228b3c5d322cd1cde39b80c6a3d347a413c4873a4fe031a42cc87310b21a8a942c05d02854a0e1d483caa503174c280527f8e7a1f0e42787c2a4fb033493dc0df068147d6163833a8e1b006406391f50e1949e641187888f9f21843e7527784720bc23eec7c70fb949d61f58340a4e71f144118756a4e3471c91f5207a40e031a937c05905be08e412f526d8e72031a8fbc3a9018e47dc0ce5167818e14048b38736a4d704648ec5269a45a1cba155c3a90555499e28785bb0b31476e03991daa4cb021c155526382160fc45d447a190e61e823dac8730f6949864278786a4bf01bc92ec05123a549060379240a4b71b941d1525982160d0292bc7f70f8e1cd292ac2ad24a7025c928c78910461cca5d4c30f0681297e045810105ca489a51aca5f175204d451a4a5f826604ec52f4283861e0a0a927c2a1249b1e943bec8550ef947868f0821aa4971b941cf5249819a036490651db861e476a408c8731021491e39f80c68ff721cc3fd524586920d5a921c34907594906083920ca3071e048c18330a44b08c491291e6a47f0d241aa523d81fe477a91dc4eb01c9476603891d8a4730fb40828220a4570d249155237855a48d606391f50f0548ce4378780a46308c430c827ea45f21843b9522d90c21c8a904c069018e48240ad522b86aa47041d647b390ea1eca914c783241e0cca3d0c7a106a91cb6438872ca3c7478c19951ef8d4647bc414522780b202b290bc08700d608c490b9225855a1dc4911c8710f0548860359216a43f07b40df80c70132481e39b886f0e551c66027805103cd1c5e3ee80c70e321d02385c76f0eee1c2c38b871f0fb6481a90ec73b018d481e903807ca437031c221873b0faf21843eb52198eee208c3ed5217846209e290ac1d90441484e201855308910cd619a80c6a423025c198872d241f21c43cb520d80a201fa905c09109ce0392904c74310c21cea19ac73f066a1e6e38b879aa40f002422151df811607648ef52058636480e0398282a403213c3aa51ff84a233128fec86f0edd47ee43887508fa721bc3e9471189aa01b40fc80c70e6e1cec38587110fda1f5c27e85bb088147e606391f78ea247d64388738a3c3031c8f08764836b02340da51f381fa01fa8f8c11902bd1d163a2884f0ee947be43a885684d3023c13451ed8e2e1dda8f5c04f00fd20fe439883ea3d31ddc06387170e7d09a618b82c084c309840108268837302340dc51e7846209da0dcc1210371479619891e3818e1e548f0c86f0e6d477e02b80aca3bb01cc18d91db846e0a0a8ecc20b02bd475e29b8148a3ab008c01a825ea3a7041403f51d1811a06e23d8c6bf084e16cc29c471d8e3a1ec28e0d1c10f65473e12082430d71467e2db919ea39b05641388fc2a397028426751c9833607128e3c865238b21cc3d051c3a2fa00da3d5c8750f55470643a879ea37f143429751bd8b5e1bba8ddc15906d946e61a3827106d5216e42d86a2a36f1d743fec8670ff9203e40788750eb546d636786f48e9704341fc471b8e361d2a8d9c817104e1eea8d8c7f9235f21d440751ad8ff2201643a8804a35704cc1ab51a987760ef41a682bea34f0d5c8d2c75d0f47219c3d151a3806200cc2fc51a1848e0c6415f519f843e02840f2519d8d9a15ec0ac8554a3370c5c15e5199862a0afa8cbc5b30cce10c426245138a1a144c8cac41d00321f2c4378708a327142c296519187ae0eea8c7c06f020e01fa8c6c225044608141f9518b823a050a2b6c40b0ad9462604884ed081612828c3c119028546160a1803104c9460e4378794a303034407082228fb31f6442787448c5b188c31686b8a2ff035c06e8036a2fb08ec11e86b8a2f704141018220a2f3047c29351778dae33328bac10522e7080c1115171820a206e037807e845321bc40d422584520334112516f8cd61bba8b6c6bb0d9e1b9a8b5c10b07e20d028b4c4fd0fa6459e43787ec8adb024427684988acf15b43578566a2cb024420484b109ce12628b1c66b22c31aa48afc5b70ddd457618c82c0a2b708fc15e51598902191a415c8731055455e240859ca2ab45546568575199545562bc857f1939454e28c851b006d0a2e11f83150515165e2dd850f0b2d0dfe138837f0541) (ReplayFast.packedGroup 6 0xe74038807f2052432c87b808503ee0ea4183823105621e24411875716763b8c608922520c606fc8e9811325823d8a912c07125ad30460428111023206740e08f6280ff0e7417e8c11244a4094042877320ba03dc1f18b3b1db606fc03f803900a6426414682cf242101fe038807f02324b06924815e80ff3b6c82e80f7204a02140358f5d008601fc084846708e6441c882910309aa12ac90f446189ae138423052b58cd60bba912c06b05fa01c404382310ee62cec9128eb1202203b416581f1055a1e0c43887390f2e031c907828d2036014c03f928d8212119c81a84d520654a0e07682cb037e494a912c2fd046249cc0389225051a057c066924900fe497402991d302263d12939c1110232474c92ed25d037e06f4744525d9d8a0704799522585fa021c11883a905621e0c43887bf03ee489416592e51d89489617e808707520ac43c188710f2e483c76280ed24a6070491280511e65494e04383a905621e24411873323a6001404b520f85fa483a912c1bb1d8a07048c38f32a41f03dc1f18330a3e70ab43c1878910e2208c3cb87330662025c1f092b4a3bf0b2c1648ecca3a7021c0fb83a924e60672608c2fd2186408404381f707521dcc82a80f716763b4c16581bf055e1e2441187330eae489259dc04f00e247ca3bbd20f0f051dce0388203258110fe00f9170887b494c157439d873a10f486f9117206244047f4806b05f602140fa8231087e41cc07b92cd1dde0b2c0df82ad0f061e2443888230e721ccc0638097008e1d1e89e846d08b6450426a913e887f08c408b81f5010a0bec03592cf1dde03b416582ad0f0621c439c80c7087e4b2c856443f85f6021411882cb055a1e14430870f00d60a340229217003210fc233913e8e87013c8e9443d887a40a486590f71faa02140fb83a9060e08c41b392ee887b0bf49668b3b00d61d0c8128fc91db602140fb811706ce03b421e909900a64b2c82e81730e7f442427bc08500de01fc084847108ca441c88191050956011c26a921e887b03b4035822d051a0b3c02282770eee1dbc411886f0e7e1c5439987470f2a031c00c809b02b60ccc21e84f708c3441423091068e870bf4043823118223e3c74f81f7075203b416582b10f0a1e0c3c4886110e2208c3b987970e661d5c3a191df1f3e06fc912c097000a06728efc2cb01da4b2c7d8828d06620f841cc4c118462021c17e81fb06ce30448ef8eb120220b2c1f182ad25e21e0a8efc36703f608c4043806b05fa0ea415887850f06218443887730f7e479c941829307c20f8c1cc906a98230d9c118808700d60bf46088eb105960ab43c288610ee6479c146917100a6406a608c36703f608c404382fd07524bba59dc2fd00de430c8108fbf1da6021c0fb83a9022e0b2c157878910461d5c0ce81bf0382415492e8f548e8701ac17e92df1fc20a4c8f3439d873a1d0c86f91172062440472c8fe905f60a54042823101e605bc0b490731ee603fc0ec91df058e0ab43c188710f2e2cec1984873810a4a323a1c39d0e86432c8618e3720423efc04383a903ee045c608819d10e606ec17e80ff244e1e0c43887bf2449489e043808b05620abc11782c7244e4242608c3a9010e0bf4608487382de41522e0c5c102b61d1c97383d08b83170443983d098231d544278787055e05bc0b482c720aa48f47aa4743873a01ac183874306ce3e3c7ea8dfb1f9202140fb8295075208c415887850f06218443887230e7230447fe52e587c60f32970c085037607640ce81131e19304607980c725a213847fc8ff508aa3fbc3e2c04100f91d0e183806b0e86382481490251f1e0a54043823102de479c808877302d2218478f8785247a0b1c1564743860e02140fb92f3011643dc7e48e4102de03cc82e80ff02d23d740ec8057247a02bc33587430f8a08923a1d2e10dee3044356865c873b4b941ce87432196430c71b90211da60bf404383a901e607dc01d82cb055e1e0c3c4887110461efc3998097037606fc9129054a5eb05dc87652eb85fa0f32912c2fd079a2cee1f082248e870d9c9758f8e873b4b9491292e5167602140fb839d2196430c76982fd07520b2c97682ae873b07dc042806b060e0e7472490f71faa3b8c1d48231022e03a401d82b10f0a1e0c43088710e1e1d0c3b987390032056c13f80c707f610fc2a1861109a2446c229c07508a50e7618381f7010a0e74979c3a904624bbe15892ed8f0621c43df83d0873b3f2472080f30f8a05d487e86f70d9e0e723e2c3e12216045c183806b03ee02141e787c10f8a218441187430e7e056c2e080c6a5cb437c88b903122023964777806b05f60214118829501e600ec16592e905592cee9778b3b244b408470490291d6240940358307052a020c165922496774bbc04281f725da07dc0428307167643dc7ea83a90462045c946c1a124e749841584b3b860e01ac0fb8b3b07c249cc14a80f325ca3b6c01d83cf251a1f02939c1f7010a39046fd83a92506045c93981a0a5e321c43df83ce98274a343a94b3ba5c230445f18c13065a2cec332865d0d5a1bda977d2ef20420d9c7c752ef810a07dc97592eda196430c7df8ed305fa0ea408b82cb03420abc930d2610ea94bae042806b060e0d9c7ea8dfb1f923a7c14a80f3075208c401d82b125d34a343c252e790461f12972c30700d607dc94191e70ee6)) (q (ReplayFast.packedGroup 6 0x218604492b090bf13942e4485d860e4a6a42dc06d2461215e26e921290ab16d48c6485380ba4612428c4d52525213e041929890930c0490b484380ba097a03ec06700f90676042819c84ef01ac13b409b8106026a156c0870559067e042819e834302140d0444580da1112221c06d0885025e0418096890b0224242444180da1102224c06d0891111e036844684f701ac13d427f80d609fa13cc06b04f109f6035827c82b701a40ad44838112120a243c089090d02660418098813b020c04e42b1810e0ac2244c08909110abe04382ae907b01c4906482d90ce216a404c8671011209e433882c8e1f2184387476b90c21daa39bc86f0e6d1c2643787088fbf21bc42447c990de1f7a3dec7c90f791ea63e487a88f271f243c9477f8f921dfa3b1c7c90ec51d363e4874c902f209c40b480b904e202a400c82710011fae41387ea8ec3209c3b0483990aa210a41ac85510711fa642a87e8905f2154417471590ea1c52412c8751079208e43a88348f8f1f1c42948218f8e20923fbc7c70fed1f463e387d08f9b208c428476d90461db23e2c84f10411d9e42787668f1321c43e6476990e21da2351c85f0d451e0e42e86a28e2b215c35140198e2a0062389c71300311c3e38780188e131c2400c476f875207dc18183ca8ea301ac957428380e60a0a3a3c20524711d0e04791a08e73023c8cc4723811e466a373c05d231512660488498816b022c05a40b1811602c224dc0910935127e048849e850f01cc143428580e60a12144c07305110b1604782c4857b023c15e42bf811e0afa160c08f0581183e047915a8587023c161453b8d7e14ea0afc07102bd05960388164815f022c05740ad811602b2059c08b0165058e038816282c301c40b045418d7a183a29fc6bf0a8114f635f853c8a731afc29c44558d7e14fa20ac6bb0dcd06ce04681b2836302340d841b7811a06da145c07305150f8e0ec92c0873b12fc37740c7863e48ea03fc39d00fe437c88b9031220201ac17d808504620f8c83981ed01ee105477782cb037e0ab43c1878910e2208c39c8733018e025c01d80470e8e396220ad11707c641cc81881ed2202021459d8e5902f610547b9443da3060ab220ac0f71b4e451421e82c7059242b40c48415228510f614a823105f601ac15687850f06218443887230e72031c96884e1228244fc22a87c522790f8e88082312062021488b82fb23e23dcc1f18eef01da0b2c02181c124a90f8e8f88f7320620f8c72c9117040601c40b2843d03f2451221ec03d052a03cc04282fb00d6060c8a1855f227e1e3c8a243e380e21d0a03fc39d00fe1d441f190291c92364486590f71dc602140fb8307075208c407482b10f12208c3ab8c11244a418c0df92c924a63d8c16382cd214a105497543e385fa1dbc1f190211c123ac48129011052a020c1658231055a1ddc90743e385fa021421e92271c82361476d905d01e60a5401d83e3037e05ec9088f5d058e0b3c84c81892212105602e811900e2057c0b180d30abe156c2b0814922fa14dc13380370bda1052913c06b03ee021417e8071075208c493982b102c61e143c1886110e21c8c39c922701e6031c14a80f300d64bcc7628ef90312138477b855f1de5489e17e8e192506374221ec08505fa430c71b90551da60ea407981bf00760b2c21e476f8ede409486192271c811dbe8f882fd010e1dbc78f90211c123ac401e823101e60a5416592e905591dbe8f8820305fa01c40fb83a925de057c17e8087075208c4158878510c21c8c035811123a64bc407982950ede3a24979c03b00f94bc66f281c11ba14bbe0438ed31eaa0b2c08981c1055e49840ce51f18406475e03891f08ea301fc1ce87512052392486590f7010a07dc1d48067060e08c415887830f1221c441187390eae475c83180f1018e4b247b1811900e2058c89084e12236157c975c189223d4b260428113037a06728ebc0710406057c0888c128ea301fc1ce8751204a430c720808503ee01ac14a92c920ba05ec8eb8f5ca3cf17d401b51d78232015c17e807102c6062488491e70082475c88152e58cc61bba964d0c3244f080c038815f02323d7401e8165052a01ac0fb808505fa479c0c19108a3cf03cc2af910522161e3e270873a8f031e943aac8550f1d1d4603f839d0eaa01c43a887811c1240440bd8f1f0232058c08c8057029206242c390368f0308c4035808705fa07dc1d482b10f0a1e0c43088710e461ce43df878101e60a5406391e707c6420496884e120fa41e422a87c520ed479e0fb92ea8f0307dc17e92e51c311dbe01e807c8ea3021c17e80711c6e408482a80f303ee0ea40bd8f550232057c0b180cd21de1dbc43887510f060ac4913801325911dbe0338739018e1384873855f031243b23aac07f073a1d54118820305fa01c40af8031003e044408c8c1325de3c7a1e4c23100d6021c03e871f10de1dbc3c091e707920ac2977c2031a924b040ee8e09007a0a54079823101fe021c17e808b25d20ab416382c901624bbc80d52e980d64ba2609c0ff23a606ec111475580fe0e7471b9021040601c40af81191eaa044400f8031075207dc6ba80ff010e0bf40458c130536424496081bb03ba06743aa884f0f0e0abc16380b125df098c96bc6670ddd304e01e8111075207dc0798067010e4b040dd8c1303394b0607f822280ff) (q (ReplayFast.packedGroup 6 0x49e415682c7059202b40588e2d03be4bfa83cc4d71cd539b602b881a8cf71f3433d4733a5fa3dfa388c0f703da08c403582f9010e1c4406780cd01fa040c6f28e67037a044c93083a502ce05fc6fd8e6902ca0f7c2af83e11cc239ac27085d323c11c46107823105f21c4415682c705924b347168059015a02c42db81e28e23022c07b81ed00d60be4043922324f249b49668de502ce37ec038820b0e2239ac2728e6c8c0f002c11882f900fe0abc1468293052a181c83c8d531d8a3864823906b059603b402982ad24f21ccc96490e3037611cc04b804720ed41e614a8293051a08c483c925f25ea4b8a83cc2f920f23ba47b582cb01da07040219272a0f30be485b82ad24f21ccc8ef80fb01da41e423c8dd0a3bf4b448b892cb0e8e00e49818ecca16f0b2c8ef92cb1ba141e673392cb216d181e14a929b25f20a4c96792e2855f002c11880870c0e03cc15792eb055e181c005807f25ee033c08680f304620be483c92e926120b2c01d9283a5060ab2974d07901e608c417c808707da49ac9748205046201ac77a8e9f03ea4c1404382b1244649b497dc4d71df141e611882f925f641e4165930f24660ab297dc20501e60be41f6930b0e3e4c3c97d8e88a61f1c7c079930d807601f2985c23124660ac4982c3a507bd4bde1578607001601fc9828205046247cc97b93099dd205d4983d1f11d3d4c1600582310c0e01fc10291f3055e4bdc83c51f381e60be404382cb007647ca981c1bb012d41e674481811dd10abe30380f300160be4043807f055e41e4799930120d649ac7cf8177249641fa980c08720f23ccc0ba926b1f3d4bfe377866704c141e6035803d02d2060c7cf907f041605942af9079210207e43c752b187fa41e2930c19d24c20ac2957c3a5033948a602c9299015e053417585b30ddd0abe30380f3001608c4043807f040a03fc97c92af01fe08140798231055e05a40c08fe1256242a4113820500b248a2157c0ff040a03cc7b582af02ea3d147868227040a016407982312453021c1f0843d058e48a297ec4d71f054bee01e807ca583157c0b252bd807e01f2914c15f0062097a909c7150f3d181e0058231010e181c9098ec5059603b495e5213a42603ec0768dd108f23bd2909c231010e48a49748dd08c0f181c94d42af84620be416482af055a0e048c6d18d0f09181e03f820501fe181c07d92cd1a36399c1f18de525f239449098e2d00b24b040ee92efa5de1bba97cc0ff25ef0814979c3ed044d181e07f807f040a002c9668d1b07c637949588e2d00b24b040ee92f3058e02c497a8e5102d606146fd8e69073a346c10286068e230c7c07284d1248e07e4735460782be059409281230e22158433386b90c0e131297ac3ed07314bce11882f9010e0ab421e878507c248bc13b838107323942958c23105924ac415752f187fa110a977c2eb25db12fc05852eb9d8a4ba616592bca5933b1492e92c91e654b466e892f125923792914c10522f608c48ef922904621c1404382af087a0b2c76652c98086025a95ec43d25631c1491452afa47a0764163843d07c2088294dd2cd1c3148a617c9229055943ae3f684fc8e2300c4133400b80fe002c82a87112535202e4058782a1c7214c37381430c0a047c35c86e3073d1c4607b81ed05f24b3476982cb037e4a4c84880531036042487587111eaa49ac7df806902e643b4238846521c6439c02384ab09aa3642388c1bf03da044c021817f012e43b4395847108ca1d3c87190ef21ce067c25583fd0e214a6e71b817b1eaa49ac0b78fbea533015c0a68143015a02d40188103232e099a949c045045e49ce04b9251055948c633282f0855f021c164822f0879002e17c807f24623b4c16580ed001649cc71b829f21aa0fb4157926b1f7e0e8c37292f4855f0fb4769803b040a3d540e080970e5648cc1579281874a0f7c0678226a4e7041492f8f550382010c04b872b24660ab4117917b2121002e76980ed0596081417c808724e642449408f550382010c04b872b24660ab400592cb1c6e05a40c18fbf21da05942af90ef21ce07e42708736a5034a0486a925f252638da94bc3330e0a0cc2949c17523e23efa940ced324e6424407682cb07da4b2c71b803b25020892941d29700f94a060dd80970e5e49fe916807ca4e703b416582f9010e08bc156843d24461e5c3828332a4ab0774377525380b20bac26180b0a47307e439b5231a59a38dc03f8205246248e40c090d4a4634b3471b807f040a48c491cc3e31ea948c61f6820502d23efc913d1d902ca048c1df83df063e487e36b86f2a4331eac3cf521785d61bba909c2f9059201241a9c22f06a60ab412b876b0f09484637782c70c160982907c051103548360e09184a40f0bec14691d2a3d305242da81e4a3a703b402282cf222d468630586ee8f2b04143ca909922f7014c40d479581da0bec022822d059e09dc3b891fd0e5a1e5404b833103760f848bd519ba3da1c9c03e519982324a128c6d22f0ea11efe15892230f7d462e97682b0a30b044c43a5183a432110a8adc7870f860f2a2e0c1ff0b811c460428710887b0be421e513d8606494a88bc083242136460419206982301ac8f4451381d6487a288c5110a252cee07d92bc8e2f136c38b470b80da1c2a43ac30323a50aae04382aa90e303d427e486f89ae4a02433c08924fd) (ReplayFast.packedGroup 6 0xf841f8876f23e24b7a7bbc31124e93d8e1f7820504413bce86f8607862213de1f7834087c70c441a043d587aa03921cec5870a2a1ec21c0c3fd08810d4e021835280ff1994179400b80fe0e740059029221e0e04724818702ea06048318fd523e23d8a1c0d10f07020f8c83180f909ed0f8e1f18606870343dc8878f771dc63bcc865830107013dde1f18ef3a0c6062c7bb43e39de63f5410583e31ec606147bbc47b223d3bce0b8816b20c6438c7b1479582320582063c20b00e2031a303cee301de13de23c911c86a70b341a94381a2e201440298f63214a0abe0e08fee80170e7403f800b055e43f41c08e41030e05d40c0905d08db3f248f88f5c870343f41c0905d02fa05c47bb4381a59a3b6c87e8293204a11b47e48795070247c47ae81c1240e4b2c84c446d82f211a623d9108887b4b3476d43e78bd61972157c00b05f60e740438231055e0b2c07682ad0f0a48bc1f3902b052610f41c0875087cf002c11882fb055e0b2c156927901da021c035839d0c0e07b40df91e1248e1d1c023846905260f9c21e44699ca2449c236913309aa116c89742af80160e7403f84691d6240ac1498ef3055e061c0c584f69de708141f18f1f0302061427bce0908f640da234c39d00fe181c2348ee902e205f47798e9e88d3181c1ce807f259a11a40bd818702de3dac9358fe088d339440b8817d242237ea1cec07f073a11a486590f709ee418c83c8f851c9141e677190cb060240a483181bf01d63fbc852808500d6014c890926b1faa206c084911d02e6447c23884652232446c0239078a2433b8c86583012052418c0df80eb1fde4294029808500d63d8c021817f1036447c084847108ca447488c911b20f312ac26a85129fdf0b3494944f7a1ee40a477183ed09ee39247f78f6324d63f540bb925b223d3fbe1f6820504620c0408981c1224207e494092608e8f00ec074927289ef0fb41028105044d11a61ce807f001601ac17d874701ee11a48128eb1010e08c416582ad244613dc78f926b1f1e07bc9368fef02de38227f7c2fb204a3ac411884f71e3e0144946881a89ef03dc0e18043234111a623484f702f605bc7bbcf5d24d63f2239fc349075513de17d823109ee00ec8f044f782f63a24935816f1d3d11a607b82fb00d611a476d8e4109ee3f2493591d91eba007c0bf873e89ef059c0b98f5d2212014427b4ef189560262234cef108d248a483c8043008e3ddc93584731fdd3dde2398f76a0f34a4474f817f1de749ac74444699de208c40f6808501ee0bec03581731de6374473482cb008e0ab472e922324da11a483c8e669de705cc948804708f611cc8a34ef1846207b404280f705f601ac8f08dd125323a7c105926b23b20594744811102fe3bdc2af8ef91de6138490e870f07fa11c4778529985f608c48f08173252311ec77b524b8b6614ea914cdd11bf6010c908d26b1bc9478607b81bf23430b2c939474780160bec1ce807f23424094758901104620b2c07682ad0f0a48b43a38e09052a4c323a3d2cb0e8e406c0dd9292a34301fc30392f520b939b638f807c8017408400590c2873b01fc966839d1c9239b48318f8582f605bc7b1926b1fa939b673690e31faa05a47b1439da59a01fc1ce8e411f0a3d749358fc921c605bc82e50e3840a0f8a7c2cf8502f641727c2ce6d02d23f22736c3ed040a489a1ced2cd00fe39b4035823121c6040c1ce828d052a38b468d8e0900b2181c7c292ef216f040c0ef84bd015d3e1607b8e0903da38b402c8d1b05f2021c6f2817f02ce39a46fd820b23b205940188125024615842af86b91cd6398430284e123c2098a1ced2cd00fe42dc91490e3216e39b403f839d1f0a49ac0c4816f08ea3fea7c2c1ed01ee040c11882f9010e022c0bd818902de3e047868071041605942af8f831ef613846088619018e3e12871ce6d259a01fc90880cd01fe492c14682951c5a346c70c805925223794871809f03be468413052919a3605fc0b38e691bf61b948ec8165024a048c36b86b90de61884302863ca497484407f92cd00fe0abc914921101fe0abc736807f073a4a44935818902de492c7fd529183da039c066806b05f2021c948817b031205bc7c08f0d02ca157c2a18f7b09aa48de39b92370e810abe1579010a52305ec7bf52119cda08c403582f9010e4b34908828d052a38b47048e6700b2181c0f680fb20f2491c93c82ad058e0cac05884a30e214a0e8be8262a4234b3403f90b7242248a6704817b1e3e49ac0b78f8ea42342dc736807f073a03dc1188087252249ac0c4816f1a8e3fec37292831f6248a41d181df07c2484421e528385f20b2401f9282a52307b407b806b05f2021c0bd818902de3e04786820b02ca1ccc2a1855f0e6e1d047bd92378e3e1f7403e8009088147861639236a3bf1aec37750b7a59a01fc1578e09202208141f683e31e3e489c0b48f8e9cdb002c81047658aa6056a388c73725210e76303800b00fe1c441ce80cf019a03f40818e6701ee07b4118806b05f2021c83c92470e6e49e43b282ad05620b1c16483a51c5a0f7c1f092990376086c2e98e6a873b01fc00586070e2249ac7368dfb1a36015c07b81ed046201ac17c808702e639a485b8e6723be491c93c82ad058e02b405881df0739477e85b8e671cd6138422e8e60a16f346c02b823100d60be40439079248e)))) (q (q (ReplayFast.packedGroup 6 0x5d41af803b206e3e3c3a88119040647b40b090390792157c92384e120651efe30b8f1f02160c0411887bf1fde40c41888205044206ec0ec8ff91d613fbe3df83011a92042c06f903909ae39ac1018f8e9cd70c04118806b010e07ec88f4d499a92042c11081bb03b2076c9498eb11fde406a3dfc30100d6021c1f783f11f0a40c48158eb1052e0d7c01d875123da40e41e484d7248d185e085818102d240ac9818f8e8c2707fc33f86190c26185c2e285c70a1e202c2ab433b801638dc1578e6b0f7e0cec6a38da781be4be26a3c10b044d1efe180823107de1efa19dc00b1c6e0abc735833b1b4d1d1e2fc86b8867739ac08583ef040a08840ed81d903760c44180823100d6021c9358d4703ea447c10283ef0622042c1108e6b03b206ec180823106764bdc16387469ff347d43a34da7a15a369a7aac297244d369e085927b02160c0411081bb03b2076c7fc8da725263d527fcc10b046201ac0fb923510ea045c95f8ff89a8f3a7c6a38fef25263ec27fcd1f11ff213647ff50ad860208c43dfc3f10f7e44940ba91f11fd13e16085923d03b2015c17480af029a3d8e2d98ef58d7e1bba735c10b1ec6478410190ef1ec647841018f8502160c04118806b227a0ea40fb9235056213443c39201182639ac77a918c982708c418083a905621e1c3e181f707c2304c1e5835f25013d8e08583f1215a0fc40858f63044d3e0e04581e69ec708c40f582031ec6044c0b48fe910ea06ec1124f63860208c403580871ee63c347b18f829ef73dcc7c18f7b03ee138491a51e19f0a3f840c08f0c982708c418083a905621e1c3e181f707c20f2c1af92dd1ed6080c0898c12a27b44940c08f729f0b05d40b48f6a9e8b3fe426b8ffc9deb022c11080e500e24b82735c10b01be089a730c11702d221d47b942af9c6e0c04118806b010e002c1578ef51c1238640f68de51f0a043c7a28e512196062c0b883111cd237ec08c820b02c239ac2af8e6109c23efe8f0926c9e8b38247c28f45263639627a2cf85021e0c047df82311e8a37ec08c90e724ba37440df928b22794a662da86eea4bb043c68d9175a5da42dc37750e781be057a7c2ce671f0a39648738e5102e249ac6fd50e79cce3e1472c83eb24d637ec0b9925b1cd13efe02b805d1ba245d47164f8583da08c403590e69e8b08c418083a905621e1c3e1811706ce21d4108876e9bcb38640f68de5261205f40b38fbf26213bd671b830100163bd49208f849deb041c907918f060208c47a2918f020e01bc8f5925d1dea3ddc7aa5227860208c49855175837e3fba854d2cd03c13e168c790111e3e406c9638eb103863fba7a2d2cd24ba3e147f78f45208e05f48544f859d123ba40be8ec4855f38dc18082310016042c157925f1c12346c7c29299060208c4035808703d608141018e591bf639ac7b1c3a90b83045c1b385c110e50abe0858231055e38247b181bb0c0e4c427dfce51244e37ea7b1c10b263a3d8c86542af8602463c1578f1f20363efc0dd8fef259e3ac27dfd31d205605ac8ba8f8e855f463c1808231055e06ec7df530da24a06148a14fbf82164b3c3038fbe855f4c741575299844206ec0ec81db1ba23fbc9498e2ca197394418082311cb24c341d481f706be0e44865529382161bbc17383429f0b0fbc72c87bf87521efc7c250ef87de089a1a9d01b051e0d4c9668eb0a15b081411342afa31e042c9668f6306024c4c98790ed1dde0abc85650ed84624a041479292a1cf4c847354fbf9dea3d567778fef21593bd643a929302263fbc7444ef38462399c81a8f7f02164b3c3038ef5241a450271bc00b20423bcc71b8067263e4154078817b031205bc7aa90ed1f7e046493590df21de4a6427090e7081f157c0b1440d881e103435c5299a0aa07b491a8013045e47dc84881bb14be4a6298fcef31c6e4c8c86a81751f7e002c98f91f11ea94c8e00583f107314c8626b9234a63f042c0c0816921aa4c0c7df51f7810e0c0c8fb5235810e0c0c1d492349de7002c083920f0016463c848822f020e40847aa81131de641540b381bd1f7e21d48d090de9de7002c8c790911eaa40841178107259a3b4c9068ef2a31b4a0414b918ca63b0fc4112531b86224c661f592f8a62f3ac40778479206948561029214a5db0ba49765315a62a03ac07c8ef4a62b3b14077907ca62746347b98eef224a0d4c856518d84620ea48c69280a62339648c28de4a61f3d141478f6aa61b08c472c8e5126170ea48c6c35f231a0ac2984cde5037a3862981c3f125ff080c11342e582020b9297ec3130de94bee0e081bf1eba497c82e52f9821e0d02914d27924514bde97d8ef4a5eb135c39b52ef86220cfa975c02b02bd4ba63818a06a5ab01c410580e4a5a304041a052c98062050a94dc6d70ded4a6692e92991d3e06fc7cf52998376466476681bf208d4a069408ee8a5273b349068f4485cb297c1728059016216dc97f528d8cc61972940d20d1ed549ce34386f2a4530ab4163833ca44f49ac8ad8de5074a044c930521184160fac91351e1a446478288fd11f24d9478694582aca343476400f881aa2b7082c18883eb07bd451e0f681f51f3d44869678e9ea23f0cec91182c705594476189833aa2370c4c19f511980e24b52871c1f703da41ca865d15b056141e617386eea0c70fbc1f1c10b07c53f562c881a09f0b) (ReplayFast.packedGroup 6 0x12ac04d40798cc20f9a024c1b1036a04a42d1400b801601e48618d850092390405c905d02f606240b78f5d22123f2408c820d0522426402e919905ca47a2106c119221649ac880830701e240940f6808500d6083476d803b081e1e3c882420d8232442c9359101060e03c481281ed010a01ac6c2840f220a138439b871f00fa00fc17290988173012472080b921fa05d40c0846c8173012472083f1017247c41d18fc90dca05dc88440b9809239047ae81691f92042c9814049a04a02e482e918f2132041c037808500d649048f58f5d10363b6c0bf81670092007c02a91091f924764881847708ca44047bd9107060e12ac28940b988f2441c05c80ef087902e68129107020e021403592cf22e23b6c303803900aa4bec8809103060e07dc25580990e561cdc230910a80f3002c71b820d01ce02e403d80f101ea01e407482af202241f476283531cd641ac0ba8f551f3e49ac83943539aa60c04118806b06a6015c8ba4353a0220f24799818320fe0d4c908907286a7044c04383a910ea0ac40dd81330f0a297c3b5870f208e095c16380ad003e016c20792b120ed0abe15783531d6240ac7c281811e3d0d4e15783531f0a3ba40ba8f551d3e0cec7774353855e4784101833b227a304c113433b840643ba157c3f1055e3ac419d8f1f02d24bfc7c742af87e208c4157833b260e045c1138225040a06ec43a8eee8677076498e42af84624bfc1138225040a06ec7308f0d230a3fa205cc20d001602e41578e09202201bc07591eb1d610abe05c820d1c6e002c157833b01ce490470c80eb1ba2015c85b92411a364bb4377433b860208c423c8de4855f02e41068e3700160abc19d83a706a638621d3c0e710790d4e07c8e6686774c541808231259a379205cc33b0172497c70440b9867602e410680e71c6e0f94005433b817238dc180800b0676382478f902b231e0d4a19dc0b9041a039c71b800b074e0f3419d820321de0f3418090cb231e4b3498990ed261a4c3a1e6c60708ee432a1d3c20d01ce002c157820321de08340058e371de603bc05c83012196463c1d3845d1d9a0a3c98943a79c6e02e496690ca8173083405c8e09259e4c5a05cc00b07e2083407392ff055e083405c80e71c6e08c400583f1074e497c6fd85c106224be21d3c3f1079a0e9c1138225040a06ec23b9310879b3c341e68607241a3fa21d3c1170c2621d430383a68c2706ec98e43a79ee605b48a142af841a002c157820f01f24c549638e66855f08341578e19259a4c52157c2af041a039c71b800b074e0f9630383e4874f02e4073924107e237ec73380ef1ba248542e042af841a002c1d3820d0172039c71b83010462002c77980ef055e184c18883ef0f0e081430b47879bf64b3474f4617844206ec08b930524c1184e865918f0c263fa47f08fb1051e489a309d2cd1d1205ac22e42af81ce0fc493d82ae8b830c041188e5907520d9c8c542af81ce181c157445da26603bc77443e5a4be432a1e6d1211bf50e9e70c92c726290abe07382311de603bc157433b86763e047fd816b22690cee19d818502f23c3219dcf6b02da3f82157c3f1044206ec98892cf1d124614777420d9c6e0c04118806b010e002c157833b041a40440bd818902de3c7c81b8f8f023249ac818903903e20e9c81a91d701be103c81984e10f7d0e9e0bd8f1f02de3e3c935903103e2062481c8301046201ac04384d70ba6491c39e92790f9a1f1415882ad074e0b1c309903b0626475c066833e841b0cec1578e370016185c1f2820d24d6352418883cd02de4c647f043cd86224c64835420d801638dc157833b07ca185c180823100d6021c871845d01be083408c85c103120f348a191450f0e1efe9239279055a0b1c087833e8f0f1384207913e879b0f9430b845d01be438c1d4823106020ac43c387c3079917068718301046241cc1d482b10f0e1f0c83983cd821e0f341a0445da3ae438c118806b0f7e48d42e0818902de3fec7fe84e108ba3fd22e0c3a9060208c403580871f3e17048404da78bee479a1f2c3e50c2e49ac6a48311060208c40358087228e3efc0b78fe11e8a369a7dfc311060208c403580871fde41ac6d3d24707d648a26a4c301052e061c98043e58c2e0c04118806b010e438c1f280df019a352408c8da72282451426b8fbe9b4f08c403592351fde06240b18da70abe3dee7bd84d709c245227bdd14f09aa452a6d3d14d09ae45426a4c61707ca438c18082310f7e0ea415887870f8649f41e6c3e107990f968eb83e48e67174c39e87c50b8d0f963df90e30e660f94118830107520ac43c387c31f3e0d9c1e847bfa0e605bc7f44733860208c43df4617860208c41e48d490e66043c30b820b23b2059401586d7018e1bca30bc23100d6369c8718617246a134408783c900e23dec0bd920d1d8a022c84080e509ca0c4c8414f7b9e6606247c0845d1ef51cce03582311cd60f2490890e30c2e48d4399817b1fdf41f426b90809a9339ac1f58d489cd739ac0c0817b20d539ae79981871ed535261f090e30c2e1efe1d482b10f0e1f0c1e646179ee605ec83943c987923e7c0bd8f0c879305a40b78f3286770abc71b830100160cec30b8f1f0f7e40d41e48d490216037c102820320623e3c81c81771cd640dc270845d20650f26180806b010e0fbc1f88f85206240ac7588297031a)) (q (ReplayFast.packedGroup 6 0x225c46589a311da04ec1268f011e720d9c79f4897868e225c4b292e912d5225e1a380c9003a206c44d87a7112e1c6c40088d1134e23c409d850d049a272c29781771e01226e92283550276230c12688ea912f225c09d87031359225e064801d10361e9c400871b0f3e1eac047808d1396244444688c311d626741268f010b16378a446c581237d22264a6870312a92216154864690ff03540169203256621fc4428889111a04cc47f488d803a032440d88c9011a04cc48188ab1232066c446815902da05a448a85891c1522360468f8b04e218e44934889919200ac00e81431112163449b889702b2225c44d889f0af616ec801488590fe00ac00e814306ea4acc047808d11662224446888506960d5c3cf87ab0b1a244444b89378a2a1b4c7c084590ad524461a58f2c9193024404685ad25b922ce49b802b003a050c06a802d2406032440d92b3119222cc06980c912d6088c1098f28919324dc43f802b003a050c06a802d2406032440d92b301a6022c047808d1222056411189411e263ca40cd88c91fea232a4a0c21302e605bc4db85891bd124de43f802b003a050c1ba893711fe0d241ab87a70ec22504109894c928307140cd8947112b16347df487f805600740a1889510fe22244a089b325da2532488cf051dfa0fb47844895912a04d40998910912b221409d889490ff21fc015801d0286035401692032566034c06488950446259a796c6cd02b23c141b649679186032400e881b1e52084c4d3487f805600740a180d5005a480c064881b06ea4acc047808d12ce2234442887f06960d5c3cf87a70f5620044d98f291e5a37540ac8173112e14bc286923d11353cb61a5816f03123c141b686990a5d3ca67938dd91dfe0d9c14a8f2d07d63ca24d9c0c901a6088a4b3c02b003a050c1ba89b312060d1c1ab87a71002259a6f1d30102ee0d9c7ac49cb831e378c1b38ddc92cf034c064896b0446160410990351e6e162c4b349b3805600740a180d5005a480c064881b06ea4acc069808b011a4bec4d982231dfa162c913819b139616041098f36a44f02346eb8177244d3bf677e8e73037e3bfa980cde302ee3dd24d9c34b011e023498183570f3e4c04782815906ce26cc0cd8f169e0b3c141d48efca607023448c89150336056477e530186961eac3d983ad033626cc8ddc6cd23754bee1a5802b003a050c1ba80d30192088c976891f06ae1e9c400923d136e4bde28585770a5d4bb62c082130dca3cda975c4810c914ba6286858102764b8629792df86ae47a63d48802a033022c015801d011a47a40f050178116023c0468ea7202e0b2c80c52dd8a2e16a2967c08b011e023417682f307e24b1e37681e4a567034c97546218c421ae2958c08b003a023c01686ef25271184179528190721ee24f3d2e913cd49ee41785fca4c3093c81b525d8bc217fa928c0d501920cfa91ec091011a48a628e85aa93c31bfc37e89e0a44f022c0468f23202a070c75a5215900214ba908c6d308293ace0e181bd1d6548360e08ec8a3d7016c05851e7848a091c35c51e18d72091c1df5199846e0a128c6c0cd0a0d462e26d840308924aac2445185821e141a8bac06b045a1c228a8c619088d453e24d84a1229b16bc815514b8112137439b5149860e07fc90e5147852208b412b51458b96171a8a1c10b22830814072513f87e20cf289ec239057944d6102831107de0f7a880c0712201449628e8f0ca2431784300511f894e129474251098ffa2102883c3990829441674681771ce5440e32f86630931440603a8566a1fb13c43794477821a03fc745437189aa11dc223436986d21a6c1b850ef8b26120a871c2cb21c543b602e8148a1c7025c9289264a1bf07d408b819ca19749a404b50c3811e0c5c07250b7a31215b43318658a15b049c8e8477785f20cc43bb9264a1070be411782c9055942062af907f840e04840b0507d84120ed418b83dea0ef0ed4391434385d20404058433d8686033c19e507387ea076c377505d85de0bc481dc1dd242d40e62db80ab03d135261e18d48a06f177c2ff50358a1615cc2975033904620a2818c82b0bfd40ae28e85a4829b046c0d84147829a007c0a34fff8a2e1ec27fcc5170a713fd62c48fbe9fdf17f441388409fd31ea41aa4fbf8b5a145c29d4fb18a2e11527cfc42d1f03145429e4f7b8a2a14ea7b9c4310a813d768e092449eab0ae41df4f458bd6195a799c5af0922168a78fc5b11e1b06b42d24ef3810a022452f850d10261ff42974e6b8f121fba730c14108a939662f785ed006d27ce28b85a293af27cc4eb4e37827a0722704c79305a91d6e3d9875a9bf70ae432c4de586920eba4f9c70313e5361611c82be887b0224041843c982702240438c129aa70f5c37b443d89f612b21f2c43d25be0f9486f4d49841e0fd2609c5e10c91297e286859c90eb01ac3ed87d723da487400782788fb3022c07f80e48f7f007c12f478f8b6e467c072808b03c91e1e959861c8c2f016c05743d187520f42309c05d04c9181e2539295109e170639687d48a27110c23bd2b900f911b6034855310ae1f640ad44618d7a099222ec04f015d10f696f8fe887cf048491243e586ce0d8c89243cd8a3a168a1e4c207024206c21d3c66b09990d4e36b86f485cb081c0af42af8c1a10e423785ad0a75083608d8201039a06c205cc0ef008e) (q (ReplayFast.packedGroup 6 0x992732c07300e239947e289bb0c72425e2bd908d9292275413888cc9ccb0d844dd81771c7b01d4038806f1ce238042a68e64937701c41b0807300de26ec8798e3d02ee3f124ddc36100e201d42b38639128726ec4a18271118941c66f581791c25405e7fa901720e23784843c1711ba941c6038806f02fa41760b38df4a02f01c47fa806f1bd637640b58e129feb3fd40c3816f02f63c1a7facff51e5605d477f4ff582d206047cc415b84fe1d140ad4ff182de41c27f4cfe904e222d6466821911693fbe72b8fe702d23dc27adc07300e201bc012801b1c7a3f140b481491eb53fae2d881ad03c53fa64a4821912713f868e2835686c31b941b04fdf87ae0fda7edc6cf1f9b0fac37b496392c604ec4804f2d8b621bba789c13b248a1e9c40092f6916347a492243618ae2162c31c863b08ea163489c8f131e5a0d841c183d7118a22fc46b88d3115a22c4366850b0bbe15541a5880a915b23140ac88ac9f170a54148909e9e27036406582271e253cb64a4870312a13ca6794837b070622a2794c8ad071623f2789c07100de3c4c7f18e5302de41b2789c07100de3c4c6fe81711c353c4e0c381751f410d860398f1306c20d8c8704f1380e601c47e0835f1fd53c262858efd235a4672782c66b23793bf609d90349ddb206c01092029daf0bec6084ea58e1609e2750c6b30d6e09220cec0ef03f207042c98ef125b6067274ec22d1d370c2413c4e2981d213742c983ff0952120c3f187e7245a1f3c39a807d083e093c04d4e0b8292050c6f1c5b50a71296e22180c504f1280627e927f0fe127f60118029005e00d48a9853c93f3134c2528483083a1f3c3f149f5862a0b7419f49ed896e27862048498833b044c0e0819e8027473c901400587520b2c4f6819d000a004c4f049ed8eae480493c87310556001c04b49e78b2606824f0c2f921c5272e0fa811702b5270e03481fd248d26fe1f683b8936f104c35c49b3860209fa4d3c1d30299268e2d7848b07990e461c883891559267621b805d0a81263627786510826126a4c5c839102925ae36389678dfe1bf460e495b8f5221b436f4891912204cc09d8a5a912328c409a8ba49103256c440813b1121256e09a8133121925560398285005a0392499c599125b203c0e349278daa1bca472c58d0f611a6e2f085fc8d331a6434d92e091c3081486148d184a20d643d287a7105e20042ff869d0a5d225e24884cc8cb717847f786428c0f178441488250c85154633885e30c850f9633580ab05e10e1602d80b486e721fc1c283e5124e002c1b9870311a10f9643f800b124e0e141b983e50e0625321f2c38510fe222404892b310fe032400e855110360e0c06a802d24060f941c2800b058e035c045802f08a626f40ac8e9b1bea3f7c03d86071fc61b3c23a84148aa321fc005838501aa00b490192b30aa21b3c1c2455181ae03542a8868f04e2024404784150b1611ec1c183e521823ee486e8641112d154613886cb0122022c04786650cba0bc4179865b0bba0c84125866f0c3a20ec3bf838305410dce048808f12aa23844fa834b04e21b2c47289ed06e6177c33286cf0cb61054337858b0b1a1e1c4e1850b13590dce4f689f511c20dcc414903704a224b21b9c9f513fa178c06b80d50d1e1b2c47082710f56208c38a861f0d9e46d420a83c30b160dcc2a889c291cb022c047866905e20bcc496832104960de4927923e870b0354016920310fe035c048808f0c7a01e434788e512aa23844fa8a0713fa0e1413890c121aa190486e48e581aa00b490186fd13f2256c4728a01126609c4338837921b925962f089478bfe24a67f4883287cb3f8486a8e5107ca4b8c0b783ef20d5249e4b5870312dd247e09a92f68017278400589e692330f0c37a400b90fe002c44489b70e06270a444c58b2421002e43f892711124acc06b80d50122022c047808d123224a446486cf0de6056420a863908ea11bc347863f0016251c48f8964928f251c75084a51d3925964c685bb1315251e25384a91fe125061808736925321fc493888925661b3c20a86f30192446c1fc808b1252035c06a80d30192023c31c847b0d1e18fc4a0491f8b6e247a4a0c1591f8a3f9c7e68e011fb60e0c11891f29193022c015801d011a23242d889378292079a494ceed1d4a0d8c76b492781aa248e0169202923f0244045847508de131a48cc87f01aa034c0648223067e0fe2488c6d70ad1242e33786f89207106447fc783100214b247cc8010f0523c62db84ca91db48543d348eb8bfe239e41787a491870d1c8d548b3868e0d5a455c6d925a5227e79281bf1cf1225e0ac89be90ff0e7c95980d501920244045801d011e00b435d881b240621fc80c83f107da222444b8903115622cc12f88e7113e093c491807912520aa446186ef0b6e16c4485891909023b6c16790f69187247c06b80c9011e199c4858507125a13ec19590f8913f023c44f48b387e2023c461905c912f40641f683f10192007440d86bb06ea225c2da86ef1166230c478870311f1230e00e802d259e19a413248b3803a00b4163825f11861c0c459896e9197120432148b391c2023c45948c3811e25ac46888b3849a227e80b889f0752423471482952141227e84b8fa906ce421a44dc5e10552191244bd019041e022c015801d011e00b4046814903ce1bb42d882f104be) (ReplayFast.packedGroup 6 0x27ac885909921ee304c128884506661fac3cc879d095a48b43fb807d0a0239042e58468902f247416989fb114e128c0428087134a034424e849b0046205c47489910169269645384a3010a021c47a80b301620084011849f0936038c15f8991931e23dc4b688bb06921ee41d7498f8dda257e0d685a50d6e0efa47ac9fb102f229c4ef8089010619a44f58c13108a1fac25685d1102d23ce04280871bc923a606780d1057e00d424d48df91be38b414a90a491bf0a341488e4891ab186431989d69177020c043875505aa093446f48178dda021404480830cd227ac60988450fd6205c257859b082e10644e689ab0a2e14e42c689df0dfe2812169c91d05a61c0c34848478d620ee234bc25305a91a4645386ed0112020c04389d90cca198447789d304a60b543c6878b0f221e8c8d787eb095e105c20c89a50d2e14e422a8691025a27941c7835c8d2f021404485090a2e16744e44693835a4c2a169c089010e0b4c47a4647846e480a169c8a70dfa0b4c32388450fd610f4420882713a6178499588ce8d23274c20c858d1349191e334863b11f50b4e0448083010e1a443238847108a1e4c3f5869705a51a4604180870d221a4c16946918112020c3c887eb0d2212b2453c0850112020c04388a70cc219a43338991132623a445d86470aa2192433789d70d3e1b5437a869305a61e2c3d983af0e0a257c4b948bb8106021c423879305a60cac45d48a7914e020c043898f0cd6198c47989eb13d23824169832b11a9382604480870f16209447ac6470aa219bc49389d6914f020c04388a711ea264c33189fb11ee304c1298e09108d23d63358992914f4ca4453866511e94ca6041808704a60b543c5882518264ca42ef89d70dfa18e49975329810e020c12982d526521e32997c9ff0cc6265a453c8e90cc6229a996c13b25ed4cae12885fe91eb19ac4c88c130bc2210441385ff04a222ea453c8f51826178442088270bfe0944453495f87ae257a994c8270bfd1a5e34b84ac92571c0c49553278b0e14e248ec92b0e062472992c3d70de94c8e1878288a643093c98fc2a3206e4c76415877aa63300c400f8264a62f08dc1435103a206196298ac0f31d4911161fe8444a41b13bc18c86550d1d3a962898ea4936708c44d950158dae14742b24eb59d6a483480a5313830a3752988c10706814c3e116830704ed117607e845ca61b183411c8262a617145c2d2530987fe12942414739847e1ce2959c1290b424742847d08f052a4aca518c62b0511288e9848a31143e09445114a31849a093c51853099412285c1298a0aa60f0ae417753039bd205d47884e6b8956011c07784d507fa39ac1c087d50fae1e243f8841d0b0213f2735c4ab008e03bc2bb857b083a39ac27e5301810a045c0fa870ca5f715dc2bd857d195d4bb63eb84409d37186474d52e382f63e8a96ec17f1bd54b6e2db81e8a5a716cc22a52cf8a1a14b276bc22d1dad3b4e04180891da53ad60e181bd1d694ace14890a2833b070c07580988097012c0ce527f8d661152927c2cf013548f60b78e76a44f200c3d4835ca44325ac36f521587e24be28d6c2311821408e81181bf1da94386129835d212f239c301508d860248823cbc7690f2d3b5e1468ed693e337b44f88e2ea02f05cc6f74e678d021bd26e9ce670952374a807c15912ad3fa635e866722bd3d6e37e89dc9d871b7c38a88629ccb1e943be82a29baf47141ae4dc18b663dea4ddc9bb201e070476149bb838606f475746098c121bba4d4c4c10ddd25fe248865692a319ac05584ce91bb100c24148d391a637646df81bf1bad234e4698dc30382380a469c1c3037a3702289c017000e144a45fc5df0bf922e6038806f202d0d861b0858d1eb618e4846870312a223720a8c15502a21c3245ac71f0fa61102456c6690ddd0d8631d8361116a22b44d480730036009c8b682651172438484983f10536433245cc291052a46b41f890a686c326a41b084f500ea01bc466847d0c7618e420b88dd11a6235c45484fb0bbe22e42fe8427106222fc400894f827614ca45ac9a901b2032c113894f116a42124a7c0d90196089c45689a901b6032c038834121c20a547ec816f20cd22b64d480db01b2032c039806f1c7645b436788ad044e387431c83411c963fa44bf88b4915b01c40378dff004a006c4a788ad115226ec0a488bf027637a24a7c07300de38ec0388dff0036009c31d82651c5e0a3472583eb1cb60d9c47e8251129d26a64d486e322d926a673289a90c72425c90a894293e305cc706495192a209c44f850c98a9a3e9a847d08f0536432290ac6d3137548469098354a3e70944494497f93e20cbc4bf492584e224928dec28d0522392a494c929206d46b6038806f23573ed4717816f209543e614a81831e75438e6f9816d1bbd4386039807100de38ec850cfc302de4162732c025003639944dd814900e601c403790a11bde060c78150a180e601bc0bb816d1bb93f161a382510bbe40dc36591ee9ccb18ec732801b004e099403980710af62524466891b13a205641288fa69ccb006c013826500e601c403788c5122626e41288e211c7b05dc7d349bb80ea01c428a856a935318e44dd8e3d0b0226a4138893c9c7b252413889d4937723342c088be86c30d8403a807300e2006c0138567137638f4732900321e622b414890bf0c76))))) (q (q (q (ReplayFast.packedGroup 6 0x4dde3828be4a2b31b6c84c86fd12d633dc7f48c8f07ae1a4c6a988470df2337436b86d5183a0a9c3378ccb19e6274e1a391590a1e178c4e9537587ae46a41de83190de94dce36286c718050b4e1dc82d30d714dc6204849aa6df087c1fb536d832a0eea9b5c24d06a94da62848538a6cf14542c48538a16745f412f4fb39f66154c8595365a38a201a404c81310124672778c5151de146de4048812938327048db536380ae02b29b0c21303894c1e12993069de316247784c6799be1c1c633535f8066008c0a145f38be61ae29aec3bf07760c5c15f535b852a394a9acc6b507714d463d1882706b64d4430051a7868e04cc1bd91a703914d5e1268b10a6ab1b6435c5353a66a44829a8c417025a11529a7c8eb06b93bd62d68ef4a63b4c74150534d84a64d2e1268af098eb33bc3838c74a39716dc8e5452d883214b29a4c13b0a5d4d1e1bc8354a5bf03fc0564867820e219a8dbc3d7108d14ce96f8532906346dc4185345883217f29a1c50b11d94d061ad933f8f4a20bc81b533d868e1b2c38a533b9682094c92e5339a66a497299bc34706a94cd6473835c926f028449b5333a5be4cb2998c15910061d340c8532f8db211442b253298d9e1bca1bbc34706ee0d52984c66f0c85257e2d8895e936f10444db530784a22a2a949c5750afe3312257c095095d4a461a3835aa49f0164057523586d6486445951f7820602ba8dbc8010a6546c620985f8a3430de456d515184a240da8a4c6b12321451e273849a93d304f44f451458832464a8a1c40b09da126a423c8470ded44962ba8cc8a22f0efc1dc82090365203e4078a5ea21746dc81a51098dae1ae287bc6d90c6542e625084e7099d39862d984331cc1429684e87030dfa32ba84eccad0dfe32e284cd0990e0a1c043838cfaa133426437f86fd18dd426663c870318e13e2e18682c49e8b00cc01181489e1b008c1324f098a0a039277dc51f006d3be620984a09de31b4c2b24eefa3821cfa771c5311dbf20044184ecd89de0c647664ed386321be2766c2c5006a128275bc865238a1fec1ab8eaf8d4214ba4e0c3d713813a7e884852e9c931b2c4e94e418b763c22716c6d30b161592714c5210d7114b62868a5f236214b2388c0fb0e21203e4078e369c131a943774c77804e036c1624c6d86720bd25c9cde51677470491f4649905a21043244a01940228c63828707178528065c78703172527ee4fd87070e0a33da4fdcc6d0e0631da4fcc4290a8127ae1bb88b293d31ea445949e784ba15024ecca7d027a32e24ebc7a306ad274e4168840939b1bf467b49c18df21bdc36a920c93570e7c1fa49a58d9e1bda4c8c23904c9263e2bf8573176d25b607a8a00800b0bf40024953807e38a2157c061055d25460fb91f6923b07dc91a48f781da445a47ac6e9252523a61ff89f891ab01ac8a448bb89ae45121b8c0f506e111b60fe846c87a30c0c1e848a789b22cea38bc0f50e2d228633293068677042c19d4897808a493a437c2971f15219e1878eec872b07e44f34391872a0e42430c5af112d217e01f914690b7138c8a8485781de3bc2427c31122850aae18182aa908b03e4437481589be219a3f5c4db10c11e760ff885e8f230c1442d478b80da215a349c5ad0d251d7e12082868e87134c9844739861e28c20cec04303391a462db89508c9f0c4c8b5464d84060582307c5b122490b9609082e48b37041c8d0446981d2213a170c6611e890b4e3298742838f0c5430740bf923a1bb404280890106021c45382d3017e199433088f713d6094c16a878b0f221ecc3f588f3095e25b420b841913560b840e38edb1d623b3432682bb076a099c02e8455048f1abc37a41c7817e0b4c33089eb123a199447b82530c7e071c17080bf05a619844f5891d114e020c04480870cca23dc12982d50f221fac3c587b311e625b4256863f0576091c04486910ba242e2170c0bf05a619844f5891d114e020c04480870cca23dc12982d50f221fac256863f0c9e0b8404180871dbe174434842e1817e193c169866113d6247433288f704a618fc0e3424780b2099a0e3c0890106229c04388f705aa1e443f584ad0f161ecc479896d0ec246bc25180850d22071c4c789cd0ba2166a0e3c0850106021c45080b5038e01642e9909c817f0b4c48e80850112020c04389fb08d2091c77c8edb1d6202fc39c88f71da622ec3dc88f312da0ed477786f70dae254c83f83671d3d02fe041808701123b6c45380b7000602fc05e82c70cd20b8416e89eb1d9a3b8c6098251066621143cc879d0fd648b43fb84ad00fa14046e885cb2521091e234891d05a6229c25186ed010a022447a88f711761d7c3dc881511e625b446a88a1048e263c4e6849f0b3a297c20484110a1e26ac29c8587138123560428083038e072409e812d1356235427389df0baa176c77d48d5893a126c28b840908a9091e04280830e7223a407184ef09da0afc1608035048e127c0d685a51d523adc75786af11a923a624e849b006a104478682c2902f18647524469923a0b4c4fd881708d223a407f810111ee277c45d87b911e61c1c4b68fdf130923a64fd8469114e128c3768085011247ac05980b100ae23dc45d87b9102a23cc4b688e9139a167452f850908aa26aa474c1ad0b4d11a645386ed0dd202dc00180bf017a02240418087058e19a490b82e905c6) (ReplayFast.packedGroup 6 0x2fac1c78beb12164dcc5ca82530dfa17844c189fb0b6a0dfc1eb83b9054e30545ae878d05a20c84613c39f07e53056284898718392fae4c189fb0d7e0b4c5ca890b06fe2d9412989830d26337c2f08ccd0a1e307c366834718e92eee20b9368972b2e5437e890b17852ede2118454972b242c1bf8bc492171bfc4c1890b13f61afc1694b5d904e1e8c1ae8355025a1a7c9ed8454921727ec485837f232206545ae8703032a336c9338813172a20246134b958a1e17849f18c2896bb2e044048bb69217260c35f8c6712160b4e28a83d70dae0b4c1a9490b98ce0dfc4c1869319ca17846618b5d0b6a2e5412983d70772305415393511082242c3224b9593060dfc3498bba87232fac1c88b9498cf260c1bf869318cd31d635187a906aa0de458849838c12260c63a8ca519c71bf46764ca58dfe31d64c1837f0c1233bc6598bcb18ea45240ca81ad19c64ea493393a519a931d6304837f18e932868f7903698df134c3864c6ba4ae13f25f4cd5313f5260e4fd93a513052d1e76f92ce94031f2439544f38d1613ca4c1c9fb229206b44c18a01168e4dcc5f48cc916a22ebc6018cbb0bc2094c1a3837d0a1a48425f4c983168e1bf467b898314022d1c37e8bc30a1615d49b985e1183a0d1c1be8ec2968f28044fd9149035a260c1bf8cf9199a4e6c60f85e10d9a2f141a3878310024cb2500c9fb229206b44c1837f195632bc5a58c9719422fe42f093730a1e2e8c1298987868e0df4908498393f645240d6819506fe1bfc3818983130e280466193c5181528068a481ad032a280467293c5184d280628585e119ce499c409882727c64cea4c1c6ff130630024c3cbb717762e044c7850b130d27ee1bf9098930f1b340ac91b69307327c65292fb2795251e8f485308b3316643cf4937868e0dec999437fa72618241bf893718d21c1467649378c120dfc381870718e5183e4739120891f1b3c20a8375128d0dfe247860f0e0a2d8c9bc89fb0bc22c3c31c824f065217fc67988330efe0dfa307c48f18de2d1c9bc89fb0bc22b5c9d1824f070617fc419877f054209c431c8c6a891f1aec304860f0b6a1bbc336860f0e0e1c0c35d898313f6261c36785e117d20e745008c5b068e1b342478c650b76143c8ce448f8b6a06b428b89370b523984247460fa77e3a7c30787070e06316c6328be91c822802307c60f27853a7e381870718a9183e383870318aa2fa43078c65278a2802307c7030b6e1c1c35d8be913f617843678987035a183c62d91a90ae61b34285812d25ee1fe438a834527563a7a2aac35726ca15529e1c6bb0c1216c49e153e78e7a1f142e153e5814e4b6a947c091251d4eee1a3837b27754d461a393e30a124d429f1c3470d9a20b29f0c19503c54e5e1a3813b272d4f7e2c48f7aa72f1604468519d901646728f0c5b526cd3a7e9cb91a9077e478409682a70a123a7c9ec53dd82d23f629edc4170c0146a60f1917701be08148d453d98bc219128f0d1e126b9123e2479374a7af094c4b2532184e24c829ead1c50e914f4e2f186cb0ce24f46138861c926f16dc9e7939726ba0efc1dd8021004e00c418b91e707ba039428b8936a79f122c2d353cd804200c40a453cb82b21b3428791b78b76499c8db85549e13140c78453c9806a149a9e3c5311dbe1a6a9e2c34706f64ba29e1c66d0ddd4f061299336a20f1b3c88353bf87322222404c50f0b762024933440d881a114a9decedf0c05182631d8608a5c30d1c28692e0a77704ec1ab53b983c6079402b8148a76f04ec29953b5824a058a9d9c66f078646d228fc51f22114ec68db85968b3346bc2cc5347868e09349a353af878626929d0d3a100b6079a9d6c50f0b7646729d5c66f26514cce09d9332a7470cb41958ad68c1318240d6909922930f5c8a446098c124e8c9c6d38d17894e8e30493898dfe4e224ebc66f0de5182630489d719be1c0c67349d78dfe1bf466e46098c123fa49d189d70e06426468390a5192a14342408ffd2753204c3fe888d827622324ebc609195e32449cd8cf9183e12041a390991ffa204c1bd813b13ad4d5e9ab8354a7471bfc37e8cf71fd24e8c2869099191e12047fe88130f4630745b1834706fa0d541268b0ea74f1c243e5841ea6134c241a953a58dae354a7fecffd0b394e8e30490a48e27480438953a183c6079c07f80b087270e1c54b839316e14e7e19582d0a73b0d1c363836aa737337c2868caea7334dd41dc5397811a00b49ae53959fca39540b48f6e97d70e3c1c48beaa71f1bfc4974609a71e182450093938d9e354a24ec49d272313bc994538f8c124e2e9c586ff271b1c0c5e8538b978a4e2637e8bc29ffb06547fe53878b0a15f45d75385937e07a29c1c3bb077a023c9ba4b578af62d5a4e9c08d011e0ef2304c9d30b6a1af430453818a2a44229bec0c901a6089c80c5375869a0d3c01b4f83811a3e0a4e9c69313a545261de83bb011e1ac49ba49d38c76274c84c8ffda292354a4e9c9d30dae4dfa4e9c5b526fa115409f81a502be3fa44e990990dfe1c0c4e08ce71a0e32546148cdb0b7605642408ffca3430f5c1fa4beba3422faa9bfcd53213145de0f181e701fe089a8acc3c30ded42e685c84cc93a71a4c8ac8fe926f60f5c6a989a5108e1be436086d522ee337c67c8c1f19220a9c33789d319e94df63578d5326f718ec84c5379983a)) (q (ReplayFast.packedGroup 6 0x41497f492f847e0c549014925846a0a2409290e6922701440a4490d89da102c229490590ea110c480c011002e3042014c6610051235e272867e918b04640b148a9863a0a22451c20b02c9220609d8fe090f304f445947658b5a40aa133c06104cd1cee172856e8e27198c8ef45ed8b66133a2ead1530a71173e07d84d723c9173603085ec8a9f0bec98a4401840206c21b0c0670e7508d68e782868273114c01a8286826313841c040dd89aa15341c040db89b6100c22040d983fa1d92014c5eb0cb1009e2d6930a80373ca41bb802900361bfc4e2401b8052244c00d89dd0b1a266409d80730dca18e44a18f4e80370ddc497802912260d842e686f700e201bc00d802722da18ec06c89b9118a099412891aa80cb05bc7da4029925e0ddc03a80710baa00a4032834701b60d848b686f701b2173c06c836106ee27dc2e9815907860d84366807500e601c40378ff71bfe3f0c1b690010a9e1eb498d88590c723f6430a829511ad036606c80cb25e5036e1bb857b0baa05640148071073e3f92032c0290baa0ddc03980710af605647e1938f0c72249445440298baa1b34497837701b60364032857111460d842df85bb0dee0f0c0ac802910f21634486850b01ba0f7c480893906961eb442c87b50ff640d48c98139026a04c420083ad0756067c11a871281bb24bc1bb8d53120900a60ac892f06c21bdc1e183770b761b341a3836d0f5a47143da87fb1dfa27742c6899f116624bc37986f701b2032c440802912c6354c1138fea805316c41e180dd0052490c0ca81e70b4e477c25c864b0935274649e924492af22cc49ed1e92069228e1bb88a3271d24e637b8d53078624041a5836c91c703cc03e48a38baa163c0ac8275114601cc038806f073e238c6fa82911f71228e0ac88a30b6a1afc37780710036009c1cf8fad0c160992466c291119924d63818a0291fb094430745d5925e278c2ea89391aa623f449a89570b1a3c4c49e493992721c1c1bb49058e0e24122eac3770af624bc4e8837701b2032c2ea86f725e627de03a80711f46154c83d49e386c2255e13a895693bb009400d858d0291173e2a585490b9e3e724eac6af1e3d274603a80712262154c7f2492f86ee1bfc497497b8caa126a4b4c2131dfd24be4b486cf125d25a636789690dae01cc03889c5073e25ec8078fb892f7238c4ab82710daa27da451c37701b2032c03880250036228c0a18223042604cc77f49698d9e255c1bc88e284eb1bfc1bb415184ea09cc0a8494986921c52466c03f22ea39b21bbc3771199246e2c5910086ef27741bb86390dfa278a1bbc377070625221bbc9d51eb6278c4d2891b0c7627442ef8251265620cc3d4923f12d20f5c4a4837712f5501e6fd82b926b137ee3328dfa87a307dc1e843a781560e9a9e7c5af279d3b3632a8ecc9ee7199c7b9489781da225a430c66310c106ae2d881aa9ff316b47fc50f9823219320a8c06902a1132614890f8898f132437684c6a30718648c18e9aa80b0ce419b80e4a807256c922540187ae0fdc19c9148a7ff1b3c379831f13494ff636a868d0de94fee09e9244a7f3043491d53f7a392469492253f58916168a9f9c6f727e30f6c1ec80e4a7df13ac3795395a6064e52636c2f505e60cdc1624633813e31b20e3c659038e18ca266c08b012213329f6c08d012216a29f5c6af0d6204aa9f4c0fd016100160768004a7b7143429853cb8a2e146c8e853c3840247429d1c1e903ca046c876539b80be052287dc03703524e0a168c2a905a12d5e5ab8b64a0bb3fd4709905d1bc143d61d1909e9dcb109428c84549c531b647144edd811a023c1df4ed9a1ea42541678ed88bdb02442f64393872643ec77282cd214d0e4e1c982c9059e3b721c9cecf0596426a0d5c1ab07254dee18682c0a6e70aa41d54857808e215a9b4c38307162e02981d303030205ac6ff5365841247423dfc0310f7d17b62048036893f127c2f684090a8137a69718f371bd205bc78852e3a6a24b8c6ff535182ce05a470e533b862e0b12947c64105593bee038820b024a3bec0b0526784160582908c31b0509068e0d181e3040604aa890c1a70b4921be8908e2710de422a8dbc24d054146a6126923ea33b049435c50ffa22642ac16490fe96b34b3c5ac51918a3a3a7a890d19122413fc672b8ff11fcd464614d828d1c65455e2da9153006e04fc29d48f1815623c2890d0c710de391284bc3510d713f7608e811f0d713e0e33286ee874f16dc1d34e9f8b62168a730c349068e2f62720c1230ad52476118891c99cb2c441388cf4872714942d2439187260e420d2c1a526f50f5636d909887270e3c1c941a58cca0f4c0d286bd0cca457a1e9c6bd1e59069615c85eb0cca197432c84ef01221af424c80290572199466183d3077a0694072833705e2075c37743d387a60f52671c6fd22a9330e04f833905e12d760158b5c896b12d43774ca5a12e0d5263ac25304a22a52633c5e10c853056277928e97d70d1c9eb4be98dfa1c0462a4b9584a22a1a5aec01d02923e0a4fdcb6f04a62f424c1c6e51fb9182631c85f886ff16d429d42d385a618244c1837f19c633ba4c5c98b22ad260e37f8982939b15e464c498385a60dfc304890b8e063402307c60f06a90b4e16986b117d10b4e48582d306fe273467c42d3930627ec35f82d317d61bf44858b63172a) (q (ReplayFast.packedGroup 6 0x11cc74292c309c611ec746847907023a2c3eb869501f61fc428085cb1d1d51261fe8e84a88f036c961c54308f63a342a68e7304064b0a425c0f500f91f7e8378e7b046e03ec3ef87ed10961f5c27185010ba2184414345d189c6214422385d10b7e3a3aa22c40307fe3a1c22d8e84a35b021c8d651e3851a0a5473c8dbf20ef41bc838c4791d1541be30c84e301f61a5433c8dbf08f64b2c7468e77287e1fc43eb8447133f1524747467981f60c2414a8816896312c44cf43b185f601ac608924723c608ac11887cd058e39f433c90770e4618fc1d8935c8ba3004417f869501f6135403687410fee14042e88e8e8c4f189c73b9225209b04847aece751c4707e4747462783da0b9473a459b88ce3a1c2398e85010e0c24035861909c60ff43b98e770b363a0c23c84431c463a2a12bc22f0592095c93286219eba490a2ecc6270c4115762ec85cb209915662ae85590d7138768388e1d20de05d47d15071a0e205dc0c68f989dff05dc0c181891dfd510e066881a9d273a4c16682c91d313a4e74982cb1f5528862b186b8943f510c510813b143d510e0998135164944862d891209eff510c7bf84a91d15510e25584a51d11346e68b941b1a35510635e823704c950fe26a85d90a01052e02b814aa837016c35e86bf283550f63f787e10909506e204941a99671aec1d183911a75233620188cc94c71aec35f8cb314c615cc2bc8bac94c732cc35d943d14c532ce35e86bb1966298c2ba8cef04a22c42659c6bd0d761afc2b98579196550f62ba8bc4a877495c27f5439877e08241dc543794ba04ec5194ff596f22cf41298c169bd7049c0d8417d9fea41740be8dd902d637aa465c5e31195261e3638986a86b025409e81caa867142c2ba852e9e47199ca194eb59d6a3c8aa19c5b308621332a18c42d20f550be00e802d04c950b616682cb1e754ade335915e9e3b00ec47b4f158116023c78e82f0913f227c78a500d9d72401c0e08f249e3b022c00e808f005a19a413282ec8f0346a43c082d09b97070475d49bb93763c726e4cdc9201a37141648dcaa01b0b2c1668e249c7f0354069800b07bd388e3ee900c8f171e2c95b83949b93372471182cf1c7d39967328358a85700d40198350a7c7143c24093e31082190a93fc5b3086249fc7b945f38daa17ca63bc2f305ea31dc95454298bd600cc15c834f1bf601e41df84ef035e12624f3c08f012201e221bc669086e279a450c2b91142509e1799425820202baa0cc5ef04b63dca76ec6bd115923d68c783f88d571aac016808f003a022c76e88f500154d3607a80f31b2509ee116829104f532ce659825115ed47fe5528bbd049e2caa693d30716be09345844d0da3fe2be249cc69f06a9061649c86bd0d7e061454349398d7a1afc9a647a18f421eb241dc71d107506161288b4c80ab1aec0c2817f00aa0e7c6a840559272160c2c28d0d00aa298e35e86bf194e2bbc1288ba280ab041453180549a1b060c0c28a398d76349a49cc18302fe05b40c2812d0d7a1aec35f8a3928322bdc5d68cb304a224e4686821f284e50941f880551a2e343c130806104ca00d411c83e50871015640d92cb00aa3572686c6eb1a1a07a2a13c6bf0d762eb435e8cb315ee09445318d27873e3452531d2cd2596349c23c84671ac239ac6af49398d760e8c6a28d511272345251cca3914c534369668d0ca84b36642398d14a3df47bc2fe4a398d76160c09d81351471315662b86fd18a9508e18482fb1b2d5086116941f85f609e2a0ec0a305e9506e25b8438995f29dc09e8caea8331aec2c0813b1789298e35d86bf175a04cc531541794c604ec51c541582be00c4142541385520eba87bc45121ed504633285f10cb1503e2d98712a7a31b2c9e8524da49a46daa06c3470d9609c41bc936b0c3a502e411879ea81317c43408658a5331afc94c53e984a20de49c7c34712c94dc62d583c90add4c9e7ee8036a6370f5c1f9531587860eaa48cc66f12314c2e02b80b4a5ff16cc2188538a5e709c41a5836a8f2f03cc17c822f007e0b2414d83310f2e095a10dc5d304354a5e03380f305f21cf28f2c6d92307156c00951758dda0bc22eac5b50ba9013e02793e896872d0c59182511505440602f8538a1cf1e6494b50878236047c2d2507b8a2a4c9a13ec35f04f93aa60e181bd1d5109f6183827c902f138c40b500f81d201f2806c1f101f21d02798c31905893cbe2d9853e9d5b3ab40e081bd1d813ab675681c320193c7678e8e869e2f3c5c73d4f239d1a3c8c0df8f369e373c6c0df8f2e9e3b3cc40df8f1c9e2f3c5c0df8f269fd73a1473d8e8709c608b41fe91829fcb00cc0b04fe187fa08c427191829eb72c64556825315293ca6126824f17953bf637e8b169d573aac5bd824d167d3aae128824f1641248e49180e483173aac0c5817302e239520c5ceab1bea062c6ff4e4b9c9606240b78fd89c97392c6f940659dfa06240324e4b82e6392a77ece2f02e637b2755c189030e05bc7f24e6d822e067a6ead1e705792d160188162940705cc6ea49f7847e4aea4fad1e70e45278e31286b893bb27d437749c5860e1cda4dcc40309b6110a4cfc4e726e110965979245168905f60be820f1fea421c82e426780c200dc21282669333021c0428eaa8eef08bc164877692c7059c0b88e809287021c17c82c923c91f463e887349273) (ReplayFast.packedGroup 6 0x459e0f99166a577118c23384591d1a36fc742911f0b960ffc020887112da1fbc14887e11cf2121411c86411cf9272e18485530c32272a947c4d9061648723a8c0870c620a5c1af8751245e235474752759d06498e0fd923b8c4e39ca89fc1891ced3f8614a88e2909318c427a8e891efe134c27e4733863e041c93a44b1862648ea1f1c1891cee12c473d83e323c639fa258c3fd09c6184422187d700da15c42588e7f01e60a6c73c910523ba3a0c4978627260239f2258c18924c639da1f1c0dd1b7e043c03f8e7b07c60a5c74083f1044d0f8e3378e7b0c2203746df818d1d0245ac89f830d058e504473e88491fc2190474284b11d110c1618281ff03e63a0c73b918307c50c162718305010e4aec94786190e654a3e043830509c601b431887410fba01fc94752bb80da18c43a087dd00fe1844947d461088e39cc8f2c54302c9460e1f783eb1cee061c74051198c8219fa42ec305251d1cce9918e7a8c9f01c473981751d02193c91e463181ea03e431841eb81ba39da03fc07f1d0e07ac2338dbe83d707ac8f243d188b23a120f5d46500ff4464745807f1cf601ac0f584d510ba39cc105820704063a0c73a8e8f1cee0c1c04285d301f2487439e87370fae1f0c3f691831b7e13f439985491d1a4aec74894490c2211bc74280411efe0d84906827107a14aee8c192baa8e30104742473380fe39ec42e8e7304163a0c18381eb040e39d404291191d16080c73b80f91d1e01ac26a8732a317174c2e35183a2323a2c26a885d1ce6081c73a808503d601fc73d806b040639dc07c820b1d060c1c39e87c51d1e11ec74685491175217642e8e7702de36fc8c1918a90bb446474584d500fe39ec06e8201040a36fc73a8e8f1d0603d42a9885ca307446474584d500fe39ec2a681731cee037410082051b7e39d474180f510b9446688c84791b7d446623a91e49fab479c1624eed858a12841d28fd4968b03dc07986319cee03746df407f80fe3bb46df407f80fe037c692911923ca3a441448b450c62460a03fc07f28d639caa37c62f050901fe03f8e91257744646df407fa5760334010881b00fe36fca33c16f1ce501fe11b823f1cfa0904a338e770402081473a83c11d060ea403f946d9cfa39e473f82ed05922a0a776c0cd01be3bb2a33c0cd01be480c0108237103636fc88c94671d2151ae06e8e7728d305cc8c552bb81be4aeaa33ce79053601fc73f5215a40639ea88cd11923cb3a348828189040639da88cd1e5223239da8f2c0df1a4a05bc73992151cf60a248f28b44a42b518c0b78e7308c63a1c07881eb00ce082c741830b040e39d4042921d0fae4854a24c46f2892110a90ac61928c94466a3180df040608041028e731cea3a3c741817522323a0473d921510ba154ca32c4631d0d518e2728e8ea23305bc73b81751d02053c882806901be446490ac0f301ea39fc90a8e8aa8c3154c2235119840a3a0c1858e8f09ca080473a808503d6037c3a087c728c2446433e43d187a239f2a30c0df22d639fc34a84751d1501fe07080cd01be18ac88d868f051601faa2fc92f010e39f2a2ec2d9067d516e07a8360a87f206c6df52c389e2114a88cc61105112d165a292029fd7042c88c499f89a60ffc242486781ba39dc07c843b08f611cc7468e851fd6267ca1f869510ce39fa4cfc4d50fe21f5c4cf838081bb119c74392c31d22037473f864f1d0211ec746877302f239ca06ec0dd0ee639caa25c611062a39f403493010fae18bc2238e8682b7512c73b400d801a003c0ad49cb84fe1d144e547118d2a1c428cec123233951666df9457821648f2a2ac16f28a7057c73954518a86154c96243e783fa07e40f98e731cea0f9c73b516789ae459aa27c45f1d15513631f82c4a89705cc746544780de041c072541583e20bf439b5301810e0c0c90e52ad85f60c0473f92ad1cf9462e23d8e8c93ef0bdc17c82fb05fe39f473d89f71d21451e17d84d500da03ec2778e8f1d1202248a38e7703e6174c39b87ed09aa13f4239911ea28f022426a806d288e1f5c90e81fd03f239cc1f38e748e7301b473f80fb053600fc03e871f0fa61ce473d82fb0cf23a442778e8f1d12452c06d81fd03f2150c739907f1ce91ce673f80fb053600fc03e87290fee1c9c3cd871f0fa61ce430887851d2213bc7478e8901b6154ca0a8e728f0b39fc14d80fb05fe1a541458333059239f239cc4d101f64a5474484ef1d221a542e8c5d10a0113de08284771b7e0a6c1e6c03f10950a061408241047e08dc17683b9079a042c27b43cd847e08dc17986650cd61bb412083bf05da39f41408611006a00c403981e90366164439c8e8b021e451c4918e8f1d120f3427581611d2239cc320855323151ce611f80311cee0b1c73e8611074a08ac26a80f90e723a4418287848e7308fc11b873905d91e16036808724ca1e1491187d724da111c0f78543258b0584739425789c23a3a06ed2c51cf60bec036847b08e63a3474283fd02f23a0496591711cf200e423c822d051a3a2c26a80fb01ba4c043ea87db1cea488c3b491ed04ee0d9c741825707da41f473e52c5a5863a44082831d0c564b1414252c38ee639cc961944b1cfd4b0e2398e8509c64b0c23d8e8d07021f6c8f6918f1cf25134187916b02f23a02a26c43b1cf63fac1848619045a0a3c13f8e8106ce0fc41f18e82a897)))) (q (q (ReplayFast.packedGroup 6 0x513a26fc1211cea07b431684df1d12122474882150056009403f80c701ca039c0628e7b00d602140608111006600c439e924724021f348d6867f1cfa18fc776462d8ac63a1c26f8e89024239d404280c10c2224342af845908be119c7468e8f1d0a3a2c1218dbe8ac7122474882150056009403f80c701ca039c0628e7b024239d4060861909c618b226fc4891d220854015802500fe031c07280e7018a39ec0908e750182137c2b18e870c3218b63168e7703da2412316c0e701ba205c6df4563818e049409180331a4a158c31684528ac7122474884df0056009403f80c701ca039c0628e7b00d6048473a80850182150c74781f90b263dfc39e4489842a00ac012807f018e039407380bb1d06031473d806b024239d404281250246030408880330062349437886b91d1e07e42748e8909ba164c39e874124021f143f383950b920e942a18489058a39f48d686110d1d122631f85f109124b0c2018e86842b00ac01280c701763a0c0628e7b042a3a1c23384631b7e3a3414a8e7f109e44fa10ac02b004a01fc06380e501ce02ec74180c51cf601ac0908e75010a03040888033042a3a4430c91e309c639fca23884f021e36fc73b8e8b052e07b4740873d248e1c5c8ad92010f9a3a241d281a10b2219fc31f84a0842b00cc0908123024a031c015802500fe039469280c51cf6176442680e701763a0c0358e75010a030437886b91d1e07e43a087e7042a3a24274c651117508562018593091218fc34740c781763a0c0628e7b00d6048473a80850246030401580d109a21c3c10a84e90ac63a1c3f58e91018e13bc42d8e8a8fd739f48f18e7f0b3636fc14b8e81077e456a2b1c4e9018a39ec38782151cfa08c426880bb1d0601ac0908e75010a030408884ed09e23a3c7448e9103f2164c320874110e61f9c1d28815288a36fc14b82951d02456c73f44e9818a39ec38782151cfa048473a812509d23a1c27684f11d1e16ac7448e9103f2164c3208563160913a62748e8b018a39ec38782151cfa134403581211cea021406087eb1d2213bc42dce8f1d1207e42c9873d0f8a4a923f5c4d1024239d406087ea89d31c3c10a8e7d09a2034405d8e83018a39ec0908e75018200ac27480c71d0e3a443f5ce8f0c3207e48d6470f81763a0c3878dbf01e603c473f833b1ced1c3e3189070842b048473a8e2309a2034405d8e83018a39ec03581211cea0214060873d248e48743a0920123da1f5c3f382151d221c3c2768e870c321fac00b83fd1d363a148f18e7f08e60d048c18dbe8fd71344221470f824239d404280c109a2031473d806b0e7a480408880311d12158c16283a5072a3a3a2b1ce8909a20214060806b0e821f9c31f85630b263a3a2b1c4d10912100c1ff83d11d0d08562688111006213c42778e871d1e3a242c9839508061c3a05dc0c51cf601ac0908e75010a048c060811100620f0c0fb80bb0f3a1fac900856309a213c427787411d0e3a3c74487e70b260e5420183a9042a12222b1c0bb024a048c69285d901761e740908e75010a03040fb80c51cf601ac0198123024a21343a087e70fd648041e1811100623494747885b1d12164c1ca83a91cfa1d64329863f0d7212242018e870ac64b0a42dce7510b622ee250849b0b5e169242dc06b0c7e195448e8e7c909b349474784e109ba3a1c7448559a586156451047eb81761e740908e7503ee031473d806b010a030439e87e59d1e135c270944f1d0d1e76012802b00fe039c31880e509d63a2a05dc1211cea07dc1e180c51cf6048c0608111004a00ac018807f1d221e74073863101ca3a2c27484e71d0e3a3c74486190b2602ec42687e511ae1fac10ac63f0eb239f205dc6311d163a3c2738e890b2602ec90087c5033e17140dd8215230239da3cece91024239d40fb80c51cf601ac04280c128c61cf490e87c50fae278c2a1879d10b63a1a3cec543024239d40fb8025005601fc2af8e8f1d1a1e7445d85910b263a2c7448f090ad9278e03f81648eb30eec162470f89120e94a2641eb9a4a01fc0b286d913c5030606082f7018b00c490140c185ee00cc00f8025005601fc73d8309060e0bec7488e831cfe030442794471cee36fc3879375018a1a3c0f584879a4a1762062ce8f1cf60c0473e83091d221954744863f060e3a0c38783b51cea0e9417d8e7f00fe00ac17b80c1288e36fc012884f1cee4ab474580c50222164c1ca87590fce12242438403223e3a1c22b81891d191c3e73d82fb1cfe01fc01582f701820c1c741802501ca0c0473e80310e460ce41ef41eb824a519a060ce7b06123a442778e8909e23a1c2018e8f004a4ab474583011cfa0bec73f83071d06031406180c1017a0bdc08880310d0e0afc16282d9074a0ed473c8e75045a164c1ca87530eb21c3c410803f0b8a36fc2e981eaa55b0c24748807f09d64ab28e7c6f10ca61ae285bc6f30d5a195a7bfc7c50b91212699483a08ab313bc328914e8487019c2e5857109ae18c403f87370fda21c44249105094615b42c891e527cd090695d8d251d1e090412185591d1a172c748823f1cfa11642338e851b7e3dfc85b851d239e158c8824f7f89b213d47448f7f109219041ff943ca57700d4229890d258613447448e911d1e4aec73d823f1cfa1904231846708b23a346df8e85223e172c1ff943d10e14aee74784d12575) (ReplayFast.packedGroup 6 0x906120946e842b085403f8954844318c418d8315063a3a0c73e8e9103f6021c9474215801a01fc08581a9a8aa39da0d0c00d23b244120adc00d00fe057c88240d985fe2d1498b8e7b23c6205a062c5eb0a81030606084751d19030623c8dbf227e11d474680dd1b7e00342b89225220902ee0f9914a804b043c258400d82b63a1c12b8e8f0062003473d92051d06003473d80c51cfe2d1405d8e7303fa056c743855300620a1ca259202801b02ec739800d06ce06a4741400d834239fc0ad8e87004a3a4430c80d9017639cc0fe855301820444236800d241106a60d08e7f004a02ec73983631d020fac42440d982b63a1c05d8e7302220c341888e7d1d060d9c1ca80d8804b068473f80bb1ce607f40ad8e870aa6009473a80c1022201fc189879d042a482413f83671cee3a0c1f7810b07be06a41104215804a39d40198031010e022473e82151d1109fe0d08e7f06261e7405d8e7303fa056c743855301820444904816f12c60d9c6df87331d05068605d8e73034251ac6df41eb8caa3cc20d0cb45017639cc0fe815b1d0e154c0128e75018200cc01882950342186474881eb010e022473e8e89063208562778655058a06bc25041eb817639cc06081fd02ea3a040ad8e870aa60444904816f220a0d9c73b8e8307da496a0d0c87512021122012c1a104fe3a4405d8e73004a00ac03f83130f3a085413f8e91017639cc0fa808502b63a1c03480c109a213bc3a08e891d1e1f740f541a184fe3a4405d8e7303ea02140ad8e8700d2030473f8b4507621d043ee81a109de3a2474781eb8806154c22041a19cfe2d1405d8e7303ea0304042806907621d04410926d2446119473d81eb06c63a041b38e8303423a3c1e88e7d08ca39ec118815b1d0e02ec739855304fe3a440fa80c1006601fc69285c90b8e16442c98e890942126431f864b05620e941ef83ed1cee1bbc2e984b31d150f460ad8e87017639cc13f8e911cfe3a3c2a98b4503ea0304042806907621d0441080330b9216442c98e890caa12821d8c15b04ae3a1a0f5c15b1d0e095c73f8b45090d06865a2827f1d22119473d80bb1ce607d40ad8e870182044401980e3063e0c647418e7d06ce0ea40f584870342136c2c88e890d12128213fc4651cf602ec73981f5010a056c74380c10c32138c26f85591cfe2d141d8827f1b7e0d9c1e88e828ab3137c0ad8e8708ca39ec05d8e73061a0c4473e8e8304620d9c4e58e8e89bf056c74384651cf6186405d8e7302220094015807f09be039c3188b4508da03947458e7f06ce0d8c2738e831d023a3c74483eb260a1e2a26fc15b1d0e138c2328e7b0c3202ec73981f5010a01a406092470e8247b43ee827f09be39fc8f18e9b002e056422444df817639cc2328e7b04fe0d8c74083671d06056c74384e303ea030404280690e821f7492387cd24da47ec30c8111006601fc1f583df074a19fc0d0863f0b224c446df834125f2034474584a109134a54744427f82b63a1c27180bb1ce607d4060808500d21d043ee924723da119473d861904fe005c221446d82b63a1c05d8e7302220094015807f01ce18c40728e8b09ce3a3c2368e8888cb1194018828688cb00c490286111d0618ac3128464890f056c74380bb1ce602140fa8111018248242a98e8e88cb056c7438e9109c602ec73981f5010a01a40608111006600c40628e7f168a480c497926d248e038c73e91fb0f9a0ea40d085912206128488c8e8887a30c4418b8e7f1cfa2d1414a91ac87830a547f0800704ed056e05d8e7302b636fc231910482b70374232815a872b1d144d9421581ca511ca2c40c5861e03120f5c75725ce49e43a9922f04620d9c155827706521dba05dc0c1022200cc69281210246049473a8085017641340f58e9106260c7c18c831d1cfe3a0c73e8e7b168a0ea4035821507823a1c74785591d120e5426e91f8878302ec0f58e91063a39ec18c8e7d01820c4c73f806b024239d418f8e8307522d14826808502220f040d0920104ae1cf21e0c01f0176033c0f58e91063a39ec1898e7f0182206c6df806b168a41340908e75010a16441e0872124da136c26a8e891d163f848b294708783164405d81eb1d220c4c18f812302420c641e08e751d0639f41d4801f019e39fc18e8e7b07a251b411880c1103636fc07180330062488c3c482ab05620b1c31f8263094217ec3068e891d0a100c2408041083d0f4614a943e842b07ac74881250246121a0f5c2150ee202ec0f58e7f061e39ec03581211cea0c3473e8231209a0214060946324da0f447438e9b0b3601ec6df43d1817607ac73f830f1cf601ac82681211cea0214060821528c649b4318944e842b048473a80bb03d639fc1888e83061a39f41d4830f1cf608c482680e301820444019922323f60ac40d0863f0c8216442508e8883d7085473d8123024a00c40f58286842b085414a91e307a236fa10acb45209a048473a80851d1e139410a8dbf07620f462338e8687632d1430c8ed720ee39e210ad04d00d6048473a8085018248743eb924723da01fc10a8e870c323a6c00b91e50891085682681211cea0214060836100820f42063c45f1d0d02ee0908e751c4600ac012807f018e039426f8e7708ee12247488feb1cfe1a5426c821501ce02ec74180c51cf6048473a80850c5a0ec226fc5631d0e122474884df09b2)) (q (ReplayFast.packedGroup 6 0x3a0c18f81ef03e239cc96a808d1eb907c60fe8e8e83df002473d8231010e135406e8dbf00c60bec14a8b4500ce003403f921d246e48bc2a1827702b24b1206cc0091cf608c404384d501ba36fc03182fb052a2d14033800d00fe498c90e9237245e150c1828276801303746df8063168a002417b831d1d220c5473e831b1d0607bc73c823701b23a2c043844b1d0e030474280dd1b7e018c5a2800905ee0c7474883151cfa0c6c74181ef1cf2036474583fd262e03746df8067001a01fc308885102be1f5c1108e7281b3002418d8e83062a39f418e8e9105ee018c5a280dd1b7e07bc73c81f1053e3a0422f847508d63a1c7468e8507c603620f8c3151cfa021c18d8e83063a3a4417b8b4501ba36fc22f846b1d0e3a14271804124c60d820f7c08700ce00fc14d82c9045e01f438f872724661e6c841926503de0cc41e286730e6d0306030860d04c90026004807381823a2a004c06301ba36fc0398e8709aa07c4308862b1d220bfc34a821500120a6c73c87df0cf900265a280dd1b7e212c01c8009008200fc4288e851cf21f6c30682370f36098c1638332842b1a5426a80dd1b7e2d1438f87290fa61fdc2e841f180e63a1c031832101ba36fc03f91991cf200fc14d884b0e4e1e6c3c28285056225520f7c2f907a101ce31782410c5e01fc278895480c703746df8e7f00e607bc74580631cf60c3c317821480c707bc7458e7f00e601d403f825700c613642698e911d120c4c04880e480c7095c06e8dbf04860a5c7408e7f00e601d403f80631d220c4c95f80e510fe0fac4e940639cfe018c0f88e7d060207bc745863101ba36fc033827d010e487491789b304ae01cc03a800d00fe0a0c744809101ca0c44155ce8306ce514a141ce7f00c607c473e830103de3a2c31880dd1b7e019c13e80870e821f1c88c427d81ba36fc12182971d0239fc7bb927484af07c473e8231060203746df81ef1d1618c473f807300ce038c26884ed09e23a3c7448e9107ce021c9239279251621720f8c0dd1b7e090c14881f11cf1090e0f78e8b0c6239fc039807500c601fc12192a903e2134427684f11cf23a3c7448e91045a022474e830923da09f4608424383de3a2c3188e7f00e601d403180dd1b7e019c03f8e7d010e0c04846922f23da095c12180e509a2491c747827d8c4e270c73942439cfa024446c82431d11095e73e80870c6203746df806706260c447488e8324ea4a3a121c6230c52197c748864111b507c613e8e7e83df39fc22f8073818207c4743806300fe3a2c1418e8900e639f404792a9254239ec12b80711ce603746df81ef0e2e0c1c74183eb07de22e20f7c1ef03f6090a039ce8700c603746df8e8b05063a241a080731cf60c04155923b0e2d01ce0f8807f00e60c3c491434185063a247438e8b06822ea473d434180c603746df92950faa488c11883010e2e4afc748927510ba0c448fa42839d0e3a2c26a80dd1b7e18c40f8806300ce003403f8091254239ec14182571cfa0d0495f83111d223a0c93a93010fae48bc22387910a860c161b392c4850707c403f8091254239ec74380dd1b7e0a0c74883130c9e0392155c4d501ba36fc318806706023a9414b8e8107d63a0c93a8367260248bc4d9428381ba36fc006807f06120e5414b8e8107e206a213ec30d28b907c674380e303e20d0494e84d100c603746df82831cf609f473b80f101823a2c1828e9109de0aac7478e890fae022446a81871d060fac740430581ba36fc1848395052239e416c8e7d060a3a3a13ec3e101ba36fc1f883ef1d023a0c14b830706be09f43ba87c31d1e07fc1e7439581ba36fc3188816855703746df80c109de12247454283a53a1bb4140c92f23b60bca0f8ce8701c60f7c19f84d101c603746df8067001a01fc163846506820b741738e7d1cf2021c1178291053a39ec740916b07d639dc0f48e8301e207c4181924726460a0c93c828105560e52232cd250ddd0f7e0318e8701ba36fc69280c11d160f7c88d84ef1d124a543ee8729109600fc83c8e7887bf134474380dd1b7e018c0608e8b0c621c2c2898d251d223a6c73d8e8f060a277473e424387be3a0a031c4651cf6018c95f8e910c32090c7434257861a0d02121c4651cf6018c95f8e91061201fc03a845f1d16095c9548e7d1d1e021c121425789da3a3c74480890485018e2328e7b00c6446c19f8e9106220c3430c8e871cfa3a0c06e8dbf08be118c7458e8d09b21d440c48e8107e239da031c4651cf618440608e8b04ae3a1c0318e7d010e0c04225ce8f0487116474284631d1a03746df83e70485018e22c807501ba003403f82d92552018c225844f257645fa12bc4651cf603043088e8f04ae18f406e84871b7d095e74584d50c620b1c06e8dbf001a01fc2fd846d1cf2183416c8e851cfa0ff404391831d06095c46a4487a3062692236c291045a00fc42582590eda1c9a232c611264509ee13d8449807e466a1efc3ef1ced0f46164833281bb037473b83b128d239ca1d8c00d00fe057a1cac1b11ce90d8e26a92f084ff3a1c73d827f1cf20d8c748867910ce36fa13fc2fb00da18c4268800d00fe41bc74884ef1d123a3c044840304fd0d8e19080e300fe451c39c8dbe85633a442778e891d1e100c044806d0c621344006807f047e39f417c827f87ce487412bc7d728a2110210ac21509e2) (q (ReplayFast.packedGroup 6 0x18ac37a4b4582ce3d92582c06d09c6486a56dc6b90a4714942918036944344ec34a911293ef15d42bf8af8865b2c7c54a832d15b527ce26c86950a0127b60ad84ef1bf5278e8aa8cfb19b615cc65c49dd82ee41622e7c1fd0b9d272e03e87eb007a00224bdc4ef12f5170641d85c1017126ce04292388177134c07c80bb21d5266631e846322d9262e10483b31bd525fe93886de92c70f5c1dc406f80de0144993471189b21c424aad42d001124e60f081e90b624d92491c08705f2487248ecab7158215fc55844db89b64aac06d4831883220c49a24905815619ac85c45c78a1e066c2e349018a36050a47ed2ff0d663dca478d1e9237d237692287a70ec2084c8e448db8e0a311a380c701185522d607788b491b310a406248d78336197e9fd91a50cbd0eae07983aa91ab08bc11690c4917707dc0fa8fec916b129c45a48b9826604d45c148b589a63642458c8b1237d03ae0758d90915f505c09a8133175909061a4824090ef0d244b2487588b21502439c51d20561b5c1e4856890cf0c1c18190c090bb47a41ad485b8dfe1bf466541b7836e16a2427c70319291dbe2cd876e909b1384a30484b810e4a5a002c1f70009136e26d88dc909312944cf483b89aa0e0240bc5b3176d205604592a28fd700ec80741318a9204c23f3c5871f3d1f962d689f2855707641554201839a08023efc083133106e610381b88f8f0f6476947c382da4d423cec37d27391e461308265047245d230bc0ff0c2d1e2e02e91c28f13050c0a3805f1ff11e1618c86551b091dd623c84730d211dc618d82888963177c2588edf26891dbe95b82d28edb1abc6a945e78bbe179c9d3475797821c0c5e74751843e0fe23a6c6cb25e51d162da907a8e731b94836473388f605f238bc34b23751c3e09693e08e1714542b246fb8bbe4f4233fc7ab0ff119e63a6880c8ce710648a2927b0ffd184e11e86050c25197e09e81c48c9f094c81b42478c9e169c2d18209048d0126024864f8dda42da024c5a70b46012435786b31aa61bec83e865e8c8b49cc9f94643849a093c5e4464182460d42318c5b30a710f7e1ef8e931d2d18b62f493548c4f09c40ac836e85070564141462585120c6c1dc424985760922311c34906b517e612885d1a67e0d722e4d0511f7205bc71945c78902262c321459b8cc6457a2b1c51d0469031633080c48ab30a7c71c45138a3a3cca27bc7a906b113b621d856a89cf011c20e87d10131137e129882b238a24e42ff419380d2019c0c944d182762d32258c5732289124620c847689130e2c4684487a6be17e48d18021028511de1a48ca488cb18ac454444b8daa0f9e34586f2836f168c0db43e39cbe129c72e43df81263a4c7d482cf1f8d0f4604982cb1db10f3ea1b813502662e9a059c0ff01650f1636a86f6878315b41ca847c87632314935929a87570ea43bb439589ce12621afc4dd21dd0d06070918c8667212c26a88b4863b079402b81e2862b0ae4a1481a5222d0c26979883b27a10c16322928107550c0633291de8367046c0d942b180ae47da100c11b040206ca155c0ff050b015c057428382660dec0c893d5116509fe128934e84fb197417984ef13d909de331897e84c7098c13b8e110522413a13bc29b051a383a131d03f1c1a0a5481e42578cca0ae41794243883223f2120c25112c908c633582f48443088409a813b146d088653081331755060697d81810b06161464b421594fa04cc5e841f180d201b47854181a5f6333497d8581193d05ae0b58f0f1fc606046fe416b82d6379c0ba8f6c82d705ac0b48e5280eb4e5403a81f11e0e060c6fa41f182ee05b46f041ef9fe207bc7d281751c3d07be0c381711c01062e0c58e1c8353109c79741a18cd215020bcc21d03a205949f5415b8cca0ae432e40dd89224a3206cc6630cd60b4a065c103015901fe33588f080eb4c0c0bc818d262501ce26b81ff0e6d01c618f914080c7051c82e400d81f24bd2004c3b11ce603746df923d001a002408589f71cfd00363f283b11ce603746df816f1cee00340ba8e8107da496c882400d876239cc00480dd1b7e018c00480e701ba36fc03383b11ce63a0c0fd8073243a48bc39b871f001a39ec1b383c0801b0ec47398e8303f603746df80670012039c03987370e3e033c006807f28aa39dc32380711cf101ce74183b11ce6002406780cb001a021c044800f1cfa3a240398e790472173474280d900ea1c7c8fe815b0c8e39ea0adc36704ed036600480cf01ba36fc14a921480eb002406e8dbf001a01fc0638477035101ce1d88e731d0603746df829b28be39ec1b388ae80e313dc0044063a8ae39fa004c00900e2278c004806300e307c4739406380c63a0c0388e8701ba36fc2af81a080c7498c004c0731d161f940388e8700ea018c0048e7b05f603746df8295168a003403f80d91cfa056c7428041018e0d8438f8089001e47f4744827709da430c155415b80e2116474340d98fca018c0048e7b05f603746df8b4500ce021c90e80dd1b7e018c0048e7b052a01cc745922d018e3a140388e8708ae056a063c041109501ce063807180e610ec03180091cf60bec06e8dbf052a2d1403f867904fe135474880d91cfa023c18c80e500e239cc0f88877000f019c90e8361246e48bc003815904ed03660048e7b01ba36fc03182950cf23a4421d827f01b2) (ReplayFast.packedGroup 6 0x199c77290b900b22ea4a0c80ad01a2040c25091969def12942558ef692231474488515b8d3a14c28abc08f01160bca8a9d41d01c921ce2d788729df73bec2b346498bc6143432451438cd20f4a5d7d191228640522bccbaf174215e45d14bbb8bc217f45dd8714a29710c472f452b8a561a6a8a3c251266d3e2e1798f8b05e9451663d84fb194d45060a7915906d92e461388b90a27f468c8844e3f9d3a0ad475041a382c6059409181a291930f5c71f45239192148a4f9c0fb13e513a626b84e888271acc209421b81f2086a461c37b118539ee1048e7a97831b5c87e4817810a2f0232cc519102d09f613e865886131b2c184417983b605e21c6c38d04fd1c4617f871087a30c841e8513b81ee5052006c1f3001913a60f9918a84f70a4413d4413882613a2450c6651141086e0f9821a9e13274c784473b8b5e1cea894c05f0871449e3458f0aa23f142c1a58ec28e771b54228851d0e7523d696588f4a2330d2ca094f178dfe30721c3c387072e2afa720ce410d712fde5fb8f1717f12fde2bf857917ed445e60e857f17fd1cee39d902a94eb1bf453a5113827a50ca5d7c57f0aea2eba882c6ff17852f6e1a38bdaa207161c7c04f178aea300a754c13327ed372e78b8ea91b964022324c4810c91273694989cc8d8b1b0c36246d98db211442c3870a871f0e3c1c38a96a203017401b4c378afa30da87dc6ff148119261a586488d8b1b143638c06a0bb417417750ef827a14ca875c0ff05e12e4e154819b172543163358f62a187051c00450b7a5861bca83ec101050941e601480790d0e126283bcfdd0289160e2c18585195941d6679857f19692bae06780e30a0d27de4fb8aea8e9746143a585069f8f41fc7e350718dfe2852837c0cf015d41b648684c6a0bb493c178504fa3463f72210c4211d61413628a856e836f06dc08d85a8879346441e49228a07f1bfc44f500f8fae4c020f1c21f03c53f8e35f85170d7127364e68ca695d72bac2bc8aee9ca73f8c0b78e52a01b0bbc7d282f09fe3440429d4a758dfe29d2665c5850afa332a2ccc59924891a36346868b01c93fae17e80728cfb1bf433e4fc782323ad2510ca21226d3ec6153824b16772cec39f46858a1a251c92246838d061a140724e5b9fda396c0b790749f4b01641324649855219227cfc347125124b6496859c8507084c2bd82828b33066c2cc4f8f905220949ec4f7f8daa354a7bbc6631ec53dc684387889ed7080c0b24f5d87da26927a6c5b51f7e14ec28d86309e7701944f8c9f1209605dc7c94f3587f24bbc1fa4f3186924f5a78cc4eb098d136e2c984da9dd33dac7b88f191ed2164c2a984da9dcf0fbc37b4dd3a0023fcc2528ffa84eb1b341bd82749ba33cc46e884a7094a3b9a6e8d12709563ba21f1c3e31ba612942558dd09e633bac89984a922511d1e1a887468a6b14d437b4e3f9c7e3b5a1f3c6d707cd18c631881e68fcb0e7c1fc45358fca4d9200dc01b0a692ea600d8ba895b7006c56d478b80361e2a322c01b0c893c3e00d920a8b9b006c2e6402580360092038c01b00e1396600d8e589e17006c9f942678036099a2eac01b0ba93c2600d93989ddb006ca024ed780364fc2769c01b27f13b2e00d90fa9d63006c8ab4ea780363c22752c01b2705238600d88e08fb3006c3ec478f80361e3a072c01b01c900de00d80369d3b006c8a94dfb8cde0f0c1a94da7907e20da1c4d32d0712489a650cda71bf5192e2ef86c919410c161548304835714744d283db26521b3c2d881ab2322477c0af864b228615ba74dc01b0daa112c9f94e978cd6477a749c8e724c12176286813b10ba4d22748c13b26693a3e1e19242862f0b1479883170de9071e2f881c68e2716dc38942d185a24972746c66b01560bca168c2d110651d4600d86f707b64fcca0287509d17048c8ec465b883212049d5865a9d1300c49e44e878d0e4ca2733c6d51ccd3a1615c935902b502d605a838500b20312741cda70d713a061a781429b4f006c6d3495f8b5e4b9227cc4f928b5148e00d895f1e3e0ad42914e7f8d02249a318d3c303d1108e21186309cfb0aac0ec8143028e047c3d84e7b876a06d273cc5530b8139de08792a09b9f46740b043e387c6373a73ac3fd0839377e1a38358923742fc738829121e515561468d10878f37847038dcd1c9a39440258e5684db0d2c13683c706d50dde7a68ddf05223cea16bc09505ad09d60ac83470aa9006e00d827506ed006e48d801a926b04d410982711e4d0dde49a83769ce715dc8c94e5f8b5a3ec272ed3dd1ec9392e6f7828d1bd938e61318e4b031205cc032828d1bdd37261488fb687bf37241c9817707bd38968fe871f1fc1388e2c884989c3f02240428f8e9c3b19a494c4e1182b23e8a700c4171ff108c605582308bcf0a4c71245e58bca179a6fec29b1c75375635c83b71ba937ae27786f29bcf1bf437f8b0e9b7f1c0c6274d2591462692652c5b50a7d14d635f8fdd0a6a1e2a64fd21906dd325e2538468913f349c8ff47938f26227a608cc11038206fc79a4c11801206f47634793a01a070c0de8ea685a31e4c1684bcf85923b2a5e0c08301123ac205dc5d3017519f637f8cec89b3138c223432f89b20bfc34a867c86530ca41978b6e976f134c25384fd24ae026a4f1c6fd13c521a692e882f10d248825d4d15308a92c161fe8b049707)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1064301465784a23e7a324d42b136d165e095857f8db618f229ac253151d0f4e0778bb6865b015c19641af835e009a1d7c50b12910e5e37e86ff14ea42941be8bc2863f11cc2a0412b870e04ac4b3427d8d5e14d2095cde7063e04ac13e85b52862332a13ec12b063e4e2470e895b221104ae37e827d07a604ac9c483470db6455431b90a50d8e15fc67b8cdd19e6143413885e30f0e0e3e337921e83430f9c785412b8dfa0c7c13e83d5071e19a435e938907a61b1c36f88630f5621943fd8347075e1bbc2cb841703421acc35a86ad0bde17a4636837303ae077c1cb91410255165e36d86ff214a4b3c66e43af875e105c262c1a10d5a354a1d7c6c70dbe219441f88110ff60ebc1eb894f196e32b465184811ffa165c34e930919390ebe2628c8484fb160c36d838f1c820f4c18f838f0cd217ac062827d034a279c9c486330dfa1b1c36f88650ff61ed415982a7082e19241d7873f032a0f0ca01812d0d32087491280e50cae124c638469983c20b6c1fb4649987e4b3c61943d3871e450c18f43978cd217bc72c80a518d90e3e37e83d3071e0e5c36d86370c910f4e1c79389063e44244ad85710dfa2ebc8aa4397863e0b4c1c7c31f018a105c9c483970b060e3a1cbc66107a50e3e36386df12b621943fd838f0e062d3c9678b5a871f2d645a5431f863e0e3c1cb831e86fb04f434c8eb70dbd0c7e1be86fd063e2ffc5bf8a47027a25ac88b86df10ca47143fd8eae863f0df436d831f2149151e2f18986863f1bf42a3837d07aa29d488286db10f204f437f87a50f4e2c3c6478cf70eaa1d8440091ad063e2d8c04a824d1c6e0b540ca82a92292311a18fc6bd0cd21bbc31b85b9274a0c7a2a3c38712ce031422c846f082e0df436d86ff0dfa429453a8bc3226e127c8aa850d202a337224fc13d128e21e21bec38712ce379c216837d0ae23fe431b80c50d7a1b6c37f86fd231a2f0c6798c8f19ba09c42f184810a8e2d8c33481a1093e1acc3568235073e43522a3c271068e1b1c126940d0f42261c337879d06de151c1e1835310b50df637f86fd12ce29d45e1813306f9442637f86fd16c5256e363895b268d3abe45983571d5e2ffa1bec34706fa44241ab513792ce0df4910886514ea47141be86db10f24292884d1c7244142ae36b8c731aa60d4272ac1232211379615c827c8a4314846f248a19142016c12b4e41858e03142fd846f08d611cc1cd8391232642ac86c913708da39526f2c6d71c810ebe6f283af06962dfa196d1c3050a033c162432986520cb2267cea7099d17c62f8868121ed48de9668479098d2d5e19590a693f3199c4fc457d8afa2d5a919c9e7244948a6966918f05e13bee77d8564a44f13ac37c4e47943a2ba404a8a949c6b1bf46474c79a11e38d41468e46969316bc96b4329865231e41948b489f1f3e3c92e52258d121a1c072521b925e3f0a90cd32307ed202e366880aa42b3fa431e520b8e06305a2c1c6fd0b0537ee3a68dfb0df5482637f8b62a3ff479c18b4f1787b24ff2324cf170d8e1bfc8c690a516c633cc6238cdd0c92323a18fc6d70a3a487c37b831f0d1e2f04277937096930cac5a44da78e0e2c3a532c271187929665328a570a1e296261bc585186d34162a88da727a533d667a87031a0947e637e8cf2a3ef2b2c3818acc9217242c6774dbf9b7e3122532c50d0a1629928fac6fd0dfe311a8a5c7f90f560dba405c80b27593b968a58ee4a24b449465551ad90b650cc852515d8c163bd24fbc42d018915f62c2857d16a115ce4fb8b1115fe15cc57b513f94fa1c0c53b484f909e324267fc57d19911f1e3e3913c920b16dc4824c738a3a44220dbd3ff0d1d05360db849b01c205342d24c6998d21c143838cec989b313467f4c6998d21c0c639465d8cba195c344913c9e37148489f4ead9d5a3c6c00449038a16240a7cdd15d04d21bd277cc42f1cbd06d60da82090ded124e24986870cad091e450805704ad0126123804885630a1415880d1234513169678c7e819742e402b80cb015a13140688ef898e346b424c4a4f88e614e230ec5df0c391b0e36186c70dfa309210ccc71149e086453b4ee3a6ba3b8c0d94a4f98e2293a2f6c4270bd93b8e06f82bf2871385620c8ee3268937de70a818902e637da70ace1502ee3e6a665c6fd199547a62d992e4a3c70b940134c4d989a0aa45b651dba06617fa8e1d42705dd31c6109821118e146f630190370832324a8d6c6870df1468e229847ca33b1b5c939519b95d611f2670ccb1237e33822b7c70319bd15a62b484630add466617682f50cca3f52469cabf0e062ada3c9c79311a542868d582912141376e6ed828d1bb91e4e3c982911b95465e3818c28a32724bc2328028870f1bf41c3418d831a43640bb8fb8831b06340ba8fc29dd7516c1b080e91dd543363408028882310442ec4dfd9bfa46f47178295214d37f68668dfd2125447e88f8a910bc62a3a88fca9515122a0c5408a870d8a447a72ed193052a39728c9cf5902d23f0a8c8c6ff1515463637e86ff19ed462e06780df044542269438222853f2dbc3818b64852f0a7c14e82972111181e303925ca30b32c43818ca6a30700f401d8008a2ff199c7b1517591461bda8b5c10d0a0d0c4e189868ea2cb341c3818cf8a2bf11642b24f23826a177c4184ee59dca49fa29ac51b0a693b9679184310b66) (ReplayFast.packedGroup 6 0x5c60b88e0d02ea3e4a147c7030441061e147829682e305c40c38dec852f0a5c2f38e20851f0a64147829d1c61024e33284250c46092c17a82ef01260a9c0e5875b0e7d10963cf87a70f661d8439f81cb054e024c9184423a6be1962210c1411df1106e3828b8e87cf108c7588433028214fa1f2cbc5131e2eb21bed1e723850cde2ae90bc8627034428291a285b3023c04582f0857710842ea41938f6224040d4413fa38a1ed41be40d987aa01fe1c380eb057616dc03f86bf22de036437b86d500fe0aec075813f01b21bdc3578f77043e087436d842703260ade61383130df1064e913848d098e076496940d981d604fc10f821d00fe1afc15d876f00163ddc2fd8ed701b21b5c5e0833720990366075813f043e01fc35f82bb0ede002c74d80d8822b109c26340d980fe1afc07582bb1eee1dbc15b92210786109c08a86af25a604b406c411581d604fc10e82bb07b201fc35f876f00163a9c213821f1dae37ac263813f01d6073c075807f0d7e0aec3b78f77027e087c0058ed70d8a16dc15b922110d61c6c10e816507da083c94c85290946029c0ec84c3097211545d4850904561bcc27882d9231a064c08a42d99dd23c1a08ad22110ca20fc41585e110d21a6c6098859009a04548ca83ff07fa44ba09fc2d900fe0aec1ce82bb01d601fc7bb86bf0ede0adc1ec86db0bf60e7c1fc833f01424b6c09f903f09210ade36d8c370b0a15f4798938681b31bf443187ab10ca471421284df16fe291c5da407f81d60aec2db85fb01b219ac7048d53056e01fc159c5b70cd638246a99163015640e40f2811b05663ccc9b242b78b6e19ac70483e51dce0ada1f2c3e5062e08c215bc5b70cd602ac81c81e50236106a06cc0eb057616dc36d85fb04c20e7c06c86ef207e356a06cc6db01d60adc2fd82bb0b6e2d7410f866301b2160c24a86d71e160f9c31e44958db60e7c13085b716ba087c10e858f0c7a1b5478b88111dce3e6c7538a2121fe4822246c0e30916305437c433782be048c19b447788ee3e340fe902e88ef07d40fc8fe6856f1b6c3f282d901d60aec15b84770142467c08791cb25b6046c9cd447787b20cfa15bc2d907ae0f6c07582bb0bf61ba433192ef0142467c08792db023647440a4939b0042131c1a885a1056e1cec8d890aa856f338c15b85d9124d0cde1f38f1a856f488443282b709be4e2215bc6c501d60b4c36d911f08ee251a159ce090ded01fe2db8b5d043a0acc19b8eed1d4e123403f42b38cd602ac2db83e504620adc15982650856133a20dd3a3029200847c542d98db626aa15dc0eb0db617ec2bf82bb04964c6416c841b0d7e16d494c92170cca12442b88f4d0282099411e823b0bea332a248c5b5244221a443287571056375c301812d082e397c318441b8db615fc2fd82bb05b2092c9c486fd0dfe2cb48528491188d0b661eb8c2705b2211a1c6c0351e190df6922870f248509b61368eca862f08e418b42bb84c215fa075c38701d60f52136c2bb1e1103ae591826d0d7e16cc8b780eb27121bf437f896717d62d8a136c0eb0db64e24852826d06fa0e32136c5e10db609b487d437d868e1b1c2f0887906fa1e943cf882f0a561c521c6d3e920e109b609e837d071a2472075cb23092a19ac7b18495271246343228b23058e128c36d86fd0dfe259c53a90a512d6276c623837d027a4fec8aa879f0f4e144c8d787ab0ec23374587850d11ae066c342859904da07cc2ce8e3708361374075464587ae2c922f8c66b0b5e257c43092b10d4a028c3224495892a463435f91e9164512569c48b230db6463437e86ff14ea4294331837d092a4554a04892f0be12cb637f8e3496470e1c3a8824b27121bfc37e89671bce0d1c9f48929169646321a6c34917b509261a68248865b0cb47c54987883214c23a8c75107a91b761a391ee892b1b7437e896716c6261c6794049892a0122523c717170d253e1eb8e668ea30e1c2bf438982760e222fbd18d22c909262fb82488dbf0de48a3454f852a153a2fac6bf2701124e2fa8492882713bc20944238a32108a2e7c0690b9d03e607c91668d17015c73e454f89aa153a2cbc5ad1ee23efa2bfc94f0dbe291c1eb857f0ea20ce489a85970d021a2c5914751948e15fc37886df129e1b6c78a85970d160e7c3a84b2387ae0f6c76b808d01164b1c63b4a47878a165a408c6d5224d1b7e095894f1022291c36f86db184e4a7c1e28312951f1a9437b4a4782562cb4408c12b129e204437c86df87ae19b494c93890dbe19f24adc1810b1e368236fcb2304a21bfc7308a4726d625943d28c8d195620bc36f447784a21bfc7308a4712ca306c622895b08ee15c47008a8e964727b48c886ff27ae2c324a7cde7129e2c8c9c482510dfa1bfc4b393e91cc233dc4948b4b9cfe33ca591cb23129e0f5c592896727124fa48c64b2d8db61a0431e457f8256249c2bf4b258572211a591c94f2712379c36d825116460f0c1eb86fd0dfe29d44b38c8f188e2d8c4ad8477245615c420b8419033642947fc8cdc9647094437e86ff12ce4fa41a3918d1252399c6794a8fa24a4fa45fb4a47967a4fa45b049ed868e0d24557494796422c8c5968b27164a0d2c2ef8946930f094c7cf494f825619f24a3c5750a163b0a408ce7f0b2d1e760ad89ed093116162c28cfe8f0f094459746df8dfe106444f86028d33)) (q (ReplayFast.packedGroup 6 0x38cc0c383cd2115028e201808900da042486b84d701a203340678d6d0e3e1f4c89d92950882433c30885430aa61a3c7dc86f10ca6373a008c0ff20a207cc08090c700da042486b84d701ce004438f8729245a1f4c3fb8923014613f44f990c107f6128c4bd90dc802303fc82881f30202431c036810921ae135c0738d6d002213f44f984a321ba10448608923096e1f5c051441192f6104490644b781fe414407e8e3307fa0624868840b88de4362051c10921ae040486389f321ba135c07384fd094603fc82881f301fa38cc06880cd088221442a185530c223ee490690c110961f142e285911fca1262008c0ff20a203f4036810921ae135c07387f10fda1f5c051800d136600442e4901f0882150c83f40a38202431c0688d6d05fa0bfc17c90cf21ba430432a80a309361bc44db40a38202431c17c90c105fe437407e8e330212028c86b419d8212435c86d84d710421d0c86a840b033a3b4407e81011c66431c17f82f90e82437486087f112f648b4051c0a3096e1e148688187018d067686d88210e86435408490d709ae067439a87f70e82431c085810720a231cc719419da1b620843a190d5081603246478e33020e0414863905105fe0be486e90c112f619542519189112e06742d7908b1e9e421c11c9100991f1d0c86a810921ae135c64790c702164144639cc7302f63d3a647c40b05fe0be43a090dd21821fc44bd922d09461fac191846898f306fc80f4c73a0a201dc0668c788e87042486b84d7019a31cc3f887ef245a1f3c3f0872d0e86431c080810b020e3b448288e33094e06747a78c798312172486c855f0f291d0e08490d705fa0bfc17c90cf2182323c7688c790e86215c2c88593037639ec80f4c8f81fa38cc08490d708b2434402084a5018e0ffc424841f05363e3a639c10921ae039c27e84a518f1208608490d721b6135c22d8ed101fa040407f8e33218e20843a090d508b221c486848219c66019c828810921ae135c07387ed136606242e4901f210243623a0c10921ae039c27e84a30ada042486b8d6d13e64374314898d18e6243222dc10921ae436c26b80e70106116c7dc806903fa1cdc3a087ed104213f425184ab094e434486a856d0b22170c2a5845788ae436222dc10921ae436c26b80e708b641440828e3300ce323c4d982e5203d323e08490d701ce1fb427e84ab18f3116486840739c6600ec03390c70106042486b84d701ce033c25383d309fa25b416382cb0fda061c86089b300e644f480f83b5219d116e041810921ae436c26b845b191e003222dc10921ae039c3f684fd0956434422b90d908b631e2647c06708ce38ca646c78521810426084810d190b033463844479c6641442e4817b1e9e1e542a1855f088e434a63cc1891c6531de3ca8f4e98e3414471985c902f6475c7a74c458d761dba4d1c8e7247d0b46195824f070609c498e926085670d24129925d05520b444b2882906420dd43d9931507e509de33582b322de4ac410f821d0d4e489413b45138a26268c0db4c3f942204cc54f4c378b6e1af48b74c1593823a12246c1331186084c2464c11873e356a300c6011002456a27bc833068e0de427b4bf794fe4ccc5434beb949204f4600482b905637f2500c3ff09520d7c500809897b714dc9cd4bc18dca3fda5dbc021259119de33b8484975f03c407a8fa0888f0e04223912d0c3243425b6c6bd0c792cc67ad8b6d1e5231d45984bad86920d2c54b4b6d96323ca45b642b5856a0b4a450ceef2489037633485eb034a0ae40628de501ba22825d4c34704e2327c9a348dd82662372413c32b04e249349a3478186561e023c6c251273e1e343d1882726d61a7e34f932a8f0309343c04ba584ba096c01b46418c821ae25c7d3b50b49190611d864096c7398c2a58df896b743a42a58fbc96b31ae48be81270b992d2e07f924e964b12ac591c72f0f9e1f5c1fe8363083e1844248486f83d2079408d8912830f061c4374a938e0e2b62527cb4d26962e92523c20b0f2928867288e570b26381a501d3d3281622ca4edc4ab22d20d8a4d5c0ed124521c626984a510e1263e1d990ac9283021c4a0495f9d1245f225ac16302ca007ca2144b3896612d2415c82b12be263c1468c790a9a37ba4c7ce2b0a9a37b24afd08f05360a548644947840a2692264c183099205dc78147c39bd23bfc4a387c325b9251e77f8a031bb121ae4358fd31fae3a647358fd0923b42fc891828d21e521ae0b9886a920315dc2bd8aee905720ac2a68fab1b9237ca46bc5531ce121e66fb8e5a90d7419475e905f1cd64182434ce391bf9218e7af8e4302d23f2a430cd4701be496242ac92f26460bb2423c9b7093120fe55b815915f120ae63c90a290231dc445491b48f6b043c8e5478789d64ca23add27f02551cfe23d8a4e8e7721541fc470fa1a6138486d429d853a2c7a0dbc1b726511b1e608901318223acc79046c58cd203147c54425884a0fd232cd1c10c450fbe1f78584886b19a4010825d086a02a40628c6c8bcf19a42f7825b0a8110de35984371d3916669af89fc8b0b43ac82e457da2d611f2295c5af1d2d137e3818cc489bb1aec95b429985322c4224ac703142912462fd863c891b46940e54455832a3a3a219c13d15ed109695383f2853b0e2c5e8429987162f1214bc2970f0e2a4a14bc24f04a62aaa0bacedf2659) (q (ReplayFast.packedGroup 6 0x41442e984d701ce010c0e1835f21a2005c6358098802f01cc08490d701a2128c25389e121a9004686d801101a2033406787d902163b44863805f1e9e005c3a9809b058e0b2c11490c1203e07e412282bd0382044c957409b802e1cbc06680cf01a21f6476881051c6600ec039810921ae039c05c8c970136434486a84a313c1005e02f8f4f019a033c06887d91da2041471990db00221f5c0b481831f724364091864d03fa150c86980a301b6005a02fc0cd019e03443ec8ed1020a38cc01d807321b6004435886b70212435c0648d6d023a080480f81f900be03f411d878b07f6099412f85fb0c1a0b1c86884ab01721f4420f40fd819a033c06887d91da2020c0828e330076042c863810921ae436c26b80e7030e422c3f58eeb059e1c8417f82f90e5a43748608c9701360f3486a405f8216431c06680cf01a21f6476881051c66042486b805d00be061c84590d10fd60b3c061d269017101ce00886b70212435c2c880730186407c2d286ed0b5e03f476881bf038241447a781050216431c083805d00be061c84582f521a20b3c2558a84820f00442c880730186407c07e8ed103823d3c01381bb0d6a1ac46b6907681fb00442c880c3004e407c03981bb01fe41440de8f4f023a052a061c0cd01863b4407e80ff18e1030e06190c70216041c64240c3802201cc0dd8127019a06c41db90c1010e262c867886721b607fc19082cb018638cc082905103860ab47a740c38212435c86d84d700221ad435886b701ce35b403b80670076516c45a8d91030e43542558b5921a101ce08490d721b6135c00880e7055e3b4404181b920a204140858e33218e019c01d80730b96028c86c90d3018607f47dc83231cda407c1148327012e433c7f5872a864700ec03380830ea6480491687310e7a1fac1918096864f04147198011131607340b48f4e83fb048c2af864c8187028c86990db0212435c2e590d903f207f480f90811f7101ce0dc9051021604141578ed121b60c9c061845b00e6434c00bc01721a90c9e073810921ae436c26b82af1da206e482881051c66042c863832706be434400885c30a860f4c7dc81230c990c9e01d881f103a1f14916872d0fe61fac04b832b0a0106e61578ed10212435c86d84d70022039c066820f0ba60c9c7dc835f21a217240b981b887a7436c2a9854b08ae434a1afc4ab18d6215a157c011019a0abc193c12302bd0abe07f80fd0b910ab60288e808453004435a86b10d6e033c6b682c70596375486041f7a3e23d3a0f5c1f703f6407c1728fb8837311c486c419d8366407a07cd31b2279004608490d721b600442e590d9014602ee23190d28147033406780d10212435c86d85d320a21f6476885cb21b2028c25580ba8147028c86a80cd019e034408490d70ba641443ec8ed10216431c26b80f9058e0b3c165908b21821e146c290dd0c7e0bfc34a88a70cf61fd207cc0cd019e034408490d70ba641443ec8ed1020a38cc01d80670216431c2e590d909ae039c234872f0e6a1f5c91687f70fd613fc1938d910b7e20ec05dc46f21a1028e08490d70ba6414408590c7019a033c06887d91da2041471984d70806129c0518c970e5e1cac3eb87c901b616ec24140a38212435c25380e7019e0b1c16782cb211643046c2863f090a1f8c3e4922d0fda1fac19584fe8023042486b90db09ae067486980111da203e48288105021638cc863803b002e4354253807307a60c8c4b64017820a38cc01d810b218e02ec08490d709ae039c00b84fd12da1fbc0c3872d08d20b1c1658c8c802f042c863808300da042486b84d701ce034406684a309560f3486890c10812278417c849b0c7e005c911927924da270c0fc80a2802f0b2c17c840900da0ab4841822b002e422c2e68525037226ac0fc81fd203e04847dc41b98fae11042a18553055e43e47dc40f9810601b408490d709ae039c0dc800d0fda03e427e8e33095611cc86841b98176042486b84d701f238cc08390c705fa0be486790c104521fc43f787d70fc21cb40f590d50806129c06d835f0906154c80f85911f720ed40dc41eb8212435c07380cf0caa0f3444b908b047236140f582c7076a31e404e43cd894612ac4bd840921a108a608490d701ce35b427e84a3094e104486a40f980ee083c64240bb80da042486b84d701ce437407c90c70216041c8288e330452435420184a709fa02ec3f887ef08161f8433b4229a1ba03e486381071c66042c828806d0212435c06683cd088e21143f6822909d217240bd854318ed111e07c90c7021641440f981071c66042486b84d701ce034433a89db21a2102c3f8881f09fa1714251859113c1102e06687d709b221342a18fb902f631da1e6ce3320a207cc041810921ae135c07380cd243a1f5c0c490d908de111a07cc08300da042486b84d701ce033417f89f30fda1cdc4d981fd0147407c7dc812102bd00460ce90d300da436c08490d7020203fc86390510022435404480a321ba0bfc34a80f88147435420180ff20a2040486380fd1c6601b408490d721b619bc1e680a321a10f3626b804110e212944b687f10fde02ec14d87cf0fc20be420f8f8f1091028e86a840301fe41440f98101218e01b408490d709ae039c05190c112461f5c22085490815028e02d90d501fe414408090c701fa38cc08490d701460f3416f930c879b) (ReplayFast.packedGroup 6 0x19ac7f48663011e1ba43b782610d5e3e6c28b851d0d6e1acc2db821f043a2d742c7818101763a846fe8adb0e32168491b40bb81761bd434688a881773b5c2258770814739dc40a878f01364b6a046c6390b6e023c28b866b0cc61ba43b78b5d1fd209843578f9b0d6e1acc4088ea115b6029c046919f279e3c2a046c6af0b421bcc78c81b680e719ac7f48663011e1ba43b782610d5e3e6c28e86b70d6603f40468195034e168437b86f3078619bc05d807301463c2c34684eb1022131c75080a715b5028e10f80a125b6131c096810f07f20dd405140fd811e1abc8cf866b279e232437b40f1954a1c0c55540df93da0d5a04ec09d13da0f7c5fb8a88813b0f7c53f409b934e1684263408f9fd219ac3318f1f011e467c0ca821f01424b6c09685b704c2026c04e85a32652269423f866f078602ec06f8a91151a2a0c63392812485037e8fb92430f6e1ee43d188390c46094c4428b1481772a9c3ab8a7f153217845d68304814727b41ab879f0f561ecc1d68aaf23762b1a04ecde7152a2c745678b31155a2b0432c911880270a2436a80128137198c78f866b011e033c16080a10b6e4fd404e810f0136131c23f86630cd63fa405183eb0c7a249c33780ba81b73eb4713816f208102ee05d80d99662032606c867c817702ec33e8bcb189a308c1bc90948177181c2fb40a3878a0ada04ec08f043e16dc9fa83f9073e198c04dc639036d023e2db93ed22424fd407293ff011d0266961942b0819025e60d8b6105a233c2047c5b727ea44849f68ed701ca4ff490a40739fd201cc06c8efc80e7198c33586e91fd22a5458e8b19155a1dbc1598ace80db3a34118866b074e1a443199163061a4484787405f9fd216dc13080ab0cd60e9c2f891631c12122c8908d531dda0c5c178404ba59a0f541c8804399ea00046e88ae904e22fd200bc2531729005626a84ab002d00362bc83e480030034828804b1c66010c00080148097000423c90d68023051c0a1811f0a7100060088001259a38ca000c04b001a41440008223009600440069051040a080c7dc822502d20fcc7c28f4e8097012c86984d500da00440069051000235b40dd81d9039e07747a7901f0226017c71980f502d2060c7dc90d90406089c047807321a20ff486d8097219e02648f28440813302143ea87d723f64874947819f05ee43742c987d909de435204bc1dd040600f4377833b02ca150c2b0855b0666061c02c860b242e4a0a047c1f921b501ce1f08e3301ea35b4377805b0002494c261908b23d60d0c17190c7030e250c860405fa59a0042025c011259a0044006905100963d3c0ec800122e601cc719404b9c660034828816903063ee486c82032581011625384da8023004486884731c660034828846f008743640c6818303ed005e077943b0131004676884ab082e13d40069051002e010c00890630089004600690511c66019c831805f058e218400892a70406436c7dc818d1cf202ea008c00d20a20b1c05c872b219e00446b6821d1dda023c433830b05ba4374377907309de07447a790db21aa012c80f408fa19e03bc041808e80bf00348289063219e0044719806701de020c000805f0376215c395833f05ee023e0f5873680bf0034828800121110116867808d011e02444e9901f2182131c1d489608087005c7198ed1218e01143e780171c66431c7688043008b12ac39787e30fe211a444b88a7058e0b2c84590dd218208e43c28319057e435431f899e8087431c71980670956011c041800d20a21f5c91687eb030e0a6c0218f4f00ba011402f90d323e201ce231818c80bf3d3c006905107fa13542218e751076107c36485290a86177c0a290f9206207347dc8837203e07d4388861c808b3d3c03381110232046c7dc818d203e07d4388846321a60ff426a84431076107c36485e523b61872021c00d20a2060c0b490d91f7202ec10191e51075005e768847b08ce436473590d28023135c86d400d8002003471980111f72059c9078f4e8023003471980111e9e05fc23d90d880230034719800110790036107807702f606242e48f4f21b20464207801100ee083c0c490d921b605ec7a785c9023203c48698043203e011400681470a5214dc01390d100820ff40a1935f00ae3b440df8a0109ce12ac86a84a3072a435a006c20b0376037c06990db03e604640788bdb02c64344867901f0e1e434c08c80671ada150c2ad8561002e3b4402b800d1d06479c3ac404580ee083c638404380ee083c17285c8802300447688077041e062486c90db03e605ec7a785c9023203c4638926b05ca231420780df203e150c869870f037e005c5ed90d0802f433c01d808300ce00041c087d50fae1cb490e809705fa0b1c19f90c6802b11d486b40118d6a1ac403b820f0312436486d81f302f63d3c2e4811901e2019c6b6805718e2082c103901f118a103c008858720ed004638790d30a86021486780df00ae022c00081bb001a091401b83fb08821f5c90e82fd0616431c86e82db223a4e9415e400da1a643044a89301002a4bb2000c001055e3b42000d0db0022414408490d70ba6135c0738083002e13f43f787ed0fe61cb43b38043043602640008045007600348458e33231e431c192809c8087010c7a7801120a201cc06681bb037e067200bc10921ae12ac00b90d08087042486b90db0022)))) (q (q (ReplayFast.packedGroup 6 0x306a207ce610712177c24743898712103c35d826d0b16026c601813b1e264bdc12287ff0ede20bc34c8bec87132f942c6858b01360e24601440f87162ada136c26d059601fc60f8ab70c720e2c1288c19081e290409985d0881f1afc2da8f83183649744148833104a1ea491f8245256e30745f686930ce2232c606426d859617ec4a68b3d1fea4de403f8c1f0b1a2adc31c838b1832498441987a923524dac1ae8245068a04b409981a9148216d4169837f194a3dec3578519276a10bc23993a1082a09b43e183b5137d102e4728a2a88131c0c165440385d23cd212fc34724690076016801d04bd0fee2188ee511fa017400843e5a722126a1e6c5df0dbe09444754011802214fa1e2c8fd02550ede381809a875b30fc09a813b14150c8e38181c4863312040fc41c5876e286c587821315560c8c55583b714362c3c18c812d0dfe2c7c55f88b30f4e1d840e28147032a0eb455f86cf076e286c5558b0f05062bf43b28b070336354c56643b7875a0f4c1e68b0f15262afc55583a5063204b4587837b01be1e7c3d586ff163e0f1438b8afd0da60edc2da851526ce16248af43c587862c3c37f89a5163d0c661d683191bce4e4c58f43199bce2c7c1e28319112a2c1a18cc319161e0f146f38b1f159a0f9450d85b527be2bf45558349157e4eb4406871d07cf4ebc8dd43e5961e2aac18c88dc878b0f141e9cde7163d0f165878a9315ea0f1450d83b7957e2bd45558b0f0b0224dc1db8afc878b0f141e6d39315990f16555813d03761b3c58783a5078a2bf431d858b111218e458b837516360c942ef8581160e20c44398ae6878b2aac09e8b0f206a200c3d488c3157d0ede555834706322bd409d8b0f278a14cc583841700be06aa18cc319157d0eb66d38ad881bb279c06e43a986f2209a1d3c06b12810e5698b8854870316d41f3435f88e648da1a1cb2d109d0cf6091816286774e245e843338412263a194c07721410c9e26684ce864b04f40cd91590c410056023801486470dec55f431d82664d8218cc37b15550c5e2c0934508322d1a187c50d11f24f6a186cce5183d0bde1f687711c1e38ec0bf81731bba49ac6f742cb97860b2c5df863906190b2e18682f705961ebc5bc86cf154a354c122830f07860e0c3a6430f934a0c32165c30d05962de43678835154a18e45df89d70df50c3637e8bc4860b17842bb867285ef106c5e142c185822a92168d3230ee20fca160cbc305822efc9c48bc516562de416882cb8c762ef2160d3890c722f1205dc6810daa4c9405d42bf9efe4262156c89b12324dca089c42d0989037608980dc848b0ab4620863b04890ab61568c490c720aba15ec2510c06239c1ac42b79eda1b947c34245848a311a157cbd918862b2c1c18b851cc247ca156c07f0e01091637e8c488453236c61542278712026a10ace930dbd080e07490cb139503ae45780eb1121052e0c38e47029503f60a28cf517022ab43b880fc835b4894650418d840616340c6870319ce16340d6829f0a2e161c3818cdb271a1afc58f829d049a085421091e318520e7c0ac86cd1f5a2ea412f8cf5047617ca10ac58d271a1c0c2c38cdb14fa0a0c61441ad8b5a1634381938d0d7e22b47c18d011a0e2c7c14e8251035a397c0969338835b341c20b802726a6183c10a8349035a313a0c6c58d0406337c588858d271a307c1a3837b0b0e333436681590ae206343d2879f105e1eac113836f0d3a09c49958cef0c6e33d20c6d38d06f64264461822914ee063462442038b0e16340fe8203183d08a69c68349247e49149b5825102660a7c6778e1d14ed080e2c3858d03fa3334287938d0ae20dec1a382270f3e080c4618a76840715c42c6858703fa3334287938d06f60d1c113879f19f616d494c8203053e19ac76e8665109e33bc67c85e127c619bc338892719e9089e36681590f56201438a836f2376155c1e18615078a33d2101c34706f616349ab41fda71a1afc3818cdb03fa325461481f9275a0dec1418481100e29f42fb91c50b6a4a6499b8f830cc227ec68041fd8e06336c9c686bf0b6645bc14f8c29275a0dec141880714fa47147f493c11a0107e69d893ac83ef3dcc09541f59eba45b20f9c6fb206622fa0f5cf6b11460fda0e9ca69145a292c43b8a6c83a30dd445941c797d62e020e1cb5b05222d8a0e0c6bd0c5906f67558a971502094c55c41b991be42420d3cd0b00aa347a0d1c1811edd067e46293b525a5067646293b5034506364ea8d5282b716d4a18414b915e430a0a2c38726d20e1c556837b1581049e09a813316e9013e027886e81771a0478b86d5017503f61cf80fc823b236409541138bd6056c12d825d2852125c01b41098cc64a62083c0570236074c0a140fd84e2000205dc5e90cc243340e3913d10e9028e099813b148632945fd409b95de2fe45d18379068e026c65480a323e6329a051c63b2149026e31c90a4811f2774707408d85ca2e3a039caa1049e2c9a036c3d5067a0ca41308b31072243d202fc5b71fd201cc8ef9161099a4fd4890805f043e039478b863c80bf01cc2db84cd00be01b48b093f523be1f942db84cd1c121ed419f8ed725f901ce7f485b70dd219ac331808f0ede1abc35986b71f3609840399289253e4944773808d1d422b6c18e93e50136043c785408d8d5e3b9c18780a280e702343f2808d00e6) (ReplayFast.packedGroup 6 0xb2c1288c888333205c70b8e0f1c06386c6e18e19008e01ac11688e907fe06648ca4537852214dc8298ebb201241544a9905a8a6f0624811453387c60a44299818920a63aec25490548a67439477b90f08a4b102c1288a5089eb13d47c0435380d62712152c3530c7601ec0a381f50a4a0b9429992cd08e611e423384ff0a66119c23c916d08e64b3429282e503ea01ec0a383530c760dd415244ff89fe0022299d16d0a4a0d4c03d814703ea18ec7ed83f70a6e4762292c1f500f6051c3e181f522da01ec0a383530c760dd4966847308f2119c004851b054a13fe130852509fd0a9600482c7072a0dac29982a504e2289c2fc8a428aaf3d6478181771bb915261bb828b050e0a241ca92b5004241ba29bc03126320a1c1bb42a580ee297453c8a45146609446eb83470ef60cd41528a53064219ac2758e968a6726ec75685c10d8d13fe51184fe8a4b26ec75a8ead1cd61b1a28dc2e50acd13fe7a48f471e8239ac7a144f785161d7c31243538c7601ec8b68375025a0d4c7c083cf024e224432b84f689fb1b4c6a944f7881208821a9c63b00f645b41ba841709ea0f3c09388910cae177c2fe81f3105219bc3d5882306a637ec1eb88b9145113d622c8ef089db060c72e4127824e28f409d8a2683db07b413143bf877e3a2c1de44e9815a4ad405744df9e4a3d240b98f0088e31c2c0a3442f9c7605fc0b68e0f1ed637ba20acb77026628fa1acc3011dba33449e98cd2866b094420c83590f4a1e9c417860080f718e403d41ed9bfa05fc1bb409782ee060c780407b80f60cd404b84150c76136c21781ed19d218ec26d8415012e0ede381842e83db45b426d837504a207b45fe8bf10276106425286a1057907b626d83b722da0dd409d8347057a106464581ed11a110be6128cfd196a094409d84f72379025e20a87130c76025c6128cfd27d2340a04bc7130d7618ec04b870319d1025e95b870318324fa404b44158c720ec62048bcc866b01ec31c831799b21c0c66342b784a211c2151c2cb180633249f48cc4854316dc8ef41d18ee2486203dc3170c7645b403d826106ea085426d82a10dc61aec1518b4d167e09c40e8879f0f4e200415b869d029d0ade9a4858116bd074631d916d04c2136c1508b3f169a04ec0e8414f868e1b2c3d58823267a0dbc30f8509029e13b2151c5df04a24cac32b8833166e1ea409d923f082a2ccc3b78b34854345b437183750d76093415082a306ba04ec1db42a38c221e943d3882f10024984151851303550a8e1d48bfb181e223460b42a1849a18441508bff1d2210ba150c24d0c221b2c138934717521e943d3882f0efa200493091b705460c8403b816902ee37f42b18ce0842b028c1508c09042a334a150c3a9180a1e348f982a7068a0d244b18bd481472ce432b8b5280f7137c308916d05424b341ca82c7062e0dd41f086d30c76136c239847908ce1dd403d83350146094432b84fc814711cc96680a317f645141388f5721e205b40bf8fc10ee6415a051c3b104e22fbc60b80a30b0213ec15b43b182760dae7ab80091ea617047a843359226047c2b2407b858e01ec6588c2119da09c42c082f7a1ca43c476a85c121d10a8618b916d06ea1aec1f0863b09be136c1d882f7256e01ee03d815584a22ffc365834704e213d203dc2510bbe01ec5f9813b206e239c20a407b858e09c41a386cb04a2177c09d8dd71bbe39943bd87ad106e1e94033807b05420dbc1b586fb0c3e20bc17e815509c64d144c9833485ef18446588c21027609c44d2916d07da1dc417b84e903123c9c935808e8763137c26d863b062e13fc4d282710c2245b43b883ed05ee13a40c483b08a03274c43f44ff89fe482a26fc63b062e45b41ba84df1812195c66944f589ea40da26fc31709be301427fc25109fb1c0c1c444df862e45b41ba865709bd13d641488330f561dfc3d4836f054605a425344e9a2da0fb41f58dfd263243b48ec87c2862f136416583170e0613a218bc4d90da61844408863b09b613d40d5831689eb45b435d92b70e261dbc1308f9b0eae3f346fe92cd06be0e4c23f8b2f1a0a2c8226dc6d309b50c5e31d82cb0e062e745d58bb91792177c18b44eb85ea014c3c844e98da616045d584dba3c2116438544d988122ed2267d31921d9132613883790001131647388be896f06f42e844a786f2377a252c419277a261a24bc27106f20b44000448b95fa3f1466944859bfe39c42a98e6289072e7c6438ea9186111c61268b52878b146c28c8ba5078911a692282448197108c065445b9f7e29c222bc80903f21654405444b9bfa111e1bb84c9088e05b4725437786ee376c14d82951e71111e26490e2888318e4408442f98424984612415195f62acc4638150852710bc149935a885f156400043b1811e383c1d881831e4d10861078f5902ce05ec7e18e3b05ca42a20f6c58118f9045e4359067168a3f62047c08f1f2901a60f6808500d240046ff8ffb09a6516a034c1ed010a01a40b781171cde39a41ff8c6e883f15ec708441b883603d40778dc28837386c0748ec688233b0476384a51d8909b631d826d182d103e2c6863b182e09b48834389871245b420784110136106c31c8c1888372fb420c860310661ea41ba85df027610561ac86a11c29104660e826d26ed103e1c486bb0ede39842078c190da210541ba89650e26)) (q (ReplayFast.packedGroup 6 0x22cc3d3880103562c042868987012f18ec584408f89b6026a03dc07700e6015c31d916d0e260dd45848ab7161a0d1c9eb84dd151501de02b832280e703c402bc639011e45b41ba807b032e18ec039824b014609c402b80772632058c98b8853012e1f0c21783f109d9025e047916d06ea01ec0cb863b00e6092c051827100ae01dc98c8163262e214c2ab407784c2092c03b8053231e1e44180809701472ddc20a85d11809025e138931f176229a46698cd10266280a047d16d0c7601cc03d88530146015c0cb837514d62ecc6038c83199e04cc1a383351936023c029918f0f2214fc20b82bc811f065c8b6807b0c7601cc4298375176629ac0998ccf0146320c6038347066a326c7df8cbf2632058c13087c3041e0fb49fb8c39182a4fa466b4073a2da0dd40cb8073180e2ecc04b812d00f629ac45987a70ec21e94417863b199e09440518c83137a2edc143814726be349430185ff082e17747fc806f00ca0f044f881cb07e212a40dc406f8d761b8c0374073812e04b431d819722da0dd4039808f0bf23012047c07322da025c09683750d9609c4047925f24820fdc1e1825e811f09c4039916d00f6025c5db828706ea065c31d8d2501c2023c1f880ad0429038603280e1202e38ea056c05722da01ec04b8073028e04b41ba81970c761aec17a86ed0cca1b8c2438fdd02863fc42848fc50916280c6684073a2da01ec04b8bb7050e0dd40cb8057014618ec6928b7717322ec41388073058e2ed405680e102ee06646f78dc702e6023c1f882f50cca1d5c3388d05095207ca0ccc19722da015c1ba863b00f6349404b8bb7050e2ddc1388073122a051c02892411d3a0bd4376873e82ef38ec239847908ce0bda070c077053603846fe83f1065103860bb81891f2a0fc47db40ad815a4c7a039cbb100e6074c056ce3d2125025e8b6837500f6065c02b80a30c76349405683ed07e206640f68b77145a2e645d88271040204d45d080e100e6074c04b81691f6903868b6839505ea038437684730a7d08065168009012a2c9c1ca854908e611e4233836a83db45b403d819700ae028c31d8d2506ea02b41f6819907e207b45348c05190204cc46180090f4a025441a8b5305ea1bb41ac41ed83da195c51f41ed8bbe04cc13f419994d62ecc6038c83199e04cc12880091e023cfc04a836716aa0e5479c40ad80f6065c31d8d25015a29ac5d98ccf0266094426f40ada2da0dd403d819700ae028c31d8d250f8601dc0cc8b77145a2e645d881d304e20e540f68ba1026a3c8c0568f2683db45b40cb807b033228b402b8b7704e20dd431d8d250f8601dc0e983951b963efc03d86cf1aa606d20ccd16d06ea01ec0cb80570c7634940cc84150266195c534419989be0adc1288395180a09c47938f59015b05cc78140a38c76065c03d80a310a6098498c866b02c602b43e18053132248a2056d16d032e028c130866b00f60e3402b83f125960bc411c826508560c4c4a382228147015c0cb807b22da0dd40cc8077015a074c0c981a903da0fc4051821519b2333c1e789550f1907b603d819903da064e0a38051032507b60cb80ad22da0dd40cc807703a60adc25a807b035208541e784de83a72ddc5d98b2726422ec2056c19722da066425a837500ae02b403d866b0a560bd41f892410352074c0f68b7717662e8449a82ca83db04cc26f82511a1a301464c93c51979074e5168a67147e295c9cb8a68833345b41ba819700ae02b403d81990cd614ac17a83f103a64ed483f88c511ca1e4c5168a3f14d629a452c8fc483a745b402b819906ea065c05690c504c506668b68375032e015c056807b03320fc40f682630352109c7fc87b1281e028c5db86b71dc60a8c0e9821313e20adc1278bb083a7288c0e941eda51205920ccd16d06ea065c02b80ad033223147b581ec833345b41ba8197014601ec02b80ad1bfa066435d826301c221a41ef85b3084e3fe43d883ed04024b9435b83bb058506660188bb702c6111a056c28b050e4c5c1449323072a008401880cf02c6206c1ef80a396aa028c593405780f618ec02b828b050e4c5c14493230042033c2744057a59a065c03d805710a6098498c838d00b209940b1823b047a02b45a587c2815b45b40cb86bb035214ac29386e30d71015e966819700f6066405682630352015c0c9426380f645b40a380e1854a1f0a056d2cd0d76058c0b2801f0066033407080ad08a619ac74b89a9097a11f20ccc19700f607ac966807b0332185c02d942510d106668b692cd032e01ec0cc8263054b0fc4225426383321f0a0f5c16303d6007ca124199a6be0ac20cbc07b0da618ec152839d09ea1c2c5db885308ce0a1c0cb82ab0331065e36982a50a2a13d4131819723e215a21a9c1771f4e0a547d5426385ca15a20ccc057284a461c4344197854a0e74369807b09ea1c2c22c8ff926be113c24c8bb7050e117c233863b10a606640cb83e304c60624824904509561042131d0bb1dee42c20cbd16d00f618ec152839d0da613d4385846708b2117c5db82871ff24d7c22784990332214c28a852906ea065c1a98263081628ec528865714a50d4e6e281891d9d098e0df8e05031240720cbc817207a106c8249007208a098c8238eb909a6011c1f583ff11d2410c20e84e7032e0d4c3e541998a2a14a429985590a4a084c29b81988ab3) (q (ReplayFast.packedGroup 6 0x18ec51140f18046285402b8a0d003204b450580df218a0384509850f0b7609d2070c02326be037c35d85ad0f12145c7c181af029900668b68023141628341a3805701be3efc50980e1026e04bc50a81590d9a21f443d8375275a115c0fc880d080e1c748dd836f060e08cc00c91ed04f2177c31d8a1681c33efc5098f890b76285206fc02300ae150c0a383ad1202037c50681591a4a3c4206fc05722da240401183ad028e0dd406f80e115622adc9968f132666084c4018aaf068a3cdc3b183ed26da0c72070c283126e026a06fc543152e0b2c0ac82131e223dac79b40b180ae150c0b18f6b03d63f1a053c8b3068e1e7c04bc7ab07cd008e02b80231202015c011857b0b6a18ec31c803b012e14ec6528509082e2c2455b82cb1616177c36e4097a2da015c01185b50af60dd40968097259a497c92081e507ee0b2c0ca83c30c423f7c122409780ae008c31c857b161645b402b8141025a008c31c803b0c7615ec1ba809707da07342808b0905960aec2ef80351d4a0abc922879f1292143c0138b00812f029c04b916d00ae150c2da819d004618e401d863b0af60dd480c81d1059602c4284850f0a8a2c04070890d1d3d02c658483470bbe050409680df016247ba070cf9d031237e206fc3470bbe142499e864b0f3e092c98392451c7e0912058c4171bc5029e02b8023014715ec55b40698842416201dc6c90d9a2aea011c63b004645b402b854306ea00ec54e8069276a228c83f88c5067a0eec1bf8ac31e262b72034c8d322da008c01d8a9d068e2b8c02b86cd012e01a41ba86bb0146029c2da8f8315ca1784058841701be11cc97140df95ca17842fe91ef1066143c3d48adf248a1a4c56140b1953a0d1c02b8ff915be115c57040a7953a0d1c9998adc81472b8c54e8261150a094c7da409d8a6a2c4a01dc0570a863494469809700d206ec8b6805706ea0f847d189a507860fac7ec80f7014600ec7da80b1259a1f0c6ff809d03be0b8c7e587770f2e1c5c09f87ac80770f848b6809707d63f6401d82c7037647748bd8fc31bfe027417d82eb014d00ee1638fd90376033c04f8ea301623ed43238fc305f623dc023803b1fe611cc6ff40b19d463f64125920724360bb2051c09722da26941f58fd9038a06ec1f0826101463ed405881031d46474c90382f91f8624bc7e540b1812e071405180230f0e141a051c2611f6a400427d889e813b01a43e1809700461aec94c91df1e5a3d1489481df1fe63a8c25483c11ff5025e04b805680d345b4011805707c20fb41f8821f013a015c2a1916d07c21aec1f683f11ed601a416381bb1fda3f6417e80a31f6a4b2c6ff903b014f3c7475140a385fa06ec8e98ea3259a07640e7925505c637fc7c883ab10c502762a18f6b0376098404b8fb51fda3f6444f82fd23a63a8c96681cf016237fc7c8803901e6021445d83610b7a400a04bc54300d30c8c41f4023a2da015c2a186bb07c21c4c2db819d1fd24adc8ef81c500460fb41f882d300d2056454b8ab9157a2abc1598a8080d309840dd8fb51fda3f6444f82fd23a63a8c96681d9039e12fc25c8dff00f63e448008e1f007a22ec27c40238d7645b47f492b7004609842db91df00ae150c0ce871306ea01dc03d8c45011e025c36681591f6a3f2c0348a7f150e2a3454889ed11661e943cf882f177501a61178fa322da0b241668fd91d460fac92084bf020e130c25c88791bfe3e447f98303175e00fc034409784c22af45578a81037a0aa484d408f84d24dec1fb4023a2da1b8c0114077825a4b8c96692da804745b42948fe900ee3d74011407b84c23c447a481590379008e01185b700ae150c0ce87130d761f0c7a28149006218247ee4077814e00848b68fe90a52008c2db87130d764adc13080570a8606741ba876f05863f3404e40238d764adc2db8713259a0d7c4378639043a497c169917103ce008400f802325661d1a02bc05700e607143818af880e7015c03980770c7601ec24a81c480f745b403d80971b820eb41ba808f0c72028c5798ab115e222cc3d2879f105e037c3278a8681bf37048b68ab1068e2bc457985df118222f425186d306ea14ac576933d029e09cc28882552681028e31c807b012e37041d680a300f614ac8b686d306ea07143818b0109fa02b61928244814745b41ba81c5014602b425b8aba815b0d1c3818d2712522c2a051cab9068e144c58492e91605023e31c916d00f6025c6e083ad01463de41ba808f0b0202b41308d271e8102b629580e10a1a127c55b408f9b82023a051d16d00f6025c6e083ad06ea105c31c80a3015a03c406f808f95e62ac40478af081bf0dd406f80e081e30b948a640e1956a0d1c87785811601037e17283750a1a1a1424f8ab9155e43849e383bf15020ae455e40ad941a284450b8a19068e1b2c2ef90e1141214ac1878a12814745b43698473082e01ec04b8dc1075a0dd43e1820f07da116428d856b01461adc28e8a1114260eec3428a0e8147146c2b585090d6e14741dd80df0f4e1d84400853115da47245624097873a051a03dc3230c7601ec04d826d161245b43698375142a04cc45987a5105e20d431c8b0b0d96177c45f84171f0211c421d838f0c35023e26288b280f704ec50a8ab715c2230c3d287a7105e200404b93450d3a261a03bc07300ae01dc03d916d011e0dd455b8ae10276) (ReplayFast.packedGroup 6 0x21fc0fa837505ea18e431d805f025a4d7c5db806f0bba023404c889f1d56084c20f4099a2da26941f580570a861b3c8ba80192652119435d8d5300ee20ac23c866f078607d403d8099066e15747d940998032015c8b6837505963984122826d091e0c24051408d944601ec2bd82cb04fe29ca02fc82b259a13fc08b805f051a372c511405f80be01ee48e8fb50aa642d203bd0fd0c52026202fc16d02fe3e4a02cc127079e09c40ac8fc31f7a3eec74a8e6b1f81008e14480e30271001602b916d004600642a180590b5e023400280771fd20984367805f134a1bcc22c83eb08ca20aa03bc00500b216bc02b8543011a165c03b400580b2001416580a70b2e064c01185af00ae150c046857b23be199c147807a814f4b3435d876f018207d496d40598d7601642db876f014e4b3406092db087e18c2060c5b700ca016c3d840a78046015c00282cb0af601647f482610b6e150c0ce801903ea3cec755803b0c72074202cc05722da0014165857b004600642a18059118a051c5db884311fa064c05383f12316480c6fe40a78af63cec5118eab0426384202cc057000a0b2c2bd854300b24b3425a81f5014e16ec3678d53145e06d475a40a79f12400c0b3908480b3015c2a18d2500b1008e02b85431d2e16dc2d980231a4a01de0a3805983ea1f0a011d16d1d2e19ac96680df1fb60bd2002c059000a18ec13040058c72016403b8005004618ec053916d26460fac02b80190182150c944816501663d2485790931f6a0d9c09340a78c72016403b80050046015c059801900ae45b41ba80a7049a287c7b2828d1eb218ec27b80b08183288c0818eaa814f3d248538a1f0656088202cc66b1d2e029c06f852b0046015c2a1916d0d761b8c31d863912be0e34a1782650182016418980e108fa140c78540e188be41b206fd2cd231e18ec27540a78cd645b405392cd05e60bd41f591b506be18e490640a780ee0014011863b0032015c2a1916d0d76029c36791751aa6269473f932907d6204434380991055029e00c916d06ea269499483eb08ca029c1bb40b38aee15ec04d40a79122049c51a8251271d01de002916d0d7616dc3b78fe900ee40e429580ab07e218c498c823080ef45b400c80231fd20dd402b80050b6e1aec3b78543033a029c05982610276026c2bd8fb500ee05641f88b3716ae2ffa059c24d04a21342053c26101623d24780854b1e9500168b68023028e1aec1ba8057003204b43b78fe909ba02c400287130c72029c2bd8389182d00168b68023028e16dc0328fe90d761dbc096801900ae0dd40028e97016101960a392cd24be21ba002c6bb00ca00140a340b1849a09446938b4313a22d32032c14721da4adc3df40238b66006402b916d06ea1aec31d863903521ec40968e9704c2008c389876f00b6019400280a70af6103a053c4a70f4a1e7c41787ab013a028c92e857b19e1028e2bd8ce8813b0d1c366862680cb09341288eab16d62da45018b6680b74b3492f924927960792002d16d00ae150c4628fb503760064717816f20960fb41f881d9039a42bc6fe90a71d9e407449780052135008e31d85b30f623a5c13086b70d5e015c2a181a9118a04b431c801903262edc143802300ca016c755857b2355016e02b8543118a2edc143857b00b5019600c80570a8645b435d83f123021034415405ba2da098400c80571bfa0fc401dc159065237fa011d16d0c76098400c805706ea227c20784a70f4e1c6c03281590322006402b916d06ea01940ac8f93031e0fc41a9401980ae45b41ba802301be00642bd863b0c7200ec02d8fff0596028c55b405b80ae00642bd82cb22da015c00c8639007618ec2bd802306ea016c04e80a3868e28545808b0b161204cc459850f0bbe484a04ec05b22da037c02b80190af6008c1ba85ad0a2e3fe47df80e1082e04b43c4811b116616a43d2847f0fd2285454584af15c1016e02b80a3003300648b6809d00b6037c86280e1025a015c1ba88d3014e056455182cb04264eb433c8190813b006406f802300ae150c04e93b5249602c204ec05722da037c7df8019013a056478881331546143c02d90c5153a041c1f68fed0d9a008c31d8639154e2aa42ef80b3082e185c1ca8fc306ca47ba059cfbf13fa460424c916b1ba5027600c80570a862a5c0998f1102ae18e404e8f37042620fa04ed16d1576037c00c8a97026618ec55c8fbf156a0dd41f0820f07da0fc49fb8f751eca2abc17e84f707963d643e0922f261e174202dc01901be008c02b8543013a03dc02d8a97026618ec03d405ba2da015c2a1802301be006404e80f702b203c47888133020e0fc47ec812f1d4602cc96f805b1e5d04be04a82cf153a3ed48bf8260820f3c440998fa304260b2a07bd3b502c63dac7e3853d24960e12078ca7f05062a2a04ec01901be008c8b6805701e22edc4218543118a05647da863b0c7203dc04e8aa881ef150c4628159176e18e41438fc310863ed431d80f7020629fa07bcbb7108605647da854301ee040e1418d2681ef1b8c9af8639176e210c7da90b71782186480280f7019e0334068868f02064b3498584270625040e7518095153a109c2d98663064d03de9b1911b1d460b3c7ec40f1a2da18ec0968375152e2ae40de835d0f4a20bc31c90371575006601180570a8628340ac8019118a2edc07888431f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x26844a28283113202fc94c40c1a65a200c3d493bb128902ce05389e5139202cc4da850f010a02242ce82cb10321ef44799393048902ce00285710b120b2c04d813b1de502c605f8ef4814f021404180a7016224c4059897111e61eec3b080c1114a38dc05f8ef5135d030649880b312e223cc3dc88390fd21d5404180870b6203044f78697182623ec4ff8277132e10f450240c18d7a0262059c76d274a271c0598f1f114902ce4988085010602fc77a89af027a442c71b40b1925602fc35d8f2d01623bd444388932726222c9dd91c111e502c605885ad23bd02c60428083026607243ae87fd0f4600142b8807b11660d5c350852f127d029e042808313ca0b2c051889d234e252a051c6bb013302fc796408f9a7e34e434a8d40811b3d847e781691c8901ee03d8323011a0dec165408d91a601ee1c1838b00ef10245bf407388d20b2a021c6d90085016693b82f48087010c216801b0c79015e096813306fe116a00dc58700364efa025c02d00560162021c0572206010c02e85871ff20e7428a8e0b023201cc025856d0acd012e9df83a10e8a08942c3818b0db24c5c9df83a1073a012a039c7450086440c28a858700ba382c08c8057277e0e841128479031501be03f867c80af161c2a1807300ae1d14881804320f63fe41ce935f073e05141fc88f50e761a2c1e0810d1ba20d0a02bd10300861d1437386d90b0e150c02b80730c7a18142fa40578e8a440c2c38043231e017428a8225277e0e8470581190315010e03d93bf0db241ec376839d22061d14037907d05e60a2c03d85871ff24d7c021856d09320f0403b856680870e4483e87510086015c087920e80f701bc3a2839d0db2440c2c3854300e60ce4142863d0bce044c362406fa0f61bb43a2839d0ea2440c09685150b0e3fe42a186bf05de0bd4153845d050a0aac06691d703160dd403d807307ee0f0c0378247271a22846df406f85ea0aac14280cd03665004037407ba77e0e82037c6d700dd010e1c8839b008501de068883c80df0cb4010837c80d30d5419d405f8906295202dc3550595016601b937d0285015e3a882250746086400090692082384c8358ebf052212a45744051915e3caa023d19d0dae3c2a01dc6d70a3a244490f90151aa61bdc172820b089a113c1e4902b229a057c24d86510dd63952011cd3b0ddd006659280b8800b18e40024009846e3e92002c01b000a006402b854322da0dd435d8023259a12d405986cf1022119c004812d028e244c907924124be3f74032811f019e4dbc7ef863b0c2616c48cc805b13ea247403d83930b7602c4594400980ae150c011846708f211cc408801b016612d49668005003200ec02c80091e223e1c7ac8f791efa07c4041815702b2054c07784ab008e13541fe8bf104d609bc386403ba2da015c2a1802308ce11e423988110d9e006c05984b5259a00646a989a503ea0fac49c8069022e0a3403d863b2631008e31d916d0dc6006c002801900ae0dd435d803b00b60144059805f00462f245bd8bc700ee2e6a02fcb75174e2e5c03b8baa804701448b6837500ae0064002801b00b6008c5b984b116f9008e02883b100ae45b40288159003602cc00283750032150c2ef82710ce6017c41487f9117e17fc97b891f082e092c0968a2b004637f41f8806880bf09c43d5882306d24ecc37d405180ae006402f806f00a245b402b801b06ea0064002805b00be01bc381815480df017c8b6837500ae0064002801b00b600ec37186bb016601bc5fd8c7b196201de0ac827109f6400449290f080df45b41ba80570dc63c4c0378d53189501be02b801b22da0dd400c80050e06016a02fd16d06ea015c00c800500360edc02dc2cb0136142c02d8ce91916094409d84a480b71b240288c17265a0d1c0ac8271229501460ba91508077006c002801900ae150c57582890682059401d82cb013602cc99687ff105e01446748c8b04a21a62028d151239a305a01dc0570af600ec00d931921da015c2a1800506820594575828908be121400c916d0f860fc472e403b80ae150c8b6800506820594575828908be006c00c882b07e202cc79d83291236070c46b8dfe8047008c8cd8288803745b47ae863900a2017c65281412032175431d8de30036015c2a185b5033a00640e8806f0602092402d803b1e7501be00d805100be378c6528141203217540e88ea1056a006c028805f1bc632940a090190baa074475092990a321abc02b85430b6a067400c805b011e0b7485b882a80bf11048b684730dc6006c02880570a8616d40ce801908b23f34415403b9d56227c2bd803a8037006c028860b2531006e02885b50d764c64130801b2532485c17380511bc61abc94c8ff903ea0fdc9638d5326c9006e8b6942f071a098498c80510b6a1aec0308265047208ec11e86e31fc6006c90b93850c610146028805f259a014c8c7863b0f2211cc008405f80a245b402b854300be1b8c30688532632058c3e183ed0ded017e02b8543000a01442cc86390c76214c98c81630f864604229857c804718bc01140518032015c2a1916d0d761b3c4d293291aa645d41f5846500ee20ac239916d134a0fac02b85430d9e45d400c932908ca1aec6a980771056017c376853f00a2004202fd16d134a0fac02b85430d9e45d400c932908ca1aec6a98077105611e49668597036a) (ReplayFast.packedGroup 6 0x1bc08e806f01761b0c1c3814f0dee0f0c03780870176092c9c486db0dfa0f4c034834d0f521e84436922120ea048488b40879eee007601d801d02aa01bc09587c723aa41e404e8637010e143437f809a803b0554037812b0496053c35e801d070e027a00ec7bf003a15c4665851522fa046c133853c822f1efc08b40878256092c36d93890bee259c2a38086822f257c08b909682ab053c6a940698db601a20a7c6db0161029e1f880a680b7092c02d407f8c92128201dc07f007619f2034c0692711053666583872442219453a87fb0db6216c85291132711027e4b5809e80771af40a7803b0c163cb201dc14f029a1b6c01d858f02a714749d280818dae1af430286410ad100ee0a681470db600ec0408387073e3dba040c14d010100ee36d803b0301020637f80812711053e35e8b49025505368ae917f0255050e1c3805b80b6488209fc6c9075d04e604d850b027623b4922411f823e2a6a09bcb8104e22ab2097c8a117ba30ec4ab8c34825321948e2923f23e9049e04b87f8824b04f4970412397d2315c31d8c55024618e4629412398a201ec5ef8b890cae2b4204bc07b012d048603d91b8823f2e445b8405187220e8c028411b80ba42ca04fc09f12fe47d208bd1d50f7e149a001c003274d03d600185ce81df000c58240078006001a019c00306c100ae0018708803f048c09281190056161c00f402b8bb203bc6d0401f82460494228815d0382048408c8033005638b400f84ef0826453c71486830dd634ec07581e322ed007e092932f08a2000c09281230222007c018847b08ca17640008d9b1b3e34546ce84611ab603d4466405f9ba2017a089c2cb16760912087c2450dfe36fa083c13d11e20d6a062c5e7018a4cea081cfd51d120b12012c025265103de03d93b6813b03dc0838ce7177218e408780050b1616346608ca300f6040c04e410f99ba1c1c632409d9e264cb433f809c80b71bfc43291c500b5041e37f8cdc81ef1bf42b780f70811040e03d83a5020503de38280f700f61b3c3818c5f013600142c58cbb1e26354c122409d97ae2b2404e8c3c8207001436786390dca20446a9800117ae299456440f78b1a0014083858d000a040c2c680050c7203dc2c6916d06ea001431d810f0e0a3182087d1f3068e1c145f141078e0a2e32081c70515a903de3828c6281e33b641e882cd213d03be02a8d3a81c74ee40a340e18b1e068a06fc2131e5502be0558a1c80271b543678cf50d5a1a94357839b09920e5498b8013050e033c01080af01bb27e431e40c1899202fe3b888a90df102f65248a1d144a0ea453e40b795fe287457b813d13a240d45ee89e91005016e1658e6100b502ce36780b1873e029a055c4331559029e03d86d505a2000436786d5014e259c0554069869a01a2055d1970619029e36786d501560f4c6f380a6815709c404440a78e060c32052ccf518462b045c08bdd04a2268c8a840a3927a0d7204fc6ff0581022667a80878dfe47e2042c9f90255020e1cf84c880a3051c112821900a1003e06e83148007000c00786ff13bd003e37e80038006029c0518087014e027c053800f014a006c0428083011225f44bb85bb0a1e084c4994089801e029400d80850112020c38380ab136902960438003014e02140448083014a245c48388830596243c28682171259029604380a701060294058809b091a24fa058c0b1013f027c4e440b1810a0224041880e8147028c44740ab8a1e08444964087810e029c5188906810f029c0428083014a02ac04380b112ea38dc09e875d0f4622cc1bc88b6810f1c1c05580a5014e0214041897d01661e9c3b08087039102ce04389ea8157252c053870712750296001889d0006029c383888e81471c1c44e408782660b2a001c003001f029c4c487051409000e053800f0146021c00780030e0e021404488ef12960b2c05f92990136297c40987a3268e233a043c7071391020609d809a801f2614381897c80071aec0448083010e000c051800f01023b6c40b89a526524ffc9b28333006204a48e782c481034e4405180030d7602043ef86cf09ba269419988468103003c0518ecd2651003e62280a300061aec00786cf2722127442382b901020ecc3ef4099813604ec165408184ae0694a03898d071a1e72007c003010602240438edb102e0ed44d240038d76026400180b301561aec0428089010e003c2da92991f060b8c24e9024801f0214044800f139208a404d82cb14be46cc479400f8102003c04fc70712f1003e0428089001e297a040c70712e9003e0078707120d003e40c87bd11e61c1c4ae40038166027c05280ab058e02dc0078003017a02040428089010e037c070849d204a0b7c16d80c1203618d481485fb0516408414682590ed6439a060c0b301c2030463440e1814a148a060c081014a027c06f80ab0d7602140448087093a4094171929924aa030206fcf5505720d3c1de83dd035903060428089010e1274812901105b640a41f4897312f225d432d89808167075c35d80bf0ddd029e05380b30182273c49880df135e02cc05380c1017e24c40419299114a12344ac40c18182038400280890b1a162c4cd81f9127d038605f80050ae23bcc06f813511060384150890881c300142b88089010a14b431d892081bf022404293a914bd030600280c10b1626c2060c9170182)) (q (ReplayFast.packedGroup 6 0x414a8fe10e3e1f4c22285430ae501ae37586e9008a060c0114069808200fc6ae404580ba5102006c6bd0d761afc006857314c609444e68cd4803f0114430807b003e1aec35f83f112b5011637586bf00d60114966886e808b1aec1cf807b003e0114034406b8d7e051c03d86eb0d761ba4035839f004501ae35e86bb0d7e03aa022cd151aa21bac35f86e9008a05ec10380230232038a034cd510dd61ba468a804502f61e54011405f8d760e7a00fc07b003d016e193857e808b01146a2401f803e1aac024805b06721a940d0405b8d7a1aec13080031662304200fca8f00b61ba493e86bb07360e4402486a70d4a1aa418892f925a20a0487b8569003e057a02dc6bb07360e4435e826101b2356a024c6bb16d9011668a816f1aa100ee5988d34806f184424b403181da0b3c198400380060f52007c00f00061b3c84c402980523f7a009c0292341003e367800f06761024007c6cf0daa33d401886d70d6200dc022804900b6333460f8b1107522d9401d8c9100be0914007801319f2275433885e327c6337a01dc6cf0532307c3528c371e0a00ea02fc6cf0dae333414c8f1280b71c0c02240498d9e4292022c6cf197200dc36786d519ea00c436b86c10d6207146148cdb068e142c02280491a0e178c41688590f061a8c42087ad10021ea4090852f268e0f0c4ec8b6f0772275461b82a719ce4bac64a40498d9e30a40e286d519ea464c26480b307350116367829d0dae336c7898c4e807729dc0928cde802702cc00940378d9e242c3678037028a0d1c36786d519ea177c01886d70d821a9401d8b1115fe2bdc2858045016e2b3c09f88ff0f3e10641aa8ae9256e31d2022c6cf15ee1b5c57f8b11068e00c4352804515d21dbc0578956808b1b3c36a8cf50bbe1b04481403b8d9e1b541e68cf4806f1b3c36a8cf50bbe00c436b86a51582300460f8c0b00f609443398bf5006e1dbc05240379802071c05140318d9e1b5c0c04029803a0f5c6a980a7184d00763678d5300f64ca400289a507da11d489a93ff0c72251c36786bb000e0f84144837308f600a4785939109e218ec2c5858d08de349411180310dda07742d88dd102060bc41308187003a2a12018c07b000211d435d86ef0cda0b1c01b816b011a3fbc0188295030e393c6fa8e4d242e39e46e64037a7fe1b3c35d904f03b208347a285a722f21e2c8cc403182d602347f780fb05f60cc407a8799130637d491680c680534ca49ff8639000e034434740079cfe001a013c18d0b1d007676c80f1179e3b82003c007003a18f2003c6cf1aa60014372894726520dcc912821f020a039c3448ed30d9e3b9c45486870fb2001400e8889133211bc8ba858d028e001c03d81870002098498c86650b0a1004906802705260a541e34027a2224454770910f204e44347e785530089001e0a383ad00f605ac0468f071bc23da47b3800109aa0bec8c183fd000e055c0a8401d800600740678105043e042c07f80270052464c153863b19ea05141cf8001061a00c407c803a8063000c1cf8145000204dc3308edd0c8a0bd41f983c3006216b402181fd0139009e00e810d01fe042c10f80cd0cc2009c322923105ea0a9c9068037084a18ec1cf40379dba083c00183c307da18ec0a280fd006216b4216805e8063092c08980031dba16e44578153025d009e00e80ff0216087c08280d1019a17ac33086bd000600c41eb86ef0ee20fb4378863b19ea051407e80bd026600ec8ea87bf0cba12640d88037004e020408d80e0807727dc0a540378d6e167c42340318c7600740858c26803b279c00e868724663b5c4a380b10ded007600e89e7008e198476e86f30df2029c76b8493230207740bc8ba505e9007633086bd003a3cb402488c90df10076170802913ce011c2f586610d7a1be44e083db0dde0fb439187c7006227dc2a0831f02c216e423781db00e9000e034838702aa01bc00e824b025610d4251803b0cd2455c01b805b029e1af42fd8637010a10a43598e5908f6119c11a91ff0222235495a86f707d60004898912b00d60ff4026800280d34e2401b8155070e04a49104037829e0554037801d0db615c401b85eb13ce00ec12d80bb13c61af41e280ca8077047403740378ae201bc665863702aa01bc00e8037025610d43349157029e1af401d86b30bde47fc95a809f0ded00de02d815500de007435e825b04ba18dc23383730c0a14841a8851f006d016e0a7815500de007403480ad010e096c12e805b0ae2332c04f863706e5027e1ed809f1dd9016e1c3808702aa016a043c38700de0074056814f02563fa4062806907b619a48ab8eed27de43f423e857122fe021a062c06f085204aa056c06902aa01bc00e8edd0cd202b409592b505ea130406240ad8db61f940aa824b028601a4037801d04b619a416c814f02aa1af42b880ad0bd602ec671843701971ae41a88fdd085a14f205dc01d0086160a056c571003a01bc12e825b0cd20b641ed83d9029e0554665933b05e21f6404fd0fd1df501a60a786f680771b6c06e812a803b01bc00e806902aa00ec7f4814f073a027403d86db0dfe29d485280ad2711021e36d839680ff13bc03f406980de00ec00e8fe900d2021c0a6866703ee16cc3ad84310195021e034806f003a3fa43df8087250a3b92043c15500de053c35e803b0c0a045a034c14f1aa6) (q (ReplayFast.packedGroup 6 0x32ca015c0150dd2007c35e802304c2403411582f10d7600641e980490c2200240068d1d1a221a54a0f8d230ef218a43ee8030803300540248009001a01ec00c802b1472007c35e807b0c221aec35f8067269a0a546bb80011ad2133c1d18d37030605ec6bc8d4d08de118c1f68d711ae635bc6bd84d506c607fc807402b803e01ec02f8d88802b003400f86bd0d760054130823924de0b1c230803900c201740158d931a2634ac6c68d39017212ac5918d8f0306118c6ca402b8056005411c846100ba018401c86bd04c20b1c93780490012003435d8033052a35dc6948d711a6e02e4255873516461fdc6b98183114e18a42318dbc8067003400a926f0472118403080390d7a098416380490d7634746848d17017212ac39a8b230fee346445386291a4500ae00a926f001a08e4230806100ba00e435e8261058e012400486bb07a600ac0198d1d1a12345c34a80b90956348c59186291a3100ce35d86bf006634c469f8203000602aa019c6110d2a00cc6b88daf0a9e18a46d440338c22031c38f87210fa61cb41b180b91a6618a4697402b803e364c6898d2b1b1a030c0634015803e008c6ac80091ad608b4689803f001a4d346c986bb00320f4c02486110d7e005416392bd04f611b438f87210fa647f43b4827910be508c37e83470c522bdc6c7837106c62144366850b080a47ba011c6bb001200641e980490c22003400f86e9004600ac68e8d110d2a50846918779002a18a43ee82f5006334644dc83631a3500ae02486bb001200641e980230c22003400f86e9269a00ac6bb86951afa005431482f51ae64af438f87d3252a0d8c6ba941b1ae100ae02486bb001200641e98023007e1844712942080471844004800d1a1e35546b0854f0d2a357c3148d66803300640118d0f052a3552011c29b0aa9006600f8d131ab20a446b540158092184435e86bb002a002400f83d30032356437e8b308033184434a80331a1e35546b3854f0c52357a00ac009001a007c68e8d771b2635849a6829508925082004c6bd0d7618f400c800d0d7a1aec317800904c2005468e8d0f0c56348c34a833b038a0a5c1268b6a802b18bc0048019001a005431586bb0d7a01b41f082610c2211bc011802b0d2a359c6de829b007e2cc40188db70aea0dc2018c6bf030a2a7a015c6bb038a01ec14d8c10804736ec6d88d6105fe0a6c01f809f0e3e1c9c3e9879b137200c46dc941b1a61005635e862f0012098400c800d0c56016c0268611002a36dc6d78d6706c64ae404f40158d2a071414d8d5f002a3572004c0190c22003400f86e9001218ac691802b1a3a346468b801586c61f6c3e6832e8013006400680091b6218ac6db8695038a0a6c0358d5e801318ac16380190c22003435e805900b600546d7804106c61f543ee872d0e5202e404f8d330012359a00ac0190dd61af435d86e90d2a0cec0e2807b0536017c6ad8d990012011469680230266005202dc6bb00f60e7c6cf4059803e1ba4015c02b00b50066006801f0dd2364c3178d8f0032016402dc92f05dd016600f800d0c5e363c6c980191ab200ce35e86bb01b1006600f86bd0d7600aca20800904c2363401c8d2b058e0062015c0612881003623a800d0d4a4fba006c0590d7a1aec0068d6308be020431e400d801a00cc02c801f010a117c235804d005601a402d806f0e3e01d46ac8fe11aa901d600f809f1ad60a44043406f803e1f4c8fe806f003e35646aa8d57052a4232034c0690e3e1f4c8fe808d003e01be0378d8f1ad636341fe829100e901be14d942100de35c40988d7a80570164019800d010a117c235804d005608fc9024069803e06246a7809f1a95016e08688e080570c6c235801f0dd20bbc015871f00d2062400f86eb0d7a1aec374809f1a9e01ec10287d91662016c036409f8536238a015c01f0dd20bbc23587d3011a00ac6c08d830262361a046cd5f1aba04c46b2402b8fa6019c00f822f011a363c6c683fd088a00ac2a1854d0222499c6a1408d8d7a1aec14d80f305f20b2403e87270f360cc41f0806c810b1844024400d80661aec35e863d00b2343c68f86a9001a069c93588aa80df007c6c794211ae500ce23a8059006601a635d807b182100ce024801f0d4a00cc6898069051a2e0c6884069806611ac68b804908be346400f8d13010218440348d1128421de43ee81311a4101a63528b828067117c0248611003e00fc0198d8f1b4a0a6c07982fd00fa1c7c8fe94211ae618ac6db806f1b6900ce235803f0092117c040801f00d2368c6c682fd053603cc6d681ff006501a6308801f07fa02146c5808d052235ac3158d970312353c04f80690d16015469c409f8616007c07781fb0306350c69c811925b1023601f8611003e021c38f87d323fa110c03a84e31ad618ac6cb4087803e01f40c480691a9e060c3458d38810b0ff401f86110d4a0a6c079807d0e3e1f4c8fe813100ea2e0c6bd40818c22007c68f8d951b6611ac01f829b01e636ac03e83fd0e3e1f4c8fe844309c636f43158d7900eb08b452d403389c200ca037c1ff09ca00ca034c01f01e603a4695404d80d2345c0268d0e80d7007c35e86e9046e24bc806826080b31aec1cf807b00d63664030801f0d7a1afc3748261071a118421c84bb00b101ae00f86bd0d761afc03d8d891a2a010431e845f08ea18446cd8da100d6) (ReplayFast.packedGroup 6 0x1c0c003401388aa1bda003c0870036001c009833b1e264272003d099002600a40158071067601bc01680070cca011c19c83f907ee0dd41e180270c663ec46614027a13200a40168007005601c4037804706720fdc1e183f906ea009c00d909d067601ac009800300ca01d405e93fb012600d405987a50bb606fc0ca87e9007a12b2016c02b010e00b201ec47f017500b62fb801300560cec1a4801b213a01bc03583a50052003c84c8003038a029c04f866902764ba4059801f005a1bdc032814707de0e7c06f402b8e06000a014d38b00260d2400d800f00061c0c04080290bee0714055879f0f6645649b94029810e00a200dc0030036031c9c5802b0006023c3818283009900ae00980030036021402b87a5105e00f42da80450a72105c9c5870306920514216809f0056009c34d85f680af051400d938b008a015c922400380b601740308edd00260b2c1a480790bee01a403f80890ce2178c041809b0006120428680cd00b1000e33482cb0bee007c001805f00b1020e00d8e1d016e01b42e3806680ff18dc030c013059601e42fb809f015e018202ec0790bee004c165805d015a018203cce7f059601e40308089059601648c9808280f3004c04f83491cfe022405280608027043c009909880bf02a4030405580f60d5a008c0190021014e33580190995012e1258106808702842fb402b8676027c03f802900a9006e28a801b0b0e4cba00dc05f025a006c02180890056027c2ef801b013e03642ff88330f5201e2015c01b0112017c096804302b650c405b938b011a00ac04a88c300a60934025409580f60d72015c05f025a006c021800b0f4642640408343011e4e9404a802a80f3027c040938b04a601e41ad8703068e016203cc09f00fe0cec948804c80bf1f9c00d86d90c79015630785f68053426402f81c50052027c03c805501561e9441791511cfe022203cc04d079a253c044402980be0934035866100f20154064804d00ca4d1c3d2875505ae0c84014407980be093402d806b01561e943d387550fd21d8400380cf00ca02d404a82d5054e01e423f84ad0bb6175ca1a8ec900664272067c3490cc2016c94c802301724ba484e40cd8bc639242a840cba132010400940c9a1324a6400640c3818644ca063c70300dd00ee059803a818b0fe401181010805030e89c85932059015e01e8056813b02cc04e40bd8b2216e204ec5a5013902ee2d5809c817316c404e40b78b5a0272059c51d013902c60b880da815f01ec12040ad80f61e02055c07b235102a603d8a02814f0e2c121406380f6018a052c07b23e5028e09c8a6680131b3c00483e48143094c91f87a50f3e20e43d983490559000e0018cae813f000c485402b800600aa028c00300a1023e001913e811b000c05e408780060a7202bc00300ad021600181fc8103000c14f407f800627ea03ac00313b101c60018a0680df000c66d406d80063332035c003192901a60018c9080cf000c53b4065800629f2030c0031621017e0018b6e80bb000c5b2405b800633ea02cc003183d01560018c4e80a7000c5a0404d800630a2025c003158101260598d52807b145c04e401f803e027201dc5a3013900e609a891f0aee4cc201ac13d0c4100c62c58004805f2b4c5c58035006218e401740358c7600c662d86fd18b900be62c825100f60c5c494834717c100260048648805b00248ff40218012166a008c00922dd002e005858d000a441a005c00300420634333800b084e16cc29c81a900221acc4ce4021873a002c01d80211cfe1242010c39d0072027401e800b271a00b43358020805b00ec03d913f18ea0a7c6df8b930bed009e0048f8280170024213839d033e16cc005853f004e199c1cf847b08ea05f492a85ec804f03242d98427001614fc1ce80268017042401c800b006a16cc213839d120a011429c802d03b2028484c839f1e6900b600486af005a00f401c802f022a01fc379402f8d5e00f4282850300621bdc03886f28017109c2d9839d00161334024400b828200f41ce866b009200bc005804a80930e04022c003004d0106004876e807b00243b78003007a010401c809d073a01ec01d863723260e7c00081fd0619010601e85b3073a00ec0c683fa807b0afc248403b9796308c6778cd5050629ea01ccfff0067000c0c64031801216cc37784b3097e09f4963402b8eba07240cd8dbe8047002437740218846109c2d9839d217202a40138010802f005c527401f80123cb200cc5af0139005600492b680270e7c009400d801e354a004c0090d7a1ba4006805304c2118411c9228801b002423d800d00aa000c004801f0d7a1aec3748d6316624b3417a400d80121bac35f80650dd2007c00682f500061af435d803a801b4b34004c009001a007c0248611002a00640108d131afe35ac9a6908d23fa1c7c00f86bd0d7e4af403e8d59007200f498c81491a71008600c801500921844004800d003e1af4374802304c24c64163900d004208ac015934d006635dc17d941f245e47f43cc871f06620f840184033803e4d3437486bd04c240341158021058e4c6435d83d30c221afc01983e1008201f401e81491a6e023c2a786291a79010638f872723fa1e6ca0f833105f235a2019c6bb0dd2007c35e8261201a08ac01093190c220e44018871f23fa507c1d1800080631afc03e803d0292)))) (q (q (ReplayFast.packedGroup 5 0x1c4c7f484dd188a00240028571002e0064381834d01ed006601091850e0600240108c33169e0acc65b40178006001c010801d0b6e2d74367821f002a105c00d92cd1dce3fa426e8639102209840c38322802b000c23a8004800f000c00b8007203218e4018801507ea0fe418883c30376002401083e1251201ec94f833f0e96511c073810103ca078405c812d1e8a00ac5238e231086484423b8a21018600040f780b109ae0a4401f807d0e3e1c943a783a70ece228410d8f9921be402a00bc007002e03140f24017800640641fc8339000a1b847858021001a00c48ba86ed0c76009c01581df099e000c7438c6c800f0124001803120fe065400a83f507f20f0c004800500f618ec23d80190672040413080230dda07a40968621048a02c400f81bd000e2d0c00b84fb04a63202011c0030062001423d907f23be07540be401980060014237803107ea0fe418890190412009403d907f032a0cfc07293910032008c0ea80268033000c018801507ea0f0c1fc800900421bb417481e91ba204b43108bd3185a0064617401580060fe438980150c724a7c0db401784c201ec00480210032056400b8fac801300d400482cb0e062e72004c00300520024322863b00ee00e4204802d08322f22016c003007a00845d58b871ce60d2c0934029800600f401680050d9e45d401c840916fe05642378003038a2cbc31d82611792190c20c8fae803f11ec23a802880130b2c3818003005a1b3c8ba8035003a007c01e80390eae00845978b7f02b2010c1698b8700123e6c1a582a9012e3e5c7e487f909024bdc05c817b009e37c200fc00300821d5c01e82cb006a00b4367801d22ea10245bf8bc902b219a40218319003d010e1658021028e08844b48a36808300e43ab8305007900d60018035002a1c4c3ab85b7005a18ec020803d08122f245c38b2f055206745bf81590d9e3e6c13082971f5100f601684d8807300842048baa806b00b401082cb00f610245da8bab146e084c01c8b7e805b00c4001402b80424f32014c0030e721b94729402780061ccc002402180061634002401b8006131c9c88f0a8033000c3668159068e01ec0028571027622043a487ad032235241b640138d3e1222005d16d0005001e0e282511895000e001800b000e4e2a007c66b22ae3bb48a94007828a003c00180070196043c00a8fe900420204021809e800f429409d8007028a003c001801b00ce01b4013824500e61e7c3d983250032004c04e4027801a014200dc00f0036354c028401ba14a160409d8007028a000c087808f0e0622c4109806f0032197c0ca809c800f05148528f13001e4dfc08740038006) (ReplayFast.packedGroup 4 0x1e00180090036008400380050c7201ec31d847b028e088440881c504c2378400082911e790026001800909460074367800700420014018847b22ea018a004c003002a006c00b8021001a002400285710022022c04880d301aa035c4d6899512de014c007834900950046001801500361b3c00486f707b60064008801d17e60fe40e28eed006e4e4487e84f31925006600186cf0dee0f0c011801b00120084006834d003200142b891bf10061ea402a40238032006c00b8021001a00246198c7f0022066c03d86208033006c01080070441005e03d8021001a001c0048017003629347898a60802f000c0188017000e006200fc63b0005006e381801680331c0c537401780420034003824500f6005c0018009000a15c401080310145005e001801700f60024010800d048a0d2404d80050ae204f49fd87a7100214bc28580310c72006405283168033000c018863b1989005e0018021001a09140048007013600142b88a15027a01ec9fd87a7100214bc285803115f1001e00180090042001c10f86cf003a311426e8fe90b6e1c4c5ae86f71e160f0c00b8e61048a00645af8ceb055201ec04c88a08033000c010809b0012006403d933300622d4200cc0030042026c9c88009000a15c4159825310ba01ec999803b1991005e0018007003a)) (q (ReplayFast.packedGroup 2 0x5c00a8001000a007c996813b001a004a002c07b126e000600280bf0001002660b8009198900460e287030e0a0042002c005023d006600283988007162c0014017800a00ba00ac0050245004e0028be68023001456b400f800a2f92003c6390005001600180050dca001a006c7ff105e004a004d3431165) (q (ReplayFast.packedGroup 1 0x1ec001800d00120b2c18b80c118050026005803301320b2c04d80030ae2089c128801f0011003655b893715f10006008800b006601ec00185710e0e) (ReplayFast.packedGroup 0 0x640038001001600cc04d80030012005c002800e8013002c019809b0596)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34307 : (runProg 6 (evenMask 217) (s34307,get4 s34307 0) p34307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h91 h94 h100 h111 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,Z7283,(R u1 Z3 1)⟩,⟨(R u71 Z733 71),Z4716,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1669 1),(R Z5471 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6761 u111 111),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z194,(R Z4058 u90 90),(R Z7476 u111 111),Z194⟩,⟨Z956,(R (R Z5058 u84 84) u91 91),Z956,Z956⟩,⟨Z1879,Z5719,Z1879,Z1879⟩,⟨(R u127 Z2862 127),Z6891,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4258 u90 90),Z7654,(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R (R Z5165 u84 84) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u36 36),(R Z5860 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7039,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z560 12),Z4455,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1400 12),(R (R Z5325 u90 90) u91 91),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2255 12),Z6462,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3517,Z7159,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3754,Z7326,(R u65 Z22 65)⟩,⟨(R Z805 u76 76),Z4927,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1740 100),(R (R Z5496 u91 91) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 Z2640 116),Z6793,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z288,(R Z4111 u120 120),Z7513,Z288⟩,⟨(R Z992 u52 52),(R (R Z5079 u84 84) u90 90),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1923,(R Z5761 u112 112),Z1923,Z1923⟩,⟨(R u57 Z2947 57),Z6912,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4291 u90 90),(R Z7720 u111 111),(R u65 Z424 65)⟩,⟨Z1182,(R (R Z5193 u90 90) u91 91),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6018 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,Z7063,Z3352,Z3352⟩⟩,⟨⟨Z625,Z4559,Z625,Z625⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5373 u90 90),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2339,Z6554,Z2339,Z2339⟩,⟨Z3564,Z7197,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,Z7401,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z4959 u91 91) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u36 36),(R Z5566 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2735,Z6823,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z312 7),(R Z4151 u84 84),Z7568,(R u7 Z312 7)⟩,⟨Z1073,(R (R Z5100 u84 84) u91 91),Z1073,Z1073⟩,⟨Z1968,(R Z5793 u120 120),Z1968,Z1968⟩,⟨Z3018,Z6938,Z3018,Z3018⟩⟩,⟨⟨Z484,(R Z4332 u91 91),Z7782,Z484⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5220 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2188,Z6166,Z2188,Z2188⟩,⟨Z3390,Z7087,Z3390,Z3390⟩⟩,⟨⟨Z657,(R Z4611 u120 120),Z657,Z657⟩,⟨(R Z1499 u125 125),(R (R Z5399 u90 90) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2412,Z6715,Z2412,Z2412⟩,⟨Z3609,Z7222,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,Z7437,(R u65 Z71 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5018 u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1851 100),Z5626,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z2803 126),Z6863,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4180 u84 84) u120 120),Z7600,(R u71 Z331 71)⟩,⟨Z1109,(R (R Z5141 u84 84) u112 112),Z1109,Z1109⟩,⟨(R u7 Z1995 7),(R Z5825 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3105 116),Z6982,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z541 u76 76),Z4380,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1347,(R Z5294 u112 112),Z1347,Z1347⟩,⟨Z2225,Z6382,Z2225,Z2225⟩,⟨Z3456,Z7118,Z3456,Z3456⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4664 u112 112) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1606,(R Z5434 u91 91),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6738,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z7251,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7294,(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R Z4904 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R (R Z5478 u91 91) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2598 116),Z6773,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4064 u91 91),Z7490,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5064 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1897,(R Z5732 u112 112),Z1897,Z1897⟩,⟨(R u127 Z2866 127),Z6895,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4271 u90 90),Z7674,(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R (R Z5172 u84 84) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨Z3317,Z7044,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z564 12),Z4463,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u12 Z1406 12),(R Z5342 u90 90),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2271,Z6494,Z2271,Z2271⟩,⟨Z3524,(R Z7167 u111 111),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,Z7347,(R u65 Z27 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4938 u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u100 Z1750 100),(R (R Z5506 u91 91) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 Z2645 116),Z6797,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z292,(R (R Z4126 u84 84) u90 90),Z7525,Z292⟩,⟨Z1032,(R (R Z5083 u84 84) u90 90),Z1032,Z1032⟩,⟨Z1931,(R Z5769 u112 112),Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z6919,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4300 u90 90),Z7743,(R u65 Z431 65)⟩,⟨Z1193,(R Z5200 u90 90),Z1193,Z1193⟩,⟨Z2136,Z6050,Z2136,Z2136⟩,⟨Z3359,Z7071,Z3359,Z3359⟩⟩,⟨⟨Z631,Z4570,Z631,Z631⟩,⟨Z1461,(R Z5378 u90 90),Z1461,Z1461⟩,⟨(R Z2346 u125 125),Z6602,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3570,Z7203,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,Z7406,(R u1 Z43 1)⟩,⟨Z859,(R Z4964 u91 91),Z859,Z859⟩,⟨Z1791,(R Z5570 u112 112),Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),Z6833,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4156 u84 84),Z7581,(R u71 Z318 71)⟩,⟨Z1077,(R Z5107 u84 84),Z1077,Z1077⟩,⟨Z1973,(R Z5798 u112 112),Z1973,Z1973⟩,⟨(R u57 Z3032 57),Z6942,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4342 u91 91) u112 112),Z7818,(R (R Z490 u76 76) u90 90)⟩,⟨(R u57 Z1242 57),Z5245,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6270,Z2194,Z2194⟩,⟨Z3433,Z7091,Z3433,Z3433⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4623 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1565,(R (R Z5405 u90 90) u120 120),Z1565,Z1565⟩,⟨(R Z2427 u63 63),Z6719,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3620,Z7232,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,Z7445,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z5023,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1855 100),(R Z5632 u112 112),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z2816 126),Z6870,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4211,Z7614,(R u7 Z335 7)⟩,⟨Z1118,(R Z5146 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R Z5838 u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3204 126),Z6995,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4394 u112 112),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1362,Z5299,Z1362,Z1362⟩,⟨(R Z2238 u111 111),Z6402,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3489,Z7130,Z3489,Z3489⟩⟩,⟨⟨(R Z704 u94 94),Z4679,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u64 Z1626 64),(R (R Z5440 u91 91) u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2535 121),Z6744,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3675,Z7259,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z7301,(R u1 Z14 1)⟩,⟨(R u12 Z770 12),(R Z4911 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1703 65),(R Z5484 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6782,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4082,Z7495,(R u71 (R u65 Z233 65) 71)⟩,⟨Z973,(R Z5069 u84 84),Z973,Z973⟩,⟨Z1905,(R Z5736 u112 112),Z1905,Z1905⟩,⟨(R u64 Z2886 64),Z6900,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z387,(R Z4276 u90 90),Z7692,Z387⟩,⟨(R u71 Z1163 71),(R (R Z5176 u84 84) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z5978,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3322,Z7049,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z569 12),Z4539,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1411 12),(R Z5347 u90 90),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2295,Z6510,Z2295,Z2295⟩,⟨Z3533,Z7184,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,Z7364,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z4946 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5540,Z1755,Z1755⟩,⟨Z2657,Z6807,Z2657,Z2657⟩⟩,⟨⟨Z296,(R Z4134 u84 84),Z7542,Z296⟩,⟨Z1049,(R (R Z5092 u84 84) u91 91),Z1049,Z1049⟩,⟨Z1951,(R Z5776 u120 120),Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z6926,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4307 u90 90),Z7750,(R u12 Z444 12)⟩,⟨Z1203,(R Z5206 u90 90),Z1203,Z1203⟩,⟨(R (R Z2161 u46 46) u58 58),Z6082,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3376,Z7075,Z3376,Z3376⟩⟩,⟨⟨Z646,Z4591,Z646,Z646⟩,⟨Z1484,(R Z5384 u90 90),Z1484,Z1484⟩,⟨(R u126 Z2384 126),Z6634,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3579,Z7209,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,Z7413,(R u65 Z63 65)⟩,⟨Z879,Z5006,Z879,Z879⟩,⟨(R u100 Z1799 100),Z5611,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2757,Z6842,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4164 u84 84) u112 112),Z7589,(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5117 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,Z5803,Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z6961,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4358 u91 91) u120 120),(R Z7837 u111 111),(R u12 Z496 12)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5278 u112 112),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2204,Z6310,Z2204,Z2204⟩,⟨Z3443,Z7099,Z3443,Z3443⟩⟩,⟨⟨Z682,(R Z4650 u112 112),Z682,Z682⟩,⟨(R Z1579 u63 63),(R (R Z5415 u90 90) u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u64 Z2462 64),Z6725,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3641,Z7240,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R Z7450 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z5034,Z926,Z926⟩,⟨(R u100 Z1859 100),(R Z5636 u112 112),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2826,(R Z6878 u111 111),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z339 7),(R Z4228 u112 112),Z7623,(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),(R Z5151 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5843 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z3255 127),Z7010,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u12 Z552 12),Z4415,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1366,(R (R Z5314 u90 90) u91 91),Z1366,Z1366⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨Z3500,(R Z7134 u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R Z4698 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1649,(R Z5459 u91 91),Z1649,Z1649⟩,⟨(R u121 Z2544 121),Z6752,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3691,Z7267,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7309,(R u1 Z18 1)⟩,⟨(R u12 Z777 12),(R Z4916 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1729,(R (R Z5489 u91 91) u112 112),Z1729,Z1729⟩,⟨Z2632,Z6787,Z2632,Z2632⟩⟩,⟨⟨Z269,Z4091,Z7506,Z269⟩,⟨Z981,(R (R Z5074 u84 84) u90 90),Z981,Z981⟩,⟨Z1919,Z5755,Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z6906,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4284 u90 90),Z7706,(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z5181 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6002,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z7058,Z3328,Z3328⟩⟩,⟨⟨Z606,Z4554,Z606,Z606⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5364 u90 90),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6538,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,Z7192,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3789,(R Z7385 u111 111),Z35⟩,⟨(R u65 Z843 65),(R Z4950 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5554,Z1763,Z1763⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6813,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4146 u84 84),(R Z7554 u111 111),(R u7 Z304 7)⟩,⟨Z1058,(R (R Z5096 u84 84) u91 91),Z1058,Z1058⟩,⟨Z1960,(R Z5786 u120 120),Z1960,Z1960⟩,⟨(R (R u121 Z2964 121) u125 125),Z6932,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4318 u91 91),(R Z7760 u111 111),(R u12 Z455 12)⟩,⟨Z1222,(R Z5213 u91 91),Z1222,Z1222⟩,⟨Z2183,Z6126,Z2183,Z2183⟩,⟨Z3384,Z7082,Z3384,Z3384⟩⟩,⟨⟨Z651,Z4598,Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5394 u90 90) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2396 u112 112),Z6654,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3594,Z7217,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,Z7419,(R u65 Z67 65)⟩,⟨Z887,Z5013,Z887,Z887⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5619,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2767 u125 125),Z6850,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4172 u84 84),Z7593,(R u71 Z327 71)⟩,⟨Z1103,(R (R Z5124 u84 84) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z5808 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3058 121),Z6972,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4363 u91 91),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1312 u58 58),(R Z5285 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2217,Z6358,Z2217,Z2217⟩,⟨Z3449,Z7103,Z3449,Z3449⟩⟩,⟨⟨Z689,(R Z4659 u112 112),Z689,Z689⟩,⟨(R u127 Z1588 127),(R (R Z5424 u91 91) u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2472,Z6733,Z2472,Z2472⟩,⟨Z3647,Z7244,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3911 u90 90),Z7468,(R u12 Z152 12)⟩,⟨Z940,Z5042,Z940,Z940⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5650 u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2848,Z6887,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),(R Z4244 u120 120),Z7638,(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R (R Z5158 u84 84) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,(R Z5848 u112 112),Z2038,Z2038⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7024 u111 111),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z556 12),Z4439,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1396,(R (R (R Z5320 u90 90) u91 91) u112 112),Z1396,Z1396⟩,⟨Z2248,Z6434,Z2248,Z2248⟩,⟨Z3506,Z7148,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),Z4704,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5466 u91 91) u112 112),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2556,Z6757,Z2556,Z2556⟩,⟨Z3707,Z7278,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R Z7287 u111 111),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),(R Z4722 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R (R Z5474 u91 91) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6764,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4059 u90 90),Z7478,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5059 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1893,Z5720,Z1893,Z1893⟩,⟨Z2863,Z6892,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z364 71),(R Z4260 u90 90),Z7661,(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z5166 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2057 100),(R Z5863 u120 120),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7040,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4458 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u12 Z1402 12),(R Z5330 u90 90),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2258 12),Z6466,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3519,(R Z7160 u111 111),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3756,Z7328,(R u65 Z23 65)⟩,⟨(R (R Z806 u76 76) u112 112),Z4931,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1743,(R Z5497 u91 91),Z1743,Z1743⟩,⟨(R u116 Z2642 116),Z6794,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z289,Z4114,Z7515,Z289⟩,⟨(R Z994 u52 52),(R (R Z5080 u84 84) u90 90),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1924,(R Z5765 u120 120),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6913,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4292 u90 90),(R Z7727 u111 111),(R u65 Z427 65)⟩,⟨Z1183,(R Z5194 u90 90),Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z6026,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7064,Z3353,Z3353⟩⟩,⟨⟨Z626,Z4560,Z626,Z626⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5375 u90 90) u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6570,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3566,Z7198,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,Z7402,(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z4960 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),(R Z5567 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6825,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4152 u84 84),Z7572,(R u7 Z314 7)⟩,⟨Z1074,(R Z5104 u84 84),Z1074,Z1074⟩,⟨Z1969,Z5794,Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z6939,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4334 u91 91),Z7783,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5229,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2189,Z6190,Z2189,Z2189⟩,⟨Z3425,Z7088,Z3425,Z3425⟩⟩,⟨⟨Z663,(R Z4612 u120 120),Z663,Z663⟩,⟨Z1553,(R (R (R Z5400 u90 90) u112 112) u120 120),Z1553,Z1553⟩,⟨Z2423,Z6716,Z2423,Z2423⟩,⟨Z3610,Z7223,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z87,Z3858,Z7438,Z87⟩,⟨(R Z913 u84 84),Z5019,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5627,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u126 Z2806 126),Z6865,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4182 u84 84),Z7606,(R u71 Z332 71)⟩,⟨Z1112,(R Z5142 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z5826,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3106 116),Z6986,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4382,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1349,(R (R Z5295 u112 112) u120 120),Z1349,Z1349⟩,⟨Z2235,Z6386,Z2235,Z2235⟩,⟨Z3458,Z7122,Z3458,Z3458⟩⟩,⟨⟨(R Z701 u94 94),(R Z4666 u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1614,(R Z5435 u91 91),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6739,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,Z7252,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3722,Z7297,(R u1 Z10 1)⟩,⟨(R u71 Z748 71),(R (R Z4905 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5479 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2599 116),Z6775,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4067,Z7491,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z969 u91 91),(R (R Z5066 u84 84) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1899,(R Z5733 u112 112),Z1899,Z1899⟩,⟨(R u127 Z2868 127),Z6896,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4272 u90 90),(R Z7675 u111 111),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R (R Z5173 u84 84) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z7046,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z565 12),Z4524,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1408 12),(R Z5343 u90 90),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u100 Z2276 100),Z6498,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3527,Z7175,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,Z7356,(R u65 Z28 65)⟩,⟨Z811,(R Z4941 u90 90),Z811,Z811⟩,⟨(R u100 Z1751 100),(R Z5514 u112 112),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u116 Z2646 116),Z6799,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z293,(R (R Z4128 u84 84) u90 90),Z7527,Z293⟩,⟨Z1044,(R (R (R Z5085 u84 84) u90 90) u120 120),Z1044,Z1044⟩,⟨Z1937,(R Z5770 u112 112),Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z6920,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,(R (R Z4303 u90 90) u120 120),Z7744,Z436⟩,⟨Z1195,(R (R Z5201 u90 90) u112 112),Z1195,Z1195⟩,⟨Z2138,Z6058,Z2138,Z2138⟩,⟨Z3372,Z7072,Z3372,Z3372⟩⟩,⟨⟨Z632,(R Z4579 u120 120),Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5379 u90 90) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6614,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3572,Z7204,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,Z7407,(R u1 Z44 1)⟩,⟨Z864,Z4970,Z864,Z864⟩,⟨(R u100 Z1792 100),(R Z5574 u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2748,Z6835,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z319 71),(R Z4160 u84 84),Z7582,(R u71 Z319 71)⟩,⟨Z1079,(R (R Z5108 u84 84) u112 112),Z1079,Z1079⟩,⟨Z1974,(R (R Z5799 u112 112) u120 120),Z1974,Z1974⟩,⟨(R u57 Z3033 57),Z6949,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4343 u91 91) u112 112),(R Z7820 u111 111),(R Z491 u90 90)⟩,⟨(R u57 Z1248 57),(R Z5270 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6294,Z2196,Z2196⟩,⟨Z3437,(R Z7092 u111 111),Z3437,Z3437⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4624 u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1574,(R Z5406 u90 90),Z1574,Z1574⟩,⟨Z2459,Z6720,Z2459,Z2459⟩,⟨Z3632,Z7234,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,Z7447,(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z5024,Z921,Z921⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5633 u112 112),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u126 Z2818 126),(R Z6871 u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4216,Z7618,(R u7 Z336 7)⟩,⟨Z1121,(R Z5148 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R Z5839 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3205 126),Z6996,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4396 u112 112),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1363,(R Z5300 u120 120),Z1363,Z1363⟩,⟨Z2239,Z6406,Z2239,Z2239⟩,⟨Z3491,Z7131,Z3491,Z3491⟩⟩,⟨⟨Z705,(R Z4683 u120 120),Z705,Z705⟩,⟨Z1637,(R Z5441 u91 91),Z1637,Z1637⟩,⟨(R u121 Z2538 121),Z6749,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3677,Z7260,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,Z7302,(R u1 Z15 1)⟩,⟨(R u12 Z771 12),(R Z4913 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1704 65),(R (R Z5485 u91 91) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,Z6783,Z2626,Z2626⟩⟩,⟨⟨Z247,Z4083,Z7497,Z247⟩,⟨Z975,(R (R Z5070 u84 84) u120 120),Z975,Z975⟩,⟨Z1909,(R Z5744 u120 120),Z1909,Z1909⟩,⟨(R u64 Z2887 64),Z6903,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4278 u90 90),Z7693,(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5178 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z5986,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3323,Z7053,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z571 12),(R Z4543 u120 120),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1412,(R (R Z5349 u90 90) u120 120),Z1412,Z1412⟩,⟨Z2310,Z6514,Z2310,Z2310⟩,⟨Z3534,Z7188,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,Z7377,(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R Z4947 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,(R Z5548 u120 120),Z1756,Z1756⟩,⟨Z2665,Z6808,Z2665,Z2665⟩⟩,⟨⟨Z297,(R Z4136 u84 84),Z7547,Z297⟩,⟨Z1053,(R (R Z5093 u84 84) u91 91),Z1053,Z1053⟩,⟨Z1952,Z5777,Z1952,Z1952⟩,⟨(R u121 Z2961 121),Z6927,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4308 u90 90),Z7754,(R u12 Z452 12)⟩,⟨Z1205,(R Z5208 u91 91),Z1205,Z1205⟩,⟨(R (R Z2162 u46 46) u58 58),Z6098,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3378,Z7076,Z3378,Z3378⟩⟩,⟨⟨Z647,Z4592,Z647,Z647⟩,⟨Z1485,(R Z5385 u90 90),Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z6638,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3589,Z7210,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,Z7415,(R u65 Z64 65)⟩,⟨Z882,Z5007,Z882,Z882⟩,⟨Z1817,Z5612,Z1817,Z1817⟩,⟨Z2758,Z6843,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z324 71),(R Z4166 u84 84),Z7590,(R u71 Z324 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5118 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5804 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3047 121),Z6965,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4359 u91 91) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1302,Z5279,Z1302,Z1302⟩,⟨Z2207,Z6326,Z2207,Z2207⟩,⟨Z3445,Z7100,Z3445,Z3445⟩⟩,⟨⟨Z683,(R Z4651 u112 112),Z683,Z683⟩,⟨Z1581,(R Z5420 u91 91),Z1581,Z1581⟩,⟨Z2463,Z6726,Z2463,Z2463⟩,⟨Z3642,Z7241,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,Z7455,(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,(R Z5036 u112 112),Z932,Z932⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5640 u120 120),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2828,Z6884,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z340 7),Z4231,(R Z7627 u111 111),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),(R Z5152 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2024 u111 111),(R (R Z5844 u112 112) u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7016,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z553 12),Z4427,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1367,(R (R Z5316 u90 90) u91 91),Z1367,Z1367⟩,⟨Z2243,Z6422,Z2243,Z2243⟩,⟨Z3501,Z7139,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R Z4699 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5461 u91 91) u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6753,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3692,Z7268,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,Z7314,(R u65 Z19 65)⟩,⟨Z782,(R (R Z4918 u84 84) u120 120),Z782,Z782⟩,⟨Z1732,(R (R Z5490 u91 91) u112 112),Z1732,Z1732⟩,⟨(R Z2634 u52 52),Z6788,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,Z4092,Z7508,Z270⟩,⟨Z982,(R (R Z5075 u84 84) u90 90),Z982,Z982⟩,⟨Z1920,Z5756,Z1920,Z1920⟩,⟨(R u57 Z2941 57),Z6907,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4286 u90 90) u112 112),Z7712,(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R (R Z5184 u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6006,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z7060,Z3337,Z3337⟩⟩,⟨⟨Z609,Z4555,Z609,Z609⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5367 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6542,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,Z7193,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,Z7387,(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z4955 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6814,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4147 u84 84),Z7557,(R u7 Z306 7)⟩,⟨Z1067,(R (R Z5097 u84 84) u91 91),Z1067,Z1067⟩,⟨Z1963,(R Z5789 u112 112),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6933,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4319 u91 91),Z7765,(R u12 Z456 12)⟩,⟨(R Z1229 u84 84),(R Z5214 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2185,Z6130,Z2185,Z2185⟩,⟨Z3385,Z7084,Z3385,Z3385⟩⟩,⟨⟨Z652,Z4602,Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5395 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2402,Z6686,Z2402,Z2402⟩,⟨Z3595,Z7219,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R Z7420 u111 111),(R u65 Z68 65)⟩,⟨Z897,Z5015,Z897,Z897⟩,⟨(R u100 Z1848 100),(R Z5622 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2769 u125 125),Z6852,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4176 u84 84),(R Z7594 u111 111),(R u71 Z328 71)⟩,⟨Z1105,(R Z5125 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z5814 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6976,Z3071,Z3071⟩⟩,⟨⟨Z519,(R Z4364 u91 91),Z519,Z519⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5289 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2219,Z6362,Z2219,Z2219⟩,⟨Z3451,(R Z7104 u111 111),Z3451,Z3451⟩⟩,⟨⟨Z691,(R (R Z4661 u112 112) u120 120),Z691,Z691⟩,⟨(R u127 Z1589 127),(R (R Z5428 u91 91) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u64 Z2474 64),Z6734,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3649,(R Z7245 u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4049 u84 84),Z7470,(R u12 Z158 12)⟩,⟨Z941,Z5045,Z941,Z941⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5711,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z2849 u63 63),Z6888,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4247,Z7639,(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5160 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R (R Z5850 u112 112) u120 120),Z2044,Z2044⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7028 u111 111),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4442 u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u12 Z1397 12),(R (R Z5321 u90 90) u91 91),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2249 12),(R Z6438 u111 111),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3509,Z7152,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z722 7),(R Z4711 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5467 u91 91),Z1659,Z1659⟩,⟨Z2560,Z6758,Z2560,Z2560⟩,⟨Z3708,Z7279,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7289,(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R Z4723 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),(R Z5475 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2590 116),Z6765,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4060 u90 90),(R Z7483 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),(R Z5062 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,(R Z5729 u120 120),Z1894,Z1894⟩,⟨Z2864,Z6893,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z365 71),(R Z4262 u90 90),Z7667,(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R Z5168 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2069 100),(R Z5866 u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7041,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4459 u120 120),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1403,(R (R Z5333 u90 90) u112 112),Z1403,Z1403⟩,⟨(R u12 Z2261 12),Z6470,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3521,Z7162,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,Z7337,(R u65 Z25 65)⟩,⟨(R (R Z807 u76 76) u112 112),Z4935,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1746,(R (R Z5500 u91 91) u120 120),Z1746,Z1746⟩,⟨(R u116 Z2643 116),Z6795,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z290,Z4115,Z7516,Z290⟩,⟨(R Z996 u52 52),(R (R (R Z5081 u84 84) u90 90) u112 112),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1925,Z5766,Z1925,Z1925⟩,⟨(R u121 Z2949 121),(R Z6914 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4294 u90 90),Z7735,(R u65 Z428 65)⟩,⟨Z1184,(R Z5198 u90 90),Z1184,Z1184⟩,⟨(R u121 Z2128 121),Z6030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z7068,Z3355,Z3355⟩⟩,⟨⟨Z628,(R Z4563 u112 112),Z628,Z628⟩,⟨Z1447,(R Z5376 u90 90),Z1447,Z1447⟩,⟨(R (R Z2344 u111 111) u125 125),Z6574,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3568,(R Z7199 u111 111),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,Z7403,(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z4961 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u36 36),(R Z5568 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6829,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4154 u84 84),Z7574,(R u7 Z316 7)⟩,⟨Z1075,(R Z5105 u84 84),Z1075,Z1075⟩,⟨Z1971,(R Z5796 u112 112),Z1971,Z1971⟩,⟨(R u57 Z3021 57),Z6940,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4339 u91 91),(R Z7784 u111 111),(R Z488 u76 76)⟩,⟨Z1235,(R Z5232 u120 120),Z1235,Z1235⟩,⟨Z2191,Z6194,Z2191,Z2191⟩,⟨Z3427,Z7089,Z3427,Z3427⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4614,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1556,(R (R Z5401 u90 90) u112 112),Z1556,Z1556⟩,⟨(R Z2425 u63 63),Z6717,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3611,(R Z7224 u111 111),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z7439,Z88⟩,⟨(R (R Z914 u84 84) u90 90),Z5021,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1853 100),(R Z5629 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2807 126),(R Z6866 u111 111),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4184 u84 84),Z7608,(R u71 Z333 71)⟩,⟨Z1114,(R Z5144 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5833,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3117 116),Z6988,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4384,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1352,(R Z5296 u112 112),Z1352,Z1352⟩,⟨(R Z2236 u111 111),(R Z6390 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3469,Z7124,Z3469,Z3469⟩⟩,⟨⟨(R Z702 u94 94),(R Z4667 u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u64 Z1616 64),(R (R Z5436 u91 91) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2521 57),Z6742,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3666,Z7253,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3724,Z7299,(R u1 Z12 1)⟩,⟨(R Z754 u111 111),(R (R Z4906 u84 84) u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1700 65),(R (R Z5481 u91 91) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),Z6779,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4068,Z7492,(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,(R Z5067 u84 84),Z971,Z971⟩,⟨Z1900,(R Z5734 u112 112),Z1900,Z1900⟩,⟨(R u127 Z2869 127),Z6897,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4274 u90 90),Z7690,(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R (R Z5174 u84 84) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z5970,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z7047,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z566 12),(R Z4528 u112 112),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1409,(R Z5344 u90 90),Z1409,Z1409⟩,⟨(R u100 Z2282 100),Z6502,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3530,Z7178,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7357,(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4943 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1752 100),Z5532,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2647 116),Z6800,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z294,(R (R Z4130 u84 84) u91 91),Z7533,Z294⟩,⟨Z1046,(R (R Z5086 u84 84) u90 90),Z1046,Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5771 u112 112) u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6924,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R (R Z4304 u90 90) u120 120),Z7747,Z440⟩,⟨Z1197,(R Z5203 u90 90),Z1197,Z1197⟩,⟨(R (R Z2157 u46 46) u58 58),Z6062,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3373,Z7073,Z3373,Z3373⟩⟩,⟨⟨Z635,(R Z4580 u120 120),Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5380 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6618 u111 111),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,Z7205,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3822,(R Z7408 u111 111),(R u1 Z45 1)⟩,⟨Z875,(R Z4976 u120 120),Z875,Z875⟩,⟨(R u100 Z1793 100),Z5575,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2749,Z6840,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4162 u84 84) u112 112),Z7584,(R u71 Z320 71)⟩,⟨Z1082,(R (R Z5112 u84 84) u120 120),Z1082,Z1082⟩,⟨Z1975,(R Z5800 u112 112),Z1975,Z1975⟩,⟨(R u57 Z3034 57),Z6953,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4344 u91 91) u112 112),Z7833,(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),Z5271,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6298,Z2198,Z2198⟩,⟨Z3439,Z7096,Z3439,Z3439⟩⟩,⟨⟨Z679,(R Z4639 u120 120),Z679,Z679⟩,⟨(R Z1577 u63 63),(R (R Z5409 u90 90) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u64 Z2460 64),Z6721,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3633,(R Z7235 u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,Z7448,(R u7 (R u1 Z101 1) 7)⟩,⟨Z922,Z5025,Z922,Z922⟩,⟨(R u100 Z1857 100),(R Z5634 u112 112),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2821 u120 120),Z6873,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4224,Z7619,(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),(R Z5149 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z5840 u112 112) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3207 126),(R Z6998 u111 111),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4411 u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1364,Z5301,Z1364,Z1364⟩,⟨(R Z2240 u111 111),Z6410,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3495,Z7132,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z707 7),(R Z4684 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R (R Z5457 u91 91) u112 112),Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z6750,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,Z7261,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,Z7303,(R u1 Z16 1)⟩,⟨Z773,(R (R Z4914 u84 84) u112 112),Z773,Z773⟩,⟨Z1706,(R Z5486 u91 91),Z1706,Z1706⟩,⟨Z2629,Z6784,Z2629,Z2629⟩⟩,⟨⟨Z267,Z4084,Z7502,Z267⟩,⟨Z976,(R Z5071 u84 84),Z976,Z976⟩,⟨Z1911,(R Z5750 u120 120),Z1911,Z1911⟩,⟨Z2888,Z6904,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z395 1),(R Z4280 u90 90),(R Z7694 u111 111),(R u1 Z395 1)⟩,⟨(R u71 Z1167 71),(R Z5179 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z5990,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3325,Z7054,Z3325,Z3325⟩⟩,⟨⟨Z599,(R Z4544 u120 120),Z599,Z599⟩,⟨(R u12 Z1413 12),(R Z5350 u90 90),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2313,Z6518,Z2313,Z2313⟩,⟨Z3545,Z7189,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,Z7383,(R u65 Z33 65)⟩,⟨(R u1 Z830 1),(R Z4948 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1757,Z5549,Z1757,Z1757⟩,⟨(R u116 Z2694 116),Z6811,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z298,(R Z4138 u84 84),Z7548,Z298⟩,⟨Z1054,(R (R Z5094 u84 84) u91 91),Z1054,Z1054⟩,⟨Z1953,(R Z5780 u120 120),Z1953,Z1953⟩,⟨(R u121 Z2962 121),Z6928,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4314 u91 91),Z7755,(R u12 Z453 12)⟩,⟨Z1206,(R Z5211 u91 91),Z1206,Z1206⟩,⟨Z2171,Z6114,Z2171,Z2171⟩,⟨Z3380,Z7077,Z3380,Z3380⟩⟩,⟨⟨Z649,(R Z4595 u112 112),Z649,Z649⟩,⟨Z1487,(R (R Z5387 u90 90) u120 120),Z1487,Z1487⟩,⟨(R u126 Z2393 126),(R Z6642 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3591,Z7211,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7417,(R u65 Z65 65)⟩,⟨Z884,Z5010,Z884,Z884⟩,⟨(R u100 Z1845 100),(R Z5614 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2761,Z6844,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z325 71),(R Z4167 u84 84),Z7591,(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5119 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5805,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6967,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4360 u91 91) u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5280,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2212,Z6350,Z2212,Z2212⟩,⟨Z3446,Z7101,Z3446,Z3446⟩⟩,⟨⟨Z685,(R Z4654 u112 112),Z685,Z685⟩,⟨Z1582,(R Z5422 u91 91),Z1582,Z1582⟩,⟨(R u64 Z2464 64),Z6731,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3644,Z7242,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,Z7457,(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R (R Z5039 u112 112) u120 120),Z935,Z935⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5641,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2832,Z6885,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z341 7),Z4239,Z7633,(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),(R (R Z5154 u84 84) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,(R Z5845 u112 112),Z2030,Z2030⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7022,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z554 12),Z4431,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1394,(R (R Z5317 u90 90) u91 91),Z1394,Z1394⟩,⟨Z2245,Z6426,Z2245,Z2245⟩,⟨Z3503,Z7141,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z4700 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5462 u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z6754,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3694,Z7272,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,Z7316,(R u65 Z20 65)⟩,⟨Z787,(R Z4919 u84 84),Z787,Z787⟩,⟨(R Z1734 u36 36),(R (R (R Z5491 u91 91) u112 112) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2635 u52 52),Z6789,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z271,(R Z4095 u112 112),(R Z7509 u111 111),Z271⟩,⟨Z984,(R (R Z5077 u84 84) u90 90),Z984,Z984⟩,⟨Z1921,(R Z5758 u120 120),Z1921,Z1921⟩,⟨(R u57 Z2945 57),Z6909,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4287 u90 90) u112 112),Z7718,(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5188 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6010,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3339,Z7061,Z3339,Z3339⟩⟩,⟨⟨Z620,Z4556,Z620,Z620⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5370 u90 90) u120 120),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6546,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3551,Z7195,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,Z7398,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z4956 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1776,Z5561,Z1776,Z1776⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z6815 u111 111),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4149 u84 84),(R Z7558 u111 111),(R u7 Z309 7)⟩,⟨Z1070,(R (R Z5098 u84 84) u91 91),Z1070,Z1070⟩,⟨Z1965,Z5790,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6935,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z459,(R Z4330 u91 91),Z7770,Z459⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5215 u91 91) u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2186,Z6142,Z2186,Z2186⟩,⟨Z3386,Z7085,Z3386,Z3386⟩⟩,⟨⟨Z653,Z4604,Z653,Z653⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5397 u90 90) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2406,Z6698,Z2406,Z2406⟩,⟨Z3596,Z7220,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,Z7428,(R u65 Z69 65)⟩,⟨Z909,Z5016,Z909,Z909⟩,⟨(R u100 Z1849 100),Z5623,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2770 u125 125),Z6857,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4178 u84 84) u120 120),Z7596,(R u71 Z329 71)⟩,⟨Z1106,(R Z5138 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R (R Z5820 u112 112) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z3090 64),Z6978,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z532,Z4371,Z532,Z532⟩,⟨(R (R Z1314 u30 30) u58 58),Z5290,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2223,Z6370,Z2223,Z2223⟩,⟨Z3454,Z7112,Z3454,Z3454⟩⟩,⟨⟨Z693,(R (R Z4662 u112 112) u120 120),Z693,Z693⟩,⟨(R u127 Z1595 127),(R Z5429 u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2507,Z6735,Z2507,Z2507⟩,⟨Z3651,Z7249,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4051 u84 84),Z7474,(R Z164 u36 36)⟩,⟨Z942,(R Z5054 u120 120),Z942,Z942⟩,⟨(R u100 Z1866 100),Z5712,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2850 u63 63),Z6889,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4254 u90 90) u91 91),Z7646,(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R (R Z5162 u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u36 36),(R Z5854 u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7037,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4443 u112 112),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1398,(R (R Z5322 u90 90) u91 91),Z1398,Z1398⟩,⟨(R u12 Z2252 12),Z6446,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3512,Z7154,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R Z4712 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5468 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6759,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3710,(R Z7280 u111 111),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,Z7293,(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R Z4724 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1678 1),(R Z5476 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2596,Z6769,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4063 u91 91),Z7489,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5063 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1895,Z5730,Z1895,Z1895⟩,⟨(R u127 Z2865 127),Z6894,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4263 u90 90),Z7673,(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R (R Z5169 u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5869 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7043,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4460 u120 120),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u12 Z1404 12),(R (R Z5337 u90 90) u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u100 Z2270 100),(R Z6482 u111 111),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3522,Z7163,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,Z7343,(R u65 Z26 65)⟩,⟨(R (R Z809 u76 76) u112 112),(R (R Z4937 u90 90) u91 91),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u100 Z1749 100),(R Z5504 u91 91),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 Z2644 116),Z6796,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z291,(R Z4123 u84 84),Z7518,Z291⟩,⟨Z1023,(R (R Z5082 u84 84) u90 90),Z1023,Z1023⟩,⟨Z1928,(R Z5768 u112 112),Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z6918,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4296 u90 90),Z7742,(R u65 Z430 65)⟩,⟨Z1189,(R Z5199 u90 90),Z1189,Z1189⟩,⟨Z2131,Z6046,Z2131,Z2131⟩,⟨Z3357,Z7069,Z3357,Z3357⟩⟩,⟨⟨Z629,(R Z4564 u112 112),Z629,Z629⟩,⟨Z1458,(R Z5377 u90 90),Z1458,Z1458⟩,⟨(R (R Z2345 u111 111) u125 125),Z6578,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3569,Z7202,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,Z7405,(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R Z4963 u91 91) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u36 36),(R (R Z5569 u112 112) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6832,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4155 u84 84),Z7578,(R u7 Z317 7)⟩,⟨Z1076,(R Z5106 u84 84),Z1076,Z1076⟩,⟨Z1972,(R Z5797 u112 112),Z1972,Z1972⟩,⟨(R u57 Z3022 57),Z6941,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4340 u91 91),Z7804,(R (R Z489 u76 76) u90 90)⟩,⟨(R u57 Z1239 57),(R Z5240 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,Z6210,Z2193,Z2193⟩,⟨Z3428,Z7090,Z3428,Z3428⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4615,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1564,(R Z5403 u90 90),Z1564,Z1564⟩,⟨(R Z2426 u63 63),Z6718,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3613,Z7227,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,Z7440,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),(R Z5022 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5630,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u126 Z2815 126),Z6869,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,(R Z4192 u90 90),Z7612,Z334⟩,⟨Z1115,(R (R Z5145 u84 84) u120 120),Z1115,Z1115⟩,⟨(R u71 Z2007 71),(R Z5835 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u128 128),Z6993,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z547 12),Z4388,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨(R Z2237 u111 111),Z6398,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3472,Z7129,Z3472,Z3472⟩⟩,⟨⟨(R Z703 u94 94),(R Z4668 u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1623,(R Z5437 u91 91),Z1623,Z1623⟩,⟨(R u57 Z2522 57),Z6743,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3670,(R Z7254 u111 111),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,Z7300,(R u1 Z13 1)⟩,⟨Z758,(R Z4907 u84 84),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5482 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z6780,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4071,Z7494,(R u71 (R u65 Z232 65) 71)⟩,⟨Z972,(R Z5068 u84 84),Z972,Z972⟩,⟨Z1902,(R (R Z5735 u112 112) u120 120),Z1902,Z1902⟩,⟨(R Z2874 u120 120),(R Z6898 u111 111),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4275 u90 90),Z7691,(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5175 u84 84) u112 112) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z5974,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7048,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z567 12),Z4531,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1410 12),(R (R Z5345 u90 90) u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6506,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3531,Z7182,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R Z7359 u111 111),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R Z4944 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1753 100),Z5533,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 Z2649 116),Z6802,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z295,(R (R Z4131 u84 84) u91 91),Z7535,Z295⟩,⟨Z1047,(R (R Z5088 u84 84) u91 91),Z1047,Z1047⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5772 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6925,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4306 u90 90),Z7748,(R u12 Z443 12)⟩,⟨Z1200,(R (R Z5205 u90 90) u120 120),Z1200,Z1200⟩,⟨(R (R Z2159 u46 46) u58 58),Z6074,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3375,Z7074,Z3375,Z3375⟩⟩,⟨⟨Z644,Z4583,Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5383 u90 90) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6626,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3577,Z7207,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,Z7412,(R u65 Z62 65)⟩,⟨Z877,Z4989,Z877,Z877⟩,⟨(R u100 Z1796 100),(R Z5584 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2755,Z6841,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4163 u84 84) u112 112),Z7588,(R u71 Z321 71)⟩,⟨Z1088,(R Z5113 u84 84),Z1088,Z1088⟩,⟨Z1976,Z5802,Z1976,Z1976⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6955,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z493,(R Z4346 u91 91),(R Z7834 u111 111),Z493⟩,⟨(R u121 Z1280 121),(R Z5274 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,Z6306,Z2200,Z2200⟩,⟨Z3441,Z7097,Z3441,Z3441⟩⟩,⟨⟨Z680,Z4643,Z680,Z680⟩,⟨(R Z1578 u63 63),(R (R Z5412 u90 90) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2461,Z6723,Z2461,Z2461⟩,⟨Z3635,Z7238,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,Z7449,(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,(R Z5026 u120 120),Z924,Z924⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5635 u112 112) u120 120),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2825,Z6874,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R Z4227 u112 112),(R Z7620 u111 111),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),(R (R Z5150 u84 84) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5841 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7003,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4412 u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1365,(R Z5310 u120 120),Z1365,Z1365⟩,⟨(R Z2241 u111 111),Z6414,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3498,Z7133,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),Z4687,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R Z5458 u91 91),Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,Z7266,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z7308,(R u1 Z17 1)⟩,⟨Z774,(R Z4915 u84 84),Z774,Z774⟩,⟨Z1712,(R (R Z5488 u91 91) u112 112),Z1712,Z1712⟩,⟨Z2631,Z6785,Z2631,Z2631⟩⟩,⟨⟨Z268,Z4088,Z7503,Z268⟩,⟨Z978,(R (R (R Z5073 u84 84) u90 90) u91 91),Z978,Z978⟩,⟨Z1914,(R Z5754 u112 112),Z1914,Z1914⟩,⟨(R u64 Z2898 64),Z6905,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4283 u90 90),Z7699,(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R (R Z5180 u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z5998,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z7055,Z3326,Z3326⟩⟩,⟨⟨Z603,Z4547,Z603,Z603⟩,⟨(R u12 Z1414 12),(R Z5363 u90 90),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6530,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,Z7190,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,Z7384,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R Z4949 u90 90) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z5552 u112 112),Z1758,Z1758⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6812,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4139 u84 84),Z7552,(R u7 Z302 7)⟩,⟨Z1056,(R (R (R Z5095 u84 84) u91 91) u112 112),Z1056,Z1056⟩,⟨Z1957,(R Z5783 u120 120),Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z6931,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4316 u91 91),Z7759,(R u12 Z454 12)⟩,⟨Z1210,(R Z5212 u91 91),Z1210,Z1210⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨Z3382,Z7078,Z3382,Z3382⟩⟩,⟨⟨Z650,(R Z4596 u112 112),Z650,Z650⟩,⟨Z1490,(R Z5388 u90 90),Z1490,Z1490⟩,⟨(R u126 Z2394 126),Z6650,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3593,Z7216,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,Z7418,(R u65 Z66 65)⟩,⟨Z885,Z5012,Z885,Z885⟩,⟨(R u100 Z1846 100),Z5615,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2766 u125 125),(R Z6845 u111 111),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4170 u84 84),Z7592,(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5120 u84 84) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5807,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6968 u111 111),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4362 u91 91),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5283,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2213,Z6354,Z2213,Z2213⟩,⟨Z3447,Z7102,Z3447,Z3447⟩⟩,⟨⟨Z687,(R Z4655 u112 112),Z687,Z687⟩,⟨(R u127 Z1583 127),(R Z5423 u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u64 Z2471 64),Z6732,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3645,Z7243,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,(R Z3903 u84 84),Z7462,Z141⟩,⟨Z938,(R Z5040 u112 112),Z938,Z938⟩,⟨(R u100 Z1862 100),(R Z5647 u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2838,Z6886,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),(R Z4243 u120 120),Z7637,(R u7 Z342 7)⟩,⟨Z1129,(R Z5155 u84 84),Z1129,Z1129⟩,⟨Z2033,(R (R Z5847 u112 112) u120 120),Z2033,Z2033⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7023,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),Z4435,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1395,(R (R Z5318 u90 90) u91 91),Z1395,Z1395⟩,⟨(R u12 Z2246 12),Z6430,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3505,Z7146,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),Z4702,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5464 u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z6755,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3696,Z7274,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,Z7322,(R u65 Z21 65)⟩,⟨Z798,(R Z4921 u90 90),Z798,Z798⟩,⟨(R Z1735 u36 36),(R (R Z5492 u91 91) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2637 u52 52),(R Z6790 u111 111),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z287,(R Z4096 u112 112),Z7512,Z287⟩,⟨Z987,(R (R Z5078 u84 84) u90 90),Z987,Z987⟩,⟨Z1922,Z5759,Z1922,Z1922⟩,⟨(R u57 Z2946 57),Z6911,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4288 u90 90) u112 112),Z7719,(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5190 u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z6014,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,Z7062,Z3351,Z3351⟩⟩,⟨⟨Z621,Z4558,Z621,Z621⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5371 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2326,Z6550,Z2326,Z2326⟩,⟨Z3563,Z7196,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,Z7400,(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z4957 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,(R Z5563 u120 120),Z1777,Z1777⟩,⟨Z2719,Z6818,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z310 7),(R Z4150 u84 84),(R Z7561 u111 111),(R u7 Z310 7)⟩,⟨Z1072,(R (R (R Z5099 u84 84) u91 91) u120 120),Z1072,Z1072⟩,⟨Z1966,Z5791,Z1966,Z1966⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6936,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,(R Z4331 u91 91),Z7776,Z473⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5216 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2187,Z6150,Z2187,Z2187⟩,⟨Z3388,Z7086,Z3388,Z3388⟩⟩,⟨⟨Z654,Z4608,Z654,Z654⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5398 u90 90) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2408,Z6713,Z2408,Z2408⟩,⟨Z3608,Z7221,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,Z7436,(R u65 Z70 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5017,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5625 u112 112),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2771 u125 125),Z6858,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4179 u84 84) u120 120),Z7599,(R u71 Z330 71)⟩,⟨Z1108,(R Z5140 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R Z5821 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6979 u111 111),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4379,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1346,(R Z5292 u112 112),Z1346,Z1346⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,⟨Z3455,Z7114,Z3455,Z3455⟩⟩,⟨⟨Z696,(R (R Z4663 u112 112) u120 120),Z696,Z696⟩,⟨(R Z1600 u91 91),(R Z5433 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2509 57),Z6737,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,Z7250,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4052 u84 84),Z7475,(R (R Z188 u76 76) u84 84)⟩,⟨Z943,(R (R Z5057 u84 84) u90 90),Z943,Z943⟩,⟨Z1871,(R Z5714 u120 120),Z1871,Z1871⟩,⟨(R Z2851 u63 63),Z6890,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4256 u90 90) u91 91),Z7648,(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5163 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u36 36),Z5858,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7038,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z559 12),Z4450,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1399,(R (R (R Z5324 u90 90) u91 91) u120 120),Z1399,Z1399⟩,⟨Z2254,Z6450,Z2254,Z2254⟩,⟨Z3515,Z7158,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z725 7),Z4715,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z5470 u91 91) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6760,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3712,Z7282,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34307 ok34307)
