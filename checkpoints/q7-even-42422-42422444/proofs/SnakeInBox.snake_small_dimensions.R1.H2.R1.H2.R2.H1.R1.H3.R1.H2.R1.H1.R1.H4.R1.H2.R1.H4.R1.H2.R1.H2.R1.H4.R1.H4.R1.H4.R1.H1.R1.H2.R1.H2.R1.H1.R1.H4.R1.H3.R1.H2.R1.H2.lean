import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s42509 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 8191327228716233981974) (lf 90117)) (node (lf 10805813393) (lf 131950455947336) (lf 10805813393) (lf 10805813393)) (node (lf 4228341791) (lf 9371972904725949218860) (lf 4228341791) (lf 4228341791)) (node (lf 140202699612319) (lf 891820486613844036) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 221195) (lf 3391851) (lf 7231979448788838760480) (lf 221195)) (node (lf 2751782949) (lf 6641602571436743295004) (lf 2751782949) (lf 2751782949)) (node (lf 113263053914246) (lf 954863182198407222) (lf 113263053914246) (lf 113263053914246)) (node (lf 59930565173291) (lf 8781397851398063046664) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 14026940553) (lf 819747500218302504) (lf 7305703380186586021930) (lf 14026940553)) (node (lf 97318390243469) (lf 9371972895929856196636) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 8855491099955487916090) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 6051252709085342334988) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 50031738707987) (lf 1080962875676033076) (lf 8781650096957661364312) (lf 50031738707987)) (node (lf 3557187621) (lf 8265123222106065813544) (lf 3557187621) (lf 3557187621)) (node (lf 119311307530437) (lf 9371972930014716657754) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244301) (lf 7674566191972782178324) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3244363) (lf 8191102050933888303130) (lf 1335435)) (node (lf 12013854883) (lf 1008922871206674443) (lf 12013854883) (lf 12013854883)) (node (lf 1144019320927797406) (lf 7822257255745224917044) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401054597152) (lf 5682227753418909384712) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112710479093893) (lf 3359091) (lf 7305658340891777351716) (lf 112710479093893)) (node (lf 11879653541) (lf 8633886960198017777692) (lf 11879653541) (lf 11879653541)) (node (lf 12101460473106039095304) (lf 8412670160794827784246) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 130857655943338) (lf 8781505937789120135176) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12013723795) (lf 1026913083077722152) (lf 7969849220534656024624) (lf 12013723795)) (node (lf 11879702695) (lf 6715425583125804515368) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434573) (lf 1008926169741606984) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 8191102043237306908684) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 1008906381418037302) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638307680295) (lf 7527082324569524437036) (lf 34638307680295) (lf 34638307680295)) (node (lf 12617996333166321254422) (lf 882780302010253320) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 3195163) (lf 7674737328758622568468) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 7305766421785276301338) (lf 9463472261)) (node (lf 125905692565667) (lf 1026943869671735392) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 8412634130898297126964) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 7305586267904576503816) (lf 15772459235) (lf 15772459235))) (node (node (lf 1187979) (lf 3539325) (lf 7969885242734605287460) (lf 1187979)) (node (lf 129204227498147) (lf 8855274910680699322396) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314800843) (lf 8855491097756464660534) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574827) (lf 5682263784414951669772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295474325) (lf 94567060275244) (lf 8781532989073698357310) (lf 14295474325)) (node (lf 3288702993) (lf 8264961092519480180776) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573325) (lf 8412670172889455689804) (lf 123709085573325) (lf 123709085573325)) (node (lf 208915397509228) (lf 7969849200743446724620) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 720662262378037388) (lf 981886979388424203) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3691421737) (lf 8855256905078282829868) (lf 3691421737) (lf 3691421737)) (node (lf 12765696389844703002698) (lf 891794098334777364) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227941) (lf 8781370837496880168982) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3473761) (lf 7305649331493499338784) (lf 1237127)) (node (lf 8412526040113757855876) (lf 1144042957541720170) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 117111747289283) (lf 8634085131775761973300) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 6272631650169745866760) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957193) (lf 85766739034123) (lf 7305766428382346068006) (lf 1140957193)) (node (lf 59926403964965) (lf 8043735265026314502172) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 8043735281518988918842) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788145326) (lf 7305586270103599759372) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14563942551) (lf 98960878764039) (lf 8191291225207982391364) (lf 14563942551)) (node (lf 3691421747) (lf 1008898681950765096) (lf 3691421747) (lf 3691421747)) (node (lf 680003) (lf 8855419056655101018196) (lf 680003) (lf 680003)) (node (lf 3162371) (lf 7010438369321756573716) (lf 3162371) (lf 3162371))) (node (node (lf 14966595743) (lf 116557292929096) (lf 14966595743) (lf 14966595743)) (node (lf 12550824091) (lf 8633995055385167888428) (lf 12550824091) (lf 12550824091)) (node (lf 69825498701915) (lf 792727000757698602) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522861) (lf 8191147084731138834454) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 6272613645666841002010) (lf 286731)) (node (lf 1008894837821505680) (lf 139647037456456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 96114251522628260181950494) (lf 6863008549512073887796) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9371954918371161129118) (lf 909835984634986566) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1269899) (lf 3539307) (lf 8191210140623480274976) (lf 1269899)) (node (lf 2751782921) (lf 7822194192156302082076) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 1053942375476953142) (lf 44535120453701) (lf 44535120453701)) (node (lf 58830516477995) (lf 7231916385199915925512) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7674638256168252833928) (lf 837761893560287243) (lf 7674701312056231444522) (lf 7674638256168252833928)) (node (lf 1433647) (lf 6641602578033813061672) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 981896874993221704) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 7010483400919983849484) (lf 1007715) (lf 1007715))) (node (node (lf 120407194837147) (lf 1144013269854748683) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363716796102272647188) (lf 8412724196293774934056) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 118761551708308) (lf 8855464099248444571744) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211535) (lf 7969732111551181389844) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3457357) (lf 7453250302382673575962) (lf 1597603)) (node (lf 8338730055520019054755) (lf 1053958870097805396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228259873) (lf 8633913994989921583156) (lf 4228259873) (lf 4228259873)) (node (lf 123709622460577) (lf 6493884492663606050824) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7526974222789667537028) (lf 3506547) (lf 7969759141945038684196) (lf 7526974222789667537028)) (node (lf 1400875) (lf 819740898920677404) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 8265123229802647207990) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742821) (lf 8191237149027105013768) (lf 7315742821) (lf 7315742821))) (node (node (lf 7748434236364146507923) (lf 1053934681110429736) (lf 7674728336952530599984) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 7822230227550390878248) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1144034160575987784) (lf 53331750395977) (lf 53331750395977)) (node (lf 958517) (lf 7969759128750899150860) (lf 958517) (lf 958517))) (node (node (lf 1279039888305635348) (lf 1080963975187660854) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 100617327796375) (lf 8412526040109193527340) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 675616918174089228) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 5903651740395191353366) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 7674728324857902694426) (lf 10000375941)) (node (lf 125905692598437) (lf 1080987065200279648) (lf 125905692598437) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 8043735278220454035508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 6493947543058389352456) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695889) (lf 3441023) (lf 6494019617145101828134) (lf 1695889)) (node (lf 129205167055019) (lf 981870486714122268) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478226456714) (lf 954865381221662778) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110621361578709332567638062) (lf 6272559594774731063308) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117110136283269) (lf 954857684640038923) (lf 8781541996272953114686) (lf 117110136283269)) (node (lf 7583703057) (lf 9371765736944066543656) (lf 7583703057) (lf 7583703057)) (node (lf 123709085556881) (lf 8265123241897275113548) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884832075838) (lf 7674728317161321299980) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4228128799) (lf 1053944574500093963) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 765699905435287584) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227943) (lf 6494001593950499291158) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061023700435124228) (lf 3375461) (lf 7231871362397781671968) (lf 9740061023700435124228)) (node (lf 88858040197222780681601030) (lf 6641584557038233780252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 8855464075059188760628) (lf 117111747289221) (lf 117111747289221)) (node (lf 6644359207) (lf 7674584199774221926408) (lf 6644359207) (lf 6644359207))) (node (node (lf 2214731785) (lf 981870486713761803) (lf 8781505954281794551846) (lf 2214731785)) (node (lf 11068262641749675245580) (lf 8855392004271011168284) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114362968260804) (lf 8855392020763685584954) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856946225) (lf 6051225687487578062860) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14563844233) (lf 918833285130780683) (lf 8191264204709729747014) (lf 14563844233)) (node (lf 3959840787) (lf 1144006672785145896) (lf 3959840787) (lf 3959840787)) (node (lf 14698586323) (lf 8855446078252865290324) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 7010456383720266088468) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 119856096297032) (lf 12819095703) (lf 12819095703)) (node (lf 102816351084699) (lf 8265096202707324796972) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701855) (lf 891809491094913072) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424565) (lf 8191210135125922136086) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 7305631313796454940698) (lf 1138821)) (node (lf 2886000675) (lf 1026932874287022156) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866543) (lf 8043600170231632674868) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 972886379418288198) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 42334217805837) (lf 3309935) (lf 7674737335355692335136) (lf 42334217805837)) (node (lf 3288670217) (lf 9371720694350722990108) (lf 3288670217) (lf 3288670217)) (node (lf 44535120453641) (lf 8043699250522946633782) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 7969786148149640167432) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1812127763) (lf 918826692020633640) (lf 7674737340853250474026) (lf 1812127763)) (node (lf 7449485359) (lf 7527046293573482151976) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1080976068271767624) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7969714092754625363980) (lf 811059) (lf 811059))) (node (node (lf 120409073901723) (lf 100064618414134) (lf 120409073901723) (lf 120409073901723)) (node (lf 12148056213) (lf 8634103139577201721384) (lf 12148056213) (lf 12148056213)) (node (lf 6376071239) (lf 9372026976508780085344) (lf 6376071239) (lf 6376071239)) (node (lf 3326223) (lf 7674611227969055965204) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 8781415875692177211418) (lf 1409359877)) (node (lf 55528357437477) (lf 1144030862041055243) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 954862082686779444) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 5682263782215928414216) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 139275) (lf 3187075) (lf 8191147092427720228900) (lf 139275)) (node (lf 58827831894059) (lf 8264961085922410414108) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233316286277107722) (lf 9371927874227233570870) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584194637) (lf 7969885227341442498568) (lf 7584194637) (lf 7584194637))) (node (node (lf 46731190509573) (lf 1080956278874701864) (lf 8191246178216592326704) (lf 46731190509573)) (node (lf 16040583343) (lf 8633886966795087544360) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 1144037459110920264) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023641) (lf 7674638245168773726220) (lf 2023641) (lf 2023641))) (node (node (lf 88521223397525) (lf 1144014370239397942) (lf 88521223397525) (lf 88521223397525)) (node (lf 135801968320663) (lf 6863008545114027376684) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 855760903269236748) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490077) (lf 8191048005539336503318) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 8191246166121964421146) (lf 13221666949)) (node (lf 125906229502117) (lf 1080989262411497483) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 8855392017465150701620) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162274341) (lf 6051252706886319079432) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1302663) (lf 9060286475) (lf 7231916401692590342182) (lf 1302663)) (node (lf 8633913991695816810634) (lf 1080949679992668188) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921925) (lf 1053944574500208698) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735759) (lf 7305577262904345001996) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10256632915856606773254) (lf 1080958477897957420) (lf 8191327250706466537534) (lf 10256632915856606773254)) (node (lf 132503030800529) (lf 8264979106917989695528) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008921229322190992) (lf 8634103159368411021388) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140204310388927) (lf 8191246158425383026700) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375596059) (lf 1080966174479351866) (lf 6375596059) (lf 6375596059)) (node (lf 11585104751532957909034) (lf 981879282807144492) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410684874907) (lf 792723702625468452) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 7969741119849947774998) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205152083120300038) (lf 3506533) (lf 7010528447911373914144) (lf 9740205152083120300038)) (node (lf 100617059360931) (lf 7527028272577902870556) (lf 100617059360931) (lf 100617059360931)) (node (lf 954875284410613892) (lf 9372026952319524274228) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 196819158614054) (lf 6494001586253917896712) (lf 196819158614054) (lf 196819158614054))) (node (node (lf 5436088337) (lf 1053928081825431563) (lf 7674737338654227218470) (lf 5436088337)) (node (lf 11068532859376786243596) (lf 8634058096983858167836) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114362968211596) (lf 8855419042361449857082) (lf 114362968211596) (lf 114362968211596)) (node (lf 1657386792662171696) (lf 7010456379322219577356) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118757994446996) (lf 981883683873701940) (lf 8781587036667273412678) (lf 118757994446996)) (node (lf 12148170899) (lf 8633995053186144632872) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 9371972926716181774420) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 7969687075554907602964) (lf 3178761) (lf 3178761))) (node (node (lf 2214846493) (lf 123154631229512) (lf 2214846493) (lf 2214846493)) (node (lf 1532061) (lf 9371900847131911159852) (lf 1532061) (lf 1532061)) (node (lf 8523603999) (lf 972874284387729456) (lf 8523603999) (lf 8523603999)) (node (lf 3178809) (lf 8191237156723686408214) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 6272640667264605274138) (lf 1204359)) (node (lf 11476967587) (lf 981901276059746388) (lf 11476967587) (lf 11476967587)) (node (lf 860289795624386718) (lf 8855256909476329340980) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457315920) (lf 999913474740699216) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95117487743109) (lf 3457393) (lf 8191327234213792120864) (lf 95117487743109)) (node (lf 97318121824393) (lf 7822230220953321111580) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166948361) (lf 8855355989767643299894) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 7305766411889671651336) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403094675) (lf 981877086803935272) (lf 7231979457584931782704) (lf 10403094675)) (node (lf 4228243495) (lf 8412490009113151242280) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1026937269984591944) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 6272640659568023879692) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539944263818) (lf 954863185889493046) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3691405335) (lf 9371999924124690235432) (lf 3691405335) (lf 3691405335)) (node (lf 6376022039) (lf 9372026982006338224234) (lf 6376022039) (lf 6376022039)) (node (lf 3162391) (lf 8781442893991406600212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 7453277323980437848090) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 1080983766665396314) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 1053941275965325364) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 6124994647185017716744) (lf 7181475939) (lf 7181475939))) (node (node (lf 647179) (lf 3416479) (lf 8781505953182282924068) (lf 647179)) (node (lf 90068884532266470469812234) (lf 9371765730346996776988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206509478091) (lf 9371954895824997842998) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315497005) (lf 8191291192222633558024) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147925139) (lf 810742494416699403) (lf 8781650074967428808752) (lf 12147925139)) (node (lf 3288719401) (lf 819747495990444072) (lf 3288719401) (lf 3288719401)) (node (lf 101553310987325458780586000) (lf 1080992560946430024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007707) (lf 7231979437793722482700) (lf 1007707) (lf 1007707))) (node (node (lf 10537361549) (lf 102263910105146) (lf 10537361549) (lf 10537361549)) (node (lf 1107986125593821334) (lf 8043600165833586163756) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843417) (lf 972854493581082636) (lf 1843417) (lf 1843417)) (node (lf 3211553) (lf 7231844335302459260950) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3342687) (lf 8781623041275036631066) (lf 188423)) (node (lf 8412526040113757855906) (lf 1144039659006836836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042086981) (lf 8634058110177997701172) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 7231844327605877866504) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695903) (lf 810733698323546123) (lf 7969786164642314584102) (lf 1695903)) (node (lf 26941055131685) (lf 8412634117704157593628) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 8043699252721969889338) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1144046262788374734) (lf 8191020978444014092300) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10805764245) (lf 819754091852234763) (lf 7969885260326791331908) (lf 10805764245)) (node (lf 1080961229026328720) (lf 9371783751342576058408) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 9371999943915899535436) (lf 1728595) (lf 1728595)) (node (lf 140204243271870) (lf 8191327223218675843084) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 86441664369572614550798358) (lf 112159246352456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325107) (lf 1080958476085690412) (lf 12819325107) (lf 12819325107)) (node (lf 120410617757850) (lf 855775196517744678) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391789) (lf 7231916392896497319958) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11342585993) (lf 3424615) (lf 7305703374689027883040) (lf 11342585993)) (node (lf 819750800968704134) (lf 8412471988117571960860) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1026937276964839556) (lf 8264979114614571089974) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876137) (lf 7453232278088559411208) (lf 1876137) (lf 1876137))) (node (node (lf 11879456909) (lf 774711504212951080) (lf 7969930279830390702118) (lf 11879456909)) (node (lf 11611234469) (lf 8855446047466539712540) (lf 11611234469) (lf 11611234469)) (node (lf 6376005711) (lf 9371954898024021098554) (lf 6376005711) (lf 6376005711)) (node (lf 16175194321) (lf 7674539165976971395084) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269787) (lf 1026919677798285323) (lf 8191327257303536304202) (lf 1269787)) (node (lf 12550824099) (lf 8412670153098246389800) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623812) (lf 8412724223781565628506) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293449) (lf 6493974571253223391252) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884652048) (lf 125353654517832) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 102266662387868) (lf 8634085127377715462188) (lf 102266662387868) (lf 102266662387868)) (node (lf 123710025195679) (lf 936853183950094398) (lf 123710025195679) (lf 123710025195679)) (node (lf 3359035) (lf 8781541974282720559126) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 8781650060673777647638) (lf 155653)) (node (lf 15100813469) (lf 131948912115723) (lf 15100813469) (lf 15100813469)) (node (lf 8523341883) (lf 8855491092258906521644) (lf 8523341883) (lf 8523341883)) (node (lf 1144037465621479630) (lf 936856482484977732) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 352267) (lf 3441003) (lf 7305766425083811184672) (lf 352267)) (node (lf 22542605918217) (lf 6715389547731715719196) (lf 22542605918217) (lf 22542605918217)) (node (lf 13356253318) (lf 981884780365283382) (lf 13356253318) (lf 13356253318)) (node (lf 59930564976683) (lf 6494019600652427411464) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 11879587985) (lf 819747494782369803) (lf 7969786166841337839658) (lf 11879587985)) (node (lf 11879686285) (lf 8855491083462813499420) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 9371999934020294885434) (lf 6375989319) (lf 6375989319)) (node (lf 958563) (lf 6125039685380314759180) (lf 958563) (lf 958563))) (node (node (lf 85231410240267290920763402) (lf 1080962874132037643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557187605) (lf 8412697174696010661928) (lf 3557187605) (lf 3557187605)) (node (lf 117112149942421) (lf 9371999951612480929882) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260685) (lf 7969714097152671875092) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3342667) (lf 6494019610548032061466) (lf 1597579)) (node (lf 15235080355) (lf 1008922874092453972) (lf 15235080355) (lf 15235080355)) (node (lf 9371806279240076607646) (lf 8043618184630142189620) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025179345) (lf 5903588682303826657288) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552835717) (lf 3391859) (lf 7674593222366639472676) (lf 112711552835717)) (node (lf 11342749833) (lf 8855247889082935050268) (lf 11342749833) (lf 11342749833)) (node (lf 12101460473106039078920) (lf 8634031089679745056822) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 129207784521898) (lf 7305793433487435923464) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14161207443) (lf 1026913080728420363) (lf 8191210149419573297200) (lf 14161207443)) (node (lf 12819243183) (lf 6862999535715749363752) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 1026940568519524424) (lf 53331750412361) (lf 53331750412361)) (node (lf 135255098540210) (lf 7010528436916257636364) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888236557) (lf 1026920779659116598) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638307581975) (lf 7822230229749414133804) (lf 34638307581975) (lf 34638307581975)) (node (lf 1540282755513466902) (lf 891787501265010696) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3244315) (lf 7969885233938512265236) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 7453340374375221149722) (lf 10000343173)) (node (lf 125906229436579) (lf 1053965465221333003) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235342531) (lf 8633995059783214399540) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7674521149379438624776) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 3359103) (lf 8191246171619522560036) (lf 1187975)) (node (lf 129205167038635) (lf 9371783744745506291740) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314768067) (lf 9371999931821271629878) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523751535) (lf 5903624713299868942348) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147925125) (lf 94562832187403) (lf 7674737351848366751806) (lf 12147925125)) (node (lf 7583703085) (lf 8412535045109425029160) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595533) (lf 8634031101774372962380) (lf 132505178595533) (lf 132505178595533)) (node (lf 2089087) (lf 8191210129628363997196) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1008908580172857402) (lf 1302559) (lf 1302559)) (node (lf 450601) (lf 9371765739143089799212) (lf 450601) (lf 450601)) (node (lf 12765696389844703002650) (lf 855766400424722454) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3309861) (lf 6125057705276382412822) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3490145) (lf 7674584212968361459744) (lf 1368199)) (node (lf 1368103) (lf 1144046255808168048) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 8855446060660679245876) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909249589412) (lf 6493992579054663139336) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214731789) (lf 85771235688476) (lf 7674701309857208188966) (lf 2214731789)) (node (lf 26941055082509) (lf 8265096193911231774748) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8265096210403906191418) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696787118) (lf 7674521151578461880332) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14563860617) (lf 98965106786356) (lf 8191327254005001420868) (lf 14563860617)) (node (lf 3959857203) (lf 1026913080728682536) (lf 3959857203) (lf 3959857203)) (node (lf 679955) (lf 9371927890719907987540) (lf 679955) (lf 679955)) (node (lf 3187075) (lf 6051225691885624573972) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 116553870278667) (lf 10671579287) (lf 10671579287)) (node (lf 12550758555) (lf 8855355984270085161004) (lf 12550758555) (lf 12550758555)) (node (lf 6510338127) (lf 855777395541000234) (lf 6510338127) (lf 6510338127)) (node (lf 3211569) (lf 7305766419586253045782) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 6493974574551758274586) (lf 286739)) (node (lf 1335331) (lf 139646433034251) (lf 1335331) (lf 1335331)) (node (lf 105015911309487) (lf 819754093060210740) (lf 105015911309487) (lf 105015911309487)) (node (lf 1144037465621381278) (lf 936857581996605510) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 1400971) (lf 3178861) (lf 8781505950983259668512) (lf 1400971)) (node (lf 3288670245) (lf 8412490002516081475612) (lf 3288670245) (lf 3288670245)) (node (lf 48933166964805) (lf 1080963973643829302) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 7305703361494888349704) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1204243) (lf 837761898996252712) (lf 7969849217236121141290) (lf 1204243)) (node (lf 3288719403) (lf 6715389554328785485864) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 1008918473160097864) (lf 14027448519) (lf 14027448519)) (node (lf 1007699) (lf 7231844329804901122060) (lf 1007699) (lf 1007699))) (node (node (lf 120407060603027) (lf 1144013270727770164) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170917) (lf 8634085125178692206632) (lf 12148170917) (lf 12148170917)) (node (lf 117112082825364) (lf 9371972933313251541088) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244303) (lf 8191093040436098662420) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7674611231267590848538) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1053958868151468043) (lf 1351717) (lf 1351717)) (node (lf 401441) (lf 8855274923874838855732) (lf 401441) (lf 401441)) (node (lf 123709958062288) (lf 7305541231908302716936) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7527046280383705464964) (lf 3539315) (lf 7305703376888051138596) (lf 7527046280383705464964)) (node (lf 32438747504683) (lf 7527091322972686172188) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 8412697182392592056374) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742797) (lf 8781532959386884407304) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220629) (lf 1080956277062172679) (lf 7969876242132420296752) (lf 1220629)) (node (lf 16040452267) (lf 8043591156435308150824) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 1026943867054456904) (lf 62127843418185) (lf 62127843418185)) (node (lf 2089207) (lf 8191120057635816423436) (lf 2089207) (lf 2089207))) (node (node (lf 1279039888305635340) (lf 1080963973643681803) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015642742935) (lf 8633886968994110799916) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 693631316683603980) (lf 6510288981) (lf 6510288981)) (node (lf 3391773) (lf 6493947550754970746902) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 8191237158922709663770) (lf 11074117765)) (node (lf 99517145063557) (lf 1144037459715145824) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 1053967672365564066) (lf 7305604282303086018568) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 1302667) (lf 3473791) (lf 7010528451209908797478) (lf 1302667)) (node (lf 129205167022243) (lf 1008892084880998428) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058123378647646346) (lf 981886979388538938) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203907735787) (lf 6493920523659648335884) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957683957892) (lf 981879282806915083) (lf 7969930293024530235454) (lf 7822230220957683957892)) (node (lf 91882494582086001678942224) (lf 837761894499958824) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178579089) (lf 8412724216084984234060) (lf 132505178579089) (lf 132505178579089)) (node (lf 1720444884831944766) (lf 8781532961585907662860) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 6375612447) (lf 1053944576715079738) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115755) (lf 9371783753541599313964) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066955) (lf 792721503199559712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 7010510428015306260502) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3391845) (lf 7305658338692754096160) (lf 9740205138888510980100)) (node (lf 96218610196643) (lf 6715371533333206204444) (lf 96218610196643) (lf 96218610196643)) (node (lf 125907840311429) (lf 9371972909123995729972) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449665575) (lf 7969732104954111623176) (lf 7449665575) (lf 7449665575))) (node (node (lf 3288473609) (lf 1008892084880637963) (lf 7305793449980110340134) (lf 3288473609)) (node (lf 11068532859376786292772) (lf 9371900838335818137628) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 936861435992506508) (lf 9371900854828492554298) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856716849) (lf 6125012663782550487052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14563942537) (lf 954862086109429812) (lf 8781560015069509140550) (lf 14563942537)) (node (lf 12282405043) (lf 7822338313941447966760) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 9371954912317672259668) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 7231817312605183361044) (lf 3260675) (lf 3260675))) (node (node (lf 14966579351) (lf 123151745351687) (lf 14966579351) (lf 14966579351)) (node (lf 855786745484361882) (lf 8412670155297269645356) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8523604059) (lf 891809491497566256) (lf 8523604059) (lf 8523604059)) (node (lf 3473717) (lf 8781505945485701529622) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7453205266386399789082) (lf 1204357)) (node (lf 3422871587) (lf 1026932874555457612) (lf 3422871587) (lf 3422871587)) (node (lf 140200551866527) (lf 8264961099116549947444) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690018337) (lf 972891876573773904) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 80999653353768227677749252) (lf 3375473) (lf 7969885240535582031904) (lf 80999653353768227677749252)) (node (lf 97318121824421) (lf 6715425576528734748700) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964745) (lf 8265060179407863906358) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176132714901618730) (lf 8191147077034557440008) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 5570256915) (lf 954855489039663144) (lf 7969885246033140170794) (lf 5570256915)) (node (lf 3154468903) (lf 7822194198753371848744) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1144026463994478664) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 8781370831999322030092) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 100064886849590) (lf 120409073868947) (lf 120409073868947)) (node (lf 99517749035156) (lf 8855464068462118993960) (lf 99517749035156) (lf 99517749035156)) (node (lf 6376071191) (lf 8855491123045232099428) (lf 6376071191) (lf 6376071191)) (node (lf 3522835) (lf 8781415872393642328084) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483101701) (lf 3342673) (lf 7010555466210603302938) (lf 2483101701)) (node (lf 55528894308389) (lf 1008926169741606923) (lf 55528894308389) (lf 55528894308389)) (node (lf 5033730115) (lf 981883680853655604) (lf 5033730115) (lf 5033730115)) (node (lf 123709555343520) (lf 5903624711100845686792) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 385041) (lf 3219847) (lf 7231979450987862016036) (lf 385041)) (node (lf 58827831861283) (lf 8412535038512355262492) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 8412724203990356328502) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194605) (lf 8191246156226359771144) (lf 7584194605) (lf 7584194605))) (node (node (lf 46732801187861) (lf 1144006673389568040) (lf 7969930285327948841008) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 8855247895680004816936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 1053967664244621384) (lf 53331750363153) (lf 53331750363153)) (node (lf 2015448) (lf 7969786150348663422988) (lf 2015448) (lf 2015448))) (node (node (lf 88521223397517) (lf 102259413696519) (lf 88521223397517) (lf 88521223397517)) (node (lf 855784546461073558) (lf 819749695013699628) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272277) (lf 882782501033508876) (lf 15101272277) (lf 15101272277)) (node (lf 3522845) (lf 6051252714582900473878) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 7969903251635556663322) (lf 13221798021)) (node (lf 125905692565637) (lf 1080989264223535204) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 9371900851529957670964) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426180) (lf 6125039683181291503624) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1433735) (lf 756690508365234204) (lf 7305703377987562766374) (lf 1433735)) (node (lf 8633913990596238000266) (lf 1144000075715379228) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 1080966172667084858) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735727) (lf 7453151215494289850380) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282159251) (lf 1144008872412823596) (lf 8781623061066245931070) (lf 12282159251)) (node (lf 797232803100295312) (lf 8412553059507934543912) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1080978823360118928) (lf 8855464088253328293964) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140204310257855) (lf 8781541968785162420236) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228112407) (lf 1144016568994218042) (lf 4228112407) (lf 4228112407)) (node (lf 11585104751532957909018) (lf 1008900880974020652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122060489244874) (lf 882795695173042212) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244331) (lf 8191102048734865047574) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9731907717) (lf 3539301) (lf 7305676353091263610912) (lf 9731907717)) (node (lf 6715398561535624495238) (lf 7822176177757792567324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026932878448541828) (lf 837769591081353270) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 196819963920422) (lf 7010510420318724866056) (lf 196819963920422) (lf 196819963920422))) (node (node (lf 5436219409) (lf 1053928084040663068) (lf 7969885243834116915238) (lf 5436219409)) (node (lf 97318390292645) (lf 8855419025868775440412) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 9371927876426256826426) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 7231817308207136849932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118757323341960) (lf 981883680853491723) (lf 8191327255104513048646) (lf 118757323341960)) (node (lf 12550856883) (lf 8855355982071061905448) (lf 12550856883) (lf 12550856883)) (node (lf 981901281160872082) (lf 8855491114249139077204) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211529) (lf 6051252713483388846100) (lf 3211529) (lf 3211529))) (node (node (lf 6509830175) (lf 125351037042695) (lf 6509830175) (lf 6509830175)) (node (lf 1482925) (lf 8412697176895033917484) (lf 1482925) (lf 1482925)) (node (lf 105785658228184424664121374) (lf 1071953476190060592) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211577) (lf 7674737329858134196246) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 6494001596149522546714) (lf 1335431)) (node (lf 12013838499) (lf 981901273039798283) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196298414) (lf 9371765743541136310324) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1585320401457315872) (lf 1071971068376105040) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112709673787525) (lf 3482023) (lf 8781650066171335786528) (lf 112709673787525)) (node (lf 11879653543) (lf 8043591149838238384156) (lf 11879653543) (lf 11879653543)) (node (lf 48933703852041) (lf 9371864823832450269238) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 7674701293364533772296) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013707411) (lf 1008898684568207400) (lf 7305766433879904206896) (lf 12013707411)) (node (lf 7449468967) (lf 8633850937998068514856) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1053958868151468104) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 6494001588452941152268) (lf 2023603) (lf 2023603))) (node (node (lf 8043618171440365453450) (lf 981884780365135883) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228309031) (lf 9372026945722454507560) (lf 4228309031) (lf 4228309031)) (node (lf 5570617367) (lf 738665113934135304) (lf 5570617367) (lf 5570617367)) (node (lf 3227927) (lf 7969849205141493235732) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 7674638252865355120666) (lf 4630618117)) (node (lf 95119098552483) (lf 1144034160575987723) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161584323) (lf 1080962874132201524) (lf 14161584323) (lf 14161584323)) (node (lf 876643) (lf 6493929528659879837704) (lf 876643) (lf 876643))) (node (node (lf 647199) (lf 3441021) (lf 7305793448880598712356) (lf 647199)) (node (lf 90068884532267569981440010) (lf 837755297430192156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410282221763) (lf 8634103147273783115830) (lf 120410282221763) (lf 120410282221763)) (node (lf 110016382146554406048989228) (lf 8781587002582412951560) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408787) (lf 819749693805658123) (lf 7305793463174249873470) (lf 14295408787)) (node (lf 7583703087) (lf 7527091329569755938856) (lf 7583703087) (lf 7583703087)) (node (lf 101553901283135817486237712) (lf 1144042956669141064) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007675) (lf 7305766414088694906892) (lf 1007675) (lf 1007675))) (node (node (lf 88521223348365) (lf 918836583665713163) (lf 88521223348365) (lf 88521223348365)) (node (lf 1107989974220062870) (lf 8264961094718503436332) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 1071933684980760588) (lf 1794139) (lf 1794139)) (node (lf 3326241) (lf 7305631311597431685142) (lf 3326241) (lf 3326241)))) (node (node (node (lf 319495) (lf 3375457) (lf 8781650062872800903194) (lf 319495)) (node (lf 8412490009117514285188) (lf 1080992560946429963) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042021381) (lf 8855419039062914973748) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134604257418382180388) (lf 7305631303900850290696) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1695919) (lf 810733704162213916) (lf 8191147093527231856678) (lf 1695919)) (node (lf 26941055131661) (lf 8633995046589074866204) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386380) (lf 8412634134196832010298) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1144046262788374702) (lf 8781316788803793485836) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10134659209) (lf 819754097556504628) (lf 8191246189211708604484) (lf 10134659209)) (node (lf 1080961229026295952) (lf 918826688061177896) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 696403) (lf 9372026965513663807564) (lf 696403) (lf 696403)) (node (lf 140204243140798) (lf 8781623033578455236620) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805829787) (lf 112155286896651) (lf 10805829787) (lf 10805829787)) (node (lf 12819325099) (lf 1144008871808401452) (lf 12819325099) (lf 12819325099)) (node (lf 999919527894007962) (lf 855775196920397862) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440941) (lf 7305703369191469744150) (lf 3440941) (lf 3440941)))) (node (node (node (lf 756683911430455428) (lf 3457383) (lf 7674638256163890004000) (lf 756683911430455428)) (node (lf 819750800901554310) (lf 8633832917002489233436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 8412553067204515938358) (lf 1630279) (lf 1630279)) (node (lf 1974441) (lf 7674593206973476683784) (lf 1974441) (lf 1974441))) (node (node (lf 14026940557) (lf 810740300963545128) (lf 8191291208715307974694) (lf 14026940557)) (node (lf 95119232770189) (lf 9371954881531346681884) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8634103149472806371386) (lf 7449747535) (lf 7449747535)) (node (lf 16175194289) (lf 7969687071156861091852) (lf 16175194289) (lf 16175194289))) (node (node (lf 32437673631771) (lf 1026919680415924276) (lf 8191327260602071187536) (lf 32437673631771)) (node (lf 12550824083) (lf 8634031081983163662376) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 8855446081551400173658) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326217) (lf 7010483405318030360596) (lf 3326217) (lf 3326217))) (node (node (lf 10805829789) (lf 128651921014856) (lf 10805829789) (lf 10805829789)) (node (lf 1564735) (lf 8855446056262632734764) (lf 1564735) (lf 1564735)) (node (lf 140202833862863) (lf 972881980969123902) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391803) (lf 7969903249436533407766) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 6051252716781923729434) (lf 286725)) (node (lf 123705863938193) (lf 131950724382792) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523341879) (lf 9371999926323713490988) (lf 8523341879) (lf 8523341879)) (node (lf 1008928926708908190) (lf 936856482887630916) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 614411) (lf 3457387) (lf 7674701306558673305632) (lf 614411)) (node (lf 3288670247) (lf 774704902646890524) (lf 3288670247) (lf 3288670247)) (node (lf 13826056326) (lf 1008906378532159542) (lf 13826056326) (lf 13826056326)) (node (lf 61030076801067) (lf 7674611221371986198536) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14027071633) (lf 819747500486737960) (lf 8781442906086034505770) (lf 14027071633)) (node (lf 11611185293) (lf 9371999917527620468764) (lf 11611185293) (lf 11611185293)) (node (lf 7449731143) (lf 9372026955618059157562) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 6272613637970259607564) (lf 958547) (lf 958547))) (node (node (lf 85232590831888008332066826) (lf 1080962875944468532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 29140480991253) (lf 8855419032465845207080) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 9372026973210245202010) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 7231862348601457147924) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3391821) (lf 7010528444612839030810) (lf 1335443)) (node (lf 12013887651) (lf 1026937272333533268) (lf 12013887651) (lf 12013887651)) (node (lf 516145) (lf 8264979113515059462196) (lf 516145) (lf 516145)) (node (lf 123710025179297) (lf 6051162634893771505672) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552966797) (lf 3424627) (lf 7969741127546529169444) (lf 112711552966797)) (node (lf 11879653513) (lf 9371756723147742019612) (lf 11879653513) (lf 11879653513)) (node (lf 1663051) (lf 8855392018564662329398) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 7674728314962298044424) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013756563) (lf 1026913083346157608) (lf 8781505959779352690736) (lf 12013756563)) (node (lf 16040468655) (lf 810740296735686696) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 1053962166686400584) (lf 62127843434569) (lf 62127843434569)) (node (lf 958565) (lf 7305676342096147333132) (lf 958565) (lf 958565))) (node (node (lf 15944730714125) (lf 1026920777309929483) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841255) (lf 8043591158634331406380) (lf 105015642841255) (lf 105015642841255)) (node (lf 1540279456575832086) (lf 666609718516678668) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3277083) (lf 7674755343157132083220) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 7969849208440028119066) (lf 11074084997)) (node (lf 99517413531813) (lf 1080987064931844192) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 8855355988668131672116) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 8191029983444245594120) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 3383707) (lf 7969930278730879074340) (lf 1302673)) (node (lf 102816082649251) (lf 918820090991411228) (lf 102816082649251) (lf 102816082649251)) (node (lf 8043708269824413548682) (lf 9372026953419035902006) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 6051198665889813790732) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295408773) (lf 94567328710700) (lf 7969885257028256448574) (lf 14295408773)) (node (lf 3288670225) (lf 8633895973994342301736) (lf 3288670225) (lf 3288670225)) (node (lf 132506252353743) (lf 8855392030659290234956) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438225983) (lf 8781505939988143390732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846491) (lf 1026922976333217803) (lf 2214846491) (lf 2214846491)) (node (lf 434217) (lf 837764093523214380) (lf 434217) (lf 434217)) (node (lf 12765696389844702937114) (lf 855766400827375638) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162407) (lf 6493992586751244533782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3514795) (lf 6494001599448057430048) (lf 1630343)) (node (lf 3691323431) (lf 1144046255204073483) (lf 3691323431) (lf 3691323431)) (node (lf 125908377182403) (lf 9371954894725486215220) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449894983) (lf 7231862342004387381256) (lf 7449894983) (lf 7449894983))) (node (node (lf 3288473613) (lf 918820090991050763) (lf 7969849215037097885734) (lf 3288473613)) (node (lf 59926672416805) (lf 8412670146501176623132) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 8412670162993851039802) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 8781325796003048243212) (lf 1974385) (lf 1974385))) (node (node (lf 10805747849) (lf 98960878764043) (lf 8781623064364780814404) (lf 10805747849)) (node (lf 3959873587) (lf 1053934678895558696) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 8412724220483030745172) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 6125012668180596998164) (lf 3195139) (lf 3195139))) (node (node (lf 12819095707) (lf 116557561364552) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 9371864818334892130348) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523620447) (lf 882798993707925546) (lf 8523620447) (lf 8523620447)) (node (lf 3309873) (lf 7674701301061115166742) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 7010483408616565243930) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 139647305891912) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309471) (lf 7527091336166825705524) (lf 105015911309471) (lf 105015911309471)) (node (lf 1144036915530023070) (lf 936857582399258694) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1663115) (lf 3162479) (lf 7305793446681575456800) (lf 1663115)) (node (lf 26940786647049) (lf 8633850931400998748188) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 1144014369366540342) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609002) (lf 7453277314084833198088) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1543675923) (lf 92368037019688) (lf 8781505956480817807402) (lf 1543675923)) (node (lf 3288719399) (lf 6862963506918730334248) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1026932871938015304) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 7305631306099873546252) (lf 1007667) (lf 1007667))) (node (node (lf 120409073885339) (lf 837769590141796363) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148170901) (lf 8855446054063609479208) (lf 12148170901) (lf 12148170901)) (node (lf 118761551593620) (lf 8855491120846208843872) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260687) (lf 7010510426915794632724) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3178833) (lf 7969759136447480545306) (lf 1089541)) (node (lf 55528894275619) (lf 1080980467862077524) (lf 55528894275619) (lf 55528894275619)) (node (lf 175926021586976) (lf 9371783757939645825076) (lf 175926021586976) (lf 175926021586976)) (node (lf 123709958062240) (lf 7674476113383164837896) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7674638258362913259556) (lf 7527046286980976582794)) (node (lf 32438613270563) (lf 7822239228152575868956) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291179273090748661770) (lf 8634058111277509328950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742765) (lf 7453376393276635529224) (lf 7315742765) (lf 7315742765))) (node (node (lf 46731190509587) (lf 1080956278606266408) (lf 7674737344151785357360) (lf 46731190509587)) (node (lf 12819226791) (lf 8264952085320225423400) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 1053965465221333064) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023607) (lf 7231916387398939181068) (lf 2023607) (lf 2023607))) (node (node (lf 1279038238836817932) (lf 1144014369970962486) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 135802505322663) (lf 8855247897879028072492) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 738667312957390860) (lf 5973385289) (lf 5973385289)) (node (lf 3440925) (lf 7010456384819777716246) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 7674737332057157451802) (lf 13221601413)) (node (lf 125906229469349) (lf 1144037459110920203) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530236715075) (lf 8412670159695316156468) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876069) (lf 7674539163777948139528) (lf 1876069) (lf 1876069))) (node (node (lf 1433739) (lf 3506559) (lf 7674611237864660615206) (lf 1433739)) (node (lf 6862972516324592599178) (lf 1026906483658915868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058124478159274122) (lf 1008908577555415098) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090831) (lf 7010429357724455305228) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 1008900880973791243) (lf 8191291221909447508030) (lf 1237015)) (node (lf 132503030849709) (lf 7527109343968265453608) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 8855446073854818779212) (lf 132506252353681) (lf 132506252353681)) (node (lf 14093884496544365527102) (lf 7674737324360576057356) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080595991) (lf 1080966174210916410) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 918828887084433452) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 792721503602212896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 7305658333195195957270) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605864921497911300) (lf 3424613) (lf 7674593220167616217120) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 6862945485923151052828) (lf 100616656707747) (lf 100616656707747)) (node (lf 125908377182341) (lf 8855491096656953032756) (lf 125908377182341) (lf 125908377182341)) (node (lf 196819964149830) (lf 8191093033839028895752) (lf 196819964149830) (lf 196819964149830))) (node (node (lf 5435957257) (lf 1026906483658555403) (lf 7674728331454972461094) (lf 5435957257)) (node (lf 11068532859376786292748) (lf 8265123215508996046876) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114362968260748) (lf 8412697184591615311930) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129722499121) (lf 6272586616372495335436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87970997764232) (lf 954862082686615563) (lf 7969930297422576746566) (lf 87970997764232)) (node (lf 12550840499) (lf 8265060171711282511912) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 8634103163766457532500) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 7305604288900155785236) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 123154362794056) (lf 14966841503) (lf 14966841503)) (node (lf 1532085) (lf 8634031084182186917932) (lf 1532085) (lf 1532085)) (node (lf 6376087583) (lf 936845487368699952) (lf 6376087583) (lf 6376087583)) (node (lf 3506485) (lf 7305793441184017317910) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 7674566195271317061658) (lf 1335429)) (node (lf 6644097059) (lf 1053954472319729740) (lf 6644097059) (lf 6644097059)) (node (lf 140200551833775) (lf 8412535051706494795828) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332689952801) (lf 972891876976427088) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000833945388945089052676) (lf 3408241) (lf 7969930276531855818784) (lf 81000833945388945089052676)) (node (lf 92919941079177) (lf 810733699665920028) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852101) (lf 8412634131997808754742) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 8781442887394336833544) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 82814444134824463330082835) (lf 954855485616750603) (lf 8781541985277836836906) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 8043555127638289121320) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 981901273039798344) (lf 16040714443) (lf 16040714443)) (node (lf 13651140117477859147826) (lf 7305649320498383061004) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 6862900449933387776138) (lf 918834388870463542) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1499191) (lf 9371972902526925963304) (lf 1499191) (lf 1499191)) (node (lf 5973270551) (lf 9371999957110039068772) (lf 5973270551) (lf 5973270551)) (node (lf 3227925) (lf 7674638249566820237332) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 7231916395095520575514) (lf 4630585349)) (node (lf 55528894341157) (lf 1026940570868416602) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 1008905279020531764) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 5903633718300100444168) (lf 1859683) (lf 1859683))) (node (node (lf 647185) (lf 3375485) (lf 7969849213937586257956) (lf 647185)) (node (lf 90067113590792198824411146) (lf 8633895967397272535068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 8634085132875273601078) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315693645) (lf 8781541966586139164680) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801122309) (lf 1144006672784883723) (lf 8191327243009885143088) (lf 46732801122309)) (node (lf 1450033) (lf 9371756729744811786280) (lf 1450033) (lf 1450033)) (node (lf 62127843385361) (lf 1080989262411497544) (lf 62127843385361) (lf 62127843385361)) (node (lf 1040507) (lf 8191147079233580695564) (lf 1040507) (lf 1040507))) (node (node (lf 10805813403) (lf 102263641669690) (lf 10805813403) (lf 10805813403)) (node (lf 1107989974220161190) (lf 7527091331768779194412) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272277) (lf 891789700288266252) (lf 15101272277) (lf 15101272277)) (node (lf 3522847) (lf 6493974572352735019030) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 8191291202118238208026) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 1144039658738401380) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 8265123228703135580212) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382426148) (lf 6493974564656153624584) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1695879) (lf 756690501989793803) (lf 7453277330577507614758) (lf 1695879)) (node (lf 8633913991695749628042) (lf 7822338307344378200092) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 1144016568389795898) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 7674512144379207122956) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282224791) (lf 1144008871808172043) (lf 8781650082664010203198) (lf 12282224791)) (node (lf 1080961229026328744) (lf 8633913988392851816488) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080987069898670224) (lf 9371972922318135263308) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203773386943) (lf 8191291194421656813580) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596055) (lf 1144016568389681163) (lf 6375596055) (lf 6375596055)) (node (lf 11585104751532957843482) (lf 1026915279751938092) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122060489244826) (lf 891802894427799588) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309867) (lf 7010528442413815775254) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92918464454789) (lf 3359079) (lf 7010555469509138186272) (lf 92918464454789)) (node (lf 783718705347707014) (lf 8043537106642709839900) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1026937276495052932) (lf 7822257256844736544822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974501) (lf 7231871349203642138632) (lf 1974501) (lf 1974501))) (node (node (lf 9731940489) (lf 1144000075715018763) (lf 8191246172719034187814) (lf 9731940489)) (node (lf 11879686315) (lf 8412724189696705167388) (lf 11879686315) (lf 11879686315)) (node (lf 5436465227) (lf 8412724206189379584058) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792661942320) (lf 7305604284502109274124) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118757994446984) (lf 1008905281637974068) (lf 8781623065464292442182) (lf 118757994446984)) (node (lf 12282388643) (lf 8043735271623384268840) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 9371999948313946046548) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 6125039689778361270292) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 125353386082376) (lf 2214830097) (lf 2214830097)) (node (lf 1482909) (lf 8634058105779951190060) (lf 1482909) (lf 1482909)) (node (lf 123710025195727) (lf 882809988421550142) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277113) (lf 7969885235038023893014) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 7010510430214329516058) (lf 1597575)) (node (lf 15235063971) (lf 1008922871206674439) (lf 15235063971) (lf 15235063971)) (node (lf 1144019321196298398) (lf 837768491569725492) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401457250336) (lf 1071978764957499486) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112710479126669) (lf 3506545) (lf 6494001601647080685604) (lf 112710479126669)) (node (lf 11342766217) (lf 8264952078723155656732) (lf 11342766217) (lf 11342766217)) (node (lf 12101460473106039095364) (lf 8043735279319965663286) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130857656139978) (lf 7969849198544423469064) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161191059) (lf 1008898681950502923) (lf 7453340386469849055280) (lf 14161191059)) (node (lf 7449600047) (lf 8855211866882985787432) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 1080980466318344264) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 7010510422517748121612) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 1008906381149601846) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228309015) (lf 6715425585324827770924) (lf 4228309015) (lf 4228309015)) (node (lf 6375923735) (lf 792708309462679560) (lf 6375923735) (lf 6375923735)) (node (lf 3277079) (lf 7305793440084505690132) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 8191147086930162090010) (lf 4630683653)) (node (lf 99517145063587) (lf 1026943869403299936) (lf 99517145063587) (lf 99517145063587)) (node (lf 15235326147) (lf 1144013269854912564) (lf 15235326147) (lf 15235326147)) (node (lf 811075) (lf 7010438362724686807048) (lf 811075) (lf 811075))) (node (node (lf 647215) (lf 3473789) (lf 7674728330355460833316) (lf 647215)) (node (lf 96218878664867) (lf 7822257242551085383708) (lf 96218878664867) (lf 96218878664867)) (node (lf 129206375243971) (lf 8855464076158700388406) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 8191327221019652587528) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 837764092583575563) (lf 7674728344649111994430) (lf 117110136283283)) (node (lf 3288703017) (lf 7822239234749645635624) (lf 3288703017) (lf 3288703017)) (node (lf 101553901350691461298487312) (lf 1144046255204073544) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007725) (lf 7453340366678639755276) (lf 1007725) (lf 1007725))) (node (node (lf 10805813397) (lf 954865381221548043) (lf 10805813397) (lf 10805813397)) (node (lf 9076653868811560468630) (lf 8412535047308448284716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1071933685383413772) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 7674566193072293806102) (lf 3178789) (lf 3178789)))) (node (node (node (lf 581639) (lf 3408225) (lf 6125057710773940551712) (lf 581639)) (node (lf 8412526037914533249156) (lf 1080992562758418538) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 9371927873127721943092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789637) (lf 7674566185375712411656) (lf 15369789637) (lf 15369789637))) (node (node (lf 7600842271574581133446) (lf 819740897712504843) (lf 8781442903887011250214) (lf 7600842271574581133446)) (node (lf 59926672416811) (lf 8855355975473992138780) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124496039062568972) (lf 8855355991966666555450) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080995317913600174) (lf 5903633720499123699724) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14563860629) (lf 837768495797583924) (lf 8781541999571487998020) (lf 14563860629)) (node (lf 1080961228892078224) (lf 954855485617012776) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107603027) (lf 8265123246295321624660) (lf 6107603027) (lf 6107603027)) (node (lf 140203706269886) (lf 8781650055176219508748) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805829783) (lf 112159514787912) (lf 10805829783) (lf 10805829783)) (node (lf 12819325083) (lf 7822338316140471222316) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 936839989810561062) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 7674638250666331865110) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3506535) (lf 7969786161343779700768) (lf 1138699)) (node (lf 1384489) (lf 8855193845887406506012) (lf 1384489) (lf 1384489)) (node (lf 598087) (lf 8855274924974350483510) (lf 598087) (lf 598087)) (node (lf 16107995304) (lf 7969741112153366380552) (lf 16107995304) (lf 16107995304))) (node (node (lf 10805715081) (lf 810740295393411083) (lf 8781587019075087368230) (lf 10805715081)) (node (lf 11611234445) (lf 8634103132980131954716) (lf 11611234445) (lf 11611234445)) (node (lf 5302214727) (lf 8855464078357723643962) (lf 5302214727) (lf 5302214727)) (node (lf 132507191877809) (lf 8191048000041778364428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738724379) (lf 1053941277911760948) (lf 8781623070961850581072) (lf 50031738724379)) (node (lf 6863008549520194945170) (lf 8855392010868080934952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308434414017740820) (lf 8634103167064992415834) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178765) (lf 7231844334202947633172) (lf 3178765) (lf 3178765))) (node (node (lf 123705863954589) (lf 128652189450312) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341815) (lf 8634103141776224976940) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862815) (lf 999903578733396030) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440955) (lf 8191291199919214952470) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 6125039693076896153626) (lf 155659)) (node (lf 15100813457) (lf 139646433034247) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705591) (lf 9372026947921477763116) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479582) (lf 1071964471708991556) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 1155211) (lf 3506539) (lf 7969849211738563002400) (lf 1155211)) (node (lf 26940786663433) (lf 7527046286976412385308) (lf 26940786663433) (lf 26940786663433)) (node (lf 113263053914246) (lf 1026920777310076982) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076604459) (lf 7010555456314998652936) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027202705) (lf 837761898727817256) (lf 7231979454286396899370) (lf 14027202705)) (node (lf 792728653582860428) (lf 9372026939125384740892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 954875276826345544) (lf 7449862223) (lf 7449862223)) (node (lf 958515) (lf 6493974566855176880140) (lf 958515) (lf 958515))) (node (node (lf 85232590957989897410068490) (lf 1144013270459334708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3557072917) (lf 9371927866530652176424) (lf 3557072917) (lf 3557072917)) (node (lf 118761551708356) (lf 8634103170363527299168) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162383) (lf 7305649324896429572116) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3440973) (lf 7305676349792728727578) (lf 1597587)) (node (lf 15235113123) (lf 1026937272601968724) (lf 15235113123) (lf 15235113123)) (node (lf 516129) (lf 8412553066105004310580) (lf 516129) (lf 516129)) (node (lf 123710025113761) (lf 6272523563778688778248) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 6346382602072256233604) (lf 3473779) (lf 8191102056431446442020) (lf 6346382602072256233604)) (node (lf 792726454291169416) (lf 6863008536317934354460) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 58829979623499) (lf 9371900852629469298742) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194667) (lf 7969876220142187741192) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161240211) (lf 1053934678895296523) (lf 7305793455477668479024) (lf 14161240211)) (node (lf 11745452199) (lf 7527082322370501181480) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 1080983764853276744) (lf 62128917192783) (lf 62128917192783)) (node (lf 958549) (lf 7453250294686092181516) (lf 958549) (lf 958549))) (node (node (lf 18143888187405) (lf 1026920779927552054) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841239) (lf 8264952087519248678956) (lf 105015642841239) (lf 105015642841239)) (node (lf 1540282755513368598) (lf 666609718919331852) (lf 1540282755513368598) (lf 1540282755513368598)) (node (lf 3293467) (lf 8781587009179482718228) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 8191210137324945391642) (lf 13221568645)) (node (lf 95119098552453) (lf 1080987063388209163) (lf 95119098552453) (lf 95119098552453)) (node (lf 15235375299) (lf 9371864822732938641460) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 5903651732698609958920) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433745) (lf 3408255) (lf 8781623046772594769956) (lf 1433745)) (node (lf 129204361715875) (lf 954848888547246108) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634004080183119200394) (lf 918836583665827898) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523735147) (lf 6124985642184786214924) (lf 8523735147) (lf 8523735147))) (node (node (lf 14295670933) (lf 918828887084204043) (lf 8191246185913173721150) (lf 14295670933)) (node (lf 7583703081) (lf 8855256902879259574312) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353741) (lf 9371900864724097204300) (lf 132506252353741) (lf 132506252353741)) (node (lf 1720444884832075870) (lf 7305793435686459179020) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 2214846487) (lf 1026922978950807610) (lf 2214846487) (lf 2214846487)) (node (lf 171527438237736) (lf 7822257251347178405932) (lf 171527438237736) (lf 171527438237736)) (node (lf 12765696388194831515674) (lf 882790197614903322) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211559) (lf 7010501420816051503126) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3539297) (lf 7010510433512864399392) (lf 1122313)) (node (lf 3691372583) (lf 6346436651858344083484) (lf 3691372583) (lf 3691372583)) (node (lf 125908377247941) (lf 8634103146174271488052) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449894951) (lf 7305649318299359805448) (lf 7449894951) (lf 7449894951))) (node (node (lf 5435957261) (lf 954848888546885643) (lf 8191210143922015158310) (lf 5435957261)) (node (lf 59926403915789) (lf 8634031075386093895708) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 8634031091878768312378) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946257) (lf 5903651734897633214476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14563942549) (lf 918833289090400308) (lf 7969903275824812474438) (lf 14563942549)) (node (lf 3959840803) (lf 1080956277062434856) (lf 3959840803) (lf 3959840803)) (node (lf 6107586579) (lf 8634085149367948017748) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 6272586620770541846548) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 119855827861576) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 8043735273822407524396) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338079) (lf 882802292242808880) (lf 6510338079) (lf 6510338079)) (node (lf 3391797) (lf 7969849206241004863510) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 7231844337501482516506) (lf 1106053)) (node (lf 2885984291) (lf 954875280248963148) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866551) (lf 7822239241346715402292) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 972886379015635014) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3285391) (lf 7674728328156437577760) (lf 1155085)) (node (lf 2751766537) (lf 8855211860285916020764) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852103) (lf 7822338321638029361206) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261412394) (lf 7674638242969750470664) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1812111379) (lf 92368305455144) (lf 7674728333653995716650) (lf 1812111379)) (node (lf 4228259887) (lf 774711499716657192) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1053954470104891464) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 7674566187574735667212) (lf 811091) (lf 811091))) (node (node (lf 120407194820755) (lf 837769595577647158) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517816152213) (lf 9371954888128416448552) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376071251) (lf 9371999954911015813216) (lf 6376071251) (lf 6376071251)) (node (lf 3293455) (lf 6494019607249497178132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 3211601) (lf 8191120065332397817882) (lf 872488965)) (node (lf 29140078370853) (lf 1080980468130512980) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 918833285130944564) (lf 1597507) (lf 1597507)) (node (lf 123709957996704) (lf 7969624018563054534664) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7969786163542802956324) (lf 7527046286980775231620)) (node (lf 58827831877675) (lf 8043600157037493141532) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 8855419040162426601526) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194661) (lf 7674737322161552801800) (lf 7584194661) (lf 7584194661))) (node (node (lf 46732801122323) (lf 1080956277062172683) (lf 7969885249331675054128) (lf 46732801122323)) (node (lf 16040452263) (lf 8412526037910170271784) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418129) (lf 1080987063388209224) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114783927) (lf 7305703363693911605260) (lf 17114783927) (lf 17114783927))) (node (node (lf 1279039888305586188) (lf 1144014369366392843) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 135802505322647) (lf 9371756731943835041836) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 792710508485935116) (lf 6510288969) (lf 6510288969)) (node (lf 3473693) (lf 7969687076654419230742) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 7969885237237047148570) (lf 11074183301)) (node (lf 125905424130181) (lf 1080989263955099748) (lf 125905424130181) (lf 125905424130181)) (node (lf 55531042021443) (lf 8634031088580233429044) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930162520133) (lf 8191047997842755108872) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1695883) (lf 3539327) (lf 7010555472807673069606) (lf 1695883)) (node (lf 8633859947400709554314) (lf 1053928081825792028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 1026922976333332538) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 7231790286609372577804) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691241495) (lf 1053936880133685292) (lf 8781587032269226901566) (lf 3691241495)) (node (lf 132503030833297) (lf 7822257249148155150376) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898670284) (lf 9371954907919625748556) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140204310388959) (lf 7969885229540465754124) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228112411) (lf 1080966172666970123) (lf 4228112411) (lf 4228112411)) (node (lf 32439015923739) (lf 954857684640268332) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 882793496149786656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 7674593214670058078230) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152082650513412) (lf 3457381) (lf 8191102054232423186464) (lf 9740205152082650513412)) (node (lf 100617059377319) (lf 756690504137375772) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276964839618) (lf 9371999930721760002100) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 196819964149798) (lf 6272640657369000624136) (lf 196819964149798) (lf 196819964149798))) (node (node (lf 3288604689) (lf 1026906486276390940) (lf 7969876236634862157862) (lf 3288604689)) (node (lf 11068532857727317475340) (lf 8412697168098940895260) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713499443340) (lf 8634058113476532584506) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657386792662171728) (lf 6493947545257412608012) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 972865490509791368) (lf 954862086377865268) (lf 8191291226307494019142) (lf 972865490509791368)) (node (lf 12148170915) (lf 8412634124301227360296) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 8855464092651374805076) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 7674539170375017906196) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 123151745351691) (lf 1318945) (lf 1318945)) (node (lf 1532077) (lf 8855392013067104190508) (lf 1532077) (lf 1532077)) (node (lf 8523604047) (lf 936845487771353136) (lf 8523604047) (lf 8523604047)) (node (lf 3522869) (lf 7674728322658879438870) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 7969714100451206758426) (lf 1597573)) (node (lf 11208532131) (lf 1144026463994478603) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833759) (lf 8633895980591412068404) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332287299617) (lf 999913474338046032) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 8191291205416773091360) (lf 81000834017446539126980612)) (node (lf 11342766245) (lf 7527082315773431414812) (lf 11342766245) (lf 11342766245)) (node (lf 44535120437257) (lf 8633995060882726027318) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 7231979435594699227144) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10134659219) (lf 954855489308098600) (lf 8781587021274110623786) (lf 10134659219)) (node (lf 7449468971) (lf 8264916056523206393896) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1008922871206674504) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 7969732107153134878732) (lf 2023651) (lf 2023651))) (node (node (lf 8043492070650799079562) (lf 954863185621057590) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3691405351) (lf 8855491090059883266088) (lf 3691405351) (lf 3691405351)) (node (lf 6376022087) (lf 9372026978707803340900) (lf 6376022087) (lf 6376022087)) (node (lf 3277077) (lf 7969786154746709934100) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 7305703371390492999706) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 1026940571136852058) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 1026919677798449204) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 6051207670890045292552) (lf 827491) (lf 827491))) (node (node (lf 253963) (lf 3391869) (lf 8191210142822503530532) (lf 253963)) (node (lf 90068884478223274941366282) (lf 8855256896282189807644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 8855446061760190873654) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693613) (lf 7969930263337716285448) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836931262867980292) (lf 1144006673658003496) (lf 8781623053369664536624) (lf 10182836931262867980292)) (node (lf 3288719405) (lf 6863008542915004121128) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192721) (lf 1144039658134208584) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007723) (lf 8781442889593360089100) (lf 1007723) (lf 1007723))) (node (node (lf 10537361557) (lf 102259413696523) (lf 10537361557) (lf 10537361557)) (node (lf 1107989974220161174) (lf 7822239236948668891180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777877) (lf 936825696562053132) (lf 1777877) (lf 1777877)) (node (lf 3178785) (lf 7010483406417541988374) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 3318163) (lf 8191327230915257237530) (lf 73735)) (node (lf 6641602578041397330052) (lf 1144039658134208523) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530236715013) (lf 8412697181293080428596) (lf 55530236715013) (lf 55530236715013)) (node (lf 13134604253569890156580) (lf 7010483398720960593928) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1433759) (lf 756690508633669660) (lf 7674638259462424887334) (lf 1433759)) (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 7822338323837052616762) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 7969660049559096819724) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 819742003734659206) (lf 819754097288069172) (lf 7674737355146901635140) (lf 819742003734659206)) (node (lf 8855234388183685070992) (lf 8855274917277769089064) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1080987069898653840) (lf 8855491109851092566092) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140204243271902) (lf 8781587004781436207116) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375858207) (lf 112155286896647) (lf 6375858207) (lf 6375858207)) (node (lf 11585104749883086422042) (lf 1053936877918814252) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489179290) (lf 936838890701586468) (lf 122060489179290) (lf 122060489179290)) (node (lf 3375405) (lf 7010555464011580047382) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11342520453) (lf 3408231) (lf 7231916398394055458848) (lf 11342520453)) (node (lf 819747502366670982) (lf 8264898035527627112476) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670172895966150788) (lf 8043618185729653817398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175112361) (lf 7305658325498614562824) (lf 16175112361) (lf 16175112361))) (node (node (lf 10805715085) (lf 774711497837576203) (lf 8781541983078813581350) (lf 10805715085)) (node (lf 97318390292621) (lf 8634085118581622439964) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 8855446063959214129210) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792527724592) (lf 7453178237092054122508) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 118757994430600) (lf 1026919680147488820) (lf 8781650087062056714310) (lf 118757994430600)) (node (lf 12282388627) (lf 8265096200508301541416) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 9372026969911710318676) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 6272613642368306118676) (lf 3260681) (lf 3260681))) (node (node (lf 6509830173) (lf 125351037042699) (lf 6509830173) (lf 6509830173)) (node (lf 1417373) (lf 8412724198492798189612) (lf 1417373) (lf 1417373)) (node (lf 140202833862875) (lf 891817188078960702) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309881) (lf 8191246163922941165590) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 7674593216869081333786) (lf 1204363)) (node (lf 11476983971) (lf 1008922873824018516) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196232862) (lf 7527109350565335220276) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12986944728738332016672) (lf 5460866824533992112136) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112711552868493) (lf 3539313) (lf 7010510435711887654948) (lf 112711552868493)) (node (lf 97318121808009) (lf 8412526031313100505116) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101460469257547055112) (lf 8265096208204882935862) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 130857656139946) (lf 8191210127429340741640) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10403111059) (lf 1008898684836642856) (lf 7674701315354766327856) (lf 10403111059)) (node (lf 11879702699) (lf 9371720700947792756776) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1144030862041055304) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7969741114352389636108) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 1008906378532012043) (lf 1286173) (lf 1286173)) (node (lf 3691307031) (lf 810742495758942252) (lf 3691307031) (lf 3691307031)) (node (lf 1540282755513466950) (lf 855758703843328008) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3293463) (lf 7674728321559367811092) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 7231979445490303877146) (lf 4630814725)) (node (lf 125905424130211) (lf 1026943867054456843) (lf 125905424130211) (lf 125905424130211)) (node (lf 13624729795) (lf 7822338320538517733428) (lf 13624729795) (lf 13624729795)) (node (lf 811043) (lf 7231799291609604079624) (lf 811043) (lf 811043))) (node (node (lf 81605370723245044590002182) (lf 3506557) (lf 7674737337554715590692) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 8412553052910864777244) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314784459) (lf 9371972910223507357750) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211051) (lf 5534689831825006821388) (lf 7584211051) (lf 7584211051))) (node (node (lf 12147990677) (lf 94562832187399) (lf 7969876249829001691198) (lf 12147990677)) (node (lf 62125695672361) (lf 8043600163634562908200) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901350691461298454544) (lf 8265096220299510841420) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958573) (lf 7674701295563557027852) (lf 958573) (lf 958573))) (node (node (lf 10805813389) (lf 954865384912748602) (lf 10805813389) (lf 10805813389)) (node (lf 450613) (lf 8633895976193365557292) (lf 450613) (lf 450613)) (node (lf 50033349713947) (lf 882786899080019988) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 8191075027137100775446) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122439) (lf 3440993) (lf 6493992592248802672672) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1144042956669141003) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 8412724202890844700724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789605) (lf 6125057697579801018376) (lf 15369789605) (lf 15369789605))) (node (node (lf 1187857) (lf 837755296490422283) (lf 7231979452087373643814) (lf 1187857)) (node (lf 24741897609229) (lf 9371864809538799108124) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531337228) (lf 9371864826031473524794) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9372026984762365821102) (lf 7010438364923710062604) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805764233) (lf 837768490630152203) (lf 7969930296323065118788) (lf 10805764233)) (node (lf 1466419) (lf 981877083783888936) (lf 1466419) (lf 1466419)) (node (lf 745555) (lf 8412697198885266473044) (lf 745555) (lf 745555)) (node (lf 1148553160883421374) (lf 6051207677487115059220) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819112095) (lf 116553870278663) (lf 12819112095) (lf 12819112095)) (node (lf 12550824107) (lf 8412634126500250615852) (lf 12550824107) (lf 12550824107)) (node (lf 6510338139) (lf 936839990213214246) (lf 6510338139) (lf 6510338139)) (node (lf 3506477) (lf 7969786155846221561878) (lf 3506477) (lf 3506477)))) (node (node (node (lf 106507) (lf 3359083) (lf 8191147090228696973344) (lf 106507)) (node (lf 26940786663461) (lf 9371702679952213475356) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263053914246) (lf 918834384642572342) (lf 113263053914246) (lf 113263053914246)) (node (lf 1925227) (lf 8191102041038283653128) (lf 1925227) (lf 1925227))) (node (node (lf 11879456905) (lf 810740301231980584) (lf 8191327237512327004198) (lf 11879456905)) (node (lf 11879686309) (lf 8855464061865049227292) (lf 11879686309) (lf 11879686309)) (node (lf 6375989323) (lf 9371972912422530613306) (lf 6375989323) (lf 6375989323)) (node (lf 16174948529) (lf 8781343810401557757964) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738740763) (lf 1053941278180196404) (lf 8781650092559614853200) (lf 50031738740763)) (node (lf 1482805) (lf 9371900844932887904296) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486509076) (lf 8855464095949909688410) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195149) (lf 7305631310497920057364) (lf 3195149) (lf 3195149))) (node (node (lf 15100813471) (lf 131948912115719) (lf 15100813471) (lf 15100813471)) (node (lf 4228341807) (lf 8855464070661142249516) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612367) (lf 1071961172771455038) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473723) (lf 8781587010278994346006) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p42509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29a056c087015912160449194832f02240cb4195811206520cdc0890335120e032848288ff0194242443f887e11fa971c10123854636031918ca5c3020408781a103054b7e323802a8fbb226c3ee527581d649d296ec0f7010e0c14053528f839e016c1d1928e890300640138480a5b718a42aa52d5850e4b5296cc6cb0eb94b5e0828552a5ab03ac0054e8d850a3a32969c1cd25a30e7c0054e8d85123a32411c80710454b3e0868150a59b009c23b52cb804e004c23a407b80be01ea964c11900550a7e022829ea58f085c12d47d18fa20aea8d1c08b23451e3619586e28b7f16fc8d240bf8f1a02fa961c10724cf143406e4aa7a4ce025a3cdc405154d1e5e152807a8f1704dc44787968f0f015c05f80570f0e1e2c45888ad0ee21e6c03492c302a14b16375853aa58709f41ca8272a58310d4953523f862648fa95fc1072579207e459881ea57b022c18f80dc8993023426452bb869e0372266c08d09994ae65cb86c717354ade031832101b94ad6307853ea5670e8c00552b18d7e34ea957c0c906b54ab60178096a5534aa405f52ab905a14ea954c78b0eea01b23c8c791017d4a9e34384b2a37f18548df52a58f0e02fa451c8b911461c5259bc403166d4a8e37f835aa543015c141803300d1492e0748287061a002a3e6c6150a7d002e02b925910ae1f34134800b000a492a92cc0570ef21e7c92c4805911e201294fc6ff06ad4a7691d87a2a49b003405f924d0ec91f5642b87d4a53707a41da529981b61552409c8ad10254a5e37d835aa4cf499c05f47898f1202fa8dfc0bf0a7e46fc3c3529581f20d4a949c0c506a54a463ba8780a51f04440a842b5879a0ad2946c55f0bbe170a91cc06324714a2e191841ea513020c15a5287918e1fee45c87faa50b0794196841ea507017c02180ff00f51e163ea88570f094a0607c830106a549b604380f9060249b291cc321247149fe463884d917221323c7c78f017d49f64248865119920de45c8836a4f709bc1da52798a8e1c023a5c5e50e9506ee07b81baa4ef143c06e526381ea498a3e8c0bf249a1f423e7c8b10f9d1f2645687c88eeb22b43ba527580b60a1c93a47f9918a1fe23f1c7d10fc60d2a93ac03100d11dfe459877ea34b1c543a091a5114149ce3a588c38e8246944615271a33221a2937c655248b1c549228868a4db012c053526b91661f42934c1c5034602fc04a92678f0e22c43be526581ca0b8c1a55263810e010405352618f1602fa92fc5130c19497602c925b805e038491e476982221f923b1c05901d60a4405f87870f161d8c3b487710f364966034800302a1470e02291c2a4af1dfc3f1c8b30fc54956046850901b91f963f280bea47722b43cd47e58f1a478c0a8476d8eda1f920ddc087037648ea3ccc8b10f31491e02c803301d248f603480bf247a1dc23d2c88f0f491f1692387c4a4a707340a8525191621f123d0c8b30f41493e05f87a1249b22cc3c447b78f6e07e20ccc08903311e763ce888f0f95492e0a8806924931e64923c8b10ee1491646288a084c3022c13051d9811a4762921c76d0f994906463888191722202130c32905a1096612c801504c10676044819ca47f0844134419d823e067291ec8b10f0d48ee02480a6a473085c139523780c60cb410b8274a46b232c44cc6f10edf1dbc44c5233802e00a412b5231808e46da917c51f09d148b6044819ca457145c306441d8a2e18aa20dc41d01ae106a914c22104461c8a913c17d03511f9e45c87e6a44b19ec1a9522388fa167a910c1ed083e487e06d860aa41f1d0430e920f116d48761e28ba8a4371cb43995219843600aa90bc61b0e4e156c42f88390af548561a38bfea4271864908c837241f22e442e520d828216223f4c7350e9508763a0821d0fd122964528714a417152c38052098f5a20e645788389097212c46287a8a40f1cac3ac520590a621944005203906a4806462884aa3ff040c1a951fd8b3e47ee41a8841918a21028fcd1f50e4547de45787e8a3eb0094013864aa3e7089c19582cea3e30ca416651ef864e0b3a2b3c55d0ace204622e800d102222c43b051ed897e13a22abc7350e8e1bbc46188c51125153e2a780c90aad47ae39385ad0ab615e28f4c013004e11c28f3c21905f20b328ddc43f237547960468511087e1332243c065090d478e447879ca3c3033c06a802aa3bf1c948eec65b23b71d04436821d915e22ea10dc21b043a1c8a23fc0650a2211fa8ecc5130999475e3958602a3ab146c06e51d3823a15ca8e8c1e10c09473e013843b087a052c1c78722a39b1cac39951cb8c4e47262868554a38f0d6c8e2c0d704110a7e02f80ff053e01ea8e1c05f054601ea8e0c10306b146fe458882ca37b0c9437051bb811a144426251b1811a10e48d851b98a16181e03284370901180e30380d90c0546de02f810100f546d60f086270a1a18228d9c05f235d46c62708509098946be285847ea35b0954121802aa3571ce425386ab235317048d3c7411096469646288b4a3470cac16851a1843e0b32435c8b910d5467e175919d8e821f7444d88bca3371ce425385c6a333231446151978b721cca8cac127032d464e2b5856d0055464635983430ded463e39d836507fa0f428c6c21f064e09ea8c5c7390bbe157c2e051898b5e14a48c151878d6213628c2c3430d660baa8c1c47d0939) (q (ReplayFast.packedGroup 6 0x1ecc0d653a58aba213c41c857a87af1c4c1eb53a38652107a26dc52d0d62136a9d0c6450c8600aa9cfc5690ba54e7638b8662a5770d3495d41fd83fa18ba9cdc6d30da203740fe854d0c5d4e6636980dc840b16cc31541fd840a07f406e539786860bb29cac7dd0ffd4e4e09981aca7231cac3ab538f896e4e3636e938b86624e26395875aa70f112c274538590fe22829c1c8a706c61fe41eb538186c60f5a9bcc08501064de29bfc08100fe4df60fb81aaa6f714342a680dca6f318e434853778a2a1b729bac55d0b8d4dce41487aea6e3021c07b80dca6df19bc9b6c87b0f254dae02680a888130f3420453698992133421c84f09f633ec4823c1cd26d13ec67d88fad03aa411a7d8c1d3039e075c7d85325820a4c929b4c1d1039e3fa29b3c1e1020a499a3bec7990ef94d960d38092a6c70c9437e850f0db94d860f1811f03294d7e2e68484a53f0a8494f535d873a05429adc6fb06b14d66092836d03294cae07f804726554d5e0e983a302a1461e0758287062608448c353558cc211ca0d8c11903b606c40ca5353832a066409385d28fc70b6410787e2a6a3036c2a9534f8ee201b296fc64925bd4d361918358a6971cbc3ab53498886110439147d181060c541e687d0a68f0e8c947879d04d14d16144923ea687473c2385341911a213c2e0533f8da21d5a99ec20d25421f14134533b8a32121a951c10725454bbe18992ee843b08741c4533980c207a406e53378ef620cc29f53358daa1d5a999c39f02a14cc6008807aa65f1b2c350525d86260844041805b24c21e3c3e487d524b94cb63fa83c6a6570a9403d5329873648fa993c0db0aa14c963138208a6471bfc2aa532183da106298fc303014d060e1e681cf03054c7637f8358a6370c8c0f692c2a3ab07b48ea46cd8d9a037298cc11702ad4c5e01880688f7307e404a877f0f714c56022807aa627473c23a52fba5f60f42982c51b26094c4628b8606a61f0ebc1d38722a3ab0cc48ea530d8a2e11fa985c6410d454c2604981370f2a1e02983c517090d4c163aa92f2a6070e7c92953018cbe1c8a97fc36307a14bf6372867ca5f71fe445352f9805211ca97bc21b04b51ede43287b6a557219495552f590061c52979c3310dc14bc61ca8418a5d34ba420c52ef84224bba8c3c2db005e461a977d2510f9e4976134925d05754bb610d825ea5d71dd403648bd917a1f4a974c3310ead4b9e06d8418a5cb20343a047e386161f8c15b52e18d5e221296ec82d0a714b3e0df80a6a5831d541988420a55b0e7c953d23f0f3a494a952c8490f6949ce90085c0a4d303d403d525d872a0f2420c524b8cc20962923c43708e9473e21e843b0e45471e034924924a5461e15b87d30eea01a2553c8c30e8d231645588c190c6186245fc1050aa122f63e4923e9177012c0df92dc87670ecc38d83ba8f0f018c3c348b980fe2a9a45bc73524e5159e07192688acb15942b348b580a2473a459c1c7248d22c603f925c856b020c15a47cd89f21f32457c085254d22b604292c09153040c8e348a5838e4b3a3cbc0650f2d226e0e3924a912301fc956406d80ae01b2034c05700d101be02b806e80d7015c035407180ae01c2349c7370d251a3e39b868e8d231cdc348468d8e6e1a32345c7370d15172639c85c88b8b1ce42e245c18e72170232bc7250cad19663928658830702040c1426980b609a204bc07f012d0ae604182b8856f020c15b4185810206120c3c081030d024e03f8092895b0214256415180b20542255c085095512be04284ae89630214258409580fe0252447c52d230d0e2639483888aff1c9c2bf457d8e4e15f22bdc7270af50aee04182ba8967021425947478e6a1d1a1e8c73b07a1171e39c85c68b871ce42e143d78e760f5a1eac73b07a90f4e39d83d28af31c9c2bc47498e6a1d223a6c7350e99196e392865a8ca71c9432946558e4a1952446c8af114921e64578878908b22bc4224817915e205a436c8af10d9221645c88a8904b22e441247d991721f623d5c8b90f551d9e45687668f8322b43e04795915a1e52432c8b125491d864588760903b22c4446480f916220720ecc80f03b104564078114901b203c4064803901e200a3f7c80f0fdd1f8640787e08f67203c3d9486390ca218a429c86510a521264328848907b219441e482b90ca20aa40dc86510351ec643287b090ff226c442487b913621ea414c89b1051206644d881890df226c437476b918a1daa43ac8c510fd21664628874900f201c42c4833900e20ca42bc85711211fde42b87f68f87215c3e147f5911e1fd23b2c8b30ec91efe45987be8e8323043a048ab917e1d02454c8b70e81229e45a8740914322f43a0488b91761d0238ac8ab0e291ed645487148f27229c38a476b91421c5235dc88b0d7507663da81d8822b1e4c08a400d8ed600323b3c76700191d963b2800c8ec31d84006523f80b648fa929c11100b2494a946c1c525c147ce39c928c8e971cd43a551f1811647ca8f7c08b23dd479e04591f0a397022c8f351af80ca46ba8d0c1052395131604684c4815f021c05740ab810e02aa139c06304e5131e04684c689970234265427b80c609ea13bc06304ed09d6031827484f3018c13c42d581160b52166c08b05990b3e04582ce85a3022c168519581164682169c08b05a5055e03081568153021c05440a7810e) (ReplayFast.packedGroup 6 0x47b450752a5a54a488aa82d52b2a0a246c48995218ab6488c30c884110b5541606980c300be003c00d8281051239a4a82867504b943f603190fd2a465484a95c90d078a258a7ffc06500c63ffc87e90f12a46549e23e952587862432a91c06300be39ec03290f1003a003c33d867908ea43b424689e11402284435f91ed13f53ffe0328061073e3fcc3358ffe9fcb2644a91847d132e2644032805f003a003c7578289120219e44d184752a4d0eee395806500c6018400e800f0eaa0eec7f28991132e548ca928679134611d4a94c47d2a4f11548ab55259fca034c061805f12020a1414492971d1d548e4c8952180ca018c23e90f09fcb018c7f2839d073e438a7f2c06300c23f3c1cd8fe4aa3f018c03087572a3a43ec1cf8ffcaa3b035406194b2aa371c743908228aa330b541f782cea5d74bac418551789ea1344255845d2a2b204c4105513a3c2121aa88c4390989543e3978758aa1b1734916550ba45209caa84c3f1014d541e2de8186aa0b09f4142835b1d1d540e02c81d50f1d540607b81b3014d53fe0e9810d26b953f62238722a9f7030c060843900a200aa8ddc5cf237553e60288472a9ef11b40278662a9eb06dc9f954f3814a13b2a78c5150d2a111c26354ef914221fc34554ed9002214c2e1485190fe21427c4d36909d93d7e7c38f890b2a3d7aa75c06304ea008406e54e9909606aaa73c45529cb18e432954e383be509a1aec6a70bc20d74387868b24821d1a1aec5e106ba534a9e7c6af0b6211549e754e18e1e15dc32c54df912a1bda9f5c64126164fac34e54dd897e13baa6dc82b10e1536632082bf0d3d535e35c809129ab228441484dea9a717842e054d18d7e533e31d868aa59b004c96654cd8d6e08c419e82f0a997013405754c98c9a19f2a63c86d112d53162db8732a9871a1c86e509f873a427aa60c39f21d152fe3938365080e516aa5ed0ed073e3fbaa5dc52b0ddd52e631b8725234952de04680890bad439e7f4839f21cd52d606780c129671be42aa54b18a5a2312a4ec08d010e008c008949d019e030404680870cea51f2a57d4290c3552b68cc8748a9570234045930b010e008c008949ca953101ca0754a78f6a529641e8578a94720f43da54a188e6162aa4fc6bd0e91527623a84ee8fd7195443787eaa9373dcc0d18ec4a74f4e9c3a04f77811a021c2a384ec9e0b0abc7824f67811a02242fb85d69e0b022c7b38f05034606947bb4f059ece021c0458ec903423c12a4cc55d0af5525e0468089292552563f7883ea92715a42ec5491805e01a2a47c5dd0eb55236450876f0ddd522e43f87fea913226445054879142521643786529ecf021c04580891dda40240d38f66a90721fc34649b187fa100c4d85385a70a1a32a40c8c30e9129764508a158ede1bca509c08d01161a9c35886af142a4c2c5094951811a022c997494f92a22974359894e92a31a9c3568950a8b71ceca2d4ef19e123bc2a35cf9b034a3d02784d46b1ef606947844ef19de24032a3fc7f70ef151f62aa84eca8f7411484381a31e8151e6017806b25222242a3bc087011205740b081c0a8eb069c0d08ef8a8e722344645471811a021c276546fa77615e2a36c6cb0e013da643588850e121952778cf69034e3bc2a35c1a103463b32788c1a51e2151a600f80cb02ad519e193821f04e951969248150a8c70c8410b829304e9518602680aaa8bf2de45b5845316b95176387859ea8b71ab415792faa8b308941138722a8af020c185878ea8ab085c14b8274a8a74f641fb80a8a8a31894305544f80b608343b0544da102068c81f544b810a13fc43254498506083411b544783ca0f9c0ca54458206510e0ef80dca883040ca1fc1e101b950f628c847ea8771bfc2858552a8730c7c179943784320b32a1ac6af280d50ce31c8658a863014c9894a11a862276422a8a10a863116422889f4a85f134c2688ecea4ff49fc2e1542d820a03dc76a47838f4a1e0c04a542b86461062049d291012550a643188aaa84f022c19480dca84b04340888ec0a8471d943b9542185b60844944541f80a600aaa0ec0c9018e1d5436f541b8616083c16c82b6a833036c064941784ea005403d541583c6047c0ab541383ca0f9c1948418a8230f9c8f353738122137c9b981ac86bb214c46686c10e8d0d561ae80c706a9503e15786c1221950368cc8746a817010c03d5409873a3f42a03c6370ca950162ad85ab0af5500e337940190b221a29ffc6370ed54fde2ad93f6a4df18dc93753fd8bca4fee3a5861b27f3218c46653f78b561d2c2bd883911914fd62dc862ca7e704640ca53f18f5621729f7c44b0af14fb62b48586a7d70cac8e553e98c6a1a729f3c72511414f962d993d0a7c7146c37053e1a7a6161a23cc86d110511be237801708f14f7e271854ea7bb22843b786f6a7b71f6444a53d981f602aa9ebc04d09ca10e423853d58b124f4e38c8732a7a315a42c453798d524de29e7c83710d6194c38785788b9317ac2e453b98d4e4ee29e6c5690b154f2e20183d4904b209442e53c9849a0e4a348c8a110fe1a429e3c36b07254f1625f85d8a787119c33153c18a8e18ca9dfc5dd0ba94ef62bd93bb907a22aa9dcc6c10d1d4ede41c87fca76b190434e53b3897e174a9d8c7b111554ebe41b85e5275b217430c53ab8896161a2e2c5e10b894ea618084f0a74f))) (q (ReplayFast.packedGroup 6 0x1a6436e5599841a0a0413455978a3607b43aa8608ab2b013c0a55593906e15eaac8c459286551aea3595910d621abc6a85591a8d6364c35a8d56a8d71a9c35586a91aa5405e5f686b31ae53c46a3590449df73bec7889016a5631b0c958558f81fe0d6aac6cc371a3204cc566558b88b211545ad4093805e024aac4c6af0cb6531c378550d824e5432ac3c20d063209a2ac2ca8715161164544558385420bcc33095818432096aabfc5690ba955f60f393f2aaf710cc26884aaa3df087c8f7409381c2024c0345547824e17449165505aa0a0a1caa3557981d201a29a5c41f26961062abbc5130b9e1822abac647097a1a72ab9d5732aea2a041198a8aaaeb08bc1188a9eaae7299c53c823514d155c601880eb00d155be0f484208db7085c13d46d98db2036c36d54038c6e50d43619402aadb1c5c38e829b245255ae1908274aad301340535567802e121aab2c6b50ca51e063c087c10471558e2448eb8aac315742bc555f906e557642e8620aaa31574aa847b9806e1ee2a14d4290c41556e2dd8604aab3173c0cb555787b6472aaaac2570cc54a2694487d528ad554e1ca9412aaa320dc2bc554f8ae61c8a77dc1a703423beaaa6c4550b5a4562aa5c71d0d3d55260e991faaa8f0a0c8554095834e038c04a554581a200640da83dd03291ee60d387b89cb71c742c54e599cb239742448e5aaa87034c06182f506b155062448e42aa7f0e8c44d409785c6025aa9ec2af231d54ee361866caa731b0ca9bc4050e914cf60fb8620944b0a0c99e48b9807222e2507ca11141e114c5124ffd8e5e3ff2a9ad45d0cd908568468491211d084e10a82130ed554ae31c86a90ca9159e282831b010200e42b355258c6e194a8fdc3192565391e7239011034a3c32723c1a703423bd2719c7130b3d38c63cc81509c4712fc34e4e21814a13c24fdc3ff07a127664ec8e331c3e068c71849d993b2388c0d28e4693b3069c0d08e208ccf08d435b865a8777276433385a9077627ec33d867923f6400c2db8a4f0a62287c51e855b08aa1abc31b92230ca621ac4214a4f803a003c23a806500c601845168a4f08aa11f47f6839f21d5400e801899ca3f7199c2db89fb0cf2276439885a900c601841dc952506be0dcc39491fb143e28f44e1855b0c6e1cec95251fb8cce16dc1dd89d913f619ec33c85a90a6228b4527953523f6115431b88711c330e1c32b49fb8cce16dc4fd86671c3216dc4ec83bb00ca018c02f801d001e0f14a92899d132e14c44d48675134611d423e84552a463a8aa92c6670b6e276439885a90776018c030859b077225d44b5835f06e614c4393855b12ba260439d867512ee18dc9524e198cce16dc1e189fb93b2199c2d483bb1236244c87d892108aa156c70c922293b3199c39885a9077654ac4c889ed0b6e2784a9a8871113a54944f6851f003a003c33d8679140211d429689fb13b154ae03086670e62018c1dc83730b3616a44f68963136a16dc394873b13c254d4455952b0cf619e450086af13e954d6030805f107a218ca02861b025654ce0f7816caa630fec9fb552d8ab6488a4fdc9f50d5e1b9406a80d100c6017c33e943504560a9c19a86f10d7a1b0c35f8a0913f61d5c8f68604a3f729142ad922323f65012a91c28921d543fe24884971f39400e29889a88ccf400c1dd806500c6018402f86671d7a400487f9173073e124490d8990a1f719d448685311259436e2ad8578a00743ec801891b0b5e2432801c3bb0cce1ccc06a80d30e5619ec37090db2006126c50086c31411166e396859aa1f7019403180610cce548c87d90f4aa470a2486d551f8b2a3f0aa82d0a1051a434a991c3471351460613f82831d21436e032806100be46021ddc3bb00ca018402f866721b6460675e8e450b2a3aca86dc3bb21b61cca8bfd0ff21f716547e9500380ca01848c091770b2a400a86dc3bb0cce1cb439590db21f619ec8bf50fb921a240423e9504a1b70354061806305120a4487d932321b5199e06a80d10e661cac30543bb87760354068806500c6017c305917f0cf6199c87d8e7f21ea1bfc86d82912a45199e1dd80d101aa182c8bf86750cf616a4a8f951d0dfe16dc333551f80ca017c75c916f0512548a8bfc0d501a6030c03280630aaa1b8487d916f0cd645faa3fd47f00dd5036a06885aaa0b019403180611fee0e7c87a48c18fd223044664ffd80c60184207837307793f962d18e19a3f615e270bc3ed0831166e031806106d60ee21ddc72b0b520194031806100be007400785b707761d5ca8f951d1c2e3ff475c916f21f638647f283b906be0daca82867b0cf211d48b0848d13ea28042cd866914515416031950521f5548e23e890c87770354061806500c6007400783bb0aaa547433d86ff0cea11d433395232a5a2434489892108fa54be22a90eaaa5b018ca968291051e4272a96c06300be39c41458e5eaa47003c00d8fff84ba0fcc12d46678cce11f47ff50fd85123a527ffcfff122624842ad84552446127440c88469fff019402f82851c170a24745466780ca017c486828505123a543358e8a87771cac06a80d10c0a018c030801d001e0eec9038fff1fca103c1dc835f06d643f4a82867b0cf211d433389e1136a28044fa87270ab61cec31b8a298d5e4692333c06508fa3834705917122ae199c952855b145a289435f84531452) (q (ReplayFast.packedGroup 6 0x5afc5804adf8e6e5a94450887f094a5afc56f4a87ad4a1c9c5438a8b2b0a5af2348c727094a572c54b8aa515421aacb62436188b21aac39388ab11161a44415886d09ba0b7cac8421d87de5b0c1f783612d9a5ad40998727094a5b4410e80912da6365439a88ab10565a6426e56d38e4e08d422c87ed09ba0e24414870d11410876b5a8d51043a0dcc3969225098e53f622294fcada35ad43938be117fa301422c87352d9f22ac41e855b0af95b3639384a52b96310c5d586b9012222ac41584dd08a230e21b0c3ef2d860d82b62c8a110fe5afa1b0c36107de5b12b65c67b17295b16b6287372d665b2c04893a702f2175422284c7244b032491256cb8e4e1cdcb5988a110fe1294b5f8d552d9308d4b4256c58e4e1cdcb5988a110fe1294b6496c52d7e3002b62c7272d895b2639b96b3114221fc25296bf17c95ace35496b2ad8f1aa4b62c4592d790d861f783612d875ab4b6084c6ad5b00a400b96acad83036c06496070cee0d4ab5fc63b0d8e1a2ab5ec6390e6e5aa644596a190da55921b0c3ef2d521cdc25283610c725aa439b8727111621b4b5096bb88b25592b50d6a1188d3566083835286c31c9c2528c4117520244455882b09ba114461b421d97c2356464b82350e6a0d8410e56b98fde0e22b5bc51501b95ad6b5a86b70d6a2f82b5acbfd0d723542b59c6ad0d562f7a912c0db244a581ab58c7271756319c62186b908b25abe04888ab10561372b56c4470872198c33b8256ad57012c05456a7ad4e0e22b54c6ab0d523102b53c7130af95a9635586a915b15a8e41e857ead433104b4fc6c72cfd5a76223864aac0f1424b03569b8ae2064c2ea569988a234cab4bc509098d1fb63f687ef107a1d04385857cad2b103cb49c72f0eb5485e2f29216a7774eec2bf56918ab64ef2b47c45921b55906b208c6ead1b1794a57568ba2964514244913ead1307dc6b256878d7a59fab42c7370c721aa4b41d1db0ca95a061988700acff1cdc31c86a929dd59f600a8474ac1358249ba567b89c214242c3856b0ad21332b3cc5090aa959de284862aaceb17ac2e056738bbe52bab38c5eb116d59be266850909e159b606c8420a59302342c3858908724b22b35c4392ccd59a6441886d29c9599e2db8586accb04cc9015663804a009c16a80db0999590e06b80d92c855986194965f83ca107ab2ec84d2759596e00b825cacb300949165657878a2e52b29c01d2ca5595628f8e2083f707ec06e565381aa1332b28c4470999592e207964aac9f214c4668746ac9b4aec380564b8e5e1d7ab24c2810cdd591e9029374ac8b20f4438564385aa00a4266435d98920d746275641880a305ab1fc7130af5480e8c59203280958f60828554ac771154567563988aa34ea1aec35d18a558de41e857cac6b18dc3579486a74b16c49d294d2ac6714c4a145631a34e534ab11c5eb2c4558be361874686bb31441ae8c4aac5b534c692562b8d8635cab14c10706b5589e20683b6ac4b1abc9ee562388fa45dab10c3c5077e2d1a7d3c3c5077e2d22374c6ed0dd23e9ab0fc31925a1534e2ae94d2ac3b15e42cf84890c31586e1e28b64ac331cac99f561780a611d2b0ac3bf1941584e1df8cb2ac230efc655560f877e2d12651c3bf19455836900885aac17151c9b4560990964e4ab03c5150e0158161e28b92ac070f145c8559dab3a05d2972d2e50859580662795ff878a2deaafec54705ea1c02afdc47d0cd91a4e31d86c70d2557e60999404abb31a9caec55f788aa47aaafac6c31a71557e2d5813303ee557ca0255f3829a168aaf8c5a90e6557be1df8cc2abdb21fc4658748abd711acaf4c2530cc5579e1df8cbcabcb1b0c3a455e3878a2e2aaf0c47509e1577e0fb9428abbb1c9434855db83ee06a2aecc53127b9575e2d78d18abab087c19382d49ef704cc0fb8f799ef210947bd55d383b60822ae8c6a70d523622ae7d2870e911a4639b86a90c721a429c1c73b27054e9e3938133274d1b7e19586deab9b1cec39b8c28ab971cd439b8c6eab93572463386a718d1572635786a918d94d560299354ab8f07ac0ab47d1839e1f42969c28925a51ee607187b8a1f719e487d549da92e5272968c28925a1545e2199516a6e71ae49b94409862a10229a3c319268d4b5618692d4ab231aa4ac840978072025a1aec6c106b9541e0e89506a9cf1aa4a7353f584064fd2a24c033289150ee083943aa88b0c8ca22545183c2514294fc107253d4d9601b9364a6bb074c9ae45c98abe172215ac31505691f3607887cc915f140445748ad89fa22b2ac1c0532b0555ee27a957aaaef079cabb555983ce556204ac037012950ce3549432a9a31a9ca685557865e09eaa86c4050fd14b060f692c0a8a703eca29532583c24c92452c05911491e5e07f879691230384448535f83ce5432934c3292aad47c60209268a32b079c9af51118d2e47c2887c32723293a16888910f091a3a12ae2c4c9098e15a421c858aab8711cc2c355c1831a175aadfc08101064e02adec51b2b770cac06e55b98a5a1862adbc7290e762282177c23505dd56d60c6957eab670dcc1da55b18b661ccaad7c3fb2a1d56b644a86f0ab5708c435b9406ab530c8413c55a7804a004c12e55a584f20cbc1908700a59f03dc96755a3842e09daad0c6af0ca5567e39083b8a4730a4c91c559da63205daacdc5150656) (ReplayFast.packedGroup 6 0x58727c3c6c72bda5afa6bec3730e5a1c8a656c3ef2d592bc61b983ea956b5afc9208f84904f08749d29203104e5a5410e91e5094a586457884cd0052009c00b83ef07e2097c0a596531afa32b439c8ab502663e1cb6b4cad877e32b26becd7d1b0e599457e5653ada2305ab1dc6b7110958e638d83ea95e30874578560b88aa533ea7294a5a94a21c2901d203043a4e92901c8272d2a12941f7872b0eae1af4b1d87272cfe1cdc39396870d5a229c43a94ce8ebb133421c9653011a1d74208841301ba152c38080f909e1469e1f8814a904f08744138af197ea0fbc9014827843a4e9410e960b104e12941f7963907e21cd43938af715e22a3457e94d30d6e469ab1cc3f1160958c622c84551a1d58b62d884550af1582e413821d07de5b04b058bf52405582e25283f12d7a1cdc3938af516022bbcb188a8a97eb14245fa54ef88aa2b9a9d2c3ef2d813e2e35688aa9f0b1b1c3a34d838aba2b9a62cc3832349209e10e83ef2d82209a5fac5470991209e0cf8827094a08741f7872718b204cc6c18735244a13342648029004e005c21c825f02963e2c2a3960317ea1adc11a88a71f0a480422a962d1a593e2e39a813323ca1294901960317ea3e1e39386b7046a222c7c38f8b23ee20e41c487130b2215ea5fac13317ea2fe49d28bd6a4074894b0584c89b071c9c6c18d95180a1ce411a86b7111647dc41c96392d4d316639384a518b2572c6378c6717565ac435b88a72402534cb748c60904f0fbc10e96c12dbe0fbca77821d24065ba4413560b8c5e489426696e72c15209e0998727094a5a7c39b8727094a209c5f98bf7274a2f52b18c6ad2c61480eb6f83ef29de04cc10e96e524065ba691296e8adcb1c9c39b86a9111621b4b4294e7046a2f6a901c4a51b02480c6c556e181ee029ab6fc21d2dc953be10e83ef0e6e1c9c25296df114e4804b6096e1094a1cdca7756e9899a582c2a3862f2dcf005c96756e589925b8e1f79224adc3315c635855d2ce95b7eaff96c1ad5a5b0426656b1ab965ac2b51d6a310e15b761198b1e905717943a346918e5a0ed210ec3ef0d225a54b6e86bd043a20ac6519695077e12945db8c810d5a18ec23e868b11065b5643c866cad8f064420985d50e321d6a415c21d0d225b7435e83ef094a2e8c62786ad0c761a2c44188792bf630c210ec67504391fb61ee875a843b1a441f89695043a1fb455a8aa08fdb5b7435e83f12d2a12943f687272cfe0efc55947ed953e1c9c252967e843b1a4410e83ef2daa1294b6f969510561cac09996e12dae08d41df87270c6e5b1c3f6845519115b8635b96d690575a5441556dfadba1af4b4a87272cfe0f141df867b16855b763ae87570e320f742ea56d5ad2a12dc25d963b1756305c39593890eae1044243867b0df62cc413c8c39067a099423e90d2ada319ec1e18b30ac771c9c25291dd2bff1aa43568ba8950f18ec36395fa8d2319d454383ef094a58ec34896d10cf657fab68c7290e6a209cb64d69f17d51a463488c4eac77314c6ba961d97e235c4af7c7292d9151be4318849107a156c2f2961c950f19d45434ae78e4e51ba543cae707de57bcb6883f115422c145468735046a1adcb1d8a86ada30fc457e55ef95ce0fbc25295ef07e21294b5ed6bd2da208d43939684ada31c9cb4f8a90ad7b1c9cb4f8aa4abdf0fc439b87271602209c5454ae7843a0fbc57396bd2da220acb6b82350d6e5b5409987272bde0e241df870d196a5b6e44596d990725012af7c7270fde1d0439a95eeadaf0efc5df56d1ada25b562a396d38b7218aab68c7272c065b2c35b872d0cf60f143998b8b173216a40fb96cd8e6a5a32b65c67b078a2c6ab01c67b2c0558feb1f8388ad8f0e2438987330b5215ecb228654ad7b0fbcb5e8ae6ad87151c31756bdad7a1cdc39386a9111621b4b64867b078a539c58756bd8e6e1c9c25296bd0d5a228443f83c52d7e5b2ab5ec67b2d4b0f1458c4ae78e4e572c5738bab18ce1adc44588392bee30e2b50c5470c55564639083ea95cf572c2528ae729df1aa4393967f111621b4a7786c72b5619ec59a54ef8d8e2eba573c727094a31ac5d488278d5a5b1226ec1f726fa0b6c216421d87de0874b6184dd2d2a209c65187292d661cdc2528ae6992f1af4a77482787de0874b6184dd094a313c62683618e4a0d8226ec3ef043a0fc4b4a84dd104e564455ac3bf1569209e39383f1152e2a84b638a9e89bb0874b4a83ef104e1374b5a8133094a20ac64b83bf177e0244b694c97877e325a415c3bf197513761f7821d104e5a5425296b30e6e1c9c455882b06c2310cb43809109ba1144b4cc3bf190d5a1e1df8bbc98870efc64a4827894a56446218bab2d6a319c22c80910c6e1374b508826ab231294b59872723bb1cdc573c63b11421cac43f87570d7a1a2a1b0c72b2d0e1d5a10ec3f107de08741b08aeb0e6a2a643948ae715121ab425296c486c30fbcb6183ef043a0d845f68d43012235d462784a51ada1ae439a8729115620ac26e84531a350d861f796c3043a0fbc1b04adf809602ba1b0c4a515be1ca41b08729094a5acc39b96c495bf314c348cc4d0e4a5a7a1b0cbf12d9235c210ec3f107de0874348836115b62c145468adf2d862bf256fc7350d7208d422c8a878e4e47721b0c3ef2d860fbc1f8821d150e1cdc39396a5114221fc2528adf06c2)))) (q (q (ReplayFast.packedGroup 6 0x3e9e7d38b34af7708443e857b988065792bd8c52b2f615ede6f693dcaf6b0184068841f07655ece2b885d4af631ac49ee57af8bd6155abd6c5dd0c555eae2b784c6a6d313b49b484b523b15ea622a96a69fdf1574b964e3f9fde38fc2488fecaf4f031c0628420af4b080c31957a3886e120abd0c6390d155e7e1918420abf71afcafd579d877e3292bcdcc53077e329ab96d72d114d5d86bb082f0a4ff17ac2af927f0e8d5e66064860caf2f1014bcac8c32bc95e4e9229434af1f1164bc7579188221b4c3ac578f88aa34229cdd39b0ead5e3635f9684af1715242a080dcaf1311842c557878052096a93ed27d0b451c4e38985c2ae231774b885785847a092c0155783894a1702b42c6b70e4a22144539685112a21d437882d92ec559a6b349762a5130c2c94457818d6e1aa45f654cd811e5332b6ec2352db95dfe22c84551a21580e2af9602aef71164bbd5603ac06170a939d27310d15df61e28b88a95b52b4449577b88aa342abbcc55f0bd649fc3f45777a7125d4c30257758d8e1afc6c8577388b216acb815771903621c2bb7c86d10bd5d9ea6287192ecd5b76b6e8baeaedb11546a3576b846a0cf417557698a5a50a2af1d5e30d4e1ab43548bfea81b503430d576782825d962db8588abdb57b4bb1c6390d195a9e39b96a6aec31f84439575f877e32babaec3bf17715d6ea6386f6ad835b0490357598656481aa41c8a10c72520ababc63b0d7e5d56132866eaea7481c28d9388aea317fc25b85d6ac07580c2d1574f8a261812ba6c51529fa1332428c8510d15524e0148572904b0634a4944d9904a1362b5ac3bf1905582e2d8960aad675accb5a574ba692121aba4c7252d095d1e22c95612e8b591432d57438b5e30c2ba0c0c90c153e2e39b8f8a90171dbc405522f889648bab9fc0d90aa15c4e9c885a92e255cf635e973b8bba4e42b9cc89d0c315cde252922e94bb0d0c52e433f867e1bc2b9ac4a526e95cce2529386ae63109c45b435d987e312462784a706b95cbe1a19488ae5b48042e1572b8b624ebc8f556df8a5a5b7a909c4510a5216c49099560909f213c41c9560ae531794b17489d90c62272b93c52d0a523472b92c5dd07f64e22b91c45115cd5c863609536ae3f0efc658571d86861bc2b8dc85911255c661e28b8eae2f144c263571588a247aab89c5dd0c315c4635e8756ae1f1c6c3ac570d905220eab85c55d0b855c2600a802908e1405e80b86a70d5a2fbab83c5130c155c161a193dca8fb021c04680c1019e51f2b81c55b15cd5c0600d8229058a0372b7fc54b09d95bf62968531185d59768f985df2cb95bee289851527215be631d86bf0d195bde2f285df18b9185e06486048c27184c8a686172111184e309861121095bd6843914b0c2a4542b79c37906f600aab78c64504515bbe18c8a24addb14c48c8566facde13bab75c4ef01f61552b74c31f059d5b9e06d8604adcb1c8438c96e3881e0edab5ec439098d301eb5e86ad0d4e301a6abcd570d561ab43538be28ed301643b456df8a522f62b6bc5eb0e8d5b4635386ad17f55b2e1df8c9cad930b6437856c58cf20d52b3ac55f2ce91fb62db87ec9b071ce46c156c18d7a1bc290bc5ab242d5af66cc86b318095ac629886672cd7531c8c84d57acd6355c35c8c02ad5b10e4265566b8d621acc5f05603908a213aaf1d5e30d661abc5fe55e39b261adc6014cad8092029a55ad16122de123475c421d843a2ad2546c1f70c351fb60a0858c843b08742b487ed0b664f9431585872cf632b48ee47ed843a15a42ea81792b6a1fb433a83ef07ba4e245468aa118c22eac63395cb18de07dc35b872511561ec4aed812b27a216a4b464a8d843a56d43f683ef0cea578c57b8afd151a08d42db8acf087e19ec12c85af08fa4302af1c5690baa0f749c483ef02f2578cb3596030d6e5b2ab35d66b0e521cd445587b12d5a576ab35c729180a365411a96ad2cd6576ab56c12b2cdb16dc9e855e38cf6578ab35c7ad0f6647dc3a0870d071132b62848cad098d2fd657e86b715191fb610e87ed0b6618ac284967b17ea131c2b484390b0d594e2af85c08fdb1fb455ac21d2dc61334222966a8fdb08742b485d5156a1cac3f64ab5843a15a4b358ab52dc6131a55ac21d07de19d455a86a90d5a30045fb8bd5087e179423e85af0b6e45ca55ad6530cea1cdc252966d08962ad439296a7a3b6539255acc6b156a317ab36d69f0439594e10e87290e6e228443f888b10da15a42ea86752d3659b438b872d2ca618e4b4f844b0ca55a7e2b49666aca70f8c1f083ef2cd60234b29966709c211a4015867b04b25694114566d87c20f7425287232d3a088cb33844b0cf65394ad996bf2cd95a1e202874aacdb2e541e18cbeaccb08d41198b16aca70eec52a85e5147958761df8cb8956b179455a56158e220e229d2c04901f2029a920c0db2cd9328e8fb886d0712328c32c51e58ad24792912c6a90d5a2a2a901c7ab035147962c393d123bb10e4a7c4ca3889604ac2c54883910621e433748278ad21d76029804f0b150876413875d189e08741f79225099a11142238d7d19451d7610e83ef2d8247741f796df104e087491284cd088a111c6be84a50eba1af4394967f2c291d76912875d2c3a1ca425296c90d5a47928eec827189a1aa439284a523ba1c94252969f18a5479639487372d8a) (q (ReplayFast.packedGroup 6 0x25ae1cf934492cf040402f81ed24cd258e045832701b9248608781c503091df616882cd044e1a7204ac0950efa229248cc1010c465f5236fc6990dbd244e81b8fab0b3a40f2488d07f20f216747da49078c821a7a47dc6cb0d3d234e2cc9423309223ec1dd85dd239a16dc9c8951d1226234c48383c5077616642ef951d01aa034c00e800f122211d448c867b0dba259c4b18531149e400a48cc3bf12012446032806300c219e487d890108fa3fcc1cf90f0920f0efc4c848d38b32508cc2488fb077647342db85dd2722547448985a90e520354069806300c23ff41dc872106be234c4da85df0ab60f1439d89e7121a260433d86790dba27d48f686371422529a469d8491ffa1664a1188fb077647342db85dd27225474489875b2846018c03083b906be1c8450f83c5077616642ef951d0b521774394800f003625ac48389190e7626044b889632abe114422a88d312222484710955492e3156c87d892108aa18dca53496b877616642f185df0bce54741fd80d501a60344032806100be0074007867b0cf21b7423a867f12ce38fc8f589630b3a20d4298853312ea1fe44e6925d25fd259e22a8a0f23da28d24b1c06500c2017c71f859d22ad244e2ee939101aa034c032806300c227842ef8a1912ce265c1dc8721078a2604489867b0cf2258c516496793c203540698065003a003c1e089130cf219ec527847512c71b7423e853123da283c8ab48fbb09223ec4b5895d8b6e473247dc9630b3215d44ae89573092508c00e800f077617742ef875712e21af4a8e8967089611d48f58679107611f447d887b12ef0994339496780ca018c030805f0776259cc22495db092508c2cc806300c20ee4390895d11f60eec8e685b70bba177c3ab951d0b52258c4b589711302259c4bb91eb2a4720dc40a498181aa034c00e800f08ea60742e98675097e1b724bbc06500c6018402f89671c7e1674a91849e92cf0354069845108aa259c4bb91ed0cea1b724aed8491ffa257439d91cd0cf619e42db85a9130225dc4b1896b309f1abca77c55b29dd6136b8d866ca91f0feca47584b86e60ee2c24c0612846166403183bb0bca261c1df89ad07720dccbda58438bca0eeaa97c0e1289f00bc8e35423877616642f2872b0e5a261c1df89aca69f04342b185a2a3e705f48f950e186c60f4a7f5c55b0b3d3f4e1ce90e09497019403180611fd63f2c3358fe2948b0e741cd8fd2947b04cc2bf4a1f80c601844f6c71f0e2e0ee24e1d4010ce12676019944f269d246ea11806c8b3361242cc83bb3086246c03280630b3a164c87985b70cf2287c4f6806500c600740078a3d08ea54ba4bac06500be018c73b80d501860074007867b0aaa19e48788475092e43aa2ccc3bb0bba610c48d806300c26124c25899d0b361cb433d89750772291433c872906be0dcc51e89ed138618dc39d847d0b321e4c43d866d2a761af49c88a4ab0970e7cc24d84312360354061806500c2017c00e800f0cf619e4c2489ed0aaa3fcc720849709363fb47fa85b708e9612623e89ecb08f20dc86d58459c7e0e7c2ce90eab0870f141e189750b362672c20c32b28b25462204c1cf08114b561cf92d4814b029427757a18d525e82bb1c6a92ec5539635494e4812f039404b536581c64d92679c73519e5340e39a8d02b07f1cb48cb45bf8e7216fa3f2c0590fc94d6e192935ab07b0e6cac3583b892e00d40355219808a4862b1dc7252c753da63928f68a7171cac9c58756b07320dcb8a583780a211c2c1ac72b232d60ce0829276b06316d42c4582f868610b29ccc6d1273160b619294408c5f17dc317582b8bc21fa2c14c04d00a20702c13c087011a13bac12c089011a1762c11c0cb0c1652dac10c153077102ae07a80aaa0fb41f4890842b210d607e3d08772b03b003c00e8470b03707b420f581984ea0ecac0bc1df038160562f288c4a9a7050410185b50c5a07049af8588909f213ca6958138d9e601c38057fb855e0baab2cc46709e1340e39d87371a0533ce39c873b19e5458e232856b0b15440e8b1913ea15359641664f338d7214a4a144f29811a5fea78bcf1722063ccc16f90ae9e2f3c5c16c82e31e513c5e78b82db21512ec620284031761604620183d2b01f175cc06c50d0c15602e06080cd06a5458e8b1874522c9602618f82d0afff036cbff5807863e0c9434f5805863e0b32b9fc0c52e7d4a4e06b9292b0075f8cc00c32306a55ffe0648352affb0864169519f855e467abfdc43900555fe606d82ccafef11142625799818a5e62bfac32d04e95c1eb8385d8afe70cc437157f19d1e44a4246912c831306242ea57efafbe1c8abf6c40318e55fae5a483fd16b12cde2028b36afd3571c0b657e7a24242d416c910aafcb048c39157e3818e031420f53bb8e4e4eeabf0c6a30d9e0b32befc36f06e200aabebc3752fad5ed603180d32f695f76bec8700afb707ac0ba57d9818e032437157d786ee00aabeac50d0aa15f4e745859d1c755f461978274af9f14a431057c38bca5f0a943c4030fd24a1c1ea57438b565d0abe6c55f0bd6488abe5c40318495f2639083b4ab9f100cae783d4a7071ca49c157c78a56460a83ec425084e41f2be2c40307a15f0e2f58d5caf835f04212842b21115f06891842720fd04762948d5a8237046c08e8722af7f078430541fb840207eabdec1df083d) (ReplayFast.packedGroup 6 0x641cc7b591db212017476580f3051a00cc036877124a26474763830d041a19ac1348edb072a146c28a8ed91da6512c0ea81d11d7e5054760591db2123b2c079828d006601b43bc876d32363b6c28d8ed90b3a164475f81611dad646e765828d01e60c442f486eb28ce0d2c16c8ec8b233055c75f5917819200a4243591581fa03fcc89d8fb1d85644610b829504e9259e28189671db1641ec83990f82be3afac83c595320d6436076806cb2170c3c76659098922123c70f990782d63b5ac52c513314964160aa83b6b20710fc7685901886663bc76758ff810602147648ed30a12509ac2cc4e130b1259e27e84f71da63b540468966a8230e5421052b3866227362128ecc903b4acc75f45e99d960c44079827d092219ac76386eb09ee369414b8ec5006601b43b887790ef620743b688330696273429f82d70d720b642128ec91d9a087ca0891ef1d8219fc04086c9136a17a445b58fd9d9e4cacc7dc42b1d9563e61408ec4b1ef10ac76158f587b60fdc8f3533789f603b414886eb266e01c28afc0dd27324cfc28687009d4f63d4753849122bd63d6244848d1d6d135e39b84d6a6db029c2784fa596fe100c5a74cef997e0ff467f4bc3880a100c63d4bb197622f0c1fe8bca89af1ce439d8cee89ab135c7d284d51da9135e26b84d11da54bae07692eb26d9043608687e4b1e717ec99f547981c251e2417c4d126da1a1c417881f095963c6028814aa6db13449b65347841a4d1ac53d8a716b963be023807aa1cf141c4594a45948a439ac76d7f7098a632439158eb83fe18b2c74c403080a31e2304c6092cfe0372c73c12503295fb620297ecb1cb329c1fe8ceab1c7157c2cf58e18e6a1cec66a58df87e62ecac6ec6b50e4a2212c6dc6b51799636623a843909d9635e2dc8602b1ab00540148474b1a707dc9134f71819603041044a618e6a1cdc53049cb8e761cdc4e54f058a5a188247cce810e3a609246bc0870112070446b88f91e0a6342776c2af011a021c045808901223c9c77684a702fa272a77dcefb1ee1634649498c31249608e233982690a3129c35588510b8159fe0679822a9370fcc1a950118e4a59fa805c0e1005e01a49968776a00b05f48084f738dc21a827b6cf07034a402a7b1d49b1ec53c067809005034a3dca723c1a51e05389e7238f6c9c4b389cc688e2505b238a2c68c2db05be398ac67c0cd01961062c66c0c12661632e0458089081e2bc2740c08d01161a8a737ce6f0d0e3a02730c58508e925d64948975055e242a713ce271cc20b8c74158c98052009c1be4e5b88ce396c9e158c7804e15bcc62c5d926ca174ac61c08b011a4c2aaf4c46d2bd1630607c80a8b17f191412093c2b17b16a48e65291a3e205b217bc2f724c522469488890aabb14c49e7955cb17750d4337822b04c60a9ac5cc4b90d3962de2e791d0b16b2cb462f8231174d5996b328bf7045e2e22c59c4e301f614242a95245a48a194ac58cd1702662b2ac57c4e726d562b613d82a6b15718dca4356a78d525a9ac54c1ed0c59629e592813314dd629622285cb0999628e08d802ab14315a42c4989f8bb255f42e9589d9cd2124c85f52f9802a4be2c4dc049015d626629586f6b12f119c2c3582d8a3660b2badc6af051e0a44bad865aab8312fcae05895893a548cab0589396260d1c5f7589181da03a483d531ba7224c6c903527da4fa1fa2c47c55b0e9617942d5927caacb16d42c65515886612b4a8a845e8157010405552738aba18e422c9565094e49cac46c0510b0d47f686d855b23f9622e203836507a162263618556b10f151c2745885834e068477557c98e325f22c41c32d04e562061578cc7094e332ac3fc6d90dba146c3ad587d86560b52c3dc50b08fd403e22995649f0718ac082862c9e171c9c4424ef39de606940d08f0a9de73bcc0d3900e9edb3db47684f659eca3b1a7b8ced71ee2068c7c14f759ed6068c7be4f6d9efe068c7b64f659eca068c7ba58799d8e61de3358ed0b0eb009c0ab47818f0230541178bbc8f0308cc1188b9c807300e41718781012d618e0199862b0e700cc0354fdf9fbe38ec2498fdab0e3008c239586fa8b20b32c36c1e507ce4d4ac35c5bb032d61a621e8472b0cf51648f3523ba4764d72c32c1c91f59618e1468068b0c3041c2a9585f8d661abc5ea585d818a03642a9585b8246055ac2cc5092d79615e0ca98538026614ac2ac36507a54d960f381948f0b020c0408eec8573083c16f82b90f0a4d92c29c02708e56146014802706fa473a7e1c39b1f853f4e1cf8fd2adeb04042aa91f10a9e142427746138c265bd2c24d26d05ee08a2c22c21f064e09cac0ec325255e46f2b86d56d28c6198ab6ac4392e2d59de28384fb0c315556377957b2f4154762fb85d4a9070cbc13c54738bea59dc2e954238bbe186a9b6c4f50a754d16029825ea58b1c742ea85d9088e5c5a954d4730fd1499e28984c4a1f714ac22986ef298e559281bd36d0cd93ff62788555097213ba7d5c3fb04c60ed27d3c87b1195388626185d296e357949389434949f5b544644a3586ca4df41fe87a90ff20f4a516c0531e5128663929482911f16ac447970d21b528465b286bf16cd283e3588b7093cf3e9c1e283c3183527860ed8194939b03cc962400d886600fc00649b580ae4aa24c0d22904ed25d60458087060e23e24b8c21704e5))) (q (ReplayFast.packedGroup 6 0x7ec14d82971d963b14c83c0eb30c5439e0fd829703f63b14873995ea82f07740ed9906a1cf439c70f8033072a505c07580690ee21e644e681e903ca641ecbb8ebea4775064c89523988fe3b42873c1fb05c35064cad8ec283f707ec0ee8ec303d264da0fdd907018a005403d8ebf03f6439c75f41fb81ae09d476181df1d9a076ca128ec1282e036406b80d1019636946d3820b0442085c10f8ec51d920fac1e681fb14da06bc3d9874105c20ad491d87d2a1cf439c76d9907003664da873ce1f01d2070c873997b32c6000400180330fca3b141888317326e3b2c91c8ec8b2c7505ccbd80e90386658c034800728c9658e02b9417038603a4cbd91c7247a3b0418e81e51d99505ecb1827d018a035ca0b596381ae387ca2a9962b25b1674768590781ae09d2873c5050a0264b2149c27d0526077c8738ec285273b34c838292b2df65c476142939d9a09f470f82930002001c058806932db1dc43cc935c8527387c766831d326e3b0c0ed81e11d823b64283996d00663b14149996f01d63b2acb6c1e11db2141c18e827d00b2070c91e80eb32bd439e0f28ec10102656c70f997d32da439ccb9596d83da3b6428381e51d8250940e180d901ae387c074997d0b3a65b4768597d8622657acbdc39501ae09e2cbcc0810fc965de9298ec0b2eb10a47665973842e3b12cb8c4291d9565be088808103860e743f25239a4721034a1c596d81021e1c01a993b8c0e3b3a873c1df03da3b0c8738ed88037087c76482171d8a00a4010801b26763b442ce85951db23b5c28d91d50eaa07b4459945132760422cb5c1e902ad65a6a0c8ec3075664dacb3d46332c70a3c762594584fa147c14e829b052e387c7658ec500666514768849109ee64343b887cf0f32203ccb1991d31ed658e765832f0dba19fca0d8ec9231a566c1ca8ed3086a12cc2dd99631d7e65961d589ccb2c7018c2ca859d24a63b5c76c8ec103ce258c302862502116516019851f0a32181cca28ecf0cfe125cc8687710f9e203ca0d8ec92b363b4c26a84f5086612b2cafc29b1d95651619785190db96456ca28ecd32be3b1c1969915053a505acb0d41931ed657ea0c8ec300be19ac76d98fd1da6657c07f98fab2bf02348ea9956b2bb0a94951595b853263eacacc01504e9655e2ce8ed8b2ab0e741068281063209a4ca9c7cb0f92478c930800702a16516a0c9926b1f30e7475f51b3b1f246cac83c29932895066a0c9906b2a30c9494b541981fa5064763829d327e63e600b807aa8335064766995128323b3413180fd02d663bc03d8ed71d9e057c00b98f91d7e0ecc1d18b39092a46bc76a590fab323b12a0cd419321d65461529945884a3b2ac87d90f320f641c768590f80be03f4a718ec923863b14ca282a51d960c4c106827d04c6077cc8782690f8e49aca0d99511db61a1cc95594580be03f40ef826300f6004400b80dd0662540e76d848730f15066a818ec7053a5062a81c5111da6142c76a851709e6017c07e81df32a23b6ca818ecb0f2e4cac15298f93289540e18d80fd23863b4c0428ed91daa0a140798ec5041a098c0af990f1d7e09a49219502b2a30cc499d851900460372c87cec7073e643aca7c4291d8565361e68186b22f071c0e498739d7e5f961d58ecca56b0484bf248b3820e3b54c9780df01fe387c0818ec3329a3b1c04180c9018e4ad4768991704ea09ec13e88b3062a3b341d2c3a5075a5d2a95ac1031d8603fc70f81c70106015c0838ed501be032406284910b3a61cc76c87710ef61dd4432883332520c5c7668edb260a1d5437292b50c1565360e3831325a164662ce9918b29707540e58ebf1d86057cc8e8e1ea37f13e48df5949a5a23b1aca3c67f05a965160b58ecf09d650bc76b9943892a2d6ac7cc04531f1650613e91c300f63b1400b993f05023b1ac9fd419090d64f637d86e0b273017c07f80dcb26f109c76654898922124c76a86231dad1f36c9b8ed90b223b5c0b08ec303964944a78839500ae037c2138ecd07563b1c14480710ef620cc3e68865001209a23e6c0df019203140618da51b4e0c3495f831b1daa18543e685390d625222c9bced90b223b5c0b08ec309223b5408398faaaf7041c76a81031d86037c06480c51d9e50bcc1d84970ee21dec40788332af614e42dd860f0c2a181476c593587de61f2c94c083062a4982a78c15500c20e5427999371c3e53c476b993532723b4427e850532523b4c76d8ec7011a0cbc06e593989e611faa78d933326e387c279815500c261ec76899390a0613f42828ed91da63b6c311993d011a182c3028ec70e5e172c1d4832f0e460374a7886950a9661fac9ec51f02aa0e54c9c8ecd324e01840b0942d32523b5a95fc30d06263b2c95f8ec8b277143c3aa86230c1564e60aa806109e613f428185051da63b6476d808d0eaa47543058623326964de0af992f1daa649c76683a7075e64dc768850512ce0cc476d5937a69246bac9ad93102ee0404c99d92f1da964c6a16992f89ee13d4c96ced1325710fc7695929816a02f4279849309fa14147698edb011a037419583251d923b2c10882870f8b09a43e28070b24f109c761541fa39e507ac7ed8fd31f6147c252932b09d650bc07f82a5238601ec5ad8ec5002a0a04ab58ec6b24b0c24185830d1d923b1c10f9923853a09d2c90d9091d8663f624498fcb23f) (q (ReplayFast.packedGroup 6 0xf3c341c5970d064692257d5871d8e03bcc9b8ed5324e3b6a204d5871d8e047c760840903a23b6428d851730ee3b6a204c4f32b0e3b1c02d811f1d82020417080bf0f221e9441184091db612bc28898768b7f0f6c16a44af823e3b0404082e109e6561c763805b017e1e943c8882308123b6c08580251da612bc16a83c92a0e16fa257ced31db613cc04082e100b61e44411867f276a12bc2de85bf9db2145cc3b44af89e6009c00984b3095e10cc26784731d9d1026279810b004a146428d85151da23b6476985bd2a0e10d43cf43a1ab0e3b1c02d811f1d820204170810b004a073cc87993732c61e941d084f30a32146c28a87911da23b6476988230b7a541c21a83cd324212ca1d0c01f0032006c06e99630f4a643cc9b811f1d82073cac38ec7024604840858027004a656ccb783a11da6657ca8c91d91d9216ecca643a1804e643ccb7933b1da264dc08f8ec101020b840e795871d8e016c0908123003e006400d80dd32b61e44411878f0faa658c40287a5021600946d284352f7654643718ec90e861d3c10883cd08120ad439187d1030e0e8431a86ad0b7d5eee02d801b0cfe12cc2dd99730e461a5cbdd59738e9e1832cb7d90f326e047c760808105c2073cac38ec700b6009c0908123003e006400d80dd32b61e4441199630f4a042c0128ed932de3b4c2de9507079a3b24a8c99718cfe12cc21a9946b2df3b04caf99678baa1332cafc05b0cfe1a64bddd7bb1d91656ecaf995b1db1657e00d933b1da213dc76a995f09fa3b4acafd95f0a961534b8b86cb0c15658ec879937023e3b040e795871d8e016c04082e1017e64bc013990f023e3b040e7808105c2561c763805b326e02fc00f8019003613cc06e995b1db23b54a1692c332dd657e36e86e10d2a65763a78722b2b7140cca3d33b1da164de00c801f0036037c07780dd0a1e3b52c93c50b30ed648633f95191d91643e76d958730833b1c013866b2bab120c768558782a6471aaabc29d1c3e4c1e14d85e8a38f009413d479f89660f24ca34351852e3b12170c309004a561c13d8377072a1e7c76d83512b0e02cc184802504ea09f414d8ecb06160c3c7648ecd0d2e0eac1d687231d7e049c76082e1238e00cca2a8ec48f3f561c184802506223b2c1d8c29b04e90d46ac383511db60c5c76495d5063a555a1a8c3510a32146c7688ed90f3e0094ac3830904f6048c1d883ab1d9a6104983590b8922648470f4351ab0e0c2400c801f004a006c06e990b05aa3b241858ecb0dba0d4413a590b803e0c2400c801b01ba561c012827b0dba09d43718351081e642c76551ef87de47bc1f555879d8e0c641898ecd1d920f6c763801b06120c6476683131d920c6c76d8027004a0b5420c93a306ee1d54a128ed902464cecc968ebeaaaf0f6c76654258ea21a5c39154178eae1c5c34e53338052120a983c3151d914c0e21381031d854ade077851f1da6135427a8538a543146400d8325327200443cb5277864a49da94fd29f05e707540e58ebf1d860584179529f892203bc282805d062e020c43287710cd63b1ca318ec50066659c03642b781de006c3ce8e1f09224a7c76383210536518ca3394eb04ea0d5c7628ec90a36144c10582d700663b6c76983170d0e0adc3e98775051e01b294fc79d1c3e13dc077805d003619ac76d851b064a1b74982867f1d9a4a7c95e80dd1d92022410887d11d814a7e18c80611d7e074c968479d803650641528ec3319a63f47698513256e1e74c9c51bf864a0a62149c1010a1a0a4c768805f0036658476582a5319a037495b879d864a3b1c14cc66b1db50a4e98380170f2e48ea0e1d33b1db503be07680f10525006e00d8ed101b211fa00dc01b1d8e19ac76d80ef1daa0a6475f81dd1d8603c40f18ec10102070c00d8ec700b607a4766831903d63b643ce8e1f092246fc372928f81b2035c9c486e08f3b0a6475f816305323afc0f58ed905e7164476b429981de3b5427b801b1d8e070c14c8ec301e2167476c81ed03ce3b34760942506320e8ccbc429983c2655a077c2991c3e5064761801b1d8e1e74765830d01de0bca3cec0d732b90bce00d8ec7251e3b64981929f0102001c76081e303ca3afc76682f307461e72947d28f03d63afa947c1e71d8207b4766801b1d8e0e8c947879d8f3a4a82981c503282e3b42950c01b1d8e0a6470f92e3321d4a7e14c8e1f25c63b1400d8ec700b6070c05f878f23c6490c950929f1d7d4a8600d8ec703d23b341cd9598a53f0a6470f92e31d8a006c763805b03860bcca1281e532aa3b32179c01b1d8e070c999429980363b1c1798ecd03d2079475f8ec10532478c981429985e63b340f68ed903ca077c76180e9253e3b44a0b8ec10102006c763805b03861ddc9508ec5053202faa0bc4ff32550a6600d8ec701ae0c4c1868298a53f0bcccad8ecc8f3f167475f42f385e63afc0ee992685e7006c76383a30632070c17994171d8603a496842f380363b1c3cf92430512006c76383a30386035c8fd9587247e03ac76282999d923b2c179929e83f71bf42aa401b83f664dc3cc995f1d960a6400d8ecd2aae649ac7cc0d9018a1552aabc1dd31f2505a873c0ef01d60a4e76194191c3d006e87381fb03d23afc1498edb0036555acafc42b084a3b0c0ef8eccb2b707a40f699571d7d64de0fd8771326e0b861708e1eb26f) (ReplayFast.packedGroup 6 0x6401080110046023476984fd2a263b4208fc0633291016e7618ecb32ea3b0c70f84f30036016c3aa860b00364dec982405b865e0cc4763953f1d99006600d801f0032009c02d8ebf056a3b4408f8ec1024a049c17084f30a0a140c27e84f71db63b647698ed50b9e133426286950e461d3c8da95771d865e2c197832506623b1c7658ecd052654fc70f42e1864e3b1c1e68ed9056a3b4417090e7084646fc76542e1856a3b4402d8ebf0b2a3b5c1938ec7079a3b6417081c703a63b0c766878705310b8602d8ebf064e3b1c1cf805b1d7e0b84085848107423b6c1d887e487430ad47688327074112061938ec7056a3b4424080831d920cac14c448180b6120475f432789560c84765832d1d9a653c25583271d92020c17083211d96439c02d8ebf00b20cb476681d30f22208c1978edb01b60f3476c811f1d820ad476885951dae18942df91d11da616ec45644ab8956387c012992289570ad4768805b1d7e165476b84ab079a3b6421182e10216009429d84af038e074c7618ecd0f0e3b6c25582b51da2009498382748f0f146c3aa94508b7f144cc5b453b856a3b4424883cd1db2047c7608027003602140008ed300d6144c2e784c50ef6181426788330c1e14e2257c7e5072a09ea255c3cd1db2108c08f8ec1056a3b4402d8ebf00b20b8408580270032007c012801b1daa4d9c2868ec301ba071c0808e1f0b2a3b5c31186050b76173c7698085086a1e243c3881f006a00cc2558ecf1d8a133c9aa44238032007c00d80df01de03742868ed48763047c7608027004a020c0428ec907623b4a1e6c05b1d7e0ad4c9643b18a2a1a6416a81930999047e15a8ed100b63afccab83cd1d9a007c3cf8ecb023e006400d85bf01ba14ec76d83b11d8e016c15a8ed11d7e1d5421184f712ce50b470f8ec32822226a211c53b1db60f347668755003e1e7c765811f0032006c87385bf01ba016c75f81cd01020164170810b0f121e84257839508460f240c385bb2f3112be3cf8ecb21ce12ba1e6c79f1d960ec4763805b1d7e0e8c1e6479f8a763b6c1d88ec700b63afc0e682e1003e006c19299370b7e64e49688e1e8b7f14ec76d805b1d7e0ad4768851b32ad0f3608f90e707623b1c25782b51da2016c75f8019003e006c27984f701ba3b54080942d1c3e54fc761411fa1ce14ec76d83b11d8e016c75f81cd056a3b44170810b004e006c06d833106563b3476483a3079a047c25781870a0613f42dd8ed91da6133436b860c8a7761041d8c0250a76439c7658321076114ee29d805b1d7e16fc1968ecd073a12ba2dfc5bf1db6016c75f8179056a3b44012801b04f609d41bb95570b3a04a476a85951db215c476b87518a1a188c30245bf8102016c75f81cd05c2016429d80bf23c6042c012832f04f60e540a8453b856a3b4400c801f0036141428184f71db63b6476a832f30664b0cc8944af80b63afc04081cd0903042c17087e4856b009c15a848688131b9437593051db50f3e01a80ef25d614ec76984cf23750ebe1f38ec8856b0ad41ca805b1d7e009406d827b073e3b1a15ac4810a2e3b6402d8ebf09e607542858ed501de042c17085111da602143f2412380da0014134411f8f4e1f543d187c904220e8c15a833d04d1016e01383af1db6651c09183af1db60c94765832f1d8e0a141988ecd06563b249948123075e3b6c1978ec700b6047c76083311d9a0cac76483cd04220c9476590e7079e036c04082e10216009c3e387c924d61e8493082bb030e13f433f84ae875f048c2048ecb06420ebc76344af8b761334769440982460ebc763832d13990ebe09180db004e0eba1e7c12301b6031c08f8ec1004e006400f81d1039e3b6476691d5065a540a1d7c48730ed048e0918ed108121202091c1231db6561c1d0c66b1d8d048e1e7801f0032006c20480dd01be0e8476695871d8e016c08f8ec10102048c09082e1004e12bc2df867f0ea23b4c1d7995b0e461a5c2108ec9072a084491f87c70f9249ac40f9261057605fccb843af80360e841d78ecc8ea31a541d787228b7f12bc20483a12fe63b32257c3cf003e006400d840901ba037c1d08ecd2b0e3b1c02d811f1d820204091812105c2042c01380250ea21d543918ed903a21a0c76984ff0b7a02fc3c787910f4a490c4119507079265c416a8ec925e248fa1e7c409004e0f3c2438ed0879f561c76382992b0e3b1c20483a11d9a0f3c76484af0dc21b8c37d86f90d323b2c76a8ed3050e387ca0c98fd1d8512be0908123004a50942df43cf804e047c09081230812007c00c801b01ba561c763995b01be0e84766805b1d820204170810b075e1c8c25787551db2074405f87910f4a208c1e78ed30d071a54cb344af8dc21bec1428eca875f1d441d78420879f36946d384350b7a541c25983cf0d121a0a204d5871d8e016c08f8ec101020b840858da51b4e13cc25784091d921f443cf8ed08fa31f4413e95871d8e12bc2048ec909e6032402d811f1d82020417085170a22146476c8ed31db607442de8791104622bcc8088058512387a3e8d5871d8e12bc2048ec909e60e84766811f1d82006c3e88ed10a2e144428c8ed91da63b6c0e8868724b91f46ac38ec7095e102476484f300b6047c760808105c2042c6d28da70f3f19ac76d851b0a2a3b6476981d10b7a10d405f87910f4a208c33495070966))))) (q (q (q (ReplayFast.packedGroup 6 0x497476643cb806a125cc864351822a61ec76842b5838e3b0a093d30d1db1048e08a8ed102463b6c280992a82470ad476c80ef00da3b1c18690e70526387c1438123079a3b3408a8ed100ca049c8ea42b581de01b4763830d21ce0a4c70f828702460f3476681151da2019400d84f90a0e13fc76a8edb1da60cc492a41238032006ca788156822b01b4763811505323b5205ac0b51db5045623d80ef00da3b1c18682931c3e0a1c873801b0cd6048c24884f71db60454764808b065603740308ebf06a2234415a435183a60f2c766411580da3b1c1498e1f01de0a1c18684f7092219ac76d847b0246084408a8ecd06620d441e58ebf267202240468ec11da6074421a8ed90eaa5fcc211867f0fa6208415d817f09650f2e198801b039a071c7608ec30112551406e435180da3b1c04184f70526387c24880ef061a0a1c87382b580ae0ad208ac06d1d8e084408a42b590ca0ad208ac2931c3e1244077806d1d8e0c3414390e70f8a01b41cd8ec680db01b41968ecd084a03ba036c06301de0a4c70f801b022a3b5492a8ed306a23b44148806c86a3045476a80630036142c06e8023235d01b608a8ed500c603bc00d84a507963b64286896301ba3b2405a8edb0d0e12ac05a8edb0a1a03bc1498e1f0aaa52240368351121d12ae05a8ec921ce1b943f186a11d8a0a5c49443cb81de006400d859d1d7e6594c8c42b58ee201c208ac2b51da203bc19a82931c3e006ca2a8ec500660a3408a87790eda646c2558275079653aa255c2b51da203bc19a94551d8a0a4c70f828d006604543bc876d32363b6c87399450dca0b642558ec885b30c2c16c44ab80c603bc19a82931c3e006c4b198fb323a3b0a15ac0ef21ce0a4c70f805728aa4c347628ed900660a3427c82b51db64ccc188827b095610fc769808524790ad600d8519056903be0778eca853302d414c42b789c2154a08fc29310090456248990c81df0a4c70f8019003636946d3811f1d8e14fc13e82a11d8a00cc2568ed10cd619a476d80b50df64d6c76a82d701de124427b82b70a76643476c87710ee6494440787bf307a5124766838109aa14547698085086a26742cb859d32321e4c38a839510fe045491f878889ab19ac76d832500361b7433f92ef05ea3b22256c4ad1daa50ec8dc843f09dd12b61498e1f0a7e0a84762803304fa1e3c27985110a323b4c76d85bf0867147c24b84d525d610ccc8686bf0ee2203c256478f8526387c29f82a11d8a00cc08f8ec704fa006c3038ecf092e64343b89251307a3b3419182b48f135d8c2de84b28a7f047c76399511db619ac768843f0a7e3b54a1d91b909dd14fe29f831f05ea0d4a29fc0ef32a23b6c08f8ec70cd63b4421f8ed30526387c764853f0b7f5e8c767453f8d0e147c2808035092e13542199515105e193497e453b85060834019990d047213f63e18778856b019406e8023090d047e14d8321056a0a6ca338ec9003613f476d832129d6047c76882931c3e55b4248929f1db2144c3518ed30d0e0a4c70f94631d8a0a6c1478b6489fb0a6c1909296823f0c8408f42f3a45209d216cc2d906950a4ea0c8ec305260a94c7d4293a476506476198cd05263b5407784fd1d7e071c02c80ff0a763b6c27d829f00f63b1400b817105e63b44c9f8ec7073e0c6cca9959885e70a4c1798ed48a770a4c76a94191d86006c950853b1da263f4769429389fa3afc1498ed90b7e3b2c29f992c8b7f02d476d84fd1d7e5064761810105263b6428392e31d8a071c02c805f0036439cc9285bf0d120a74763839f2b3265543e48ecd31fe4982344c101236516fe27e8ebf052664b476c453f8a16559c3cb453b8a2a0c94c9c44fd82c63b5c27e8ed10a76164476c453b8a763b5427e8ed132c23b2c07f879c8a7713f400c801b02ae02d476d996930f113f60b18ed7087e13f4c3d8ed489fb3b4c28f99611d960a9499580ff1d9e13aca179941328512be0ca8ec085e7058cc8a8ebe82473b4476381231d8a12bc14c4123861a017407784f30192006400d866b1db6145428d8ed31db20214c8582f30f1e2194921877132320e5409191c31c3d12be18683350a2a3b4c28d8ed93216021407784f3323e387c019991d136a072c76143cb866a3b6c28a8ed30a363b64042820b00ba03bc2798019003636946d38263042e087c7628ec906160b64ca5878f25121f54a0d86893232165c2ce936f1d7e0f2cbf244ab83aa075cc39448189020a6cad44481a8c63b1401981031d86041c76a805701be645c147806905361dd4a33992f1d9264a445998728887006400d85951d7e0eac0ab4423850e439c3ba8070838710dc873853f0dd6070a1e6cebf03a620721d8c43f235e110c34e43a18c82198a036c03321ce19ac0368ec70ee2018c3e7801b283619ac76489631d8d0b8608286f90a1e4b6a05ac0b505c10c9e1cf889a85c3147c170942d32250b8676586f90a1e0b8495991cd0dc10b8637c850f0aaa3b2c31498f6816b006c2878107064a0ec476393630df20b842a985550c4618a476c8ec303960e8470f83271d7e018405a85b329550ec614d94ea874364e41529330864f006c07492d1257e0c4caa18ec885c3143c37c91cd23790ad69518ed4823f0a6c9998274817b63d4a2340bb8396512a05ac10724ed016e70f80b5017602f408f81270036016c19292c2824f) (q (ReplayFast.packedGroup 6 0xf366bd85e51b090f2e11a9402875f009c26243a583ce5d3a1d1c7190e420eda1a8c47d0ce50c3eb5f863b11050b6675384971d610aee35786370dde531c32942b5a76a61a434e4299820e4722149c6b92d5d084635396f884031afc37741cb855e622a0e1c1ed0c15049e16186a282475374230811f805619241658115897e1a8a077c0a7018e03ec8f682ce817b13bc05ac0fb014d01c63938fee80db1c7c38b83b480d70cc4a21405b83ca605a00dc4e327b2005cb4b4019809a3ca2004c6d90dc21454351400789c602b2002c4e528c100061498007000200140e58ecb02120c4405a4007800200140818ecb061e3b341888edb061a3b1c0048ebf000e3b44221859d1dae1e1c76c400780020c3c766830b1d920c34763800501920e948c64001800a0004c9880010526006c0028109000e3b4c00c9902800f002475f82930a0213fc003401b8002001408399328033002475f8005052613dc28285031daa50b4003cedb00b63b62000c2931c3e006c763800104fa0a441478ecb1d8a085cab54003818e09e2000c0091d7e000c15a800300e21de43b687710f9e002475f81d51db20734760800100363b1c05e806b1d96001400c942d000e3b440778ec5022a01b47644115800a037ca0d82d90cfe1b94375941d1db503be002942d00123afc06382931c3e085c2ca8ed704ea17a43c38eda800f002475f81d5024d000e000801b1d8e02f40048ebf000a037c1498e1f00ae48f400180330fca3b141ca8006817b006404180811d923b04036c21f0179006e0368ecb023e00040048ebf000a031c00d80ef022a07340ea8ec11db201c43b8877b24a220cc0918ed10cd63b6c9608755072a107c91f83ae824700140048ebf038e3b0ca1681d51db20734760811f000203241498e1f0246181c7678409079d048e00280091d7e071c761942d03aa3b641498e1f092e4c447674071800a002475f81c71d8650b40ea8ed901be0a4c70f983b00e23b3cc8493111da1045608f800501be03241498e1f00ae21943b8807108fa48e2077c0091d7e001406f82931c3e020c04080b71d923b04aa9800a80db002475f800501be0a4c70f81031d86071c968406b80123afc00281031d86071c0838ed501be03241498e1f00ae219491e8771006a070c038400180123afc00280df01920a4c70f80571d9a074c0008ecb020e3b540358ec7074628940918ec480d7000476582931c3e1204002400180d60a4c70f8001051a0a1c1008ec5042e3b1a000c00501be0a4c70f80091d7e3b340e9800123f63b1a000c06b0526387c00080331d8a001e10b8005018e01b2000c0091d7e3b340e982931c3e015c00280df247a01ac76680091d7e020c00080071d9203bc7628219040265b408a4201800a031c1498e1f04fa0a1c1398ec6822b001406f829300d2387a077cecd0526387c00380091d7e074c00280df073a0802035cecd022a3b1c077806b1d9e00640418ec9043e02147698005018628b47628007072a002475f81d301be0a4c70f81cb1d9608060a8924930c5072e00480050526040c0b6406b81de001c000839500123afc0e9800501be0a4c70f81cb1d96041c76a849728ca01aa0e5c0ef000e002475f81d3000a072ca16994e83970e540048ebf1c620a4c70f877105220f2a077c0091d7e074c1498e1f072a03bc3b18eca8247048c43287e50ee2000cc1d806b03873b3c24886071da1048e00281071daa002475f80df0526387c04180071d920544ac191e31d9e1ddcc1d41158012098c1d9406d852e09ca004c0190036055c08a8ecb001265947634009822a3b2c0368ed10032006c0ab94f1072a001406f80c90526387c02b8263050e0c3433582991db63b540848491040e080403884230ee249443e682690c1600243aa872f24c23b34ad981cf095d04560368ed10032006c0ab800501be0a4c70f81071daa12440778ecd07563b1c14480710ee21f3400280c9018e19ac76d8755327903be981800480db006400d815729e2001406482931c3e01b40b0860730f60424abd992a80db0014149806d285a05da036c005052601b40778eca80db01b476d82931c3e3b5c24d851f0032006c0ab94f1000a037c06483350212081c14880710ef620cc08a86111db2182c3aa89cc822b070c767843f256d01b676b811500da3b2a08ac293000a03be081817680db0a4c70f849b0a3e006400d8157000a032419a8109040e4cdc3088ed90c161cbc2128ecd074e5d2a002c2931c3e03bc08a8ed106a23b5410880050a2e146476c8edb039607547618ebf02c23b5c24d8611266d001608a8ed10526387c0368ec70422001475f81d31d9a006c03294271d920aec3b8925112d500161a88ed502460454768806501de01b4763830d0526387c14380190036055c1ca82bb0ee2494491f82691d920014045843f0c0e03747698ecf065610cc76d42bb86a23b5408a8ed10526387c077806d1d8e0a1c1e5993a84230d4476a8123022a3b4403280ef00da3b1c18682931c3e0a1c873801b04223b2415d8ecf006a125c1e589b50ee2021400492511da609a4288942707363b3215dc1151da210dc08a95d484230d4476a8123022a3b44077806d1d8e0c341498e1f050e439c02b801b01060844a2b92610faa215c3ba83cb1d9e10dc21f933b090e3b4c76d80db0d0e1bac15d86c90806) (ReplayFast.packedGroup 6 0x1cac637847d133a19e4633505f8e4e4ef27f7c3f717553b6e22a8ec59d8a57da76cc5b324363b5ec2d93190b113b5613683b89da7101c45b4ed18b6a4832765c17d2e59226621288989d871094af2497d92fa60fcb208c6f1d9638c46368ec31d9f1b0c4b14ec3b07e305c7188ec32b913b369f69859273d3b2e28f96d292ff18dcbaa497d8b724e24315862d1f0625f44bf93911d93143c0354ec78e4a18dc35a91db201d3b16b2286529d870f0c33c8b309d8318dc3364ebf813e4da2730c67518cd38c633d8b31307e0f0c60b42d985b245b270fc5f7272137b67c185530c5506a609981a89bbb11d402684ec9b4f08d4a034da58976118c2774d8580fe015c92d41fb8a1e07ea0c1d35d253a060a337c63b0d8e19ba6bdc6010bae174c0f287190ebd30a606e85ff0daa175c2e993530e321c74b25875f28261a9250cc7250e4e34624e6d935060d26d635c8884933b18dcb178fa72a7525ae351869d12cf0cac3704963a95a1bba15dc6c3057516160288e6082f716145d9817b077e2e7a4a0c6c32bca3e9c3374929859608a2457c36307112146a5194048b0b16145ed872d0e6660fc5e9812b0b6e22bc5e7837327ee100c5e2458582f62e7c2c28bd90ec719ec4944585825660fc5e991cd0b6e2f3ca028839107a05743b1817b173e16144a2894110a20dcc5e2873b1116617c3588663179a014423197d690a31cb42c287232dca2f1439d88ab078a2144c2f47638e5a04ac2c2871d0e3e1d8c5ec983f17a6258c5ed91cd0b6e05745e783b70772501420a840f245220f413a8bc50cf21cecc2f88aa92c71c7c457921a92530f1458748afb07e2f4c396812b0b6e05745e79531076d1d8e39687330cf61c7c38e872d125105ee0a38763115e1cb41b586750cf6486c1f683f517aa2f140bd871d12530574468c3b707720cb4179417b8c6e2a142d4867b161e1cb43728bcf025624fc4a187230ab215ec41d883f106e21bc43d880d0f662174b5d85b902ba2f4c1db83b903ee576c1fd82630cde59dc0d7862102f610b40738339255522be3b18bb30cf60f0c5874887865a09ea3b1cbd9028e2f3c095858502720fd40a183ed150a2f1439d8763239a2f6c20193f717a660fc5d988ad30be22bc428c679161d1d8e5ec855b025616144a289410b5216e40ae81690af64ef45e9883f106e617c35881f70f6621749d086630cf22f340d78621151a0d5423194790dda120cbe9470787da2f12345d22727e2508a2c2c5850e4a2f543458729173e1c9c5e7894512821c1c1d0846508da5f7c1c947078e4e2f3c3928bd50e522e7c12a89451282090c8c997648b0b1ca45cf872517aa1a2c3938bcf07220e842c2867924361c0e4578b0e8d1725044a2872517aa1c9c5e78729173e1d8c5e6873f0e0a1c0c5eb8929110e2f5c4948729173e1c9c5e788d102f21a2c252939f12c6259c5e2870710a20fec5d9872d06d60edc1fa936092cf1ca41f68b9e90a30ff4383c5dd125225044a2872517aa1c9c5e78729173e1d8c5e6870707a6200c467874717b621442fb875517a6153cb6f8df892c71c9433a8bd48d171c945ea868b0cea2f62345cbd7125223440bc868b12c62f6a345c73f0e0624a4345888910061ca45cf870707da60445e2496397ae1b944288727179e258c9cf938b26ed258e5eb86e510a21cac4a089450e4a2f543938bcf0e522e7c3b18bcd0eaa17dcc3f8bd30a9e0cbc19296df1bba37b433c8285161d21464948941128a1c945ea8727179e1ca45cf8763179a1c1438193910bba21445e885f717a6153cb6f8e1a92531c945ea86750d7e2f62468cbd7128225143928bd50e4e2f3c3948b9f0ec62f3439f87050e062344443cbd1094e1a2c44388531252466a468c941128a1c945ea8727179e1ca45cf876311a124a61fa83ed150a05f45e248d18ad255fc2ec9717028e458a3b1c763029204f49d08391278522ce393873b25ca5c94a5748af87862eca44dc637113522b639a97969137231c464886b10f262ea441c5ab27f9215e35b823510d61f9cb0a8654906718d4a4f869e905f045438e93c4904716acb47481d9852203e201874a90174b7c3514805aefe34742298d448e2b18dc38a47e58b5e177c46247e38d525ea23eac7372bb103be32081150742537410c804b05f603ba3e9c84110b254d2389c8c70ff6213438983d28fa306540cd81e70ba51e963d287c316dd1f3619693208f8b30dc617845918611f0ea2f87a508a22d8a3d3c05126251e96ac5945e8f4303dc056479f897e388c8f684ed0e3e1e7602693128f2f1cec442479381fa538a3c8d2e90eb51e3e02b8287061a48f23c4c1df0412031c20c4787855e0842346c68d29160f423c1c04901511dee9a484828ec7119c72d858b048609548c946cd8ae215bc8d646c98bc2503226cc52909b25f3a33fc5f9031119a601482cd05a60cacaba45e9897e4cba2dfc6cb097e505a0c2c6490229038e07181851caa0a0c8324185851a09fc72940e3a0be3944143905c807700ec07181a30f0606122cbc0250026096a29fd7610ca914ee29686ee8a071aa450c44d58d961d62264c15506e6589a259c6cf0d9912be234858a895b0dac255c14307251206027804502e5110e1f6841e886b0fb4bf14433868660bc40586f088470234031832f2d6d102628484e309910f3e0468513287d))) (q (ReplayFast.packedGroup 6 0x1bc2ac1c0fd02d663bc2c654bb8d6252ea7c0c40f09a93d8ea72847988f25e82787d6653169069e0d38f6295f72bec0d281a31f012bee00081a11e1d2bb657685eb15f555ee3578f0182fa4e0a774c7c5189a114462041a79e02069c0d08ee8a9575bdca558c54a4871f8492151158e8a452a7b6cf6d1de10a5614a804500f6031cc88431186160c4488a4ef780fe021477b476981021da2abcc5cb0a265fda05dc615017555de0be97788887032c221556d868e0d0c533556ba326162aab3d1210b2a446a898c5950b2644c2aaed55d0b3a164c8a2555da28e16548a84b998d7e2e62aabc36b076d554e213842b1fad551639195438ae215bc015553f8eb21832a9acb030d562b72a98c28f2af15456b1480db28f1544e3589264aa0f18cc0f0862aaa0719044b54ec98eb618b4764862aa9e35654c7886628e2b1ca411996b90e2953b6437881910f6195c24f82830ce1538e92e88cd2e51531639694c48a9b153438054d59b1217946cb548988fa389a806cad103ee34ba3c2c785303e52227d4c64905821a7a7bccf79039a071c0e9900c9ef33de40e281cf1f6d3de6c328fa89edb109c1fd84251eda3de2a67d7751b19531e8878261076904a60c9857102514b7604595bc817713d407880bb25b952c60f283e531cd4c1e23e8c848f371e6c9838ac2a95717ac63254a78bd6362aa51c6470c92051284fc39f213d527e02f80433145466e8cd8b35046208cc5d753098c8e130c3524f9189824c227c7cf8f1f261bac7c85495819e13042eb85d923aa1c7435253098bea175a01bc03701ca0b6c984549183d250aa984c10f034a4c22490c1df0646248420c836b0e5e0ee293bd8e724ee034492497dea91300c4abc526181060c2c9305479820e1552792c08300fe3c929d8d3b12bb551be35b833d046214faa32c5910b263f8aa30c4ed2ad213a2a2fc5ad23d6548c24e54578fa6216c30c544b8d62229a807c637201d511e2ee91aaa887625c38e93c2a87f16bc2af85df254950ee3658756a85f1abca5c4c238e721cec611542d8e4a1abc3cb54218cf62caaa0ec67518bd506e39296a6a4cb14b437b5257812e495c9325419afda3352a08c5dd1519503691896f4a7e35c2cb068a8ca7b303f498a53bf8f7e08da9cfc01130e14dde6b986ab1a894dbe29895dea6d30efc60e536383be1e429aec41f06465a0220ec50b08394d6e13a946706420c1a7ccc6a70d5631127cac6c10d4e5232374c027002e052a373c6e91f2a1b9c7cc533f99ba1ad467e533982fa1574a769854a66f0e8c1968c608f374c1c3cd42478476091c0155333a3d263c2998c0e129214ca61fe9854a60f100c1fe8ab8a6071b0c29d52fd9e16217439384510a5216c49dd8621034e5352978d8e723f20652977c1f7295d4bae393872916514ba63578c44a5b7350c3538d44a5a3031cbf19818a587198c1d092c4a57f07dc58052b798be07dc54f52b3958204cc61552a3997a1aa466052a1b0a66312677d49507112f0e5e18ceea53f0404153529d82f24efa94bc403184d4a26090996aa4ef04940cd4d498a6214ac6a4414582760514015526b8d665c72764c1051d9149762d6946ea4b70c34a1052498976631a921c6ad2ff548ee357988883f7041c0fd479380be1e4a91cc0eb3121248619197bc8dbf145436f4785834224820f1c07f0f0906760f1819ca44f03ecc57521980be48628fdc3792e0146fe39394a6a3771aa4af651b98e6e5a1252ec6b314b946d635494cea3671cdcbc651af8d6a5d1a8cdc37f2db90bbe35b82ee9fdf1aa4b344ea78c025b1a730cd290bca34826f8c69d0d461464add4c6f81ee4daa1d2c5cf074931b6026843909ca11ca15bc509056d319e2e791d898c31c64acf42d985b23a9c249848f09163a9216cc2d918c2126424a8eae98c3455c24d8ea285b30b648ac4c4f8e2e1c7c3bd4c39865a09e260bc73b25c91b1630c97370b810cee19d86c50de12eaebb89188966318dc41196452d7525de2f288c0903b17640dc84ec8f172cc461c89770f160fc4ae6881d18ce1c946308885112a2eac636853123223fba5d5cb31103a319c392878b07e25734450886f07ee2eacad591ae96631e2c40e8c670d6e3fba40ec81d0cea31b240ecc390f160fc4ae6897718c214c41fb8bab06861acc372881d0cf24f741aa87271be216dc6274aa18c4221843b791908f171e2c5508b31187225dc63081f718da319c60b87252b92207429895df239a572a60bc81d12ee31842db8c392aba313a598c78b18da25dc6308aa103ee207433c8c39166214c41a3862110c2216c43383c30ede46644068c170dea5ca421686bd2b5e31ba3c5ce61154220744bb8c610f161cac3968c6f182e17948b1d68727f22a323c5c97718c2207461c878b233617748b18a8ca35f19ec598519b88fa4e4435e8ec110ee20dcafb895d189d458e42e88372bee5314627478b903a25dc6308c6f0bca2a34431878aa1cf2214298885d291a5c4430c5065914e1fe4c2a43bda6c20ef2769c6b723b656aa718c5e51da526762ff933e92fb1ac4a58481d92ee31842d78c388f1725dc6308c6f10e2233433a867b18ce2cc4ad58bab07de207205fc78b017d14ee358853a92ef465c4be85dd1c6231b4396872b182e31bcb1786c3119221e461c899d08fa25dc598499d987225f42ee8e3118da) (q (ReplayFast.packedGroup 6 0x499e39e8a85158a0d0c29695b9113a1bca84fc00f07e2630c320909f01dd46a64ae870b2b3e345cc58857b10761dbc9354857a1ba3f2450085f70bba25740d4873d1fbe0fbc42b8c31158e346468b8bcf151a08d47b4885c90af10cc90386bd21ba06a47ef83ef1f9228042fb85dd220a215c531cd2f1f8e2b4242bca010bee17744ae88570e7a3f1c5668a631509215e69598b117a6215c44a926aa20b30d454a8c3b173e2a3444e926a9f8f1c2c0998fc693a714b44e950ed897e0454c3685d6a1bb10cc9c450a787e22b3a84fc11508d60b2c1ef9544a1231d54801c3db120d388600795431c4200aa7f7c5f70e3a1c5c2e986951c3d047e0078473278a064c08f4fdf87e206a27e9c00f25bd3b2600785f71ece3b2470fc5f70ead10ce0d4840f07f61cdc39e8e1f0d7a3f4c64483bf07861e2c5b2983507e219ec6968acf07e634e40fb843317ad3f4e70f86cb0352103c70f91cd0b524b0435e83fb14021c2c1f883ef07da0f74abf8fd319162aa45d98c0b190249ac099959311293f4e0d483ed07de0fc439e83bf152a2e7c61d9835086607dc61a4fc3ad765914b474e1f8352103c50087371c3e47347e18c89190a3f2460583c5167216dc33c8c81190e2cc47dd8c7e9f930fb40d44fc78af648445464fc383521cdc1df83c31f860fb43c54fc383520fb461a8b250b6e19e46188c37166230bc7ddc4bf07b61a826eec00f047a5e14323954494ab0824ace4a4b898230a250fca1f16bd280639c8a4b0352481c2078c83077e2802525c739306a348439b8d2503521af43658d2714aa0fec2078c830e7237745e883f3149537760d4873d0e7210cc0fb83f1159129569c487390e6e34943658d270dae60d469081a914aa03140f081e71bba0b0c5e8835907e20d0c6e681f71591377639c81a907da30cc57896b494c749ac11a8f6911292956c1a977694970efc6194a1f8786320a504c64724cd28061f68c3293eb227429d41a98e7606a460e8739199627d466481472cd927d6c70872b0e7663844fa9835199927d6af8873b035230744fa8a0107e62f12500c73b157607dcc7091cd0352307416b8a010cf219d45a5835507860cf46e68c7302ce0584aab836b082a4f1ca2a83b894031cec55d873719a263846678a010d9619ec9c88b4b0bba56acbb78a8c94031cec55d81f70aea1cdc66887391996334c50084bf24922a8428f8ddd23d9280639d8ccf0c1e15d466395bb0a9e11bc4e949f58e7606a41fa8c1c93a7116470241a98e761cdc668873919966384385873d0e1227d466689d319920f148e68b4b0b5219ec33c8cd3199e2cc466381a9157628041a18235286a14fc438808f107a4fbca6e4a018e7626a24fac73b1359274e39d837f298a4da463949ad877e60fc63941a9801e26e439581a9199a17dc70f85b91d9106a6099955f03ee16aca02883f106e1ecc42e81a90c3605e41e285dd0bae2d2c25f867b2b7526a61f883f71789268e39c91a8917b11842c3445f917a496a22ec45f08ba50d4a02812f046d265e24690ec932318ecafd4987a13e3f0c7e349578ab6417a4a9c28f0512429a499ce7b1cd209fc747492d85223eea486c48d212124061578fee91a7115431b95f711375914ad040e981d24b4a2cdc2af220916661418fc887771b743ab40d58e42162a069d4530381034635e926a818755747f44065880a220a031c83b0d5e0072030c6a70d7e1bc202fc6b50c6e5aa200ec6372909003e007859b00c2018c6308a1f1afa5ed48e685b911a5003e06980d107761084007801d0cf6017c202962680bf549c032401d803a003c02f80c301aa28044fa86af0d8654dc465876f0de20cd41a3889b12190196032806300c23f8a06ac0d301a20eec210800f0186101406a806500c61b84525847d1fa50bae7eb8245873e433a061c01d001e034c06883bb0842030c5048a6314aa0efc4c3960d077e261c1e189330d5e0194031806100be0a9c1158245280e254c434887310d60d0c3fc87e1112a0bac37b853107da16644e985b907fa4ca47ef92ad219d007600780d301a20eec21080d50cf219d449686e12c4e101403186c32982292a007c0d307760354061806300be26b400786790cea24041ad892d0dc24372007c3bb135a400c4c8801d001e268c9918475132e11544ab89a8a00716e4c21859892af264433d8901078a255c4d183bb2646265c22a801d001e11d44d680d301a21084032806100be05cc0ba82d9027e1be499285ad220526a64d1899100ca017c4d490030576147c16c5323935a018402f85b702e6051c4ab83c50e66240438c867b0b0e26a4225863708fa5684a00953aa00726444d180d50186019400e800f0b6e16e423a89970aaa400ca9443bb8e56473406885b9077617743c883ed11a543f61f68790a1bb1b0c99190fd21b924b64d483c31259589e1e189329fc73f4c7f1561583ee220a7ddc2851cf5398e1428e629c6b38d42468fbaac1b0fcc1ac4fcd9fa63f8c1cd8fcc84031a9c10055ed9c461c749d955d9851a39f2aead55d1fcd5736392963487d31c8c1f4986e9f5b05f4b2e4921a03a0e7c7d6429f853e24840b655cb9a66516c5ea55bd8d3a1a8c195986eab7756ec663852d19a556ee294853119b956be1b28363182518262a1854b0c11567e33c958b962e0f145d354ed8c6e53b2ac3d7572e36) (ReplayFast.packedGroup 6 0x3460c68825058634445e686b314320342161c825023e0b0c0918a190a5e1edc68e8bcf01a3047c44280d08f6f048c22c98bd1b0514be4138bd48a43047cb82852d110a22543a0880d0a5e14842ae89f713e649ac19d86bd240e4e441fd85dd305e01c476581c50f6d209e35086bd1a6a048c50c811f2e5d209608f83f30d4618d43ed8d09198e34446838d0d185e15743f5c6af06c652e23edc7db1a463454693978f04491f6e0918a19023e1f6c3f58cc91a3a30c4a2583630abe1daa3f5c11f0aba11641128cd307ce30ea3edca19023e333c68c8c370aba0f9e1b191a481a3225406886a0831b0aa40c6872b240e4e24a2c86d70d2e1774166872307e60fdc1af81a9835234246638d111a1a30bcabd8ac48353047c1618123143206a43ed83e7023e157422c82251d96334a3edc11f158e2b44a25855b27fd06a60d48acc8e1b0fcc617460987e630da21bc3f715890b0e6918d151a4e5e3cae6418d85520634395986707e60b0c6848cc71a223434abd8c2e85870b0c6918d151a4e10ce22c82248587048c0d482c307cf33247808c30858711641128cd31e0230ea112c11f2b9906a60918ccf1e0230da0c6c329031a0b343be8225284906361fd82a91432047c16083f331ea2aec5628ad1152a4bfc3fc944a82471ac435a8d34823f048c33a81230e6e1cd42198d3b0e7234a450681a90fd615a40c683e708c211a408f418d8e6a10cc39c8d290fd606342db91e4831b003c16184330e6a06a439c8d29031a2b4c0c98d130fd615a469b87371a7628341f78bdb01220fb41f18c3d101608d44138da91b590b0e39a843303521ce469487eb0ad217648f2843707da30f41618af1077e3232161c735086606a409187391a521fac39b8d3b0ad234dc386873d0e120aa41618bdb046a328c3ed867b2ed62da221bc7350e7210cc69487371a761fac2b485d9098255fc2d981c287cf003c9e28191276612fcc4391ed0a96182425982c90d41073e00793c503264ecc25f83e710161a848ea854b030f026c27641238e6e1cd42198d3b0e7234a40d48a6302460fc40c3846701dd061e00784330e6a06a439c8d290e6e34ec4128a630ad2048c320843707e22b4c69e8a0b141a281c39d8d131b6e0fbc5ed80af012236c46dc84c10986173cb798dab07d6073c24382cb05921b7c1a18db5005636f46d7810b0a0a0c741ac818701be493a6dcc56926160f8c2ec4db788661cd46898a630e7234a42b481230e6e34ec32084371a7a28340d4969b0ba656d471084c115a60b2c1f7890717b602bc0488343237a36ba21bc46d29ee162a091c7350e7210cc6948a630ad21cdc69d8a0d035210dc9d993c50326048c6ef8fd3009212ba091c00f024611a4a6e44378e6a10cc69e81a91a2610dc698854f0a5a0fc421987351a261ce46948a630ad206a41f78ad317b602446db80af1b53532c024858a886f003c21987351a261ce46948a630ad228340d48e070bf20fc41f78ad317b602442d993e51db247942c385d925f2532c02881931b7236a40158595086e36d2703c7350e7210cc6948a630ad2174c2d991e494c7003c39b8735086634ec39c8d29141a06a43f5864114c612fc35183f1059603bc23584632a8600ac0c993c494c71cdc39a84331a761fac5318d311a7a06a4689854f0a5a3f7c1f78ad317b602446db80af2996012c1d047eb8e6a10cc68f8d3703520fc41f78bdb15a61c3439e87091f9230f409982350fd60e226efc4bf0d46388c16493e294c71cd421981a907da30f41df983f191928062dc863290af601c07c8358904b1cd421987371a761ce469481a91402298c0f688570ad2274c412860b260a13049da49d39f220f9c9e248258e6a1ce42198d2910ae15a45008d311a7a1cdc69d8a0d0352344c29685b723ca4f442c388250bb204ac028844b15a605e40c98fd326e6381a42bca6303da280439b8735086634ec39c8d2913a619046ef88571c45377e39a84331a3e28046988d3d1a26153c2968ddf0b5638526efc735086628046988d3d1a2614b42a787371a76274c3208a630e7234a433c8731260a377c2e5869c93a7298c0f68a010e6e1cd42198d3b0e7234a40d489d3097e3e441f385d90c16603c38c851b0f3d3e4625f93050d41298e39a84330e7234a40d48a6307ba55fa531ca0103521cd439c84331a521cdc69d8a151a6234f468f85ab14c5381e0938bda9bbf10cc39a8b69035235f44c08c8d04ca377a531c7350866344c2968735086606a41f883ef15a62f6c0fb8aa0942b4eccae0871d21d9274e21987351a6e347c6988d3d1a26153c23789d294031cdc39a84331a761ce46948a0d0352280450a85690b664f942c3805114c6047c21c85d907ce4c149844a638c8235f45314a158e6a1ce42198d29140217d40f68d3d0e6e34ec0d48d1f307e285468992c108420b244838d3708de11640f692c108425e9c70383230aa6379c3758e0494c74b048014a15a5823eea500c7350e7210cc69487371a7606a41ee83db1f2220bc2dc8dec90af146c30544338e5657c442b873712ba346c50081a908664e242ee85f71a5a0fb43c58fc7214d215e39595f10e56215c21984d490af1cac4ae8a01035243742ee85f71f92215c84892070d7a0fc41f79105213e28545318d1c942b25748d4873d24ce3f1c5468d07179e218429683431429)))) (q (q (ReplayFast.packedGroup 6 0x1d62038c6b70d522f5a006c0bb099e28640068d151992347468c80711862043c56383f7179e08d4357811f114221bca1a410f86c61abc4ef89e3023e05f444588a710da1fe41e983fb2712177476595cd286a00fc116856480e334643578a1907e62f3c08f88852e5e202435e920707f660bc8e683f50b722b1c0fb8d16801b02ec50c810f086e00340388d231a4e30cc5e882350d5e047cb9788a12bde1af41088d2480e301c469a8bd918760aae35b8181846a047c0bfc8a110de501a038c55d0f2a617c3d1811f110a202445087dd0aba0d0c297972f2e0a021425284f50d7a147c903939107f61774216807101e205fc0c091cd0b52360c225844f08b613ac04782ed05e20aac156823512c249323d1c55d023e1fac5cf4795b0be047c5ea8c370a5e5cbc1b188a7094a1af43fc920707f6572c4eb92fe801b286421b811f07ee00346918d2718662b243578133239a1c362d48956801b0fdc50c8437001a30ec5688133077e322cc1f8d2f201a1c348e6400d943210dc1fb87a30aba047c357800d13ee05f44538ecb0ff21e524fbc3bf152900361fb87a30aba28644d1817d0d5e157408f88a1114e3b2c437876f24021fe42ee937527224e2404286bd07f61bc487083d312c21c441b48367068e1954329932d0019268e1fb811f0fd62a523d1d58d186e2b341df8c87307e34ac8e681f70e1b16a4345443787e610dc6918d2717a21abc1a1870d19060ff41fa8ac9182e60d40fb8d208e1b1abc08f921b0b520fd4564942d2e5e217435e93910bba2a34c1f8d2089531c34a954437823e1574254843717b21adc3d18c8b06ca0fd4568817d26521ff431b888c8f47486c2d4855d023e228482f886f02564f1c1159406886f268c357855d023e229c3fc87a3134615741fa811f0d5e229c3fc8365150a5cbc2978437231e1af42528acf13af0aa435049a38d5e157408f88a1114e21bc90087f9134605f476593750bba12949c893890d7a0feca4683d30a3e1c449c386529347047c357855d1346486c2d483f51b062a1422597052e6e14ba4d1c3f5155112a62ae811f1a6a2f54c2f972f0d7a4e442ee8ecb09511e8e0be8ecb0f2b5c94c2a44a7959a34ac0be81a1a39a16a409bc5df27e1043e08f8ccf1996334c2ae86af114221bc0878c1d026e04cc55d83f7178a08d4a1a4137823e62f49de410f8d5e047c4428809115620f42ae837f07e62f14b9783430d7a481c9c883fb0bba10b403891cd0b5215ecab0928d021e068422d87a30f2a04da21bc639145108463ee886f0d5e461432a82a90c6a1a7a0c6d7332f4102ee05d8a19042234246638d071a1a129c687867b16b606342ee86a90aba209421b8bcc904b56ac118833d0e1b490c439418d8d5218e408f93910d7a19ec5ad93852e920abc119818c894f003c39589dd0d964e4426a81ed08660ca41b084a70c0a032417a915e886f047c7658436894f003cc79937b2c990d86194877d104a619a108c0bb1432084468a8d190d6a1c3468d855f288e129c1b0470d9992345439586cb09aa4e4433d81ed08660aa4194946708321b2c9c885dd0e5613541fd870d06be0d8c618921b0b520ee40a6960302fa0fd4563470d823e4bea108c0bb1432084422c86b50c11148631b836524890b0e665952510e220f4c5e95608423348c2ae82111a6618ec161944727210b0e25386ab023e325a108cd230d964e4433d84330552519c36593910bba1cac26a81ed07f6333c2ae811f0586148410883d10c6a200434e88532f0514862ee835f06c630dc90d85a907720534b01817d09530fd45664433a65e282447d42c387f6333c08f8c8708320d9419482110c6a23ea108c88d26821ff425283d105524cba068c8250e4502ee068946b086634246638d0f1a0e286408f8d1111561ec4450876f10fe21bc68689db13ae1afcae6833b236650d4a688211291a1bc4227845b179a08ac25482a905660cd407983070586023c03880bb07ee06ac562443381a2286429084331a2a5e3cb538d248867148450c870d08663474253811f2896404490086bd27221774b2947b7ae4e345a386c52101a251ac68d96310aba047cc5e8ae68a43034450c8d331a46129c69a811f289621d4a68443388b2129c939973d1ec50b0e0bf8181249906363868bcc81a30344412871d031a34246638a191a1a3444357811f114e1fe434e86a30d7a0aa4b978bcd07e60fdc6178ac502fa4e020c6c12301a2156450c811f031a345468e8d190c6e0b0c5e795cd2e0a1344297418d831a10cc0c687b71a4d063606888250a4228640c68d22904f0094a494521999e148466448258e325fdcabc93348fb707a43c84609823e62aa290c459044a334a0d4c6bd27d1063669a8123023e1484a2588a117aa1fe43b7818d0d7a14ecc1a8d2a831b481c35083fb05524bfc30440d181a21cacb7d84c5088e1c8c1af818d035114beb97973d134506a668686371a221abc6848d070aba286408f91a4831b048cb7d84c5088e06a40c68d1d1a3218dc1618bcf1432047c34f86bd2e5d06360918a19023e0634691978f31550b0e1f987da831b28640c687b70aba048cb7d872b143234d4161852117a90b0e2628447023e0fccc7683f7243656342d4905e83535bec262802905521a64903939123ce17741fb83f3035106362ae8123023e333c22c86372489) (q (ReplayFast.packedGroup 6 0x7c625f96eb23d9074654295f9173d018600e84cf017e003450c811f0d1a0bc40308a0313fe34d4697900d15a207c45ec86b7110a229c3a08809239a1fe43d985a9285222cca578341066e177427c938925560fec0e884dd07a907c6568811f07e630ec099855b0b565014aaf93bd107e147c35487b31a7206bc25f808f09d901868e685a90d1a0bc400e80bf099e003450c811f0712617c44288ab112a20f40f881f506865c14459851f03ee436c22591ed00c22b3a0faca19001a007426780bf0d1a0bc48e6838930be07c42d483ff023e2a140fb95df11661bacae6844f08b60aca0f8c11f0e821f8444288090b5227ac4f78bd315960d0cb82972f0d7a13ec90383fb305e156c0fa81f1277a14e43dc882d05da0c5c43243ffb0be34ac5668bd503ee0d0c45943899432003400e80bf0d1a0bc48e685a905ae133c1f983890d5e0ffc08f88ab107a156ca0290db0896140c08f8a9503ee577ca57851f0bba47b4274938f27210ffe08f85bf159604ccb4843899432047c4f98d2b159a30dcac681f706c6557c2ad94050a6e149c9de883f0dda20343d987ef085a06bc1c483ff080222e2281c13313450bc650c83f705e234d45ec86b707ea060461d445d8c6e5e4a178c68d143202fc00e83f730be003438191cd0b52156c08f93bd15ce00f4225844f05661af49c885dd023e228443787410fc2221442e91cd0b520fdc22e83432e0a147c8f684f1011e0bb417882af046a0fd43c5445d97a6186428f91ed17ae54ac1c383f5173d0ace2258a19023e617c455883d114221bc4538875110a225426785bb291a5cbc378851f17a6250c49f834723da2f5c2819555056620843e0881308ba1d9a381c3f730be047c6958bd506865c143a088ab0a3e1f8441e83f717aa16ac86d844b23da13c4699808f055e0bb2346c21100190ab6157868c83e7047cb978b9e82474d4c2eb401d801a286408f876303e63474688880502460074697888b1072208a00ecd11055a16a4b47801d107507ce3b186af001a286408f87030bba17dc442885d03e6341c68b98bd2b7107ce05f8763001a1c0c2fb85dd143262f408f86af111620e4442889510ba16ecb478d0b280a2a3430c94af158a07cc3cf83fb08525b023cfc11f0d5e222c41c90db0e821f8445387f90f3e1bac1fb8bcd07ea30bc11a812f21c200ec17847038ec61abc0068a19023e4e4435e8703110a22544d48d070a76345a4d4d8bd017e1d8c9c886bd14321e7e08f86af2e5e222c41c968f179a047c357888b10725a3c2ad83f3185e18dc1f34763801a286408f8d191a6a3434091888510ba1d8c2ee85f71a5616acadc4763823e34340918d35110a22549c886bd0e0614ec69547038b720ab22dfcbd307e630d2156c5f705591596a14852f88564f72156cec91bda1c64a3942ab852239d205fcccf017e286400682ab198e18dc3958cc90aca33341568c1d0a5e1adc35489a919a22aec365879f0a3e557a297c11f114221bc32a82330a5d0ab608f867b05591596007872b133a17dc2a38ec927164e242df96c30b5233440ef93710ab613c422591b485573324c5e84590d6a047c4458ae710da1c3cb5d40bf999e334c3578cc9001a286408f8211199a222c4368839017e159460e921b0b520aaa2b2c6af023e156ca029435070a52e2155c6af023e3334442885d07e62f14b9786bd2722177454683f5157502fe63983bf183a62f408f86af042233344458839110a225442e8843101226cc4db837f07e62f148c8972f0a6e149c35e920727220fec0f685dd305e106454690db280a07cc184845b269e02fa108c72b0b723b2205dc36b2e9500360068a190176346409b811f0cf62d741f98ed3179d06861fa8137986219ec1e28b5c8177003415582110176068433d813718660f145af41378cf615942fe817d0b5604da2fec7eb1869159633d84a7952a0f1453742c38aca30da0d0cc1d0cf60f145a540bb8556084405d800d143219ec16181a1243616a42538d23159234845af81f707e62f4435b85c3867a22ca253ca19094e157490d85a906d619ec395811f0bfa05f438183f30b864fc42ee93910d961be4038974d270e62aa2e1cbd32b5620944348d2d24021b2cb9d85c28e0705f409b8b608bfb19ec08f8a6f07e63b4c54241a18cf6287c253855d023e18dc2fe817d0e060684642470386ca4bd499445fd94de0f0c55442c38cf6047c66782ad96960fcc7698bc48423003c155872b017600342a398f304220fe4156939127164e24b6189ad0d96105c9b88f88855b003c7bb85470bfa4aec38086cb1d7e4e62108c00f055a02ec0068f770e5663cc2a382ab14320fcc33d82c30e062f445648b5f0c6e2094118946f1a4a023c36595750422135427893910e0207b423a87a7288a066402981a68e0719ec1f9983f0a8e1d8c38149ad8e564e249b196c28ec7157408f86370ec60d9444687fd07864ca40be8a6e8ec718dc5548b3902fa56aca378869011e4804b9a84ec85872d8c1e1983f190d0ab605d800d199e0ab431b854707e62f1435b867b169651bc04784f108960b0a155c00d14320fd41fb87950f460aac3b147eb878a2d823d1c11f173e1adc445886d2b5619ec5924795986e19ec2b2c3c516c514be33d8b4a886f16e4bd242ad935a3072108c71b0e3e0dbc26a91e711f5043e16a987d0652) (ReplayFast.packedGroup 6 0x22ce300938903ca55fa428c6050f2120b63468392886753a42e3436189aa1d5c1b0843290430aa408a481db0fe1d62006c00d2399204e17885888fdf202c3f79206901707b4b7384188fdf1cac3aa987f01ae5dda3f5c0c726a11f1606391c48713077c9a542ed9fa61a920fac1f516490ace1ad8306801b16dc00640d38e564e449c580d30f2107f62d991cc83eb08d458741f389f20ee20c0c07708e504de1ac8323064a1d7a02dc79100b61d6a069c0d90db90186a698ed1028216d4101858d0c6618b402684e726be034a006c00d0302018409b41f181f202b20e8c09128dd0036c5e800c803b586c3c5400d801a0604c1a801d07e201843959791143219ec16181f307de3a9c0e880710d963eec26a41d18e56267408f888b0e8220e43f085fd03a207c4225982701ba152c8f684f1299a0e220f9c67b07e207d40f986a90f162b3c6968d25026607dc159940483e719ec1f8811f11162214436883910ba0bb40fe81f314de08cca0341f3826607ca0fecc3303fa2a52176cc351a4262c4a4c41f58e565e44365895107de13549c884130fd5007603081811432047c33d801d058607d4176888b10da20e43f79525280e08cc3e247ef94de2d6c3e18a3d16491fae30280c92ffe18e2007c00f2ad51f0600792dc8f73003caa247a3801e550a3cfc00f2945091e0078246828b003c0a24795801e52523b3c00f1be11d8e007880a8d9b003c36643cf801e0f3a38ac00f2fdd12ce00784b28e07003c92a4019801e0062346c00f283d19fe0078a2c80d7003c0354639801e457a2e1c00f274116fe007931a8a73003c9cc4537801e60b2293c00f1e51148600797de8a07003cbc544f9801e5f5a26ec00f2f0912a600796f288bb003c964445b801e4af2227c00f28810ffe007942687cf003ca224385801e4aea1b3c00f26e10d1600793668673003c8d640dd801e0372015c00f00550bc6007919283e707dc08f95df2762147c0bc83bf03e50ace908942283fb07dca114181801a286408f81811a3a3464357888b10da0fb46189407046a0fbc5e741a186da1cacb714181801a286400e983500c2060469a8ad11a5e30ec0d083ef017d0686099811f2db5060600e8061306a003450c811f03421abc455888b107a212443681fd056657e40c041f3823e22ac3d881af011e20f4a5793bb277a52642ee844b0ab25a542758c83097e12dc25d9966830362f408f81f705e22214404872b295e17740c083ef03e50bc6907973d29190ace3958c35077e32141b9840f2d2a47341db85dd0ab616a4af941fd8d5e047c54a8acb0ab65014a5c8385280d068600e8061306a003450c811f1a565634b6c81a1111507d61f7800c83430fbcc2f40d181a21a8a0c0c6bd0dd61d7c1fd842c817f1adc3578bd880c30fb4006401d87e2003605f81811a3200740068a19023e018468d86a90cf62d74445886d078a56ac61883f3179d0186563811f00c20acc15f8d170bba341c0fb86b5317a52ba05fc1a1017e060400e800d143207d40fe867b05e20ce42ad811f0d5201c45678b6507e61e2c1b181330e290ce608f888b10da0e241e283e7023e229c43a93790c720f142d5855b277a04ac573845b089e22ac43191a52e920d7c115839306ce0da42d5811f152a25840fb95df151a22cc27c85e706720d1492643e78f160fccad58bd68713047c2d5855b277a04ac5b28a6f0c7204cc8d28b2506be0e4c115974885e319ec6968b610fd620942df41fd801e1cac4ce85f71d921d6c9c582f12a3a07f42b785472d8626b40b081df0cf64dc42788c6132b211d2178c1e5032a15c497841fd8bee5474bd585d683eb068405f8181003a0034395899d14321b2c4a8806105660afc33d85dd0c0207d450c811f0ab616ac0fe86b505da2b141f98a8d0c6e30bc42f8363111907f650c811f0712003c95d87010a3e16ac2ad811f2bbe2b9c22c8ac483eb047c685977b0ab61ad4a92852110e2321441e921b0b525a3a0d0c00d017e00740c082111a562b340fb85ab034234cc31d81f50cf60fcc5b18bd50d5a170a0fac55b1432047c61b958d06c621420d0ca19001a00740c082111a5616ac2ad8acd03ee047c15982bf0bba343454694af10ba1ae441b8bd50af60fccac64181803a068400e83f7017e28640fe81f507ea01c417881810f450bc6038811f17ae2e7c31c855b07cd07d650c800d003a07d40fe82f107ee047c18b867b05da0e261c483ff111510061b1855b0c6e46fa1ffc86d2b561e94a92438985da047cbb98bcc85e30fd433d85fc83fb0fd43ca41f5801e1cac4ce85f71ece01843ad939b271607d40f2867f03fa26b42eb856f2d2d0afe00786cb12a212fc2f482f1062e35ec15f92bb241630a218bc6cb097e17a4711877d0e2e0ca426a42f1801e036c06480d914950bb635b98da85671b2c96c87570e321c5c39785d5282623ea0fac00f0e5e1d6c20b939a83e31adc08f970280c31b2c2fb8e1f1fde4b6438c872f11f6504ca8e401d80c2347468c86af003a02fc00685bb1432047c34681f511162214453886d112a21d40f88d1b29ca5d2401f86bf29a2545c37741f19a3a047c25f95cd089647b40f898f90bfe4d4cba841f59a3a0fdc5e7834303ea346c1fa8c31046a12a20fac3f7179e1abc08f84bf07ea30c431b8363046a117432a855910d6207444a851f2321))) (q (q (ReplayFast.packedGroup 6 0x50f43524db9873e36e227ec4fd289139fe1408e7ea1b3002434f50c59d52558c7594cd799ae3252776c32b059927f64f491bd0012191c8f049e98d3e1a840468fd293bb27748c08e6b050e42ba4eed0d92bb242924dcce6b218a1244860494580a211d2471c9fd13ba26e44a288e31dda27a2864c66121a93a0e14282891d0539be737829121914f469e88e7b091e39da9e8c493093643c29e1d3c3050a0a2474853c39cfa0a4486c509da13a39f29ded3bd073e0e6c7f353bda81243929d8ce7d21e6124487c53ada1a2123486953a1b1ae4dde4eb8a449cc30e7c64a40318062398286ad78708e94276877848d21e53a560dd8f169d1b0a441478289213939967338e6909123992730ce8d1cf5275e4eb8e610bbe34c2693cd2f1a4e2b4223cc4792a553a3673a84891ced3a0e7468e950d0e3a0a4cbc289006300c424b849121d500c64cb90f0805f00c40178000a1934324a6190d4a5633a242448e8a9cf34ac49bb4e6f9cde39e29cdc497091a3fca9a8d3510bb54e662989368a62f4cc498b8000a71f143431653738d82258a1e6d37307994e1638f8448a7034c34a1e9390a6f733941578beaa6f31154b5194e6a6ef1b1c69e43cd9b2217ac1e64d2799a634f464587131a4d4dce2ef83cc97b334f468e8c8b19a652fc5ec537188fa40da9b4d7390ded1f8e39287e29a771cec82f4d2d9a3634ec9fb8d2ca6cf1154ba295f6a6c720dc2ef93aca6a712348265351a61a11229a7d5f51a7549ce6a88d3324e614ac228945ea6971144440c47d28bd06364358881031a53929a0c99119f94cd667f8a87199d27ee0068c3c85630ac44fd532f851a015a996c6b30d865cba991c4250de14c6e0dd80a70a9218ca97dc32f0eb12f865568c75193a329c0be981081ab03541c94bd797c22fb4b8a8bd69cb7608c0a38e5aa5eb18ec3639754a5cb2b8cb438aeaa53b0dc41b7866308c611ac015522588fa2b1a806ca8d253a576a764c5b50b1a4034ac18ec8a01b16d42c4817702e615b40ff81569cb7119c72d9225201a162a96fc4630a414b762e781e724bd4b6e7858b3ca5b314a462252c99a8214b46b252bda3b2087295dcd932a723652944d2891ae54aae6a1900f1a354aa62988200a5475f2c632528d8a62352a944d5391ae949ce23e8d32a4cf003468f4ebfaa320faa72dd3c330463afc72d4cbb997a264465d5255890611042c344478e3a111a927c6af2a4949160199530a4871cdc3c54d37801a34da77bc0811ded48f61d39288a44b15acbc447e58e721f9202bc057247947ee39a92a89237015c48d478f81d61e3a29fc6b70a7d0c3e363830e8f8700848fd41838222060a341c4cf0f85111e2238682a1f71ad487d520f8d52582a905d2a30d5e1a9c65d51d58a56464260bc0d9182d160e39191cf0b0660da8d6c7210ada15ac26e839297632f0c35b8bb099af11546474b0388aa114c66b4ac1a35a32920e5cac116062adc54781cb160d110e0668442a38b1554275413d8e425e241b7813d095e14828ddd3630eb546d66ba8ceb2a7a2fc28d6cd731aee2fbc0e58ce89d97157c2f58ecaa35356740f48174a3270d0c5894a0f8d4e283a08bc177022e05d264bc5e5192d457e2028b20a20b07ac0f4875aa00f06442ec4f6582661e2a723cf65310a391c8034b558e761cdc5aa4bbf99ca32846b6953d17d504a61bd8128977b44145de86a9177d441635686b71975437622c94d697eb48945fa50918e6a4242853d78117d61ab46b650918e6e2c1282bc451277540362b6833880e301c45ea86ad1a653cce0fb8f329a031cec39b8d00a007400c69c86ad17b1400e35386b317ad3fbe38585789fbf2cdc3a44fc988a2354a7e3c3ed08353eee10b82749f33035cb734f6781920d627b1c41732093d667cc878a9e534b6c35893769e031c7c4684ed3882a1b4ca87423f8ada08fa6ccc8c31055093e39a87371b3108fe127823f00553b461788df09d9305dc91886329d7f190c322813c9c3f13c41fa80a69c2b2c743568b969c0f2b9c1ae4df1828a60c26efc51b040936e67ac8ebd200254bc82b4db7a8ce5f4434f4db584ea5f44a6c4daf8e7633aa6d6d7bd076536ae355878a9b5307dcbe74d2594de34945b04d7bae2e08726bcc17327b205c2694cd2309e134962f28a8c9a47152c2a180dc9a43032406c82089a2b0fc40304d0d8266417a685d3f7311e220c095814d2a6534263d185da99f7109c30d4cef8e7652bca4792e499a300a400b825a940f1cec5034ccb87460bca651d0db16f1325ea538d7898e71df43504c2982e205d402191b6982f4f34c2b957e97a30314ba04bc58ad21c8a5b2c161077111760aa83b2881b102c20680dc829328f422e413d829204f2234c4690b12161c230814488d315ac178814508d21632564c60b03ce176255dca3d2b85298e27685d301361e8a3cec4e90f3a13b2525d5ff0f1528f6c468588945b05342d34a2983da037250fc119033504f609e802a86ef0ddcc104a0d8d625da2504c7350e6e3652503c73719f5280e2ad813319de15ea4ffc24b095927de27c87228f6f1edc68349f3823e58ec5874713880e60ac2f0817d0e2527beaa585d493d7130c34e49d78bd639824d9c2af237526b625298c49353051c9f24833855220ca4d1c0bf30be34d24a1d41907fa5fb4646493fa8b20b4a45cc725290d) (ReplayFast.packedGroup 6 0xdc439994a70b52031c06b80db0f8a02b40ca815715863bc4a4390ff0b1605b414e8a5512424e845544a558e4a37e4a474921914e222c8cc88390e1a53bcb8a8ad88e1b4b94556421f87da0fd41f986792ac62f8c20d812b028e248450c939b21ba04e452a870d0e661c6410f815b02ca0a9414e9076843f1924014934912d613149bb81750f8a470410f90d8a6ef4d8498c81eb0ba929561f9867917c624841fa814714324e6c86e812b07da106c0a1870d0d2e1ccca538719018e035c06d8a5527e6182c0ab9487053a4dda490c679028e11bc1f683f507e6558c2a7841b0272248401484831ed605a4ab5d68b2ad644f4247913aaad7122c24a9142924319e40a3846f07ea0fb41f995630a9e106c0a186971d0252fca538f6b01ae036c3e2980702b605a414e93f30c1641f471086130b5a248234bcfd30d2e022c4f455638f36250c23e956307261c7c1b78371297e529c06380d70f8a02b40ca8e26aac704ac0a38cce982f5ab4b6a8c172b8955760ab816caaab01dc153534981b6032486c8359043f087c15351e1a6924784ba55077a0ce0916aa9842b0489419e7db839f20cd3ee672a9079091a41da71ace351f71441e88390b305be3ce2aa5d4952a8b54a4a65832f054d1bce21586f2aa8718dc33694010ca9503e6728d711ada503c5f5474d88362f84af1874d290b5214363962aaa8335cc7c38d76aa7b11545818453285a516c6a155338e321c5c22453858e424e12268c41b17c251ac2a78e791a1e453c8a0910d27365124b1884d131022f32687c943143251ac20d8e7927365124808914108b2343aa70c24d074146d645093bb15ce21bca70474d9a0622143a088c7100646d4be1874caa63191ca97c669292533e667c83fd197154ae4b580db294d525606380c90dc11a5e36c8fd30d2e0334a4a54d78c8e535aa94c32506b1549e1518f6aa36b46d46534be18e4a2f82a42cd770d7e35d2a26c079040e05d2553c735154d358e39a87391ac505fe0bf94499a6a34dc4568c86a7d3323c8078ca08e1b047c38650dd823e2ecc5548c8727d2437463f539b9432347493388ad19014cd69cd8030a24b153c2378be3224a398408f89569cc300c471f845508a23982892c54f08de449408f8a190f6e2b1caef8d16a24b00c471f839f191e114c65050e9820e0d626fdc4c3089137d60ef91a88e2733946b28ae51ae2357c3898ca09a671c94a0d96351ae524864908ce299bb3a5c79c944d0125333e5e18cdd18ea250c2bec72508aa5494438886d107a15f4385888a97ab422c215912480df00cc03787730f7e08dca24820f21d246348864787abc6340c44588850e82228443c88c7100621fc5df8df51a66333c5ea87871a6937d65e186d9083632ec95d93352a7a16b460086c722a5367e6fd8a191b3e12646fa52898e4a222cba491df10da58c49554c75b1ca100c2028c749bc72ec46ad4be18e4e378c9bd8d6c95832b045f091b52e424a226fcc727259237e27a2c6d91cf205ec85c910d05be3d126d8cd030e4a222c4368db0a6a31c7c390843f26a2120a9f3c94317864f9ca744db1a84a54925e5c88b114e20e48cc94852bca34dc580936f1b152b0e39a873b1b622b0c66f809117953bb63518eed0d3954761d085272b79545e35788acaa23035c06294caaa1f1c7474082f0a9ef1adc6adc63729b1337635786b51932356c2038cdca9d318dc329900f08aa2c0c1fe8c8ea7cf21bc9f342edb0ba154c06d82cd05d9539e8ef8bc29ecf036c7b354a986da148433494a8a9b31c94b41533b890e4cec21f80db18e5535ebf0869ca9a7035c0628358a99f106c0d1879b1ed5533674e848d2289532e1ac98aca987443c15354c1a0ea422c3759084a97f11fcbfc86a4a9531c7ca49852099db1ce439d8cec99e31ce439d8cf0a8734924b3f802a93fb50e44fe54a7859a4362a51c4c33189525632389e923c21b82a49c4bd0d45523e39287271add521eb8385d4a90b35bca4c8d7ea8a71cec67f4be397c61acc35886af17bd2f8e5f18bff0d72354a5f1c6b50d6e2f8aa25d0d92bc53546298861e99b7336c64a8d5117be52fc6aa5447aef6345a67bccf717fd51166598cf51b0e2fdca548d8a99ef33dc65e4fc99f9235baa20cd6508a2352aa16c45308aa2f72a13cd6d08a23542a12c45308aa34fa480c901100a36225eccbd91a7133de6cb8d6f1b2652fc67e49019b12533c67b8bfb120236326aec6af26d1248664f8d5d15c605f449051c596ee17845ba50a3810e023406080cf23893a0ea3e8fd29cdf3a0c7374e699cd20a3c14490a2a7d3322c9f48c7ea84727641448e469cd339a41408e7aa83f34f4689852d1a614ffe24690bea1ab14342a94283850627627bec05321a93dae7b593ff091a125c8a14f6ba27a3a5c248913a8347389c4ec848d1de600047be81a31ed543fea88896a9f4343fc7cf848d1f413dfe24b8491224d3df67be848d1efd4d4e24b9352a8335064294853116e550665c6852b16d9502604e85548507069c1418e46a7ff3a642448e9a8d4b10fc35253f1887e50f49da53efb08a520c48353e98a5a32129cdc39f1c7f38fc9cd95411c814d3e0188285132e3a2cbf884891d114c2e4cb8e64a37b0c349694e799cf24d3a6a4c3cd0bd6352273ace77091639d28c0c3a10a4e4c2a176c5530a1e1c0c06782ec8d4b)) (q (ReplayFast.packedGroup 6 0x106c50082a30396107620e847e8acf088c004838b0496093411e83ed08360fcc38682ed11c6280415181cb9586072ca6642eda6261c4c237422380120e4403785b327a90026037856700de0024bd1844b0cf20fb420d83f307ea014402e814708de25144718029004e10ec21c8669249216e43e88be1263613b42a485410f0e088c0b282a505da41f2111c8e30db2106c13e951129964c6430683091f62088c36c85ad28ca52148aa42ed9a0616b469942239d3a45147f38f4122a61414458405d8cf20fcc1f68147044611ba004c06f0ace002436c806f0cf20fb420d83f307ea1b7c471862924c60594176816930f60404316829d054a55f4286907d0aa6133c02e462987da0fcc33c806f0dbe238c004841b124261ec55486291b3e2b0c5608786958744ec74b8493227d2b0636c81cb08aa52148a94aa980de2804547c62d14ab5f6cace4a018b7201ba3bed10719b9002603780090acf0e4c38d9196843f42042159118801301bc33c83ed08360fcc1fa838d0dbe238c3be926302ca0024277821f05d900260b29263087e00241768169020214242a9862d099e0a74152957d20fa017602e848b0335017689d914121663ce481f90df210201742b342ed82ca2802004c43f011a010ca4a8695001216e409c956b005654bc176477d91c6106c4908a55151e1a84887877d063e0a9a547d54b0a1e19244b54a558836238c49086f30a12240438b919692031a7c480910f0aa6041c15349018d3e443c48082a691c72f0c63a8bb10c6e3b6a379c6950012552a36fc5b327c1002636f800904d608a2111d5311289087e0b4810121aa18b20e5c49909163a620cdd0830856446a037c3ed07e601bc1158391047a0934125819b28fa072c1698223043e238c20d8be10db2578c6818cf72892503ca2288a1110a16c4b19853110f61dbc46386f30d7e4aec65d48e3abc6340c6ad422385e25d920e5c19b00de0e2c125824d047a0e441f983f507da072c11193130e2711d438b952e844708ac111811f1432268ca2488a110de1c4c456d4dd016a47b2389d4351a4d088e115821f0e1a106ca9398f9016a3ff4a6e80c7292a041c082810119e60664a5381a30c6a088ca6c871316022acc57f88238e4e22b2111c22317aa2c043618afe843f250c5e18c751762501c22a94e710e21cd4385883d2c5a33e20e5c06f047a092c1c8950f2ec9066e037824d047a08ac1f6841b07e6153c5f181cb1a060b4c36c821f033611bc52a8d5b19ee5124a22940f0a62336c228913c83370fb41fa83f300de09340e58391047a092c1c5819b273e11cc17891cf0e62162210fcde31785066e56f854f0b164f34007856b0ada066c0678f7111c6121c15194ce83970fcc037824d17c60fd456f854f049608f41c8822b07da106c09e81cb043e2b0c52a888b10da1c34a93940728911c3699d8647297d087e5f1894317864f9c63a94e90e6a1cec4388cf919be20f441141cbaa1e162a09ec47330a6149c323952a80df072ca3e821f07261c7c94e806e80eb11ac96f406f80ea087c1c981cb28fa04f436c871b0e420fb41f9893f1a060dc41b7841b07ea578c3868be10e6616a4037806724c60a9414e8333135a112c023816b24ee149c77884ed1116221428f8817112a128c567820115a126b627884ef31f20404381406f843e0e4c38d835f039651f409e80750db20fb420d83f507e6340c3868721127e2f84af1837106de0dfc13e89ad17b239e444290b91d42443444a96c900dd26b64d6844b2a22065468187330b52578c453888b23321fe441c948721b62b024d6d5110836340c3868157124205b43a6cd212c791c36af8870c80eb087c1c9836f0e3e072ca3e83f307ea0fb4a54807509a3552ca53869f300e530a03ad263008e01d47fe42238d5e1adc547421f8cf2087c1f68d03028e04ac0e5841b07e60fd4af184d10446112c4a292490cd21d345f096ce8447072c1f983f50446498c03c84f12cf213ba111c3ed028e087c68183f32bc6134409581cb0836088c2748921094a286473c8d2d20225122111c3ed07ea051c10f8d0307e6578c268814302720e340e5841b0a3e63e40ab80b509de1294284855528f2031c15382d104f6088c5f089ad2c7a05d24d6c12b0b521cc43918559110a417c44a94850dde5502268c943178631d42d694ee843f051c0e5947d07da0fcc1fa813902863f4c10f926300f23ff4a9789ac843f072c1f683f507e6051c0a1813909a251f47e982a7300e529c10f8029135b19e44a24901b00e087a386c943178631d45d894ee89a3463474189e9065e436210fd3a506b2041c27841cb87e60fd41f6867917c6087c68186d912020e4c390835f0e360dc4399893f0b6e11bc9f381cb1a1e26b426841cb97c6340c20d854f27ce295445388590ff2466423785a91242498c0b582a503963c241e9870d19ee2efc9a092728e1b153c6d8953d2b7644f20e5c6d91a06106c0e5870d17aa1afca778afc8f371e6ca4489429203087c1f9867917c6153c1f6841b0256051c6678a5512022f64696817b289239e48dc490187da19e40958147199e11bc10f86d907e62f8c2a7841b124205940b4956b08fe4c3424180db0c2600a416a89011b625112490cf6b08fe120c06d80c90052532a10fc3f30cf22f8c2a783ed08360fd4ab1821f07261c8438d871f06de) (ReplayFast.packedGroup 6 0x2bcc36b835901a21b6c99a83c7085637ec3fb91251d123cb4073925881a35514153802923a648a2056c3f301a202b41b5872f17aa27fc9e393c9015e08ac11e96b305721b7c33d91cd27020a8c14b881d001a4c4c1bb8b65082e06540d192c50f72272c6ad88ee857302b41b5872f13fe4f1c4ae8d4d04560fcc05793c9001a1dec989867b307e473415082a3052e153c2d48b6502123cca056c0d107e602b43af96b30dbe19ecc1a91cd0e564e04006846f0a9e16a46d882b904560a841518bb1178a2c0c39d9288978b196c438883d2836202c5eb8d010686379a5d8c4d9284e3f24a2085311d0a5fc49bd834308a22f7a26cca072d661364503970289b335bc6b292c915ca380caef42b981a20fcc3958db1239a16a4056875f0dbe60d4237800d0cf65acc1c986290e420d7c1b880ab02d6631425284d90572201422a942d08a646cc6a142b9a836202c39d8dd31b9e36fc6d982b91bc9202ea778d3289b35acc50384d9284e3f24a20880b0e4e4dbc65d480b99ca2fac5728ca126f60ff4a2d81f71b91136626c97031a811366b818d6515ca07dc26c46298c520fcc1c9871b06de0dc46ea9511054e055c3c8816d0bfe1f1422746df8ad21b7c9e6475f849a4f24390871b0e3e0dc433198c50872131cb6a85150ead02b633d83f312ba19e4c1a91cd0e564e040068dd715e616a46a680ad19b2042a1b0c0770a41042e9c8880b240d034633d80d102164f1c14b823d13fe1cbc1b58377076a2ec44f58417260a023409140d182160fcc41680d1278e27fc057836b17aa50dc3978d4d06c21d7c8e69381052e00342d4837716ca33c23afd83f021503464ff872f06d6034472c8bc481a30dac068410b92ba19e49c0846f0ebe042c03b82a307261c8438f836f06e260943c2cccf0055042ec1a867b239a1cac9c0854f0cf22574237800d0ebe042c2dd83f304fa18a40b682151db65054115823d04962b7c1c582a103461e8c39181090c6a11bc5f18dfb08563c7c9588aff100a3e843c28dc729b1042e13e837f1ee205ac0b087c50f123b6c71f86db1ed6092c1c58031266a37741e3810b0fe21e649ab475fa39a16a433c800d12ba11bc33d98350a9e4e0439583f31a9a2bcc056875f04560a8c6eb8f338346085456e8dfb1e3f14c42958ad69baf34846eb475f87e61cacc1a8af3015a35348e685a90cf200344ae867b27020e4c2c5836f06e201dc0b5875f19e327a466cc6bd17c63bcc3928cd919e22014c554cd99e121ce4384873b21f63362784c72529de5cbca468bdd2dbe2fa2779cced1de61c9ca448ae49de72f8c55488951de636246a98aff1e662ffa779c6ef2e5e14c45fb4edb87e60e4c390871b0e3e0dbc1b88dd52b7a544415384c102ae1e44c03844f02d9162e1f983930e361c7c1b78dd515e6017415340d187e60e4c11e824b0b161d7c0688e598e3a191ca50458b8e321c5c2c598530a4e37fe351869d0dae50da6fdc42b084e5fc49a68f6a9bf34d349034af3818a0324428447784964b3423b802317612b765798ae915ba46bc57f4de39de63dd40004dd7a3a246ea6eac27b110e4bea6d8d1a304c21d626cfc0c71b37106440e475f859a479c06b80db0dae54fc3af44c58d3e1a8432384c49a9b06640f281e70eb5062630081889a734c843ab4d2d9b121ad46a64d27acde012405a80a709d20324b28482d849a4f1ca70805107da051c09c9709105a4602687cf5b1e9e19ac78f4cf99baa047c6eb84911b3533de8e7954e99bb110c3d18be099b712cc34f4cd388e6614c29394d6999f1e8c6fd4cbb88a2115456c4acf86d60ee494d8ace982f008c23a982697f73f4ca97802a905b443c8f39805105a0eca5f0d65f30361752261c02b09861d8a4f5c9e901163f4c4f5802a959f0dac1da93c707da4a2c5674bd996e23eaca0143bb8c0a0eea5eac72f082a49ea5d8c23d0f46528c26e4acf877220b60ad82a6801f46b4007872323ea20b2561d69d313d2b0628d896a95532f8c44249b3a65226cc8c74a199b121acc5fb43618d960d82500d8e919f126ce1548179105d24368f298a08a9b5f642a649018e4a62aa10ace59042a125c48648e38d7a57b23c3c0a300a91a9662786a48e27036c13d470d9fe239142468ff68de7012405a46df982e4a8234bc38d0f4d19a635c8ad88c5351a47b8816c8acf011cc6c44d1a77e1dca004c67b0011088e35b86af17f505fe0ee8ed681ab03542c5823d0496543a037c6490d2d0176c03835880130fb420d806f0012250c0bf867900ba088c2dc87330e321c6c2c4839304960a8c0b9817708ea0774c3a422387e60fd41f6839100a216e40a3846f128a4c6c3348f4480bb19e41f983ed00ba16e439987190e3616241c9824b05d905fe004806f07e619e4111822b072255940bf42c7823e356a0bfca191346047c0bf422380120fcc33c89a307da01bc11185b90e661c6c1c9817b0db2106c4a18e791bfe047ca24972f19a634f44d98d38844700241f9867913460fb44a1806f08360fd450087330e321c6c2c383931432088c14e82a502b6059431685dd116e41dc64642238e661c5c38d84d1269225ac379869f1202443c163863303974704153400987da106c1f98009045608f4126824b0716088c2b38d032bc60b4c4718be103964c4c3988d5b0f0d072e1f683f300120934111806f11c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x494cae489191224cc24a1c47d1285287e8f8932b060d28660ff8207096527fe0bb817303ba055a4fac4bf1c4625aca4a850f28c1140e23e8d1c879f0f3c28149eb9fde22124f4cd7717e2351c8ea8d1e93975ffc38049c3b00e4a524d3c6b50d6e2c42419c83307a1268658c86b916dd26666b88b7f2b562fc24cac54b0f392486148842b1ca1242e2e187b891af235c48542b38116021c06080cd056522b601080230c9520b600492f69023007c011857286a7185c3028353019e18e230bc0c50c2d202e35f8a7a8fef541473b827f1d151fbe25c80dc8ebf1a8436bc6d70daa037232acd2d0d62352a132c265138656aa314d459021d13765e086b9193113662ad855f15c112ae35986af163111de38e86cd0cc50d8611894d885db1fe4994426d8ac6204202fc45900bd093635a86af193102b60568b1d0d722dca125d1ff0e0108f60fb9672838f1ce439d8bc881ab12fc9f540d393ea3c12056c6b30d622c42007c223143100261f683f501aa0024069800f038e051c09c872d13fe0fcc1b594c70cf619e4056823d04da0a5ca1c947d09b108f6396824c838f003c06980090e5a19ec1b583f301aa19e405693c704960a5ca3e83b5038e5f8c98987f7014e11da007c0d301aa00241f9872d06d6531c33d8679015a4734007895d13fe04e40ae83b904da0a5ca3e84d9249200aa007c72d0cf60dac1f98679015a4f1c11e824b28fa003c989865509b9034ec1f800981aa19e405680090cf6473439580d305da12ac924949d0c0218a41f983610b0a050c6cd80c72392387a314c679047a092c3d1864b0e290d8600482ed015a035433d84ab293a49241c983610c5112ae3f780d285db60d400440d58ebe0bb405684ab07e654c4396867b0fee27fc09c83911d06035456747f78e5a19ec05693c728fa13723afd83f09551c16359972e85db02b425583f32a621cb41b58679239a25744ff82ed304e13749e3813902ba3b545fd44dd852e0ddc26e46f5842a10ac36fd7f11efe4ac2255c3f30955162e2988619113a1bd2255c0090e5619ec056983528fa12ac390871f071a0e2ca5495bd00ee12fc2c544ab801260d44ae872b0cf619e405686df049612aa36fc2ed0dbe22b457946df814e3ff2281c50309d91b6e3978f6289b34c4c26c802b0cab53f405e879c89b300a41368d27045111dea7e84ee857318040c797b2854733dc331426fa452375209ec71f0a4211ac33140ad87ea02b2068c52b251902b61f680ad00121cb433c813d06d60344151826f047a092cc1f967f0f462b0c3dc426f827a02b4004872d06d603441518acf04da09bc90d89ff02ba33741db42a380121cb41b593c7047a092c14b82b907721c8c9b092c481a302b409e80d107220024396867b06d60fcc567826f01aa486c38e8be102ba0eda068c13d015a00241b5872d0ef60fcc33c867b17c64f1c068822b047a092c56f8477243616a414b82a305720ee41da8723029a4d841fd97e324d218d43ca85d50bba514426c865510d25364420870b0b45136625688b70e0a49f2256cd3703462c021d7c47d2a850ae63d184432f9109361c88ace838f0dac9e3823d049a092c007413d815a002490d813d015a00240e3836b0e5a057414b83b8827b02b4004867b027a071c26c983f0a9e04e44ff867908de0fccb59872d313604ac679836b072a09f41bf8acf04da486c8f0829d0b52059c0ae84ad076e0fec1d786db057222145e588c72bca201236dd6b319e6255c6b894851a3e3c246bb43af8db20ebc9dd948489b3051c0e344ad8c061b6410a89d71cf2426a1d7ceab20163d2a0e3c13d015a00241b583f3072a09f41bf93c7045608f4126824b15be19ec396921b0ef60a5c15185a907720ed49b08443001e11bc5b281c713b2068c1e3802f28fd071e67996b3307e4a2456e8afd159a1afc779413d827a0e440568009095a02b4004813d07e619ec3968acf01aa04e4037413d815a00241b593c704961cb414b83b9076a49a40f4841f01b60cc44f483af0d410356136826f294d034600483f3105a4f1c11e824b01aa334c09e40ad87e602b48e6815d02d24e0433c800d028e11bcc1a867b0a9e38fc0b38215038e16a4068872b04fa0dfc6d8842b09b20e541b583b9078e0a6c3fb97f1256203c492c44d98a9e11bc3af82b90856136215cc7250e4e0ae226cc46f0a9e51ac45388a10ff221bc26c880b29de2014a1287d5255513665df8bb109b20a6c73040d187e60342211c6cb1a721352084d3b7231d034605681390286626c33d9835239a1cac2a7816902ce057406886db06d60edc1dc841704da0a6c9f9810913d61d5421185d68db702b40a38679306a4e048e6867b0a9e0034237816902ce08543af80d102ba16a43958139028604ac36d8dd50dbe4cd41c78ddd1332269c4ca8b3113411d7e39d875f1606244e6d08e05092238023afccf503ee2afa36fd5111baa0a9c213942b12411b6e1b786490e4615642378e3f17c6417c15c8725114221bc9f4839929710ae6b448ae481a319e400691cd0cf660d42a79381015a051c237816902ce08540ae8e3f0e5604e40a1827d06fe287c068839506d60edc1dc83c7221e0a6c3f8879924a627a4acb842b122503460568679001a473433d98350a9e4e040a3846f02d2059c10a815d1c7e071c2d4872b313604ac13e837f0216) (q (ReplayFast.packedGroup 6 0x2b521e5d71b1321047602e83cb02391006294972a87975314004864d0e7a1abc35a8d2d19ba351468885b107de100466f411d8a9e1934a62846f023a473400693811202244c14e89d2823b53142a7864d08de0474ae68735023e2b3c702411d8a9e193423789010e6a047c702811d1b210ab699195e483e3109cb46405d80ba486a0e3c45508a650946a3805f8a62179491d405da98a0174326805f001a153c2378fab27020a6c14e86df118607c2055d2650de21b0c689405f8e5a098c2d4864d1f560024392829d0156201431b81c7023e536444588a71072466415682351662017c61742ad979e5a3c5e641c7a85a11542298d47079630fa055c1c7055a0dcc3bd80aa8c1342ec85e84911cc90ab60e3910f01561a9460241c78e4a1822055c54f0c9a071a02ec05d0c9a00342a794c508de4e044e982ad05421b7c46193810c9a00342a7846f1f5602aa156d381055927a63978eda93a71174397807700f2058c1d98c6113da0ee420a84f901ba5bec22448c3900a0d0ca1642ad8a9e193400687431f5600240f88805125250b422a9425187e14c411a847d217d07c6326800d0a9e071e23780ab9226240202ed4c5001216a43268fab0e4a01740b183b318c227b41fd8d7d055a5494c5588710e6a1cec40d8cd280bb531439880090c9a3eac02e82a7045602ac156863707f65364ad987ee815716a42a7864d08de071c8ef8373023e2d943bd86f480bb5314398800900ba19347d582a101560dccad983fb03e20ab61568735023e1df6494976c855b18dc40287250c9a2aa445094d9118e21bcaf28c47125208d45f241f18c9a11bc3bd854f1202244c08f40aba9a607c419a8377001216a43268fab251606541d983b502c20dd4c0280ab100a1fbc581863710de1dbca6c86f10d86311c4f4838712ad02ae326846f1f5609f4392877d084e373cc55405da98a017403b8169015605ac0b1864d1f560ecc0e081e513da318400487250e6235f41bb83b9245a48841ba85d313a6129468188a12512230c453887f100a4664a688c0280bb19347d594c500ba0a9c11582ad280e21bc1f88b038e4a22843f7c7350e7624a466342ad8b520fc40e3c65b10e2206c8ef87350e76334a02ed4d305421cc402e97c907e24a2a02ed4c529a619341f8928b076605840ae806d00120ddc19a8fab0e4a0ab40e38cf3245a1fbc44a88c71116201443686f10382501c35f80f900ba300a3f7d4d3251633cc91683b3118605740b08f3303810ab67e994c529a60cd43268fab00121c941f8948725160ecc1da815d06be0dd4c0287ef09f23ec44028637261239e4a16845508a62c0ca428d471a86100c1564e799a06221473c95ac9fa75254a944fb19fa654a47d84fd3a92a3ec69848c059a06230e39292892836230a3f7c64d08de06e402a47c18a8a377c38042c999b612cc16487ef0d3904569d98e23022a4f145e881e70f81230e4618c038f1608d46018f6318093eae33d8be29f434ecc25f8ac09eff1c949374f75897e47b4a6e8eed002a02d27b1d72917f13d6e25c8c729e97193462994ef13f5386643588370af215fc3878e189e8b497ca304f398d7a3b02799c0f910ae4d340364f2da8224eca784c6c70f153c168f89315020213c2780d23707713bce010801104b91f9e365946d09aa1d5c0f68d2288bb105c22e43a3883e0e8a2bbc8370fce21ac39286572c7e0e0c2bb88a29db7103cad94ed5808e11d2560cac10d393aae25e802a9cc347b48e24e5984320a9a710c0db097231cc70fc4b90a1e13a2701d5750d3e0b2c0154e018052596a36bc6d7317137ee25f98a09b8f371ca5c4de78b6a18ca1b0c6b706c137761429402936726cc71188030d7a37723b1c3ef1759063e7bb8547097e47b4276804d013e0c0c17e8701105e1d8c0c784b2839f254436582bf1c461c7438b81cf09a9063635e818c98471abc35b8bac838f1c944428f69184608d40e34de58e6a1ce45c3479586f21e526eec8cf2a6d375e39a94529bab1af45534dc987de2ea26e3c38129b1344e0068d12998f2c0c6634dbf8c6e21b443c9649280d369e6d38b129b5736ac6204d2d8d5e34b26d0ccdd1b4119a63348a8a97431adc35a8ba09b671afca464da198d21ac46204d4f8202154a69cc5b531d533661b18a029253193466c42658c6e09923cac64912510db61b68794888f145422346478c8e524a45ec56b11790a7e1f6829e94c703045314d33905a4bb2693c739287d285639d95cc93a752dc71041cf839e274c50a4769839a1da2682c0db2a0533c60b295828f2b022493b41c581921e5201dc1c50075311e623900f13f5337e357933e99bb1ad49744cd988b2114c93349b5975226d462049a7a84a51024d0c9a713413356c6494fc95b72b6ca9a4cd399aa337cbe38d0497c34e3c31949eb906e27aa5ebc73b0e6e339a5ead5790d392f2ea8287f71ccd2f2638e8f0082ef052c0bb4bc588ca161a08dc11b29e12efe0d38ef113b25bbc7234bb58c16603428d87009663314c62897291895137659884dc969b2d445a6918916952ec61a1989295e72bcc5d686b918892b6e35386b115b52cc635986b117692bce35886b317412b8639d8b5895bb17749114acf8a622b36698852b1a9d2b0ec739486824f12fc711812712d6146c06c8122858312fc7118115058200ac3d185d92766) (ReplayFast.packedGroup 6 0xab2352c7350445158e39a984e8a5f115444d40ab8e4a1abc055415188aa05421acc4531756403a08ec5310a5e58ca02ed83f0cf6017406780cd011a022c326811d31961b84a62967f0d4220444568d7c823b017433d80090ac6531408e8a2311a627c208ec11d06b2115441c411d8c6e1abc4b789bf13ca1cec298811c8ac71c944c28a49140a274431b873b06c6349c51c9497145e11542b1405db07e01722d3c86910d6466444a82ac8ac716b444540bf8d6e02fa22bd4ad24d511362ad8d0c87031cd46d7433b8d5e14c430c889d0ddd09b639a9814845b1adc32c405d8cf601720a8c47d21b647f441d85dd10f63ce43ab40bf846a536202ec15100ba531400480bf07021abc1168455023e0d6461a855b06d108b61ca826d1a2e312c5108a1d089a115c23e822d07de338a116c6370d5e1cecadb836929b221ec3b78563045a19c419d87650f8e566229fc87b10f2232c44b82ac84db112c267853f023e278c61889df04d914fe29887250e5a1abc31b847d0b5e0f2c05587e50b4e4e041fb90e70e76383429f83ef19c114fec7c83ef19ce537425f809f0a7d169e3578c53023a0fbc6d7453fa392048a1c0c15100121c94326838108aa003408f8d2f187634f431b85ab0cb219442bb83d390ba231c438438180ba02fc0a8844b298a00243928d1d18a235a431b83810d5235cc1e983ef19d20d8c6938d610963537425f91ed013e0bf4c7c875e87a734742d788051aee216c2f28a8d0c32595457443818c6e0e04a6c873b0d490e0639285af07ee2ba431b83870702349c6b083ef19d21cec3cb88ab06d221743d883278ab2403205fd4c502a202fc357872d001219341938455001a047c1ac8c3517a634c42ad823517b20d7c7bf4359823e193400686af0e4a156c055836918790c9ea62805d02a202fc357844b00120c9c68b8c4b17d211f431b8235068650d4aa1853f10d221ac35e86c30d7e023c42c88951ad6359c3389191239a4e049c8920729ba098c28f8617082a274c1ac86de864f02fc357844b099e002413e8725072a0c9c1e38c3117465d0c3f9844d08fa14c41e583430cb2207c3f2878b27ba314c2588c49097e4e0470443278e4a193435780ab24ce14c43f283cb08fa16bc31b83d3023a4e043858e0d0b4e3da440a884310ba21dc44a84a10b4a188433883270ded169e39d8387046a37045f38bed178e53741f886f287970f2c954458fa9ba3884a0491ec87a70f4c11a943510d221ac8cc88952e5246442988d1e87a72f3c02f8bf0817f1c9432683d308aa003405f8d2f1a7a15862d5865887a7002413e87251a3a31446b48bef0a0618dc2d786b7046a550ca0386bd10d21fe442088590ce20f4c32c8d7687a7098c1ca9391240e27a42ee83fb19d238cc2d392ff254e0f4a1b4c6371b8d09b631b86af29b200fc1168381285e158413642258ab631644ab42238d86228444c948083e31cd4361948c82a307c441e81f1001205446978c630ab647ac31b845882a300240f8822304fa19341ca86371042473400685a907ee163c39e8225078e1fc41f7855b08fa47ac4458799185647f441a83690bce21040a885a4844b18dc45182250cad228e1c0888b8ab646fa2c7c0091202163c39d83ef2565208631b888b113630ec2ad85ab1041226e2d8847d0bca47f2445c6371a7a31c42ad845923d521c62f28cfb0e9520f635787253156234c08f4839838e573240dd3910ab62b72111c0091036088c61180bf0b6218dc2ad8821a1b6116641d883d10de116240dc9010e123b1408f422590e220f48f541f18e5a017426794c504fa0e540f882d710421abc1128d170c6e493c434887110d6466442c881b112a0cec1568d6b239a16a49c0847d23062644336849f0ce214d46b386bd1122098c51295751f520ddc123802b01463c52156c6c30559089641c822490fb49c492748398a62493c2d797712305208639680090e4a34746288d690c6e208439e86a91ae620e48e683ef0b520fdc674850315d20d8c6938d61097e222c131867110ee21f445188630ab23cb2445c37708ba631409185590bba4a9241ccd771a3a20142d785e510b62a341fb8ae8904318dc0048c510ca621bcadb86a4900b35dc8cc880f0d4b0fbc67441f1801207c43528c4b17d2493c11a834310e656243f086bd0d861afc8c28d6b1ace0aa49c892071f2207b435084b90c091a963528c311746493c298966a8d4b1abc392924f10e221bc4358863112a228439a811f0a621bbc35e86a52e264732352cd1f2d622fc20f8cc511a3a2fbc3338871103621a442c88410ff218dc6b4872d072a140c2d781f123063b0433885330a461af4131831b0eae481c4f485dd07f633a42d3876921c119662f287352e625a320f8cd691aee179439a872517de1adc9778ae90cb235840f896708cb32fbc11a86b71ad235dc1f88ce906c6203c463886b0ff61964a1997c50c6a20846b9461da36a1c2438594a50cb1163e31b87250ca662ac438870b2c6d116639286530cae1cf41c087b4838f1c24385811f113658b208ec725115653649ee8863070210ac30e91a50b1e50a2055c7350d86366202ec05d298a153c08e88050d5e1c9432681c7023e511c45088a70ede466405586a508b23b0c68946a59a0e4c0c93341c7a84a14c422984550d5e1c940e393810b5e11f4706936f07ee))) (q (ReplayFast.packedGroup 6 0xc9c0a88936801760fc0054459878a1e2a01dcde516ea29cc5a78ecb16fd002e01d83f300150e1e396873302ba0da21c0d3f7084e485a1b4c36b1e02555a1a7d71918c90c9e39a86370ab616ac1b4832707a508b6357822c839f1abc352400b8e5a0174a6287330b52002c08881cf0c3a0f1461a41cf965a2d8431b855b2bee115422c411187022dda005c03b0c9a002c08881cf078a27ec1fb8a9503ee220c20183ef1839073e088800b0e5a1ccc2d4861c8223002c396873d0e6616a4a62803b00ba1c9432687ef039e0fbc9c083c5184211f41ac8c3f07ee2a640fb81110f161aa4ba4828b19dd044654c8c211da613543f38111082e0d3c6a68c49041240120e7c72d0e6616a441085e5078a0fbc610840327f607dc1fb8a9880171cb439e87330b52531401d805d0e4a19340e7800b001a047c5928b690cb20f4c31b83278aee194470c400b8076531439e872d0e6616a40e7805d072a0544005431b8e6616a40a8400b88aa002c44d8b348017115470c8815108621dc2ad847d1fd618dc8c1849f0b4a3b0433885e70a660c6c00541cf80ba1c945948b5d06b218dc5b5882507de0fdc5a78a730e760d8c6938b75039e2dec35497490e8222aca5c83870f66218c193482580ba2dfc2f283f714e607dc9fd83ef1f4920861e28c528fdf0f14618470f838e2b9a383c3c518c50e061e28c4a86a70f1463842bf878a3142116c6c31b7e225c378828b1bb9074622a93cf03a107d6573870f1171074640a975b0945044615f867c807707d401d805d022219348e683ed0b520dac36d800d298a0fd4396867d1da60d4c1c086b726ce2ddc5718ce30c6e20940e88d67045a34fa1c0c15117d10d4e326867d239a0fb42d4800d298a0dac396822b278e04ac0ae83b91792443c47d882104622fa49bc8bf8822307d401d83ed06d61b6ca6283f5022247342d4864d001a1cb402e87250cfa3b4c1a986b711320174396864d001a47342d48ed306a61adc1c08bd71ab50e06326800d06a61adc7b4885d0d964e446ad85dd0e762a3455e4353ae9205441a9422d8d9608b21a9cbed06b21b2c5ee822da7220afc1a9411183ea193401d91cd07da0daca6283f50e5a08ac9e387a702ce05740b4872d0772443c8e685a90c9a003402e867d0ef62f2447d81110d6e08c45aa94ef14e62d3c5bd81f708fa0abc839411191460a2c147811108aa11f475141118e4a5e045e38a8903ee33ba01dc1f50076531439687330b5204441f6822d0702047ca7b8bd287031c9438386b711320e046ad470797d2187622a847d0afb57dca76883a845b0fd4116811f29ee2a145e78bdb03ee220c2018706845b0fd402e8725045a1adc44c8f6910ba5d24392864d0cb226645758d7510de2a346d4847d114217746a3954311c6358a116c22d08aa57dc41d886f0c6e195a116c3f517e22a2423e85e503ee2a349fd885f07f62114516955682235314396805d0e6616a430e403b83ea53141fa836b06fe1cb402e864d072a08ac1f693c702561e9c39985a902ce05740b49557077210d4c01832d195a597c20f80d901762344bfa8559104e16ec01d822d0afa1adc58b403b845608c4145828f02f638a472a8e891c7639242298111007508b61e387f50eee244c2bd883b106e206442e822d1a4a2da2116c6f508aa147c3109245094507d602e872d03ea5314445822d1da620e43268259078a5d243c586cb09aa4e44207841706a60c5c2378ba11ab61fbc6e94839a702193400687330b52228c35b883902a22dda41cc64d04b225bc41e842b1ba24a4cbff86ff327233e2116c72d0e6616a402e861d045a0f145d38c4b0d6e4d9c61a422d8e4a20e41e28c3d045a2e7a41cc3c513221adc41c8bae93231c9444c865918a5187630e8b6116ee2c5c35b93668c3b1c9430e8b0f045a2da230ec7251226115430e86b711362c7a489c72516fe08b4589488b80ba1cb444591cd0b521934006835504b21c9448989bf13a60f144ef8dd121ce53bc6284913903e26444898f69112a5bb49b38b7c91170174396888a93bf0d1c19e8bac91171ccc326888b001e274e4c883c5186a4d9c625499196c24d9c5bb488b8b520d543268259111626fc4c849d1878a30ea4dfc3c5184526461e28991067a3da46e8885d118e21c47a5499197464d9c5cf488b903e222a4c2c65916d1222e39286591115244e4898b0e83eb1cb4a6281f50e6520463c58233102107d62d4805d0c9a3c3c39681f5233600344c28231046a05445944985914608cc0a88ba29147054458941f5914620e411981f50a5e2c4a451c231046a228a4b7cf6910ba186c2ee97490e4a25bc9c886cb11322dea4b7c7251ed25d2442e86210c36147c4b7861d23be1cd45bf496f8c9a112c22a87a516fe39845bd49138e4a226458948c3a1c24ab497f457d96ee15f45b048ad8e6a2b82451cb090d6e1c9432c489d959630d46668cd91a2d226622a861c91172da49b38b7e907b1c9445094ef10de369c5944839973e14bc5d1482196ee2e2c3f18b60903f1abc35b8b1c90231e2c11a8b1a900b1cb466583b28fe742c41488e6c8fcb112c27887a48ecb254c736475f8ebe1d923e3d05d051239423b2ce8d1cc6397a3afc28b05020a3c738473d80ba5322379c8610c410456828904b091a393a037c115278a062c03743af846a0eba156c895118e) (q (ReplayFast.packedGroup 6 0x2c74497892b12ba2df42d4872d16ae54c409781350bba177c9c5939127122e1436a841701aa43b406e90ab013a0b9c797413588fa16a4a9091fd092e112c74583a1052a07ca097c3630ab60b9419b8341084a0b741e887fd23ee211444688af2a5a18f431f812f026a179c2f1924c8fcf1cec6f58b57084a103c6fb47e58ab647342d48d0d11560894573972314fa212431d844b16e60fc4a968b970bbe163c5c2479786a6257409b92eb035247342d4872d001627945bc8ed308fa268c3cb86ff0df64a549c885dd0fca47f23cbcb190fce1ab43cb89a093471cec39b8b531f022e423f3cb790ab60894573863b0f4a1e5e3f38b9083530d4c8e685a912ba04dc3728355035204449c087972b160d1c23e8deb1035226e35e86411c45206e35987270e0a22ac35e884910351f5691987d5246e3eec19792068fab434c0f98e0a8f2f044439386e506aa2cb458b86b3068611f46f5870883531e5c0d493810a621b941aa91cd0b521cb41e2834713d21f543c5864111361acc5798ba308fa5484a2f85dd0bbe112cb4a89a30b1e3dd24f4c47d1bd11e5e97593810dca0d548e685a90e5a1e5c58486b30686226e23e8deb21cd1e5e9c085310dca47342d4872d0f2e1acc05688391626557c23e952114ce517c2ef83f10896163c58a4797a5d614c48738797068611f46f547978e762c4c586955f07e2299a0d4c531239a16a4396800b035219443cb90e700161cec4b783c51542309c1f892b68f2f19442988b2f16322de4aaf96ed14f222541f8879716a50d4e09b800b06a6226c1618675133327445b3489b826e0d4c08f94c50ac2226c1e28c3d265a2e7a44dcb0f16d22c9435986a486a704dc005899906a61c1e4df86750cb31c1c5c64353933204dca6286590cea0afe2d7889b057e1ed41a9489b96fa2e6c362c5b10f691966396800b0e6616a4328896f0cb21ae435688a3078a2e545b78b7917221b142f2889b097e48bca9048a398d61ed462646c5972a2dbc5c188a316f2156c1e9847d2f9a1b148fe47b58bca1ed24f2d60518d1266609b8999069e5314ac586b30445278e3528b2c937f5df462f49a3962a0f145d24999a98a14c409b85af13461acc4cc83c513222eba4d1c6e506aa268c1a186e52dda22544499199137e1c9c3948b30937f14c4372838327ba37bcc3d8deb281a367424689eb104320845bf49a38a6226641e28347175e17949b44999963e26462f2844c92df5a945d446598cb212aeb2b8c6a835312ac359921c826f002c33d81a9239a257433c85a90ca2003409b8c6917fe36246b7855b08fa25bc6bf89910bba4e44b4a93890d7a33f41fd873b06c6516c6c98999206e3eac31a84bf2a6243b4776967d0b1d266667e873b2e4634345738d5315fe112c2c7499188fa35bca9691fd2a4221242258fc90a3e3e2c8f68d9292df11f42ad85df242654b48fe8d5310861b16422844b109a217c36241378cf2003433d800b270219448e685a9026e317c5fb800f1aca0d0c23e870900161cec6f58cf5053627a2384d1cd0b521c1445582250d7a2124b9d945c826f4e04328800d0e5a04dc00685310e5a11f41e5945f08961144a9085dd0bbe4e44b4a86bd12de264435990e70dde1c24c26499197522ff45ef955f0b1e2a2a4b7cbf30d6625ba09bc53117d611f4359834321ce4e646f58e0d0bba041c09b41a98cf206a2111c73513221c9c111499198961a9639486a48ac31c9c3948c30889b18649fc962e87071cd42b241a9801619eca6281a91b1636245fb8d2b1aca1cd42d6844d0d86115c20183f119e906a600586510cf606a469b8d19134615820d4c67b0e5a002c4e981a90706365ca6a8d6f0f6b4974a9685c1919a211442f88708707002c1c186b31802538c5f543838016274c4c8853113a619441c187351bae31ac6b88373068611f4aaf877b2732383458085dd0a9e5704504438391421dbcb7641a98016274c328867b133226fc6348d9729aa35bc6bf855b0cb20f4c1c0925d2bc621341c188cd0b821ed441584a5035126fe00589d30ca214c44df86b318022fcc4bb86c3084e1b224e9c5b12bad26fe4cc97051321266639a87391b0126466008ba90e5219624b7cced21ce1ca45d48c570686177c9cc4217842e36da226cd6518be2bd4007844c913b227456b8af915c6265c228852b1d4907ce022816303e5254e36f828b0522399248bc1a70502391a489c729165d222e82f888a8ecb1f1c73487650c2a275c1e68d4915991f1e3e38281051e394a47fc2810061238e02a85c28fe71fcc147828b1d25236e5b181a314f11d963b289531cfd22e645c82748e7b2c0439e8c6a9173209c17943ab8756058c3af48a3972a17845c148998e4e1ca43c58c4b18a20f2c618488ba90a5202441c721158521de3598f6290c72b9c44294852b590d76393835c907b5214be18aa69073385435986a716350d76394835c904b118c23584f88b031cb4236858108ca27da3a0c6c31b291cf60998d708ca31c9c3948c4c8aef35946a590571a550a0ec0389fc80bb4654914400b80ba1934396800b00420044066828306d61ccc13a83b902ba0c9e7ff8392850760fc00580cd01960304043801f00220084044805d0c9a3bcca62832700f609d43af980b07ee052c1048283078a236a193c00b00ba60fc48f94c5122e23fc39685ab121e) (ReplayFast.packedGroup 6 0x454a6285232436085c29983ef2bd6198c16f86e9249213e425e8f0502d912f639687c51a42474413a9391077212f436e44f987de492433181552eee4c3c22284f8882f105c2ee95970dea4bbc35386e70f1604cc68d44a78dea129a323c3c5152912d637a8998882f0f9c37a8409078a177c61944098bbe2d7a1f3c1f725de425c376907e879b0e241e285df15350e262ef8a74842f034408a872d0a4604bca6285332bd6198c16f86e90712085c0b68295262a0ee41d983732fc5085e068872d025e0454a6285332bd60b7c29183ef02c61cb41c480272bd650e4c6b872d02aa085c9b095eb004e50e437486630de617f432383a707520f34c3d9385096a1024a3c81a315da5f021e6d3a902221c9c2fe834f0db233cc1e683e70c7a4d3c21f84f105f6105c1e297ca8c8f1aec33142178cc6191c10b84bd27460ed2379d5eb004e50e433187d3074e1bcc180951509e11bce37486f2870b0e1456943cd879a5f02379c6f310425f04a558f7b078a29fa25ed3f1097a4e123e9c6630e5a1aeea7e84f88cab1f4c44c86bb1132623c32a47879b6a09d4bfa97d12e1a031c06d85550f0e1f4e1e687e513a20b0e1618ab48f0f226437986bb90421aec386c6f515a51aee35d8d0d0aca30f4a5582c28de71794be046bb8d4e3d9437346558d86179441e844d0dda44e227cc30509dd0e263e28d2128a2058413a86e107720ecc1b9838885bf13e416f45338a46190c5e4865f02a6058c0ae87870055148e231882508d60b7a255c2952fc60eca232c58708ca051220bc3e72f2a2e3c7378d8e87cf1a9c3738af70f1604cc6b3438587962c121b1c8ff26150bc627c8471044a0b7e015815306ee5fd41db42c3a18a124424b915a844b1914120866283e71c74af482f0822b0344097800b0a661cb4a628733058616a408a82251da60fbc9c0899d06c607cc1c286fb082d07ce11281f30ca226fc16f86f308fa41e4145828520c2515483542df8ab62cbc53c955f0a3e51b438086bd05bd0d8e068812f07de3b4c00594c503e6156c396865105861ccc0b0880503be0f9c06e8367020a51b43808a070d7a0b7c1e2878b08fa18ec81b835f0772519ca2a830685bf281c5978b5317220d8c31d9370844b07cc4df84ab11460f1432a41158016034439685330e6616a4a6281f3058626fc09785230bbe089476983ef11721174bbb83fb022a0b7c35d86f3878a4ada35dc6bb019218e419a861b10ce203421646bb870a181483f828520dd0b7e5978a7905be2d4a08ac00b01a214cca62872d05861ccc2d48523044a3b4c45c845d2eee04bc1f78d4d270226fc2ef8d2102d605845b2820907ce0d9c8e8837501be04149c8946d139a3804b0b86df218a1c3401891bd022908964df82250955195653c8133070114ce068867c882f105c903452397060f1462b41f383e62de21d1d3370745091e123830681a319ec06842c188a25c0a158c6412bd60b02068c679307e04bc1fb80d08447177ca9040d1a98a0ac400580d11b1234d46348aff1aa635bc294955e81a35314158854f0e5a002c1118d37114a47342d4938101a2148c6b289a71101148e237865108fa38348ab8ee921ce1ac456c955f1a81088e00588390caa088a258c5af04490ac6c1f812f07ee002c267827d025e0b5c1ca94c5096236246b78d3518d22bfc4e9855b0266557c23e857b0a4614cc41a883f0ff221043d983ef0b4a576c67e876924a60d8c69d879905621aea258c00b025e1f4c69b88a5239a16a4005812f0962317c57a8d650266156c23e857b107620d443d87f9108254b42d285dd07de4e449c48cf50d7a0fec4618350896314c41e584b11ada2bf4aaf878a89630fbc23e88af0962112ca2f918315ca20640fb86f2915f22bca9085df15de557c62b48af95ca33947d68d5e914b362c5808c6b1ae214c4aaf47d38fa620e46c395d104451f4e3a1883918be34ac57a8d65026616b42ad86c308fa15ec41d883510f61f4ca9d8c970c6a049a41cc8391a3256341c048398bca14c44e9844c8fcf16d476882f1178904bec1f812e8f2f1e5c31547e597362d9c95c962317091f567c792b91f250c3e5bf830f16f51e5ebcc8f448e131ec47c54441a61a10fc24184410ba5170621f987b0b811c1e39d881a8c7f19044fa463d99e62d445c08a771d962e3a2f3c641074212fc6ff423d8e7208f22f1c64121b11706bd184e88993348c27643539f0a3e9c54343418f322292173c6b925f90b7e09994992412634a16ec47f22e508fe92e88cd101d0896be688490b8106a66f797b6826f22f4a21823f312d04be09b835312ba04bc00686751332003408f8561239a16a40d487ef0ab60f145cf87050d661af435f8ae7240e1e2c2258415081e190434f9437074106a608f8561239a16a45ae8b0f164a1acc38287090cca0892097c137001606a4097870683e70f14626412f825e06a41a991cd026e1cb41e281f30cea0d545d689df270211f43ea813483e747342d4895d001609644f2896f189a3b4c19e938108fa04d437f86fb252a4e442ee91fd089613c47744135a1560a3c1408e8b21a647c4a338f2f05be4402097c1a9026e04bc0058b330cea2cba097c13703520d4c4ae92eb0e5a1e5c33a835516fa4e0423e87e70fca02b441c812f081e132484f9776825f19d441c8641015a47349c0847d0fce)))) (q (q (ReplayFast.packedGroup 6 0x2cc2ee85cb024e13b491891a10aaa51e40b680c7060e2074a3383ab005e29f400e8a76824f0dd4120809f05fa037413896f0803b049c00e8217823e2b9c9778ac6824f14c430c885d106e15e4b008bd70d4e439a059d38d272101562d4872d08960a8c093872307de340c2ac80b300aa044410b8ae70d4e196210bc459171502ce1dc83b7266e519cbde8a1f02d9015605985a902aa05840b1805481670afc4cc40559132112c9b08d030166015410b801d8d4e007210bc863130a048e145892081671384c0740559a0614c422580550d4e58042bc883710ba18642ee812327ae01b4362838480ab0e0c5738820803304bc0688115298a1cb410b854f00320fbc8e693810b5200ec22e8377032a02cc02a91f102c605ac0b48bc907723184331835f2432112411584a50132094c2fe87ef13a2191c50196fd00d9094e11c83c515322a745518a9708a2223a11ccde31c4e12240364099a39a16a42a7872d047201b4a0c85fd16b614b45b3406d95f60d7480a4055825e034408a94c5042e0064059872d00760ddc1f7845d032a47342d493810a9e0154aca806d0132094c32383052845094e17f934e813308ac2a7823901322d2c5ae8cd9164902660d183010de901b608a865f025e094c115872d06ee11740ca91cd0b52153c068839503de22a43e28d2102c22d941b3835f00da4d3c2b085fd023e1fbc4e88a0d158a280c617406dab2a08ac2a7823900da0ea45ae406d9c7e1b7c018941901320a0c3c2810f1d0a4a9c0364283a3a20b0c17c81d51d0a4b549538e4c81333e7c7a481a5209101b69a98e4c80ab04bc0688115298a085c00c80b30e5a00ec1bb83ef08ba06548e685a92702153c33183a105061c7c5e485c300da22645b2815d00aa105404c835b096a1d7c9618b55082e1bd42fe40b38e5a00ec1bb83ef08ba06548e685a908964ccc33080b323e2058c023816b143e0ee463083b30a4e0aa41af83fb0bb20bec48b83c515322a5454e8aa3079a0d3e298952085f747342d4854f0e5a08e417d834f06ba50640fb85fc86bb2beca3a8f6e81674ccc225872d06ee0fbc22e8195239a16a416b828301660ee463083b302da0d7c1fd81ef115231bc183875f05520bec1a785d50bba0d7454685fc86bb506430f888102210d3e1a785fd08122a321a7d4190c4204445c0847d31290bee42e885f0ff6205c1e88b4c81674ccc8e685a90a9e1cb4005839502c200bc02698c126861d7c1d392eb2712177405985fd023e2d6c4be8b6681675064059842b05e3109c88f40b3a0f61094842402f93b200bc0594283a39a16a42a7872d047239a41e28a9d2dfa2a8a11cd2eb14da29bc5388a7d14ee1cec0a9c6b121cd00eebfa97d1240d00663968733025e0fbc068872d005a00640978115298a00ec5e4866304a60b7c374816d0956470a01dc0d10e5a00b42d48019025e0454a6282170a9e054c0b1815d0472023c141803b04a60bec18096ab05be170c06380c917a25f8c86c847f2f92340c25384b50892226425282f1269e17f43f783e71ef6179461e42f1941e228441482f109b6278c1a742f18dea2d6a01dc12f01a20454a628217003208e4141936102ba058c0aa814d0e5a00b42d4854f0cc60e84627806d0db2340c44c83fb251648841d584b5141e4b0c01d863d0ab61952141d36102c605542a78275018e036c19096ab08fe182c961828312a6275c3f942839b6a0d740aa827501b6182c23f8d032fa205740b1872d005a16a43f28a0f007618f42ad878684734d840ae816302a60534068872d005a16a400c812f022a531410b854f05e20a0c68183890456094c16f85c300d215bc44c890b261e0d7c9a8840115b6221411c83c5113a0f4c552423994e229cc537845104711006a118ef103463e941d4ca03164901a62d4854f072a0d7403484d915b6221442183a90b420bfc23d84a687530f3457640698db2508c4ec8e47005e0bfc17c923900d21dc43bb92510fea48fc1e387d502663ca441e8b7e8713238c331428385e24d840ae816302a60344396802d0b52006410b854f025e0454a62864127e20e8412982830f0a12d42538cf30346508c2b085fd13ae25f45ad42f1a6c205740b180d10e5a00b400c812f042e153cbfa83a926b6518c3bd8f6d094d00b63e28161097a09d4c2540198e5a1ccc09783ef01a2531410b9333097a00640b692d131dd006606884bd298a085c8f4816326c20bc4016936b009a00645e88d08805b4d840aa814d23d21cb4097811501a20e240168883121500b6999844b05ae002c1ca802d04a602cc11c87c7078a109c54c8aa5311e2a7211cca7114fe29cc537840114ed02cea1189d91c8e069c10682390f7a1efc928877304d202cc03442f1a6c2058c06884bd0b5204bc08a94c5042e47a4999844b0a9e1cb4c6b8cf305e20d7427c85230a664dac06382750cc21d92299c3892845148e26c8adb078a381a27cc6d919e65e8c22584f887130ea4346935a85e30bc421d81150c86005c9b0812f01a2531410b93331b6a43fc06480a90cc2153c3b2838885e333cc9b0812f01a20454a62821723d24cccbd1844b0a9e1cb4178857304a601349ad876525d60e2436c84f98fca283cb81803a87130e5432090ff261e036c064835b09f229dc1c497c089f3276491c8bbe897b1f140b082751b59085e396812f01a2) (q (ReplayFast.packedGroup 6 0x541414682872a3d06860ef81e1271104d606b8134813302642ca8fc50b3238ea0bdd5671fad030ea3280c282ab50ac1918135818a0d6a097cb372fd504b690387cd2721049e06d92ae82471bf42df411d8e4a1c9c5bc4115818e031420c977681a363e43a88790817b541c3cb40bb818e4c9a04cc7f7215501c661c9483240d01a64ec806d0922389a02ad56d14f900f6986943d0ead00ee28786e0803b0094009825e80331a64371400bb07e00741fa801907da0dac00480cf019a032c060808d010e0044045808900163dc401d872f239a257403d80bb007a630c33a83f306b61b74a7583b902ba235ca118e6f11e500f62d48f71019e030404380110112290498989c711de27e40fb81a3042a04ac2a8868b293a28da01dc019019e032c00e844306d6002406680c129d61a4200ed83f0032002c00e867b0cea01c200ec019019e008c005805500e2121c39698c3019a032c060808d011253ac00e91cd0776527401d947718c2176201dc01900460044a62847131960304067855500f603341ad8087003e02247b8814b094e508c04c401d8032002c02a80713186531444c80cf0196030406694eb002201ec0108a61007a0fbc4a7803b123e007449b888507a500f600c80cf0196182c005805500e2630c53080c1019a53aca62801100f61cb404680870046007c044841f007a2014be482b3029a176ca3e83f708e21ccc7b8814b00d101c64bd83c51249015633c8019019e008c24380710182002c5208a53144e19442d589f90aaa015423e85311c1a0472038c6790032525c0058a41146e25744fc84b114b10156529947d142500f606080cf0aaa033436e80cb29d60044045802104ae00ec1ab98d1126224dc48f890f12ea1b1c298911680770d5c12b875e805b00b419e9214805b2c641a18b92803300641fa802c805f61ec23f943d139500b600c807107e60dac004872d0cea531401691cd06aa16a49c0802f025605a40ae8167307e04e436d81a106d201541dc88d1032a519c01d8559104e11dc2258583030a5d4405985dd007a047c0bd900320be332468d8b5d1a2e0abc0918de1042d00f601e857b106a2104911403da02e02f401e8be916ee0cf423e8134817b140c5f78b7d067a04d201ecbb1273100be9c091cd0b520fcc33a800906aa5314396836b07da0e4c12182550cc2197c01d87b90e460ddc1dc8b651a9a15642b98445307e058c2178dff017a135c2748adf1aae3bdc37a802f0e4e417c5738885114e225401e8acb15a22b14ab69512807b00f439389d91c8e508c09692390426246a017cac70f6e01b2016c071003200b4a6281430272170c1c880090e5a0dac33a8355307e04e409583ed0cc61ccc391844b0b0633dc2d4816902ba059c2ac863f076e0ee41d194c71a061b641fd922104c607942eb84a5005e301c82f830f290a35d46758bf10246166a017c35501a2417c1c090032da200bc6c640d18db2521480b954111160c3c1a38df2805b60fc396801906d601c41c9865f0e46156412182550f721dec39985a90cc219d400483f306aa0fb4a62836905be00b40a6936102c653f49f580bd09d22b7c068870d0346507c03640d199e603443938114817b02f42a74115822a210c4238849108a221443d88cd10be400c4388a8710ee3632068d01701a104562d185a508fa275a068c6d90c06521441e97c31c3901c600c836b0012002c396983f298a045439985a907e601c41f686db1da600349c080d102560e1c0b4815d02ce1e9c02a83b911a2519c2ac88fb140e049cb59812f042a147c6ac857720be50a45bc81231b9504be2bb905f03ee2b92093cd291a464e9437a40d18e5a045400c83f300e24e040068ed306d61b6c39983ed001616a4a62800907260da4668816302c24d84b0b80d115be068c3348abf15b22b9439d82c081a334a4691926d0de901c6c1f800b0e5a1ccc2d494c506d600241f6877b1bae049c095838702d205740b387a72aae01541dc88d107f610d4c01922104c65fd41388559074632b4413965f0bae12940388d8b16022e540fb8123122101c6038973f0e021af43a488c7119220dc43c857b0ce611f468c40719eea13c428f80d100e2429c5fa857b107620dc43d885d267a2a1c6c340d1a0be0342093c72d06d61ccc3bd83ed298a60fc004800b07260da4668815502c605849b09617024e2b7c256812f26ba107cbf19326824f0dac1c9872d298a002466896170e660fb41b4936102c2058c0aa822b0016375c3bd983f0b52049ca43871d1eea08946b88b95180233fc6ca8727067a1ab48cf422580120dac1c9836926c20554005812f07f648dc9ae851f301e006c46d942312ee2bd2097c00906d60e4c1b4815500160ed4963946300962ed4be08f6d0bca2bd2093c00919a2585c2cb87330b52635c2b9882d009613c446d84ad0a3e1bfc64b97c107f648dc460942315e9045600c8111801219f2068cf871ad9015638b8bc8803360fc00c402f8d86156c23e90db23fa517c41d88350be214d440c887b2332210424f83512bca587c2d2401d803a04442d685fc803b16bc2d58b5c803304bc1fb81150cea1cb4399812f022a00641128645003a1604b84401d825e045400c80d10b521cb4014822508960dd41208645004a005416b800b072a62fc0a5805507de1b6c3918cf7032a1564ba882b11132) (ReplayFast.packedGroup 6 0xfc41d684bf086a62941f784bb08b2035c06285f9059e0054a2c80a7002a11d4278873107c911661d684bf086a62941f784bb096e116418f832b0e02151cc0684638e565e4222cc08b059e0054a2c84590e9e1e3222cc0dd1a461c0407c95e0886b0fb410e43db97ea0f6c8488885118a210c1d98ae287b7047c4628aca875b0f6c1f185d90ad215bc1d684ed09de151c2a18475002a10d21d6c3ef07e20f8c1ed83ad014e518400a85470a8610d637c85d90e3a1c642eb8e230eb2546406b860a875b0f8c2ec85690e320f7c4ca42f3875a0bca216c6410e421c6c1b8951c827b0dc419c813c882b1b1c1d742f7968e002460c42d787da31f2151c7270e52303a0e4c78b07963062078c5e50ab616ac39a87272d1a255c13688ab154e22dc0e480f1109213ec18e810d0b450a2e60d85eb182103be22582a301dd09ce2018c2a835f3b3410240938026055a020c13f0082000c8e683ed04e604bc87280931d3a05940ad828b277a3f9c5358139035e06541f99292835f4114a3d92ad05ee442a049c041000647341f68273025e43940499121082a41f2049d1cd07da09cc097812b0082000c19a809303de05640d893bd1fce41145359253085a478c40487770f564cc40d7409384e647341f6812f00820dfc00190e5210e10d47a093310eee1fd404993bd078d024e8e6812f00823d049b0947b01260b5c224d293263110d693693a5216a0b5c20fc4fd24891056075830d02b206c47f392d320890a2e020844885030fcc1aa42738082000c1398449278509ce941800304e639f41478391214909ce1408289072239aa12bccc50d7e330a027c6c3257101068e6841b07da4734bd3804f008201ec009804332d605c2020c04f239a5e9c920879303be1084191807b008201141838f17041f11741e2841e809f473420d800300660ca419193c3041e46a40278257002627fa12bd1cd08360fbc01983290646000c9e1820f2352095c22e92cf1e2d013e02783ef04ae3a5422e404f809e01241838462841f009400a80030066035c8e6841b2f4e49044ff87330e321c5c3e180a90296161c33083ef04b102a61f8841a80674734210956f03be05d2001d1cd00065e9cc41832d0842005403d8434800756a41459845239a568c001837f07da04bc85a97e707e641f410783f51d3a299c22c926302ca09cc1c98f1101ae4d62001d5a32b520a2cc2291cd13ce000c8859121216a5f9c041830b08ba0c1c1f787330e32520c13b827922a6005401280291f52031c06b80db0d86055c24392b9228a0fdc380850523e2065405484e31d3a41142a38415006603ac823932e80070a2c8e6812f000609da231cf1708b9000ead195a9051661141f883ef08ba005478b8003014d117658483bf1615083e019910b041e4484bf384d1320d116611083930893059483e428bab520a2c148828f2b4642ba145c28b04ee09e400a80c700f511161e18bc085173a4414595a31cd5110e2d6857c886b002c6fa44318016327c1df83c3189600245bb442f8d7e0d1cac3441f80160f0c5ce44178a361d54bf944159592180a204c69923451006293869c87cf16ec8d843e5a39a14348e4980d2f7e19ec0f58c2883f31eec0fc43cd8e4a1abc45343bb8e564e449908758876f54a46fc43b5877e2ca2158c0ef213e118c15883f8876716b4a9643ab8bb20ea6a8d87a2874f157490743a391361d221c4c19309850e1627091b1056e153c97c846f30a653ec9f2435b8cc211ba143d0f922660a1c75b409981322772061c0c32ba90d262868a2884cf1c94328423798c60d0c5d3420da7a24ec20ecce7b1d36390c9a38e4c839f16ec30141138bbe4ce201fc375070a00fc394800b077e0f1459c8679001a321c0e78c8c807f002c08f896112ca302c1e18b25071210141d18c3706b61abc36195390c6e2dc476785a72a4a115c46488cb119e250401f88790ede0e5c1cf820d04ce08dca9d86f1111a1ef421884f708560d2443287610be2044c0ec43a38016302c1e1867916490e2633c89fa870b002c1ba811f00120e144c98b39068e0e8c6428389191a00344ae83f319022ecc39386b30e0a4f7435e86bf0a5a481c9c88c8918fe0fb413881ed0c82241c36b83fe87130fcc005838507120dd21d1c00b070a0dd4c1a8c8d07e60e263618bb308ae0fb4bf6438580120dd41e1838516c260d45b4840507e61b0c22b8b0e870b002400583c306ea047c1c28b69001a25745ae872707e62c3c38286bd1422481c9c893b5120e0fb41388513070f07b41ff4385878600241ba84052a72233c40683f3161e60bc0fb83f514dd0e0e1f98b0e86ef051c9ea433f8d660cfa1bac00b19160dd41df8c3a86eb00245b3800b0786322a1aec00b08350d6e3928729186d0d5e4dc989d0936123c733430f837a0fe2180c0fd31dd0bfe0058c0a85f712a41f542df8d9a1c52161ceb10b263902160d48302590afe369867c8567506c40842af87e20b42119d4e50cae1e2c1198b1a84bf0fc4bfe42198432097c004958085470fc425f80a50bcd0a3643e962e85071c44419427f919e203a0c6c547031a1c02138c0c7018a1062072c0e524c1094e25f80ef07e202942c7424187ca0df2112c39f20d1085e6aa84051929084e89a81a3a2623f842c88fda813302640d1821304fe1fdc2ca8e388427399c2ca8e368347))) (q (q (ReplayFast.packedGroup 6 0x1acc9cb43b38d4e4dca029c053219109d62878dde815b02b45c2838914fa05f40058b47306a09d45cd40ad80162d1c1c48a7d04222e6c39a8405075a2ccc4d48b7d0e4e0ebc5ab841b06ca16e4399838307e6156c38c8717163a51cca2d8b97136625ac5b980ad0f4210fc0489481234a199479d43af875a0fb459943ad801658821c4c203070716e4c1f86330c5a29548db8c290026571a1bbd1fb118e193cc2342c7858e002c59c42c7858e2d841bd8b692d0e231c01f83bf0cea2c941b983f313e50b1ec1f8b39058e0efc59242c786f62da4c1f8b390b720b1c08f873307da1c6c5a583f307260d94587814704c62d741ba855b0cea0dcc1bb94b886f70de401f42c780160b1c59283bf16710de633a800c858f00fc33a822b06e60fcc58786b7058d0dde1b986b707050a0e201828286e70ddc1b98c3686ef002c643800907862d8a1b9c00b2d310d5e91a953686a30fbc0c843498c6e1abc36188c71192232c43588790ede493ca9d84890ddd08de11b82f318c508de11b8c5f0cf20b3a11bc6af0e4a08dc0c8873b23b618dc11b8191186a493c225845508625a7c392873b18aa157c1e6800b2b5e1daa11bc3ef046d098e3618348846f30d41998c63174e08dc63286c308ae0d2493583fb2546304c44b83730d2221e41318350846f62f423e872b007a0ccc6318237174e47342db843106ae206c62f96c51bd50d5e46984308693101422b43338cf6002c6098ba7165a30d423e826528390bee8f680fb29b90bce33d82b316590b3e159800b16820efc59642b380160f0c1e28c1284eb101cbbc42338d6606a2117d2b9009e2e62110c12730c106460c88c25001608820c8c00916a2002c0c84221877e31e2107c5b706ed06461e18c78830f00cc95e418585b24fb49154145836e4f12094c52909be536c807409b92fe5004a924093812613fc283916a812745a42809176811f16d4316406985f60fe2019c03307de0fb433d867504b100ce33a803280bb3e147d3866e80670fb416781850cf6017425d821d18ce6294019806915e2102c1794069843a62944c0871b18720faa024c78116422c2c11a8b428067023c167818500ba0fb410e84bb096e0fbc1f884350cf600ccab980490bee1cacbc880dd12ba47346918f0f087e038c2ee8c670b522a3442e8837001a024c03480f7020634a43af844b0566328a049d1f100e611d46944069842a13944a2806880930fbc16781850cf600cc1f6805d043a002c04785dd096e10d402480930c16026c2d986330252040c2a641298b6611a48cb87170f85026e39a809b177a1e0496d8b39167a210c1d9409b8e6a54341e183bf118e292c7858b288127151cc064049a3362e54600822f18d500ce005808f059e061402e83ed043a12dc21a80330a8e348c37c86ff0666104430540338092023c167818500ba0fb410e84bb18ce129421a867b09e200cc96083eb05f60dec02386fb25821af40ab875f130e2d1423c8b428067012427882cf030a01741f6821d0976319c04798a5096e0fbc21a867b0e024cac049809b018e040c094875307b21c8c019858523ea5572094d70f07d5026e06e98012c725e42049c7010cf60fbc04997a73001024e02484f10e024cac04782cf030a01741f6821d0976319c1f8843507d60bec1bd80510126040cbf440938e3613c4380932b02ae1ccc0b686250411012604782cf030a01741f6821d0976319c1f784e301360124094870101f2024ca844129a5820fac1bd81568137017427182cf030a0fb410e84bb18ce12dc21a8af1081e0eb4206404987de0b3c0c283f124c6017404783ed043a012407c93a5025205b493182090c4a27fa024c3ef059e06141f8926300ba138c04783ed043a12ec63398a5086a19ec38092c105f6026c02484af02da0824312848306ae0264c538f5e811f0b3c0c2805d096e0fbc33d80d71d4e4a4c04786e30e01023e16781850cf601741f6821d0976319c0f68af1314a035c1f5871b2a160de438f83ef07e210d494981e103d63a9c2fc85dd0a3e138c270808f04ce279c39987350b520f6c0a28f0f01c650a48b18bbc828b083c0d38987293e2ef43af8b39168a2d0c20a8b20811f05149e6405d859e10d402e808f0a96035c0c883e50692175a047c05d1a46151c231980f07c20fbc167867b00ba151c6918463011e603c1f886f90dfe0f74199800b04ee260400a8569016a4c4c27740e383ee3c3a047c719301a174a02ec2cf0cf60fbc1f89461018e0e2404795a504ea0884207872f2d2601741f5408f87de0b3c0c283f107da13b4a3080f701f20e24380862f0d7a13a4026844b24c6023c33d83ab02f2061c8ca874f07c21c8c31a80e30ebe08ca18ac315219d08ce1198b8917222cbc58c937d0e521c22119c3af0f5a21b4a9282330cce292a1d7c3af26fa2cb21d7d37d162e2e2c35683ae81c72fd40718a6714f229a41d7c3af0019038e07183df256e0f040058ab287bf51bc54083bf00162a0a1c4c3ef059e06141f883de830f174ca8d8a62830b12fc47c882f030a1a841c481910d9e12cc6918186886b0044a4b8c1687cb0644ac8900687bf13b4a3083ad81f25f72167c67b07be0eb425f8435314a0fbc25b808b059e0f9418f96e90dfe113c94994590e56379c30543e5897e12dcc5283e50e021384b3343e5a2221c8c395878c859f) (ReplayFast.packedGroup 6 0x3a49c083ed0f220fcc1fa8f051a66465411c81fd078608920a8d1cd00620024395806d012e47c40b5805b0a3e19d42d4837907da019ca3685b7306a0fd40b4938107261c841b887010da209940a8847908de17547c44151801247c428f84f1047205441124265a6ca52c49c4422594e214a453b415187e60e4c1b8872107da00248f8851f02a2131c00b807b018a4d6411c83c303fb2aac2948ab082a35accc6287d109ae08e40fe822509b22b9a04bc36b02c60ee2036d1cd001201c414a8169278d00c61fa86750e560024036809700e200c204bd4c5012d00c61f6806712ba016c28f946d0cea01b42258031001203a43af8b7928362dea036c3ed00624e04005806700b6147c1bc8009001601c49a791cd0b6e2cf437a8161266900c6395803d0aea19d4395800900620fb404b806701d201c43af983500d903a633a800908e1025e1b587a728624f1a036c67500620fb402d851f06f20024005806728da1c0436882bf001615d4965846f089647342d4800900da025c9c480e90c020fcc924815705a211d47e6804d092205440298e2482a31cac0048151163103a69c485dd239a16a42ad977723a215e40f58837048a2174833861b07fa064204bc72b0aea002c965878932d61a5c0b640678df6481c19183ba8063016c28f8675239a0de4004800b00e200c4033806d266a0e6c0b08f6b07da524437a40678012016c28f8379001601c433a806680db1cac004831b1685019e9a783630df6481c1f980090b2e65ac1c8829e80b7002c8e6805b0df2481c33a800900ce025c0ae996b247a0094009832680cf19d402d86f9240e47342db939103da1d441fa932500da00240388623261a17742d4837900ce0fb448c816925c647c41f9831707264d64074826516aa047415584552f0210c49778a728557522453c4265922e2fd4112872708aa2bd450388c4844b2b949128aad04ca2a22074c4a31bc620545fa886b308e549457240978cea016c37c9207239a16dc9c881ed0ea20fd4992806d001201c4311930d0bba1bfc2d483790e8603a404b81d903d2335c49484511941025e1e187a5012e10ac868839f1fb107a60f48e89051243420f4c285055503a602d86f92722473490381ed0ea20fd4992816d0cea16dc036800900e2188c98685dd0dfe16a41bc803307764fcc18483910ebe076407481e9085638d41cf8e53091a41aa0f4c1e9073e38ec2468fda83d34eb473840e9812e10ac74490d11fb203a481a4097844a38d2036c00924620fb423792cb249265ac4a2816c80b700241bc91cd012e016c986800b00e2177433a85a90e5616dcc1a806d03d207ac1ed815d02ae004c1b8839307e634ca0f4c03100164cd40ec8997269e3abc37d866b1d7501b6c1a91cd0b6e00241bc809700b6002c038872b02c605ac0b483ed06da0dc403683f526c901b68e68169001205ac8f881c100da0de404b800b02c616dc038867507e613c40f4436d801247c433a839307ea0fcc98a804509e234cc30b85cd00da07a60f494bd03fa1e920f4caab26962ab20c1d0e3219a3f3c0c1901e80b7002c1f6895d0e560de404b93910df6002403893890f2206840f28675239a4e040f4934f02d247c4036805b07e613c423181fd99765614572922504ca2ab20f4d38127221bec04b867506f2002423186f50f4a47c427840978cea1cac04b938907da002c3c881a103d20db40fe96c308dd0db6004800b00e2025c9c886fb271219d48e683790e5616dc1fa836d31de0fb4138436d80160db41f6878902d90db6237800b0b5200242c2805102ce1e9c21d8439116a0db42ec8e69082e11dc1cf8b41167e177c0ec4477a0da10ac86b44179f7a10ac7ee4097801619d48e685b72596571c8e68675306a16dc23783f508f2133c9658009001601c423b847100160fb49b280970df6481c0f6942a812f00241bc91cd0b52177400585b703b201c433a870128da1b4415f8417048a11ec0f0816702120d9c06f809688f7419c212907a83b311ec59e4097930e076498b87730efe025c212839b21ad025e79f8097223d11eea908b4088f311bc00498ef00e60fb430b924908e911de0048e6908e30fcc7be446380161cac9c493910df644a4215908f03be43f222cc5af04d9113e372803f028f16bc0a3401f804a007c23492ca817f18dc05f442f8e4a4b8220ac5310d5e4f3ca6f41458b664f942b481451bf5103e3538db2881b5bec263440ba2ce16747fd43af868e544a1c6c6a7085d0b9e1a495e48553147c2ee8204828f14c44c8413d83ee29aa084c1a10411035605683ad166502b605683ed16ad02b606a81430272051c5be8375015a2e342d887270256002c5a3836507fa1cec1e483f514fa24c41c683f307222c74173945b16e62e5c1d78e8317f62e4c33193ef089608a42bf82a90211035606a8b7d0b6e4f5206ac3f3163a002c5a3836507fa1cec1e483f514fa02b45c6837512621c9c173945b16e62e5ca9883af172604f41c980d527d62e14252817d26ea4814c2a43af87ea29f40568b8d06ea2c741738b730b621c9c0fb8455103e52bc5738d830bba15649d98b84815b02b41d78b5687cb002cb654187830e35ea120c12504810f867408cda862f00cc18b43df8016279a003c0fb000d04dec11813687b707acc2d4245884e09121ecc72713d50f360148cce8783)) (q (ReplayFast.packedGroup 6 0x297a168ca650806273a15fc081010a020c51981910862591c9e542ab8102020c3fc82ab14764f2c4e042ab8ff248040408085010617142e383d713a901861fb8060853f3c847ae866b1ea10a16b219663245901861fa85b9053e259449c83f112be0aac4b482bf13060a14030896c857f080c9e042ab80fe0afc4bc82ab130618dca37867b11f90aae35c807f01060aaa15fc6b900fe020c33a8983055714ac1e0834327b61bda14fc5b907e201849fa85dd057e0a7c4de89b70b5a0aaa14fc07f010656fc3ff87dd05de0f041e2829e857f02040428083129224f4adf8801250e214c4aa93750422252a155c3f1136e020403f841d08fa3d3c0dc904e853f0a7c1c4867914a10a7e33a867b12450a1639d872700fe020c1e086b323390a06042918a84db522c9dc42658016263212ac00b11b9091606d8f5a848708dc0008b8e8467331465c83cb1985088e35790e683fb0fbc5ce408b8116023406680cf1ee507a63048e65092e4ffa0c1c78b0d5236aa0aac08d1d5504f631b83608273163402388128223031c94c40e98d621ad465e40d3a2e661ec8bd401f803e614a068c39d073e451444390f28183427473a8499092643aa05ec48308fe00a438940979c2609b203acc1502662aca02ac7251225011610385491bcd00c61f980bc805b14e406e875906461c02000d83507e61cac8e6802d02d201541f68031001200041c980750cfa0dbcc778047018e03142168d9a80034734004803106aa1cac016816900aa0fb48f883f5000207bc193820f23864b8c02280530182031c06280c904e20eec3c88605287a034c0068597032a26b411c8f1f2ada0bc202ac097052a4f1a016c00b000207bc395802d022201541b8813902da0e4c1ed930080ab015406d80d91c2e5d4a02ad1cd0e56044401e802d053e00040f7803100120554163805507e603441f680750742057415f98f91b3e4722068c00907e60d5409e86f480ab002400083f502aa0344016829f00620fb402a98f92a2a47240ab81e880ab044433083ed0012473400083f502aa0b1c14f83270b52083c018837f03060fcc02a853108622c5c383819080ab015486b8e8f0466107c856405581d207dc02a41e984e209120c1c009050105563958111007a00b414f80310012055433082aa82ab00241f983550ebe099409ec54f31f2472407d90a30c0a369419c402d87da00b2084ca7b03ee2e2a06fc1f714e6088c53a402d805a04e40a191cd02ba4e44a1e9389053e0fd400083270b521cac107803100121e440aa8271019663e40f280df07e60e443af82c7057e473c3d3934300565184acd96f081bf04ac004872106de0e3c3af82c701a24cd422585270bb6037c29881f714e629d49b1940481bf10c40c890db14ee2e0441a817d05d9034609e8b40805b4e2400081ef0e560fb43ed816c80030fd4018803f064e47342d4872b041e00c4004800b053e000406f810907da01d40a181670272060c2ee81e90d7a50f428d82150aaa153ca8a94b501a2031c17d83f31f724924168802d00561484b7841e98016000406f810907da473403a816703061cac018920704e2472401e821482130e443958111007a197c12a824301be0004005803100120fb40f48789021107a61f691cd00621cac0b682150306571ca3480d106e21ee2016c02d067610c40f480e8830700c439593910f2250f4c7c8214821322a43a686df084a3daa06fc001239a002c14f8327041e00c4004816b02d2058c0fe83ed00ea470c97180450182031c06280c904e20eec02d943d01a60fcc8f894370b2e06544d682391e3e060c847907b050a1e92069c3bb287a00c4395865f05be0f346cd4075806200241c9871f0cc619f2000c00b239a1cac1078031001200040b498ef008e0fb406380c50f2211e433083f31b360e4c1b7842c80030024018828108964734005829f064e16a410780010a6210c406983ed0ebe064403a873b0ab61acc57340d38e56083c330838b286101d600483f3162d000600480310e56083c8e6832700160a7c000844b0b5201d4c7c83f307da014c3c8875f2392031c1dd86bd01a62c4c58b8621242247aa069c3170686373438240759cba41ec836834300120dfc03a906307e6014a03ac4fd320d00068e6800b053e0c9c2d4872b041e00c4004816b034205840b388a90e9a04246908f710f8a0d9c1f683630f221af400084cf01a60d6c218819107e61d7c393873b0e0a2c5a000c5dd0d7a0fb48e6800b04e2037c225829f064e16a403a85311aa2162c496885f10c2205c3b784a30dde4c5c359877111221e640008f3f29fe3b8a03ac72b041e00c400487552aae0a7c1b483f300a60e4c03a867c86d30d6c3af8b6c86c747341f6872b06c60eea193c00b064d0d8e004816102ce0da49e34327801200c406a83f3088a00c439591cd001203541f98355007a0a7c1ba8327196e11f419e90d305123a2c0b583f520f207dc55b432780120f0c06a41118062044218bc7272326372a0fec3ed03f90b0659e8455168507a622a81e8857f0d5436f934f266a03541a18b0a85570a043af429f80120fb41604265a69e00fa0fec0310012563c0aa8325240d05461a18b1081d30d0c58b406d8d66439a02dc72b10a100c6395800906f2473433a805b0a3e00c40b591f100da025c0a88045262a16dcc1a8169018a) (ReplayFast.packedGroup 6 0x1e2c1e2867b124d02c61f780b1016e020404193cb07e6257a05bc0b107de021404195bf016e57744e240b787de01ac05895bf139e19dc1e289088163021404187ff10fe1a4a037c9830cea25e2035c3ef000a0214041806b00de23c4136807c80df0204042808326fe1ebc3d4887f0ff24ee49e589c880d70fbc037806a80fb001404080832796237a037c08501064ee443f88cb1112200c04093cb2e420644c1f898c80d70fbc002808100fe020c47889c914864f2c201880110061ec446787e90bba0fcc3c59393145616cc0d740619bce16d4ab29831244e46c431691951ded001603083f1001600140358081010a01fc20d807d13aa2634202806e80fb01ac002841b0102021403f807d135e0ff4037407d80d6001420d8081010a01fc201806fa08606e479e400587ea01bc00285dd0102020c03e928712bd01f61fb80050bba01bc005807d010201fc04183bf078a02744c6890307aa1ffc3ee867b078226aa03ec08101064a1c49e406f80d6002c4d783bf07ea2622002c08300fa01bc002807f03723caa04ec403131901f6037800500d610fc03e80b10bca06e4792847d141501f621f806f000a01ac03e81b3013a0c9c0419071016e442430a81f8813b01ac1ae407d80fe020c792866b1e320c9c9428f2280df001403583f700fe443c204966100de0abc14280d70316174449f872d02ae10fc0dc829f00fa027478e866b1e7502763a289d507fa26ba03ecf530b3a3b92037c00503720fdc03584090d3601f404e810701720014b30807f1e863d747aa82d10a6214b43758f35300a0c7ca6980152a8e42a403789da820f443c03f981305560b3414f80292675027603e83f70812443c03f80b7087e0a7a03ec3f7000a01ac03e809d020e05bc34d96610812153c711819d05e210fc18b416f8a121a6c035966107ee1024887807f0dfe0ec40df9547033e02ec2a888bf059a0fa408080250e5a1cc40db815702dd067e035807f1c4606d40cf866b05e23cea0dfd10f03b6067c3358f3b1e5e10a4786419f9e363c0c2148f1c820f1a6c00283f70812041cc098701059a19ec012929323fe551c0db94590e5a1cc40ab8170820f027403e83f7000a01ac04080830172041c1aa800903c61b0c4aa89d5064a2622083c3f700d602e4b30807f020e18540cf86eb036a3c1a0cfc1e30171041e03f8f311e7e1d14168834312a902760dc800480fb001403f83f700d602c420481b91b7a36ec03e851f036a3c4c04e81e30dfe10ac79b409d8bca29744aa407d881201fc7ab8615036a3c4a002c3f7013a10241fb809d221e01ac040807f020e0abc12f80c7087e067c00281bf04c219ac00d8eea800b0b4c113808100fe3bfc03e80050cc61794176426184c260248878081037e19ac80f901b203a1bac3a2870114c906fe169822704c20204042807f01063bd482080050e8a198c16f419fa0b640843359050820f027403583f7010201fc041869b020e3bf482d80b720aa0aac42b903d0dd6299494389ce820f02741fb910f033e06fc18f8107263906fe040807f037e02dc777842b1dcd02de28480b6837f020403f81bf087e3bac77f866b1de9067e04e869b07ee020403f819f1df20aac42b903b085606fc80a42ab8e02604c33d929483f301ac1fb81f8833f027434d83f700d6067c0fcc0b90cea07e20cfc08100fe18540cf81e30e02604c33d929523fe3b9a0f1c5e514c9067e308852d033e251c4aa8e230bc2252a0cfc07f01060f043eb87d9055657b41e98a168173020403f808306510276040808303c640bc05c819f05de02748154329949a06444a68a4727964e541e0409d833e241c03583f7013a07e2177c4e30a1227bc262409d83c60204041809c83f3020403f8083149a06444a68a3f27961ffc3ee83c105de291c1fa8332833f020c040903100d6067c52686c71485067e040808303c60fdc00d809d205502e60408083205e145435e81e300d6020404181bf201202c430a902b016f138c07d8550816302040418a4d2b9e064204ec615037e402203ec081010a020c5268191129a290c9e586ad29161a3a035c3f7033e02c405c80b700fa0204041874300021cac19496fb067202749c49391088e0d6c0f1902f001609c466a806b20120d8400d84cd205616ec30a85f3100e07e21b0c1e30102020c36593df10ae40ac8118615129a0d0c523435b8d3236c204ec33906525bec1fb872b0102020c1ad8361240e40941b1800b01390d8e0418081204a078c26a8695037e215c1b39008864b1acc9c1409d80023354040808303c601f41b186012e2e06fc04e900901ba0c941b3c42920450d8eba698c923b10d8619c83f706520d6c3aa800b0106020481887cd203210fc335902686b75bec3958db10d32481c0f698670b96181219cc329074a4e249c581e500161062194c3f7067206e41ad83f70e5602040428083205236c41948c73010a0204041902907ee0d6c8f382270e5636c419c86cb037e215c809842b20710d6e1fb83390e5602040428083240e0d6c81490431b62444426a81bf10ae404c214903886b70fdc0dc83398e56021403f80831e4e3bdc6d883392712481c9af91112b790ce603f808501063c9c77b800b28250c9e3a289d507fa0c8e00589ae862f01fc7a18f3b0b3a3b7a178c745149a177c51d42ed810a020c16fca572bba))))) (q (q (q (ReplayFast.packedGroup 6 0x2c05b8c930a620d1c1f9835509ba06a205bc6b1068e6264c1c889481630f1400582b3181e16c402f8c0d075e1ac422883d91129017e05c80b70016017c10782371836305429885e5068e357202fc00b00be32e465985630861017e00580df00be329c0588cbe80bf002c02f8ca1047e0fb463d40df8016303c0588c14817302dc00580b91cb608dc0a38c1a817302dc00580b90862051c65340b988fa1c9c00580b9046e32e41f987350d861c145dd40b98dca002c298814728be5484119844b0bbe094c01840b78dca002c00091cd046e16a42db8531181e02c460a81c92a4211f42ef945f01de00c600583c3016e32ac05c8ca90b72465c0188c828173002c1e180b7078a30440058cab000201f41078c9d0a5e320a05bc3c300160f14608800100fa0fb463b84030cea32bc000807d00161b0c22b83f3177102c629885b103a100c6395807d045a1cd40058caf078a30441fa8ec7192202c46548547006102c600583c518220fd4557847d0e5601f430785af0bca07dc8eb91732132348423f409d83ca079c9c440858aa25f54b0c407f80fa000403f8c5b0107002cbaf407f810601f400080850106027403e983500fe01f4c5e84550d5e07d439d81c706a1027603e8001013a02c45d2834300fa000403f8415306a08da058c07d013a02c4005975c816301fc03e8343082a002c1df983519510276000808587ca3122041c95d00f901fe1bd807d801632c403e83c3170d01f60048c5d00165c7a037c72b00de0de433a84d500022574041406f800247342d493890bba481c35e895d306a0b3c01f807f01aa14c430c88610ede52ec42e88370016520c03797530c0a07ac03e858b0c2e65447cc855523a21cac40e808507ee14c406f847a810b03542d491930ab615e42bd844b025605449488ffc80ff002c1e1807e80df00044ae872b2712481c2ee86bd00de0de426a86750107020c1df878b07862ca43f18b2e81071cac0058081078a2cf45a187e3168902060008c150636303a037d1cd0b52000410882cf001600fc037807d00ff01fc1d68c1880ff0d1c2c5407d81aa14c40ec406f800247342d4872b04220b3c1e180d50a620cec30c88610ede14ec37786b30d4e0efcc688001165e2c9c584878b07ee0ac2035c1e9266a0122030c6b502510016030800500d6002c49d406b800a0184035893900120f0c47b406b80c2001400583bf12750016002808100fe020c035800900de01f41e087df0fc21ec444f937f046e4e4c218895d149a1b0c935407d80d6002403e867b130501f600583bf00fa01aa037c06b00de021403f808307821f8444f983f306a49ac36180b6810b0efcc1f807d8cf626aa037c00b00d600244ac8009306a19ec4c48263130501ae002806b00de07bc0fb8383123901be002808100fe06ac03580830016240c3d487f9231e24241df83ed11f901ae005807f010601ac118807d00de0f041e189a50cea26aa03ec00b000a07bc0fb83c30706267a035c33d00fe020c174806f078a01aa037c0050fbe1ec4040807f035501ae005806b07862562035c00b00de01fc1e189ab0cea01ac4d2406f80020cf403f808305d21f5c8cc800b0786109caf289ae80d718dca374005800a02c4002814480c301844ae806f00c200043a1806b000a0204042807f00fa25cc46c8237017215740fb843280fb002c03e806f00d6041c04e816e820f286c218828110964dfa04ec081010a01fcb04407d80d60014040808511d2239c9ba8855100656fc0c5406fb06a018603580050102021403f807d147623d40308a3126ea21543d99393020d0186037807d149a001447a806b14760204042807f0abe171c219885503de1ecc0d6812b00c101f6037806b00fa02740c784310016267c1df820f046d063e5198081010a01fc2ba9375057e21543d9939307da08da04ec06b013a0fcc4b9983f02df0efc4cd409d810205bc42988cd07de17acbbc983f2a1a027203ec18f10a601f20c7c06b000a23a40b7c081010a172203ec80107de01f2037c3f300de05bc4c440b7877e26ba035c06b016e0c8c05b806b031e262400483c3126902de0c780b700020fbc4af418f877e02dc1f7826483170fbc46f40b7800a01ac05b88f5000223640a2c3bf04a902de03580b7028a041c0b7c3bf064505160008211046e0efc005899e820f0fcc4c440b780d6020403f808326fe28d43d487f92b7e0f541fd80b701720c8c9bf87b310ce4e242ee85ab151902e6518800112d902de0358323000253144ac406b80de01aa058c8d90012235400583c311b901be00283ef00de237c03e880304fd01be040808326fe1ea43d991990ff2219c9e585e50e965a1c546809d0b5653144de406b87de01ac39a800500de237c0c883f312be02dc4e780b1080a60fc04e40b78cea063c4e289b71d8e26ea058c7290e6a020403f80b113761ac445593a70f6226f40d6812b27c902c639a808100fe05144de93a727261abc3d489c523320e8a037c06b0102020c9e5806f0102020c9e58803119e5ee2037c8010f621ff443680b1016e01bc1f982f280df1ff443683f3031e01bc4b2900f12d102de1f98982816302c4523983f077e26aa058c005016223ac33a818f11da238480788e48163020403f93930cea0f14058867b123902c6002818f0b7219ec486891480d701ac0588a5b07e6) (q (ReplayFast.packedGroup 6 0x569c0ab80bb0ad2086c11940bb800256540b64087810e60d405d86f90775021e33a82650cf6079400080871c02569c2068263013a0fdc0ca42658e020d341dd42638cf660d403780ef0bad021e33d810f0e562674131808723e201bc138802d034244140b683f70f05098e183834d0df60eea087c10f04c319ec037410f83ca1cac31485691b62043c15e80150ade19d41dd826105fa11d437c84f084c307943958629306a36c408782bd077603bca09856f081a175a0f2c72b2876180426a8951133a098413881e484c31caca1d860109aa50ac39585e909aa60d4a3682710109097e2118f99287507d60fa912684ab106c20c86d30e01094e22c803e847f15a403e415582aa4ed2119c75d04b908c64078236845b174c03e4227aafe01f2111c55f24450846635800917290836228803e83fb16b401f41f98a5200fa0c2c03f306a16e41028de72a0e33c40c241f5a1760b8c7a341f385b200fa0f3c03f083a0b620f2c0dd07fe5d620ecc0150026005c0ec837d2a9d077ea77803e83b3005400b864a83a300a401187e6838f1df401f40ad8eba34ca055c031025d020e229803e80ff14ac01f407d815a074401f867b001601f403f8c1080fb02ac0e8983500fa19ec0e386a501050746018800b015a07620e3c0ad001600c40e881c70cf2076659583bf167d074635781d1015a00c4a108c5a83a300c400583bf03a2020a0e3c00b015a584462b407f98b619e462b807f069254e2055c0ab015a076433d81c683b3002c0558031077e074633d8b3e8157076405583bf03a1076605580ad03be316c0ec867918ae078e392951683b302b40ec41df877e02aa0ecc07f0cf2315a055c00b195200c459f8caf0cf232ac055807e82ab3ea40aa41d1815a071a0e4c5930fd102b601f80ad0b5a083c0ec40ad841e00240e8803f000201f439a8009015a00c4a7786b707e62c52056c0ad00120722056c3f30159076600481d180622dd2056c00b0cea000403e800900622c540568b3f0d66083c4118b74839300c45c141c780622caa0e2c649004a00547d48e0307f1070e0808623239106fe1869256836f040428794b28367125401f41af892600fa0d6c499007d06ae24d803e834b01d4650419f892e00fa0cec03101a9066e248803e831f07b4210418b88aa00fa0bcc6e9128905de081820882a732fc3618cbc821b043436386bf1b2d04363a08d92807f00fc33d810c817302e411b406d887e313c3b3400d82a660d4006867b1add0036006872b0e6610c429885a900da33940bb83ef17d505de55081f707e22b92036c5a900da054e0188b7880db10c4006806d17d6000439d853104ce1cac372827d007a05dc0a9847d1a820fdc57281f70c42217442f87ab109a205c8f9849d0942357c225889129ba47b417d937d06060bf43a6855502f20714094406d80021cec133872b00d905de218800d02ee439c3538d6c82ef1c94111416f8dca177c1a7803e80c7018c86d4117822e05da0a8c75b0a361d620a3d5e3110905164d8898e827b077cbcf41298336109421390788197032c067860a823f16bc4bb40198656581c00c410d80620b1a002c005021903c600280f0820f00143c74057800a015a077c51b0eaa070a06fd4950db2143c15b896a818307cc2328588817300fcb7e92d8816349040e1409b880e0d94392855b0bca1d2c2d583771c6102060008fc680bf1aa4363809a80630f0c018803f0cea00c4005805f023e0dcc09e98de80bf00c41e282fe806309f4005805f010202c41e291970b721c6405c8389006102e63a1878b0d8e2a1c1a9887b10f2177414588cb112e1d2431585d30806147c6048201043a3062018c00b01021d0c1e280b1152602e4018828b018219d460c86c32c5e49fc465817d0ede302419f81fc8183017c04083c5016209f41c181ff040e002c8cb871712b61cd460a867d1d8e04f41f08a19181a57f45ce40b9801602c402f80810e860f142dc919708fa1c5c38c895b0e6a09f4a3984410706081c0ff80dd0172305433e8ec714323034c039278817319d460c8fa1300e0d1c6068de92f6102c623e80b0816f1bfc1aa40b184fa017c0408743016e083c2dc800b0162000c61c8279064202f42d683ed07e631d45db833d223502de8cb871b07064f640b283928163017c2dc841d00be16e413e80b105220a3c144820d21a6428406086ff0cc219f2058c05f041e16e4040874300163ac42d683ed083631d474c408180be09f400580810002465c2dc820f0e36329c2d683f50006010455c847d072635e420e941507063e8c879904f11764f6414481a51c5d02060058081078a306a040d83500bf002c02f83c5016202dc60c8c1b0e56257433a8080816f02c402f800b0002331433a800b078a02c405b8001041e329c2d8861d197d02de11b8001197102c602f800b0162083c05b8cb7086219d46598455260e110a05bc0b70162083c02f800b0cea329411f82d6816f02c4107800b016e274c3da8ca0816f083c1f98735027a14bc5db40b1878a017c00582b3183219d405884b1006102c60058743182a16bc23e8359181a00cc2e0841b1812100c11f91450b6e303a02fc00b078a017c4ae820f1836051c159405f80be16b402f85af0861017e0588001078a002c02f80b70862329c64783470d6217949cc40b78dca0f1402f854f04fa) (ReplayFast.packedGroup 6 0x11fa016cef1005a29ac1a38ab685e70e7c178c031001600040048b4916820e0459e4099813201520a8c79102a24b9caad426d883609b2177d1cd05db02ac30942e9a2de45ec0d78eb8811b08fc09c9897070a161a044c0890119020e35a808285cf069cb6642df9eee0d3418183ce85b3066c8a6429180e60a4216bc1a712ed0b4e09182148107020c48042d1836a638a166c0d7243d0b26c54825e858f12944278122858328649e042bfa1b6548c15742bd8dca1d0c36182b992d6129409196750bd6593a159c7d102710ac60da859e855f06d401f42ab8ab208b214fd84d04010a460d3942882a3556c0a881ce851f048c274428ba9f2161a0edc1db30d509b6055826c85133d3c0cd8e2e850b0a1471581ab1e990a160e881af1c590996132904d0356392a132c1d104c90a065e1810d2292453c0e8915284ff2cbc1df8b4284db184c16741a9aada0e340d4807314ed09960d78e4c84c70f7c2f082ce811b023409c425f84be18b2130c11d0c55097e5f0819884ab01cc8c84119823261aa11ec5fb0a262b0211cc1fd12ad08cea30801708724db2112d7a724821552111c23f0b110876286955a8437048c7768139045a00949b241e98bca07a210ac23f045907d60918188823f069c11e41158daa047c08a941683d3069c546403f893a00fa0f2c489007d0766292803e83a3123c01f41c18a6a00fa0dfc48d007d06e6245803e836b11f401f41a78b5e00fa0d0c5b1007d06662dd860c832f16ec26541938b76066203ec5d500f906262eb807c8273176403e412d8bb601f2092c4b700f9048e25f807c823f130403e411d8bea01f208ac5ff00f9043e2e7807c8217064c03e40f18ade01f2077c57100f9038e19684208083002402040cf806222c205dc0090705000e00580028167006c1db40a3803602ca02dc31300b5028600b81d0813f00c41e3404f8e86013a04ac00b2c39024674082c8810b1cec83240738a6200fa023c5b508d100f6173803e8067147c918800b00221a2437c86ff236e005402180330b1a147c918800b00221a2437c86ff25c646dc00a8043006609dc8f88675006200fc372847d007a16bc2d68b130862151c3d281f4807b43048ac90f3225e3d3c34181be806747c42d4816b02c616dc2dc80310cea09dc01f803308fa00fc87b915d1ff21a0c1cf8046806700fc33a801b00660fb420d847d025100ce08e801b07be0b3c39a803d0e8a04bc46286191342217c0198845044601f2033d17f0b3a16447e84061967a2d240788b40808f0b048468f9d012a3d1a016d11d206616f489140118016006c37c91b725c61a248f880150022010c9ad83ef07e600b409c8046809300fc4a18c752a9a2f0a023c01b0016106c01f92310cea147c01883df025e00f42a387a52282437c335913a807b047c167402d807e147c2dc803107be0b3c097811e8037002c01683f1003500b6018800b003600b4019803d00920184023803e80c3000433a867b165d0126000867b164d011e0009835007a0d6411b403d8016006c016803300e660d433a867b007e0efc5358b0b16862d040308b3a805b1cac01e872b0cea002c00d826108260244365806700021d5410e86fb0df200fc039867b04b201c403e9835239a16a4016844b0b6e4b2cc78804924c60c0401880a1010a011c0d3404984ce09643af8085059e028411e404780920efc6c18b28805b00fc12c802d008e07a2016d57301c600fc023821502c200b2023c5b724c605ac27580468123002c395801b04c2104cc1a87570122033c30240918e561d5c039867b0016006c1308411082660d430b98010c710186229809100c1027638e8bd480e7002c1f7801a80cf065c242812523f1016e185831480371cacc1a801b02161b4402d81a1000219d44ae807303b2045433d8067007e4e0403d86f90dea01ae000806a810f13dc27a8eac810b29cc53d8a79074e29da039c01b0e5660d412f406bb0a211d2023c25923e211bc01f8169047255cc01887a5044a42f200dc72b00361cca016c25900d5006e0239207319e0274395801b133a60d413880850059011e2db80870cea0004c1a872b03ca006c04f867b04b201c4369809d133a011c06e846f270200fc08786f900e607a4024806f266a03bcc2d94150bb501ce03880730752028c2e9409d83ca006c04f809d0c02175a04fc72b000233542064047b19e098200dc675086a027c37c809f0a96048c000808707f2147c08781e50cea60d49c8812d0bba19ec12c801b031215a4c5283a909de011c05d41898bba00041fc851f0e5606e40da85d930b206240b587328373000430085dd07f206e4a0a83a529ea13bcc77816c8373147c0e085d930b2502c0c4c7ed017700041338259239a1d7c2d48b55059e2314050ca4b077e2ef200dc1b9003602841d540a38eaa01ba04fc0870cea000433d825900e251c408783f9013e068404e8189075260a405084f0813f019c33d825500dd021e04380010e56043c0f2899d0cea08cca38867b04ca01c436986fb014603743c8809f099234a418398a52b4e086c33f40a387ee1cac06281a11166027488286010572175405193150175028e18380a3075108ce33d8233069a1bf41dd4233810e152c1fb872b021e079433a80710df24e441dd8601264a033411983070146138c1d492f1075508ce3958001262a))) (q (ReplayFast.packedGroup 6 0x14e01682fd0026036423f8009006a016c0a1815d022607740f580d7041e50541f6803100820004949943700b2021433a85e301aa1b8405d8053037e4522042c47f001219f404287a48027016c016820f006a50541f6814d00620bf402080010012055c98c985b004a004c013811309060fcc1fa825b028619d40b0809b015e029c05a80c701922f44a4a84e92396659c32f869e81370bf4020800100123bc40c98a7f311e29ca02dc20f006a016c0ab931925961984089405baf4600241078035282a00c417e804101ae031406c81eb00b619d4237809b2936021204dc20f08de010400484e107e606247be8196810b00b400087010dc607d40b48e9f05b2451a02dc03503ba036406b820f00620bf4020800100120354c7c81350dc2530433e866107ea044c095815d0436065202cc2fd043d015e13c827701ae00de0128156806b0104004803700b2000c01a8167022625c41fa87c480a73a8474386eb1d3500d60048031006e00b41f6805305fa0104000816d1cae04fc13c8fb701ae036c18482cd06420cbc9f9908920ea422c7bc80eb0a0e167402b9083006a181c8404059806e0fb402982fd0082000402c80c701ae0b341fa82092112164c7db4059801209e2029c1ef02ea07bc0008009006222b4020820f05fa00b40b6812b027e086c1788b8f08620644393855b0af608e41b2883523321fe43b5828307a21a040844037841e0bf402080591f96370c6e2803703de014c016816d02560bc41cb822e80a700dc0f78174806f016417e8fb71f960024018820f008200041fa83ed07e634843e291ff2f7e3f5c7f4816900a63d8401b8b8f086229dc2f885ef0262041c0168e3c80a7059c0d887330e3201f201bc02d00b20bf47b08fb700820fd43e2800907e647fc7eb83ed1b863f2c018800106fe05cc71e85a924ea014c0898771239622ec3e78fd51dbe496c01b918705b60214355889080b30104004803105fa000402c809f07ea079c1f683f3029e014c9de839f20ce05ac0b38d210f8a47fc739817b0226514417591cb11762914075957121963c740ea87790eea016c16d876d01ca026c0ec834a829f027c1f981e707ea002401882fd008200045a08b8f162e053c9de839f20ce05ac0b38d210f8a47fc739811328a20bac45d8a45066e3c742f780ce813f002410782fd008200041bf81ef013e0e7c1cc8ddb1bb208bc0bac5a9005a05d2117c1ef00820024018820f05fa00041f6802d02da04ac09f821b171e0644218855b0af620d48cc87f90ed63f7c1e882830d0a042210dc00904364fdc0fb8a728437000400481f714fd027e0188b411692027c59e87f106824fda0f3c3f5001200c410782fd0082079c8338009008200c410781e700023484bdf85931489079e5a085ab167905ee10782f31f19014e9fe8b4880830bf40058041000216e41f6802d0836014c330841d0287050c0bd8e99035a45120bdc1b9037e3a720a1d13f1d2e06bc89d4053805a16e4005800107da106c018820f0082002433e814307e6151c02981e6828711bc3d2913f1d2e06bc0d5913b30f644f205dc001001208ba020c00b07da000401683f5022602ec10785b902860564103841d07e6086c2ee862703e6112c121804102f619d423a823308dd05ee00583ed0002106c0048355006203540bd81fd2325090e63a894303fa47f210dc5b9083a0fb408980bb02b2002c000841b001206a605580c2832f0fd41f681130256083c004800b0002106c0e7803102d20bc40cb97c102b21f1413c8a44832f044c004800b00020fb420d95a907e61124522416980120dfc2ef85eb0485044e1fa820f005a0fb4005800100120e4c1f987210e360dc48cb8197035205a4055811282d34a4c0bb955c82270fcc00080090062044c5338b1f1626585458b41138002073c1c9871b0e6616a438f835f0e420fcc00583ed08360024456816904362dfc53f8b4902262d6210dc5e1216e448c172842b1bfa52ba0d4c13900fa144cbdf97e8832f4d844f0816c82d3000400483ed115a0dfc218819114ee090c393957728b62e2c10d95bd16da12941068292813700040048b1f12ee2c5a021d8f90e9a5572016c009005a00cc080931500f6010c1c9871b232e5032016c3f5041e00248f8800b00020fb420d802d262a01ecc77804307e60e4c38d871f09e21ccc331816b0136639c94980ab00621e9410f409b801200b498a807b00860e4c38d873302d6083c8cb98ef0e3e198c8f883ed0016000420d82fd1de205a40188a6d14e629fc53c809b14d5064e005800107da106c0048a011de205a60188a76805b03f40008009005a0e0c5e8402d82d203f4107800b0c6200b40c98195886207f40204193801600041f6841b00120bb2016c20f01fa05a431880ff01920314063800923e2002c00083ed08364f4c0b8936102ae009c1b8848707e60e4c8e580530b2e3c1403e86750bc6065c3cd82ef1aae3bc40168af703522be20b4c0fd0012031406383ed00021cc40b485b917a20bec181839307e60a5417f8193032a03bc980859685ff00042dc8bd102d2002c004816301fa083c8f883ed08360bfa181c5b902d2002c0048163041e47c400083ed08361c849ac950b05ff0bf477882ff148a3f8c0188a7314ee29fc2ce988e85ff002c004803114d50bf61f6800b0002002405542fb8192) (q (ReplayFast.packedGroup 6 0x36406480db0a1a0162060c63b053d02863208675276a3414560803b0c55027600983de812f004c04ac095046d01a6bd1925480ab257402a405f836a016e0d3916c80ab011402a8c6b006219e459a4055808a01544c5805b03de07dc11b85b717c218b4319983f07be465c52a871b0e2e06d4c3d80791a9e470c14e82a508d204a41c3822880b718dc02a804518e21abc32685b700b608dcc1f8c1b232e1c6438b81b50b0e28f4225801f0ca621a44398859101a19c4336839b0d7a1afcc17878b175e3ea4200405b80aa011463886af0e4a16dc02d844b0b0e047c11f405b8c6e01540228c710d5e194c50a886b185a0fbc44a8255175d0156022801b0cf60f7a022c05f00b601542d985472a0e5a842ee867b278222f47bb8675307e011423480690e021af416087470f16231c464818d10f22cbc97a8c1480d3151c7bb86fb05be0714a30818707f1015603480550339022e2d985dd0bd618ac10a82d32cf501a602f805b0b6604dc90d827d00aa0bdc63481b50c6e01a4527953680d301a478440558116017c02d85b300aa04dc04e91970e32022404b409d8e6a5b5c93f88c7119605f4217876f184e49ac6e440978b66465c38c85870e2e04dc04c85dd023a025c15e95c8813316cc31583850429025e2d98469232e1c642c3844b3062011409b87470aae231c465851f10d61dbc31982052a0e49ac3788165023a037419a826b054e08ac11d865b1751022e36080690f15015602d85b300be1d0c02a86bd0d821e2c04581c508d10156c1f85b3012e1cfc02a8467312e061411f851f2f5d015639f872500aa30541a38356812f1d0c2d980970f16022c23481c50c9209d415c40978d4e1cd47ca82a9154d01a602d805f0e86022c35e81c5008d016e02f8735046e01a42f281a70cf607dc0f493fb10ba216c201884d233220ac35e8f09012e4ed402d8c69185658ec3b14097894a594c0914069846e017c0d385e503ee07a48b193fb10be216c1fd8403108a466441586c70d7a1e2c168823f024604e4350869d28ce0f8c38f8717077a302202fc16900be01a433a8097046e069c2f286750e6a0264460861910ba216c1f79199013a637494b409d8462307a04bc237012e02660fc8031164d025e11b81a70bca1cd430c885d012e094c5d089b4812f00c402a406980be08dc05c85e5034e230403483ef15e6025a034c44f04e5017e0b487430b6605ec02f80a101325254c0e86d927c60cc428d89670aa60334319818518de19f43308d0508da0c1c96e806881334c342ee8099013a3c22050c16900be028433e409d8cfa630c483809d1be23ea416583f88133035cc1f85b30cfa028404c8f5915e6630c7d480c081af33c41c14099813206d48ba4099813206d475a4099835a06bc0d5917122ba155c3f5822126aa035413c950480bf05a43a1817b261a1774c1f85b30cea017c0c285870c4e00cc2ac871d047e0f6cabc825f05921bfc37c80d702861a7413c878b013208ac12c83ef2e922f0a04cc099080a46ac606405f8cea05a40bd85b308964e7c0c986332a0e081c02f8223023a53e406e843d302600c40c1873512022cba02fc1690b66064c3198cf12a0e19d4c2992f908961d0c0bd930d307e076c0cc80db0a36144c0ca805f0d4231cc17a87c080bf1e2c16a805f02fa099481690530d0e416202fcb23184e017c604419587de092a0c9c16902f60646313838282f716cc3158f8302f6088c11f82150b0e477433a82b682f760fc2d9862d19e234e476c862b27a6161c51e844b07ce05ec33a86f90dfe0ad497c878b04ba09dc3af941b165d05ee3a1867d1bda1fac1108661248209e43af85eb148a2c820b4c1690b661cd4c1f867b0cf2465c38c8587089605ec28f82050bba0644620828d1889064603f808318d105ee0ba8da102f631a42028ece82f71cd44804175982a0aec60c41698b6e19ec00580b90a9e1d0c11b87350bca069c4bb861922f6384c42e930d22da250c44283ef15e5025e2db82370a9e02e40d3809681d303a41268c948003002c08a8431000205a42f281a722c6004c607416988621d0c0fb8729077e069c17393fd18ea00c459e867b194a1acc1f78bb68003044c0008115086207dc005803102d205ae1da8b3c82d310c40d3816700e61884430876f10be211439580010cf2003413386af05221c2c37786bd0eae17741584167803600040a7d79d18a10456c1a8113022a053c0188013165104560a7800b0229053e00580090cf219ec09fc13f077e31440f18c4c827f329465081b50d5e18dc29f953a826b07445e541318e6a0efc0418c8e822b0efc0188b3c8227004c005979a820f436c41d881910de493c15780731b1503960c580628177179415840af9bc6389c0df89d880a70454029409f8d7e18ec0da903681373acc75685bd1c9502160398990810301cc15f405b80e6113202cc7030429014eb75854e8097012c7548eb903ca3aca025c04b033e066c8ad404ba2c206fc8b7404180e601fc5b640359c820e7474c4013801602041078035282a053401882fd005a016c00980d903ba11fc0a1815d022601041fa809b00960c1405a40418026036423f805b005a0bf40208e97227a066c89d404180a600b417e801301b211fc004803500b6050c0ae811304a207740f580d7041e50540a680310082021494083f50135) (ReplayFast.packedGroup 6 0x17433c8ed5090e041e0248103820645148a581e5227d040e0819143037244f2081c1b303a244ea02ec05f002a01e4080802d001203240628029004a121c0ab8171029610dc305805c80f3017c07a8101020659640048633005a01e400680b9006201041d6405da39a031cbf1880505de0172081c05f00f219f202fc00b00bd03de39c89011785017e062959d001300a40648487040e041407e81f300be635433a86610012002c00980fd020a040c06382790ebe0034070c0d500e60b3a02fc10501fa07cc02f86612886081c33a810501fa07cc8e680090192031cbdf80e901c2088c113821503625af416585e281d30ba40748eb303a23af2074c1ab033645ca070c01304c5017e08280fd03e6473400480f7020603240638029004a005433e84732dfe1c0437186990246017c9ea406b8bbe17ac04b405f818a03240cc80c702b206f4399986b0e361cb421083eb0351015602f813513b90026035895d020a03f401480c900d6121c0f980150cf211cc08180f7004a008490d80e9048e041c103800901fa041433c867b24365e9c0628ed7292a07cc22580f70192031cbdf8733001a1c5c34f944b09da129408a8073049e03840618405077e015208ac237012e1ca439a88a7233221d4b5f8d8d2a7232d2083c0f70206009401080290192121c07e810503e619e433d921b01d2091cbd394950896031c1f887330e2e1a7ca258d0312020a02074c0fd0206463472c406b820a03f406480290cf2635424381f280c31554a3c929e80bf0a1c5e581af1265017620d8a010185014602892cb02960fc4035405b98ea062c5e1400180022ba2022c00114e5008e0008ae4802f0004556400d802600340308017077e008c0898405008a045411b4045ae8625da011c0170046101402e867b077e004c02d8237086e19e40228a9f007a2a8a02dc0170046101416b40238b6e01a400b83bf001a004c02a8d15036a016c04b401780ba0184006800b002e044c2db867b00d233140da8e0d22da069c33c8097197e465cae687192755005e00580610026005c151805d004619ec652402383e21abc33c8ca0802f017400585b70cf619e401180170e3a1c5c2c491970f3e482c02f4023804651c408340e1920232f200bc05d0cf2002c2db867b001a004c07080e9020e00a400b856b1026161c22591dd02ea1ca408e8205042a017c2f58dd50d39047639a800b0bba2b0445b8aa7084a1b1c08f410780ba19e42db8107232e1c6455d41078b6e017433c811d00d200340e785eb020d047611f828b0445041e02e917b22de06bc0dc8eb903024582070c05d0b6e002c034867b001a041c09b805f01c2047202fc05d0b6e002c034867b0e6a003436c805f0d860ab470d8884826f16dc234805d0cf219ec39a800b002610dc8cb82050e3217742c3844b02ea1ca455388b70d7a1b1c21281c5023f4f74660410780ba19e42db867b001a002c905811d020e0814a83823d033104760918ac105a5041e00585b700d20034070c1cf0bd645ec8b781a7260d01760098031001a0f7c03080c12ece027c1df801300c2030408e82cf040a061498885dd232e1c5c00683df0062002c0da80e121e201748c694830d3e2d12070c00d00260184060810700165d9c2db811d059e18cc0ac8205030a4c4401881b51fe633c47578a6b02d607bc09583df01c244b421292d50392073490188c681c3003400980610182041c00585b7023a0b3c3198159040a06149889197006206d47f98cf11d5e241438b83df027a14dc8a19171166e552436380e1168a3d341f789c2823b004c03080c12ece16dc00683df0c1e069c2f2897722f610942139133212a07840bb41078b6e002c00982230b1a162438c856d232e27fc0e7826319e24cacc7797a72f81027e0228a6880bf017c65b406180c200c400983bf001a027c59a8405001607f44bb811d059d027e0fe801300c20efc04f840512ee08dc2dc817c813f003403083bf0062027c33c8210813f004c006867b00c20efc638818b249e28544358c2d112a46441f78bae80c300c4005801300c2041c590406183fa004c006810707be027c0058061023b16e408f40618aea00c40058061059e1accaaf8b0b07ee29aa083c09f001a04dc2dc867903fa002c08e8cbf0316041a08ec1fd001604740428cb2826f19e40fe800d001605f409b8cbe82fb07f4006800b023f047c0b5c1b522d904760c582ba813f00c400581fd013e035433a81371685027e0fe867b0cf2027a006c0310016004c00d91cd12ba16a4006816701aa19e403883bf013f04dc65e4071826e31a2006c01312ba47342d481690062002c9c0800d0cf24bac0608071036a0afc0b78e0d089608342078b3b051e2d12038c01312ba003433c80c10ab600c4975800b00e247349c085a902d20efc0da82bf02de3834878844b041a0e5c593809f051e1e2a060c031001605aa006d1cd2702004c4ae85a902d2099c060800d0d5e06d408e40c1a70203020bdc18b0d5e1c3a060c01312ba47342d48169036a0afc0b78e0d0896062c106817b077e3104147878b0d7e03020bdc95d0026099c8e685a902d2006c0058c95051e482c2b24169b06a002c1678237086219e41df8cb3026f062c15f411fa87a4c3423f917d22f6490488a411d9c1a1592086c56709e1035e086818b2909015602a8aa480b3)))) (q (q (ReplayFast.packedGroup 6 0xa94212912a802b004c33c8005003205640b287330e361c648e680092482036433d8203004207cc0a191a10a120124116811900290066965820331e100568e680092482036c33c867b07d60fbc8c68029039500160da8069001213cc06486790cf647340098005002a147c0d981ab006a002c920817f018a56c410182750e3216242c38a3d003e059400c805d1c823ad4132831d0ed2039c0798285263e3a2a01ac005002a06ac0348009239a0e54920817f1f9a0a7401a4015800a01a400480db0cf219ec8e68013001a468400a8395248205fc7e6829d04f600d40d680c3018a0e742a092f91fd90056004800d0cf6468403491cd001649040bf80c3001605fc004800d00b219ec8d08069239a005466285eb084a100c1098c7d07de3d9a00ac00b0012003402c87390a1e19ec8d080690cf2473400a80390bd6054c8bb4039884a1abc004800d00b21bdc44991990bd658ba00ac00b197e1c9400a400580d2002406c86790cf647347078e11001649040bf9145002e001400691a10a1e45cc8ba8745197e331400ac4252c4900168e68069001600240bf9241228a13cc00a8203028205cc11182a5053a073c00240158a3e473400580d902fe005c7fa9241228a13cc690919704ea1c648ba9831063a059409d8eb1003203b43b4904e801319e433d827d239a004c0058079002a01a40bf8009040607fc8cb944d0e321c6c38b98310b0e059409d803901324c9400681b51fea005c75880ed007a043c636904f289e0a2201ec0691d62022406e8309306204ec2c3827d0566459c1e4803d008e0fbc13582c52ad21f0c879911305120a8422f912e807b13d42c3806926d60a2406784d303a6325464d803d193100e60b2817f00d209f40cc986b040a37b428f838509ce25ac01c80c7007e019c03a8db9200101d62ce85bd1f5d00fe06985bd209d002600a806900f24734bdf81b522e601ac11f8227042a48340a480092ba5005603c800b0cf219ec8e6801308fe020c00a851f2c7a468496b81ff232e1c6438b807b036a005c03a818b22b200fc1c288152aa208b203ac153197a32fc8ba82bd0db1005e7fa839d073e451407190f2802b004c8e6867b0cf2002c03c808308fe00540da8ff501a2004c8e6867b0cf2002c00681b500f2020c23f827d01c2080c043801702ca0a940728fa31c2244bc03a86ed03bd039617b8ab7036a04cc7d140e1af7e029c6628cb7036a17948b940a780e610c40728cb2810f004c0b9817903e5020e23f815f02b20774c2d941502ae007c0f9851f2c7a4684101807d010606d48ac408380f6062c0da80d31f4617ac39e4079801619e433d91cd002601e40ee8083001a58f476c80aa810706cc0fe80c51db201ea03cc00b0cf219ec13e91cd002601e400681b3035607440fe81a708fe01ec062820303fe465ca2682050e321c6c38b8199306228f4044816501ba368c720830901c203ac65e8083193211a4105826b1cee029c13480f50f96021c8f1810f24a60992053c1d10356039c07982851d16612405340f5861209f429e8c99106211a43e4820b04d609a473b40eb81ba03841848e41040a177403f81d903821da472593f3021e03ac64d83ef28c103ae06e83091c8203843b48e4b27e60a3464a84690d860b1475a86a30db103867208035073e0cb473b40c5834e025c04dc735046e024c1df95cd1965024e1df8cb680f301e433d963d232e1c5c38d871908fe07fc101810525ae46840058679239a004c0fe807b306204ec2c38461147a02640b2838509ce61ac06f809312d6026c06380c5027a0a8422d83eb01863f3411481451da1031e14b918d0536038c18391ef061d031633c827d054e068c01480eb062203142f685931b0a3b82062d0511fee4b4c87a40798cf658f48cb8719001619e48e6801300f20594c1880ab83fa01ee09f811280f306bc33d91a10b221654722402985f201e200ac029090e005203cc481043100169de917321e63fd48978fa303ae0c64079800480bf00c407040558f2203640514039881645e201bc0fd0e6619e418091c32739008690d80130906009c37489fe802b002401480250042005401b98d52e12193433a8679099e017c254807907e2198402a863307de5b841aa862b28c200e4aac8c3927de47ba02ac015006e6354b84805f00120fbca8486790cea0d541f683f100f201ec267864d007209e43e281168073002400a807b04161e5402a86d9013a013c68791370072431a03cc03731aa19e402f83f103fa00c4022405f80be00da02ec07900ba06ac0e88e9880bf635400480150cf201ec02f40799d36450c0d7914a80bf106c006805f035607440558e9880bf106c018812f00bb3a740cd9144806f002400a81f300f6470c33c829d006e1e5420d8106806f07cc006829d0cf61b64016803722ca456433590ee806f1b640e8915d03fa5212016c6d903ca06cc06b91748033076c1304009806e032402f80ff018e040433d921b04f2006c33a80f5005a002406287330e321c6c38b805d1bce161c30592f92dfe1c0400c822904b20fbc136405d80be00dc064810100120094062921b02ae05c400d97a70052121c33a8ed5023a041a01bc00b018a002402e8079023a00dc0b8411d804a017c00a802d234d01768e6805c822b07f40d3843080bb0314063841900f2017c08080c90052) (q (ReplayFast.packedGroup 6 0x361417182c325c6430201bc02f000a0642010c1b530f60b3c0d385e5004245cc16680cb1ab20d1483e402f801a004400b8005239a004c0058031007206d401b805f059e19d40d385e504b200f4010802f2182451411a915e806f004c002800b036a00c40088039002e00348cb84370e321c5c01b81ab03fa030403481851bce027c180803f0cea625c06a807f009100fe12c803d046a399a01bd7ad086e06d401c80370cfa096401e8637007e01247e180c100d2027c11a90c0807f10dc9e096a103c2081c1fc809128c208cc0c34037836a19d406a807f2c5e01244649897108a3fac0604011801600148e680130062004423f81b5006e03040fe803e806f1ccc00991cd000a005c008847f006e0fdc38c80311d92161c1f7838302b20c0420d812f01864c9402e403f87de106c0979144806f06d401882cf034e1794010914507de04ba008c3ef239a49040648013000a00c40978011024e19d401e86ff006e01a4bd180c103fa062c89f403780ba63bc0814011a39a00c4002812f2482036400b80110a1e146428d8515001a030ca0a985b025a17ac8a881d1228d00468e68031000a04bc06c80370e0200442a2803f2b3900de8e68031000a04bc92080c90026005c06a80410cfa011c006807f009218cc2e0803700b901260188b27077e2cea023c0d90192036c28f870307660284b07878a8083004c0028017059e017c0d385e5001a47248a8403f802e004c00282cf0bca036406481ef04125d9c06085ab27f500f6018827e806b00d400640398016117201ac01300bd00ae00995150033017c0064017800a473404e40098082153c0064005801600e48e680050cf60064bd38009001a4904112862d00564b74c5987330e3219e420d82c90076161c0f680a9070e0fbc9a685dd07f6004c9718017029a4c64055807b1df63c5c2ad927d1521005e004800d239a0064bd39241000a19ec112862d0e661c6433c841b059200ec2c383ef25e61c5c1c3869f2bc607b42ee987b006a004c05581b53112005c12b9174805719ec8e680192f4e00240069241044a1ccc38c867908360014164803b0c5a063c19680cd03da1c5cc3d95330272042c01c92e30f8601dc015403b870a0f7409c40198012003401c810130f6001401d812920fa19ec01e91c9232e1c6400c858902b600fc2ca9553084a3ed201fd87b02521654aa98fb6803319ec002803b003241f201ec009001a0014c3d803b025241f401e85950b22554c7df403d8cf6002400680050c5a63e476b811480770a9401cc009001a001433d803931f2567201cc005151d00d600286790cf647340098035007202ac01d907d054a2a3a01dc013239a19ec33c8035007202ac004800d000a106cbd39241235201dc15292e307de18b41c380a9016a3c5c5d683bf178100e633d8035232e1c5c38c8009001a61ec00291cd011e34542c3858917c229540ad932b244e353c97184cf01be00e420d82c907ba023201cc00504fa41f409485952aa63f0476e8fb71f6a3ecc18e9256806b004c33d8009001a001433c827d239a0894c7c803500d23b5cc06959d0186109c21282a5122100d62a78225006a32f417b8cb7198a32940c58735034202fc480907d1782482c0fd82c705ea1a8201ac3bf046e31440d08070805b584c11b401f8026005604982368013002c28f80050cf219ec8e68013001218cc0148015046e024c36181b5005a007caf288c910f219b431b9612805b06cc062401f884e0efc8498069014d0056014851f036a069c2f2801f0042109c00a4021a48202c416e401fa1264c3484c401582064c343094009836a004c33d851f0cf2001431991cd0016112c06297a32126002421391448013473433d86790016112c28f80050c665e8c00980c52126002499591a8801310ac89740058016002406d867b239a007c22580050db200ec70f80210019001600f844b0012005469091cd2482001433c867b005a142c01c80d707e200d402d81b9229100e62a78509014a0fc4710403581ae0fc402d9152805b007c00491cd000a19e433d800d00424e1c21f84b9005900860028015003e00d48e686790cf6004c05c8021188500d610681f9086100860c58131038d007e00480151a42001433d91cd2482036c33c8013003e008428f8029013607e4039803d006a144428c851729e6440c8e098d5268a491c13d9554806b002400a8d21002619ec0108679000a4734014809b03f201cc01e851f003e490406d81ef006a1af436c851527c6387ca7984ed009a54043648188806b1cd413380350bba144c30d803910b900f605c83bf193100e6a79814707e2091201ac51d220611bc21c8ed5024a17840744029812e01cc63883bf1989008600f8009002a001433d91cd03de19e4009800d234214240108113012e188442e88372ac20aac2bc40218136188442e883721b601ea00fc0050cf600668e68679002602aa00ad1cd0012001433c867b002601ec0558015089611bc2a0862b0bba06d48fe40158406005400991cd0cf619e400280ab00f6002492080190316083400f82a5053a057c9de81a51f2e10947cd401fa39a002492080050cf200840f981430a82085a00cc203002a004c8e6867b0cf2001405587330e2e1c6c004924101b2036c89f801902be50540ab8021004a07cc024850f0a121a7475f401982e6) (ReplayFast.packedGroup 5 0x177c02581b5009a073a008c003000a05842db941500222f8caf192cb32d6055cae3938929a607d403597c08023112c00185b7000a058c2d486790cc20d5402b875f01aa1acc58b80811625001e06480d900d900160038679000a00dc01f803b0006004c2d48041046e1cd41df80108083000c2d485e5010a06d48fe8feb0316212465e88cd2d0d00fe33d80068077001c33d8037007600142188003002616a4042814e806f00fc00d8005000616a400981b5006e00342db804700a201cc02681670082177402440518006004c2db85a9046e024c1df80a6809b006c00185a9002601cc2ef8167009347f40c58018808f000c00985b70b5202e41df80a7012607e464c4041807e4e240018013000a00dc2db872b0082015405183f12df6348411680f109d2000c2db803f0e56004c0288ed502d90106147812303ea6354120879c806f06d401f872b0036001400185a90026147c0888041006e4e4435e850f05c21b7401d816902da515c02885df006500ee2db8002806f001401f801b022263e49c081b52342087414c81290832011c11f803b006d011e002803f003663e410e8111036a46849c08299025210641f785dd0006010428f872b0b52004c133816902da1864028885d10be00cc42281470e16167a020c01b038606dc9c8403f800616dc00380030b5200fc65f8ca70316018c33d8cc4807f0efc00380030b52004c63585b718a6062c031867b18e100de002800700360444c7c872b047e0164019826f1b3601841f780ac8067006c2a7812300a500be9d790da80472c1caaf8c708043008c00185a90026188442e8837280a0694032873c8033579c6344011996e32cc35781de800f00440038005002f000c2d4801300620b3c00b805f01aa003404298f9013a1cac03783f10f2209c48e440178026000c2db80c1059e00c400d83df07e204bc6854011800a000c00985b723e2004433a8033021a003416781f900910046009801102020062008d8ef23e2004406d89ad0026153c00c40118026155400c4007800616dc01880070cea03540028045000616a400982cf00be00343a68011013a1caca06816d0256046ca028641107620dc3b7885d040204243104011b1f254543a185e5044a6034be04007800a000c2d4801300620b3c060803d0316436c2ad8835108205ec06a801b01760272002c5b9000700bcc3d800b0022005c00291cd002606d401091970e3200dc05b93f5006200e400181fd018216242c38d391dae023c7c181bb0346001c7a882e32496430a003c5eb011608b402c85530cea4772001c031000643cc897830d22e617bc2f585f1045a01f400394151e9e))) (q (q (ReplayFast.packedGroup 4 0x3e427585eb088e4e44014401f800616e401a4019800a0064cb5832d238d00760359671118a025200cc00500ae0a6c00180bd02c200560da81288023004c33c801d054d002600281630005001e00280110e56441400180070012055cc2d81210e4616dc965983523ea0fbc0a88033001a0a3c0234011800616e400383f7000616dc0048007002600441f780150d5e2f0c01680030b5225dc95f8020802b002400185a90026000400c818b003e00bc0114011800616dc00480130022000400c818b006200ac00a4031802600a2015c0030b6e0004002814d0b52005e2ad85e51fc90046357807300590026002800302c6001c0048249000a000c2d480130b6e16e40ae8031059e030402f801701aa00340b78991008603bc1ef81210021009e241847f004e03640ab40118e564c02004c0090cf2003e00185b90055002600380050006003c33c864107424fbc398875f01aa16e4004846b256a0014ae3996b02ae4a3c0aa400f800e001400185b70b72003c33c8056801f004c153875f01aa1a9c5c58b7b0f160fdc039955f14f5001e00185b90022004c01c867917c6578c00790a3000e11fa01cc03100721acc06a400f8022000c2db800502c6004c0078be32bc600dc00698f90222055c8748025003a62b433e4037800600140b1851f051e) (ReplayFast.packedGroup 3 0x1c2d480130cf2099c008801507ee000428f98f90086616c09092cb0e4647d41f7800d301a07d439c801d00b603da006c1510065000600680050006004433c83f70b7216dc009800100a2112c96580730056571ccb593890051000600980030b7200140088679002a0fdc2db8267004e001c0a685a9036a014403980370002156c2d28843110a0fbc6804015800616e42a78014802319e400185b900223d9c0109479002b011c0064011800a000c013801902c20024008996b002900860018731000a009c00485b90b6e505400994d31ece616c0ab947902424b2c006872323ea0a3caad804b004202cc03540218096)) (q (ReplayFast.packedGroup 2 0x1cc40028027003216e42db816102ba505400380130a3e63e4088985b02ae009409087230cbe1974320875f01aa4bac0068d9b07e2011400886bd2722472407d80af10150046377948d112a1cdc9218837171657e453d400d81aa5054ab7809d1d7e013c09789628003000c3988005001216e42db815d282a) (ReplayFast.packedGroup 1 0x580010cf6000c2dc85b7000219d400d8005029a16a400983df01820b3c01e818b002d0006000801f0002000c004867d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42509 : (runProg 6 (evenMask 217) (s42509,get4 s42509 0) p42509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 33] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6575 := (m.poolC false [30, 34] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6631 := (m.poolC false [34, 36] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h43 h46 h51 h64 h76 h94 h96 h100 h115 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u107 := (R u43 Z2189 43)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u57 (R u51 (R u43 Z3032 43) 51) 57)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s42509 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7287,(R u1 Z4 1)⟩,⟨(R u76 Z795 76),(R Z4502 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u32 Z1556 32),Z5302,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2443,Z6603,Z2443,Z2443⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,Z7453,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),Z4921,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5444 u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2726,Z6817,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z367 71),Z4130,Z7636,(R u71 Z367 71)⟩,⟨Z1114,Z5046,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5581,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6932,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z618,Z4302,Z7850,Z618⟩,⟨(R u28 Z1290 28),Z5165,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2164,Z5827,Z2164,Z2164⟩,⟨Z3375,Z7077,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,Z7329,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4563,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1604 u96 96),Z5330,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6715,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z291,Z3833,Z7494,Z291⟩,⟨(R u116 Z1009 116),Z4948,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z1843 u52 52),Z5467,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6855,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4166,Z7701,(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z5073,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2033,(R Z5680 u100 100),Z2033,Z2033⟩,⟨(R u121 Z2963 121),Z6968,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,Z4344,Z653,Z653⟩,⟨Z1352,Z5197,Z1352,Z1352⟩,⟨(R u43 Z2211 43),Z5999,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3443,Z7153,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,Z7363,(R u65 Z62 65)⟩,⟨Z897,Z4652,Z897,Z897⟩,⟨(R u65 Z1700 65),Z5367,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),Z6757,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3879,Z7548,(R u71 Z318 71)⟩,⟨Z1056,Z4976,Z1056,Z1056⟩,⟨Z1911,Z5503,Z1911,Z1911⟩,⟨Z2827,Z6885,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z479 76),(R Z4206 u100 100),Z7775,(R u76 Z479 76)⟩,⟨(R u32 Z1196 32),Z5095,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2058,Z5711,Z2058,Z2058⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7005,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z700 u110 110),Z4391,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u28 Z1396 28),Z5219,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2316 u46 46),Z6143,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3491,Z7201,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,Z7404,(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z4720,Z916,Z916⟩,⟨Z1743,Z5399,Z1743,Z1743⟩,⟨(R u116 Z2602 116),Z6794,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4075 u100 100),Z7598,(R u7 Z335 7)⟩,⟨Z1083,Z5013,Z1083,Z1083⟩,⟨Z1951,Z5543,Z1951,Z1951⟩,⟨(R Z2876 u115 115),Z6910,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4265 u100 100),Z7809,(R u76 Z579 76)⟩,⟨(R u57 Z1239 57),(R Z5131 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5765,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3317,Z7044,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z740 71),(R Z4474 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u94 Z1479 94),Z5264,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2404,Z6449,Z2404,Z2404⟩,⟨Z3534,Z7245,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7295,(R u1 Z13 1)⟩,⟨(R Z808 u96 96),(R Z4510 u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1579,Z5313,Z1579,Z1579⟩,⟨Z2451,Z6631,Z2451,Z2451⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3809,Z7458,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z978 28),Z4927,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1819,(R Z5450 u100 100),Z1819,Z1819⟩,⟨Z2738,Z6831,Z2738,Z2738⟩⟩,⟨⟨Z386,Z4135,Z7655,Z386⟩,⟨Z1129,Z5057,Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z5655 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z6937,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z629,Z4311,Z629,Z629⟩,⟨(R Z1313 u30 30),Z5172,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5840,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3384,Z7091,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,Z7337,(R u65 Z33 65)⟩,⟨Z859,Z4574,Z859,Z859⟩,⟨(R u32 Z1614 32),Z5336,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2498,Z6720,Z2498,Z2498⟩⟩,⟨⟨Z295,Z3840,Z7508,Z295⟩,⟨Z1023,(R Z4954 u100 100),Z1023,Z1023⟩,⟨Z1885,Z5481,Z1885,Z1885⟩,⟨(R u62 Z2777 62),Z6860,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z436,Z4176,Z7707,Z436⟩,⟨(R u71 Z1169 71),Z5078,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z5686 u100 100),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6978,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4358,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1381,Z5202,Z1381,Z1381⟩,⟨Z2242,Z6035,Z2242,Z2242⟩,⟨Z3451,Z7173,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7372,(R u65 Z66 65)⟩,⟨Z903,Z4664,Z903,Z903⟩,⟨Z1706,Z5374,Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z6768,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3883,Z7567,(R u71 Z322 71)⟩,⟨Z1064,(R Z4994 u100 100),Z1064,Z1064⟩,⟨Z1921,(R Z5522 u100 100),Z1921,Z1921⟩,⟨Z2849,Z6889,Z2849,Z2849⟩⟩,⟨⟨Z486,Z4215,Z7781,Z486⟩,⟨(R u32 Z1202 32),Z5101,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2071,Z5725,Z2071,Z2071⟩,⟨(R (R Z3233 u59 59) u64 64),Z7011,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4407,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1447,Z5227,Z1447,Z1447⟩,⟨Z2321,Z6301,Z2321,Z2321⟩,⟨Z3501,Z7216,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3775,Z7415,(R Z162 u12 12)⟩,⟨Z938,Z4905,Z938,Z938⟩,⟨Z1756,Z5405,Z1756,Z1756⟩,⟨(R u51 Z2629 51),Z6801,(R u51 Z2629 51),(R u51 Z2629 51)⟩⟩,⟨⟨(R u7 Z339 7),Z4091,Z7604,(R u7 Z339 7)⟩,⟨(R Z1097 u30 30),Z5018,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5548,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2882,Z6918,Z2882,Z2882⟩⟩,⟨⟨(R u76 Z587 76),Z4271,Z7820,(R u76 Z587 76)⟩,⟨(R u57 Z1254 57),(R Z5137 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2115 121),Z5771,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,Z7059,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),(R Z4484 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1490,Z5270,Z1490,Z1490⟩,⟨Z2411,Z6505,Z2411,Z2411⟩,⟨Z3566,Z7262,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7300,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4530,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1594,Z5319,Z1594,Z1594⟩,⟨Z2459,Z6639,Z2459,Z2459⟩⟩,⟨⟨Z267,Z3824,Z7469,Z267⟩,⟨(R u28 Z987 28),Z4936,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1825,Z5456,Z1825,Z1825⟩,⟨Z2744,Z6835,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z398 1),Z4146,Z7668,(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z5062,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z5660 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6942,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z641,(R Z4322 u100 100),Z641,Z641⟩,⟨(R u94 Z1331 94),Z5179,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u43 Z2194 43),Z5851,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3390,Z7113,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,Z7342,(R u1 Z37 1)⟩,⟨Z877,Z4587,Z877,Z877⟩,⟨(R u1 Z1663 1),(R Z5353 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u128 128),Z6732,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z302 7),Z3866,Z7519,(R u7 Z302 7)⟩,⟨Z1038,Z4959,Z1038,Z1038⟩,⟨Z1896,Z5487,Z1896,Z1896⟩,⟨(R u62 Z2786 62),Z6865,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z458,Z4180,Z7715,Z458⟩,⟨(R u71 Z1175 71),Z5084,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2047,(R Z5692 u100 100),Z2047,Z2047⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6987,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z679,Z4368,Z679,Z679⟩,⟨Z1387,Z5208,Z1387,Z1387⟩,⟨Z2253,Z6067,Z2253,Z2253⟩,⟨Z3456,Z7185,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z7380,(R u65 Z70 65)⟩,⟨Z908,Z4683,Z908,Z908⟩,⟨Z1723,Z5379,Z1723,Z1723⟩,⟨Z2579,Z6779,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z327 71),(R Z3927 u100 100),Z7580,(R u71 Z327 71)⟩,⟨Z1073,(R Z4999 u100 100),Z1073,Z1073⟩,⟨Z1925,(R Z5528 u100 100),Z1925,Z1925⟩,⟨Z2859,Z6894,Z2859,Z2859⟩⟩,⟨⟨(R Z514 u12 12),Z4244,Z7791,(R Z514 u12 12)⟩,⟨Z1227,Z5108,Z1227,Z1227⟩,⟨(R Z2078 u100 100),Z5739,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3255,Z7019,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z720 7),Z4412,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1469 u30 30),(R Z5250 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2339,Z6359,Z2339,Z2339⟩,⟨Z3519,Z7223,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3782,Z7425,(R Z166 u12 12)⟩,⟨Z954,Z4910,Z954,Z954⟩,⟨(R Z1760 u100 100),Z5416,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R u51 Z2637 51) u52 52) u59 59),Z6807,(R (R (R u51 Z2637 51) u52 52) u59 59),(R (R (R u51 Z2637 51) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z343 7),Z4107,Z7613,(R u7 Z343 7)⟩,⟨(R Z1102 u30 30),Z5032,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5563,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6923,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4282,Z7826,(R (R u76 Z595 76) u92 92)⟩,⟨(R u121 Z1271 121),Z5144,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z5778,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,Z7064,Z3351,Z3351⟩⟩,⟨⟨(R u32 Z761 32),(R Z4488 u100 100),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5276,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u43 Z2420 43),Z6517,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3581,Z7269,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7320,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4558,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1600 u96 96),Z5324,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6679,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z285,Z3829,Z7483,Z285⟩,⟨Z1002,Z4942,Z1002,Z1002⟩,⟨Z1833,Z5461,Z1833,Z1833⟩,⟨Z2761,Z6849,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z418 65),Z4158,Z7697,(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),Z5067,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z5666 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6959,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z649,Z4332,Z649,Z649⟩,⟨(R u28 Z1344 28),Z5189,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u43 Z2202 43),Z5870,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3422,Z7127,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,Z7347,(R u1 Z41 1)⟩,⟨Z887,Z4640,Z887,Z887⟩,⟨(R u65 Z1692 65),(R Z5359 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6751,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3875,Z7538,(R u7 Z310 7)⟩,⟨Z1048,Z4965,Z1048,Z1048⟩,⟨Z1900,Z5493,Z1900,Z1900⟩,⟨(R u62 Z2792 62),Z6875,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z469 76),Z4191,Z7731,(R u76 Z469 76)⟩,⟨(R u32 Z1187 32),(R Z5090 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2052,(R Z5702 u100 100),Z2052,Z2052⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7001,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u94 Z686 94),(R Z4376 u100 100),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1391 u92 92),Z5214,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6087,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3470,Z7194,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,Z7394,(R u7 (R u1 Z99 1) 7)⟩,⟨Z912,Z4692,Z912,Z912⟩,⟨Z1729,Z5393,Z1729,Z1729⟩,⟨Z2585,Z6785,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z331 71),Z4059,Z7584,(R u71 Z331 71)⟩,⟨Z1077,Z5006,Z1077,Z1077⟩,⟨(R Z1945 u46 46),Z5534,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2872 u115 115),Z6898,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u76 Z573 76),Z4255,Z7799,(R u76 Z573 76)⟩,⟨(R Z1232 u96 96),Z5114,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨(R (R Z3259 u125 125) u128 128),Z7031,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z728,(R Z4470 u100 100),Z728,Z728⟩,⟨(R u94 Z1474 94),(R Z5255 u100 100),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6413,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3528,Z7240,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3787,Z7437,(R u76 Z184 76)⟩,⟨(R Z968 u115 115),Z4915,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R Z1764 u100 100),Z5424,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6812,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u71 Z363 71),Z4124,Z7623,(R u71 Z363 71)⟩,⟨(R u94 Z1107 94),Z5039,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1986 7),Z5571,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2910 116),Z6927,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z599,Z4291,Z7837,Z599⟩,⟨(R u121 Z1279 121),Z5151,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2157 u46 46),Z5817,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3357,Z7071,Z3357,Z3357⟩⟩,⟨⟨(R Z780 u12 12),(R Z4492 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5294,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2431,Z6581,Z2431,Z2431⟩,⟨Z3589,Z7277,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7291,(R u1 Z5 1)⟩,⟨(R u76 Z797 76),(R Z4503 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u32 Z1557 32),Z5307,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2448 u107 107),Z6609,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,Z7454,(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,Z4922,Z973,Z973⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z5446 u100 100),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z2729,Z6818,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z368 71),Z4131,Z7639,(R u71 Z368 71)⟩,⟨(R u94 Z1116 94),Z5051,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1995 7),Z5583,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2935 57),Z6933,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z620,Z4303,Z620,Z620⟩,⟨(R u28 Z1291 28),Z5166,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2171,Z5834,Z2171,Z2171⟩,⟨Z3376,Z7078,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,Z7332,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z4564,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1605,Z5332,Z1605,Z1605⟩,⟨Z2485,Z6716,Z2485,Z2485⟩⟩,⟨⟨Z292,Z3835,Z7496,Z292⟩,⟨(R u116 Z1012 116),Z4949,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z1844 u52 52),Z5469,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6856,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4167,Z7702,(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),Z5074,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,(R Z5681 u100 100),Z2035,Z2035⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6973,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z654,Z4346,Z654,Z654⟩,⟨Z1358,Z5198,Z1358,Z1358⟩,⟨(R (R u43 Z2212 43) u59 59),Z6003,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3445,Z7154,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z7364,(R u65 Z63 65)⟩,⟨Z899,Z4659,Z899,Z899⟩,⟨(R u65 Z1701 65),Z5369,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6759,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3880,Z7549,(R u71 Z319 71)⟩,⟨Z1058,Z4978,Z1058,Z1058⟩,⟨Z1914,Z5505,Z1914,Z1914⟩,⟨(R u51 Z2830 51),Z6886,(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4207 u100 100),Z7777,(R u76 Z480 76)⟩,⟨(R u32 Z1197 32),Z5096,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2059,Z5713,Z2059,Z2059⟩,⟨Z3211,Z7006,Z3211,Z3211⟩⟩,⟨⟨Z705,Z4394,Z705,Z705⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5221,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2318 u46 46),Z6197,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3495,Z7202,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,Z7406,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z4726,Z917,Z917⟩,⟨Z1744,Z5400,Z1744,Z1744⟩,⟨(R (R Z2611 u118 118) u122 122),Z6795,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4076 u100 100),Z7600,(R u7 Z336 7)⟩,⟨Z1088,Z5014,Z1088,Z1088⟩,⟨Z1954,Z5544,Z1954,Z1954⟩,⟨(R Z2877 u115 115),Z6912,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4266 u100 100),Z7812,(R u76 Z581 76)⟩,⟨(R u57 Z1242 57),(R Z5132 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5767,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z742 71),(R Z4475 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u94 Z1481 94),Z5265,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u43 Z2406 43),Z6457,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3546,Z7258,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,Z7296,(R u1 Z15 1)⟩,⟨Z811,(R Z4511 u100 100),Z811,Z811⟩,⟨Z1590,(R Z5315 u100 100),Z1590,Z1590⟩,⟨(R Z2452 u107 107),Z6633,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3810,Z7460,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z981 28),Z4931,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1820,(R Z5451 u100 100),Z1820,Z1820⟩,⟨Z2740,Z6832,Z2740,Z2740⟩⟩,⟨⟨Z387,Z4136,Z7656,Z387⟩,⟨(R u7 Z1132 7),Z5058,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z5656 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2943 57),Z6938,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z632,Z4312,Z632,Z632⟩,⟨(R u94 Z1319 94),Z5174,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5842,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3385,Z7092,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7338,(R u65 Z34 65)⟩,⟨Z864,Z4575,Z864,Z864⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5337,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6724,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z296,Z3841,Z7515,Z296⟩,⟨Z1025,Z4955,Z1025,Z1025⟩,⟨Z1893,Z5482,Z1893,Z1893⟩,⟨(R u62 Z2780 62),Z6862,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z440,Z4177,Z7708,Z440⟩,⟨(R u71 Z1171 71),Z5080,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,(R Z5687 u100 100),Z2042,Z2042⟩,⟨(R u124 (R u121 Z3045 121) 124),Z6979,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4359,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1384,Z5204,Z1384,Z1384⟩,⟨(R u43 Z2243 43),Z6039,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3452,Z7177,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,Z7374,(R u65 Z67 65)⟩,⟨Z904,Z4670,Z904,Z904⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨(R Z2556 u115 115),Z6772,(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨(R u71 Z324 71),Z3884,Z7569,(R u71 Z324 71)⟩,⟨Z1067,(R Z4995 u100 100),Z1067,Z1067⟩,⟨Z1922,(R Z5524 u100 100),Z1922,Z1922⟩,⟨Z2853,Z6890,Z2853,Z2853⟩⟩,⟨⟨Z491,Z4223,Z7787,Z491⟩,⟨Z1205,(R Z5103 u100 100),Z1205,Z1205⟩,⟨Z2072,Z5732,Z2072,Z2072⟩,⟨(R (R Z3234 u59 59) u64 64),Z7015,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4408,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1458,Z5234,Z1458,Z1458⟩,⟨Z2332,Z6305,Z2332,Z2332⟩,⟨Z3503,Z7218,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3776,Z7416,(R Z163 u12 12)⟩,⟨Z944,Z4906,Z944,Z944⟩,⟨Z1757,Z5407,Z1757,Z1757⟩,⟨(R u51 Z2632 51),Z6802,(R u51 Z2632 51),(R u51 Z2632 51)⟩⟩,⟨⟨(R u7 Z340 7),Z4095,Z7605,(R u7 Z340 7)⟩,⟨(R Z1098 u30 30),Z5020,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1973 u118 118),Z5550,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2888,Z6919,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z590 76),Z4274,Z7822,(R u76 Z590 76)⟩,⟨(R u121 Z1265 121),Z5138,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z5773,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z7060,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z749 71),(R Z4485 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1499 u125 125),Z5271,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u43 Z2413 43),Z6507,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3568,Z7264,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7301,(R u65 Z21 65)⟩,⟨(R u1 Z825 1),Z4532,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1595,Z5320,Z1595,Z1595⟩,⟨Z2461,Z6673,Z2461,Z2461⟩⟩,⟨⟨Z268,Z3826,Z7470,Z268⟩,⟨Z997,Z4937,Z997,Z997⟩,⟨Z1827,Z5457,Z1827,Z1827⟩,⟨Z2745,Z6836,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z405 1),Z4150,Z7669,(R u1 Z405 1)⟩,⟨(R u7 Z1141 7),Z5063,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5662 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6945,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,(R Z4324 u100 100),Z644,Z644⟩,⟨(R (R Z1338 u92 92) u122 122),Z5180,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u43 Z2196 43),Z5857,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3410,Z7117,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,Z7344,(R u1 Z38 1)⟩,⟨Z879,Z4623,Z879,Z879⟩,⟨(R u1 Z1666 1),(R Z5355 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6733,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z3868,Z7531,(R u7 Z305 7)⟩,⟨Z1041,Z4960,Z1041,Z1041⟩,⟨Z1897,Z5488,Z1897,Z1897⟩,⟨(R u62 Z2787 62),Z6866,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z459,Z4186,Z7723,Z459⟩,⟨Z1177,Z5085,Z1177,Z1177⟩,⟨Z2048,(R Z5694 u100 100),Z2048,Z2048⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6988,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z680,(R Z4373 u100 100),Z680,Z680⟩,⟨(R Z1388 u92 92),(R Z5210 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u124 Z2280 124),Z6071,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3458,Z7188,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,Z7384,(R u65 Z71 65)⟩,⟨Z909,Z4684,Z909,Z909⟩,⟨Z1724,Z5381,Z1724,Z1724⟩,⟨(R Z2581 u52 52),Z6780,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4050,Z7581,(R u71 Z328 71)⟩,⟨Z1074,(R Z5001 u100 100),Z1074,Z1074⟩,⟨Z1928,(R Z5529 u100 100),Z1928,Z1928⟩,⟨Z2860,Z6895,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z522 76),Z4250,Z7793,(R u76 Z522 76)⟩,⟨(R Z1229 u96 96),Z5109,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2079 u100 100),Z5740,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3256,Z7021,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z722 7),Z4418,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1470 u30 30),(R Z5251 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6371,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3521,Z7224,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3783,Z7427,(R u76 Z178 76)⟩,⟨Z964,Z4911,Z964,Z964⟩,⟨(R Z1761 u100 100),(R Z5419 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R u51 Z2638 51) u52 52) u59 59),Z6809,(R (R (R u51 Z2638 51) u52 52) u59 59),(R (R (R u51 Z2638 51) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z344 7),Z4108,Z7614,(R u7 Z344 7)⟩,⟨Z1103,Z5033,Z1103,Z1103⟩,⟨Z1977,Z5565,Z1977,Z1977⟩,⟨(R Z2902 u64 64),Z6924,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4283,Z7827,(R (R u76 Z596 76) u92 92)⟩,⟨(R u121 Z1274 121),Z5145,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2131 u107 107),Z5783,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3352,Z7068,Z3352,Z3352⟩⟩,⟨⟨(R u32 Z768 32),(R Z4489 u100 100),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5286,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2425,Z6529,Z2425,Z2425⟩,⟨Z3582,Z7273,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,Z7321,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4559,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1601 u96 96),Z5326,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6685,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z286,Z3830,Z7487,Z286⟩,⟨(R u116 Z1003 116),Z4944,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1836,Z5463,Z1836,Z1836⟩,⟨Z2764,Z6851,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z421 65),Z4162,Z7698,(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),Z5069,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5668 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6960,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z650,Z4339,Z650,Z650⟩,⟨(R u28 Z1346 28),Z5191,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u43 Z2204 43),Z5975,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3425,Z7141,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,Z7348,(R u1 Z42 1)⟩,⟨Z891,Z4647,Z891,Z891⟩,⟨(R u65 Z1694 65),(R Z5360 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u51 Z2518 51) 57),Z6753,(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3876,Z7539,(R u7 Z315 7)⟩,⟨Z1049,(R Z4967 u100 100),Z1049,Z1049⟩,⟨Z1902,Z5495,Z1902,Z1902⟩,⟨Z2795,Z6877,Z2795,Z2795⟩⟩,⟨⟨(R u76 Z470 76),Z4195,Z7769,(R u76 Z470 76)⟩,⟨(R u32 Z1191 32),Z5091,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2053,(R Z5704 u100 100),Z2053,Z2053⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7002,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z689,Z4379,Z689,Z689⟩,⟨(R Z1392 u92 92),Z5215,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,Z6097,Z2295,Z2295⟩,⟨Z3475,Z7195,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,Z7396,(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z4711,Z913,Z913⟩,⟨Z1732,Z5394,Z1732,Z1732⟩,⟨(R Z2586 u52 52),Z6786,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z332 71),Z4060,Z7585,(R u71 Z332 71)⟩,⟨Z1079,Z5008,Z1079,Z1079⟩,⟨(R Z1948 u46 46),Z5536,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2873 u115 115),Z6900,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u76 Z574 76),Z4256,Z7800,(R u76 Z574 76)⟩,⟨(R Z1233 u96 96),(R Z5127 u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5751,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7033,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4471 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u94 Z1475 94),(R Z5257 u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2347 u125 125),Z6415,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3530,Z7241,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3789,Z7439,(R Z190 u100 100)⟩,⟨(R Z969 u115 115),Z4917,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6813,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u71 Z364 71),Z4126,Z7624,(R u71 Z364 71)⟩,⟨Z1108,Z5041,Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z5573,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2911 116),Z6928,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z602,Z4292,Z7843,Z602⟩,⟨(R u121 Z1280 121),Z5153,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),Z5820,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3359,Z7073,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z785 76),(R Z4498 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1553,Z5295,Z1553,Z1553⟩,⟨Z2435,Z6585,Z2435,Z2435⟩,⟨Z3591,Z7279,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,Z7293,(R u1 Z6 1)⟩,⟨Z799,(R Z4504 u100 100),Z799,Z799⟩,⟨(R u32 Z1560 32),Z5309,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2449 u107 107),Z6611,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,Z7456,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z975 28),(R Z4925 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z5447 u100 100),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2732,Z6824,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z369 71),Z4132,Z7642,(R u71 Z369 71)⟩,⟨(R u94 Z1119 94),Z5053,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1996 7),Z5585,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2936 57),Z6934,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z621,Z4304,Z621,Z621⟩,⟨Z1296,Z5169,Z1296,Z1296⟩,⟨Z2177,Z5836,Z2177,Z2177⟩,⟨Z3378,Z7087,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7334,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z4566,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5333,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2487,Z6717,Z2487,Z2487⟩⟩,⟨⟨Z293,Z3837,Z7497,Z293⟩,⟨(R u116 Z1015 116),Z4951,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1871,Z5470,Z1871,Z1871⟩,⟨(R Z2771 u125 125),Z6858,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4168,Z7704,(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),(R Z5076 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,(R Z5683 u100 100),Z2036,Z2036⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6975,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z657,Z4347,Z657,Z657⟩,⟨Z1378,Z5200,Z1378,Z1378⟩,⟨(R (R u43 Z2213 43) u59 59),Z6029,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3446,Z7158,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,Z7366,(R u65 Z64 65)⟩,⟨Z901,Z4662,Z901,Z901⟩,⟨(R u65 Z1703 65),Z5370,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6761,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3881,Z7557,(R u71 Z320 71)⟩,⟨Z1060,(R Z4991 u100 100),Z1060,Z1060⟩,⟨Z1919,Z5507,Z1919,Z1919⟩,⟨(R u51 Z2832 51),Z6887,(R u51 Z2832 51),(R u51 Z2832 51)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4208 u100 100),Z7778,(R u76 Z481 76)⟩,⟨(R u32 Z1199 32),Z5098,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2064,Z5714,Z2064,Z2064⟩,⟨Z3231,Z7008,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z707 7),Z4399,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5223 u100 100),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R Z2319 u46 46),Z6199,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3498,Z7204,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,Z7412,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z926 51),Z4727,(R u51 Z926 51),(R u51 Z926 51)⟩,⟨Z1746,Z5402,Z1746,Z1746⟩,⟨(R u51 Z2625 51),Z6798,(R u51 Z2625 51),(R u51 Z2625 51)⟩⟩,⟨⟨(R u7 Z337 7),Z4079,Z7601,(R u7 Z337 7)⟩,⟨Z1089,Z5015,Z1089,Z1089⟩,⟨Z1957,Z5545,Z1957,Z1957⟩,⟨Z2878,Z6916,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z583 76),(R Z4267 u100 100),Z7814,(R u76 Z583 76)⟩,⟨(R u57 Z1248 57),(R Z5134 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z5768,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,Z7055,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z745 71),(R Z4476 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1485,Z5267,Z1485,Z1485⟩,⟨(R u43 Z2407 43),Z6463,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3550,Z7260,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7298,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4512 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1591,Z5316,Z1591,Z1591⟩,⟨(R Z2453 u107 107),Z6635,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,Z7461,(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,Z4933,Z982,Z982⟩,⟨Z1822,(R Z5453 u100 100),Z1822,Z1822⟩,⟨Z2741,Z6833,Z2741,Z2741⟩⟩,⟨⟨(R u1 Z389 1),(R Z4142 u100 100),Z7659,(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z5059,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z5657 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2944 57),Z6939,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z635,Z4315,Z635,Z635⟩,⟨(R u94 Z1320 94),Z5175,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5847,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3386,Z7098,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7339,Z35⟩,⟨Z873,Z4578,Z873,Z873⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5339,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6726,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z297,Z3854,Z7517,Z297⟩,⟨Z1028,Z4956,Z1028,Z1028⟩,⟨Z1894,Z5484,Z1894,Z1894⟩,⟨(R u62 Z2781 62),Z6863,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z447,Z4178,Z7713,Z447⟩,⟨(R u71 Z1172 71),Z5081,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,(R Z5689 u100 100),Z2044,Z2044⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6984,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4366,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1385,Z5205,Z1385,Z1385⟩,⟨(R u43 Z2244 43),Z6047,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3454,Z7179,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7378,(R u65 Z68 65)⟩,⟨Z905,Z4671,Z905,Z905⟩,⟨Z1715,Z5376,Z1715,Z1715⟩,⟨Z2560,Z6774,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z325 71),Z3885,Z7573,(R u71 Z325 71)⟩,⟨Z1070,(R Z4996 u100 100),Z1070,Z1070⟩,⟨Z1923,(R Z5525 u100 100),Z1923,Z1923⟩,⟨Z2854,Z6892,Z2854,Z2854⟩⟩,⟨⟨Z493,Z4227,Z7788,Z493⟩,⟨Z1212,Z5104,Z1212,Z1212⟩,⟨Z2076,Z5735,Z2076,Z2076⟩,⟨(R Z3235 u64 64),Z7017,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4410,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,(R Z5247 u100 100),Z1461,Z1461⟩,⟨Z2334,Z6307,Z2334,Z2334⟩,⟨Z3505,Z7220,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z164,Z3778,Z7418,Z164⟩,⟨Z945,Z4907,Z945,Z945⟩,⟨Z1758,Z5412,Z1758,Z1758⟩,⟨(R (R (R u51 Z2634 51) u52 52) u59 59),Z6803,(R (R (R u51 Z2634 51) u52 52) u59 59),(R (R (R u51 Z2634 51) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z341 7),Z4099,Z7607,(R u7 Z341 7)⟩,⟨(R Z1100 u30 30),Z5029,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5560,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2894,Z6920,Z2894,Z2894⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4275,Z7823,(R (R u76 Z593 76) u92 92)⟩,⟨(R u121 Z1268 121),Z5141,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z5775,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,Z7061,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),(R Z4486 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5273,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u43 Z2414 43),Z6513,(R u43 Z2414 43),(R u43 Z2414 43)⟩,⟨Z3569,Z7265,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,Z7302,(R u65 Z22 65)⟩,⟨(R u1 Z827 1),Z4540,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1597,Z5321,Z1597,Z1597⟩,⟨Z2463,Z6675,Z2463,Z2463⟩⟩,⟨⟨Z269,Z3827,Z7479,Z269⟩,⟨Z999,(R Z4940 u100 100),Z999,Z999⟩,⟨Z1829,Z5458,Z1829,Z1829⟩,⟨Z2757,Z6838,Z2757,Z2757⟩⟩,⟨⟨Z410,Z4151,Z7672,Z410⟩,⟨(R u7 Z1143 7),Z5065,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5664 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u59 59),Z6952,(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩⟩,⟨⟨Z646,Z4328,Z646,Z646⟩,⟨Z1341,Z5182,Z1341,Z1341⟩,⟨(R u43 Z2198 43),Z5859,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3415,Z7123,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7345,(R u1 Z39 1)⟩,⟨Z882,Z4626,Z882,Z882⟩,⟨(R u1 Z1672 1),(R Z5356 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6749,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z306 7),Z3873,Z7535,(R u7 Z306 7)⟩,⟨Z1044,Z4962,Z1044,Z1044⟩,⟨Z1898,Z5490,Z1898,Z1898⟩,⟨(R u62 Z2789 62),Z6868,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z460,Z4187,Z7727,Z460⟩,⟨Z1182,Z5087,Z1182,Z1182⟩,⟨Z2049,(R Z5695 u100 100),Z2049,Z2049⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6989,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u94 Z681 94),(R Z4374 u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1389 u92 92),Z5211,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u76 Z2281 76),Z6075,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3467,Z7191,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z87,Z3741,Z7389,Z87⟩,⟨Z910,Z4690,Z910,Z910⟩,⟨Z1726,Z5390,Z1726,Z1726⟩,⟨(R Z2582 u52 52),Z6782,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z4051,Z7582,(R u71 Z329 71)⟩,⟨Z1075,Z5002,Z1075,Z1075⟩,⟨Z1931,(R Z5531 u100 100),Z1931,Z1931⟩,⟨Z2865,Z6896,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z525 76),Z4251,Z7795,(R u76 Z525 76)⟩,⟨(R Z1230 u96 96),Z5111,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2081 u100 100),Z5742,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3257,Z7028,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z723 7),Z4419,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1471 u30 30),(R Z5252 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6375,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3524,Z7229,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z179,Z3784,Z7435,Z179⟩,⟨(R Z966 u115 115),Z4913,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R Z1762 u100 100),Z5421,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u124 (R u116 Z2703 116) 124),Z6810,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R u71 Z361 71),Z4119,Z7615,(R u71 Z361 71)⟩,⟨(R u94 Z1104 94),Z5036,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1981 7),Z5566,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6925,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4286,Z7829,(R (R u76 Z597 76) u92 92)⟩,⟨(R u121 Z1276 121),Z5149,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z5785,Z2136,Z2136⟩,⟨Z3353,Z7069,Z3353,Z3353⟩⟩,⟨⟨(R u32 Z772 32),(R Z4490 u100 100),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5288,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2429,Z6569,Z2429,Z2429⟩,⟨Z3585,Z7274,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,Z7323,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4561,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1602 u96 96),(R Z5328 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6705,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z288,Z3831,Z7490,Z288⟩,⟨(R u116 Z1006 116),Z4945,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z1839 u52 52),Z5465,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6852,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4163,Z7699,(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),Z5070,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2024,(R Z5669 u100 100),Z2024,Z2024⟩,⟨(R u121 Z2961 121),Z6962,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z651,Z4342,Z651,Z651⟩,⟨(R u28 Z1347 28),Z5193,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u43 Z2207 43),Z5987,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3427,Z7145,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,Z7350,(R u1 Z44 1)⟩,⟨Z892,Z4650,Z892,Z892⟩,⟨(R u65 Z1695 65),(R Z5362 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 (R u51 Z2521 51) 57),Z6755,(R u57 (R u51 Z2521 51) 57),(R u57 (R u51 Z2521 51) 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3877,Z7541,(R u7 Z316 7)⟩,⟨Z1050,Z4969,Z1050,Z1050⟩,⟨Z1903,Z5496,Z1903,Z1903⟩,⟨Z2825,Z6878,Z2825,Z2825⟩⟩,⟨⟨Z476,Z4199,Z7771,Z476⟩,⟨(R u32 Z1193 32),Z5092,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2054,(R Z5706 u100 100),Z2054,Z2054⟩,⟨(R u62 Z3181 62),Z7003,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u94 Z690 94),Z4383,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1393,Z5216,Z1393,Z1393⟩,⟨Z2310,Z6099,Z2310,Z2310⟩,⟨Z3488,Z7197,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,Z7398,(R u7 (R u1 Z101 1) 7)⟩,⟨Z914,Z4712,Z914,Z914⟩,⟨Z1734,Z5396,Z1734,Z1734⟩,⟨(R u116 Z2589 116),Z6788,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4063,Z7587,(R u71 Z333 71)⟩,⟨Z1080,Z5009,Z1080,Z1080⟩,⟨(R Z1949 u46 46),Z5539,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2874 u115 115),Z6902,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u76 Z576 76),Z4258,Z7802,(R u76 Z576 76)⟩,⟨(R Z1234 u96 96),(R Z5128 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2089 57),Z5761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7035,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4472 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1476 94),Z5258,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2401,Z6429,Z2401,Z2401⟩,⟨Z3531,Z7243,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z194,Z3791,Z7440,Z194⟩,⟨Z970,Z4918,Z970,Z970⟩,⟨(R u51 (R u43 Z1773 43) 51),Z5428,(R u51 (R u43 Z1773 43) 51),(R u51 (R u43 Z1773 43) 51)⟩,⟨(R u116 (R (R Z2715 u100 100) u115 115) 116),Z6814,(R u116 (R (R Z2715 u100 100) u115 115) 116),(R u116 (R (R Z2715 u100 100) u115 115) 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4127,Z7626,(R u71 Z365 71)⟩,⟨(R u94 Z1110 94),Z5043,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1990 7),Z5574,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2914,Z6929,Z2914,Z2914⟩⟩,⟨⟨Z609,Z4298,Z7845,Z609⟩,⟨Z1282,Z5154,Z1282,Z1282⟩,⟨(R Z2161 u46 46),Z5824,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3372,Z7074,Z3372,Z3372⟩⟩,⟨⟨Z788,(R Z4500 u100 100),Z788,Z788⟩,⟨(R u32 Z1554 32),Z5299,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2437,Z6589,Z2437,Z2437⟩,⟨Z3593,Z7284,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7294,(R u1 Z12 1)⟩,⟨(R u76 Z802 76),(R Z4509 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1566,Z5311,Z1566,Z1566⟩,⟨(R Z2450 u107 107),Z6627,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3808,Z7457,(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,Z4926,Z976,Z976⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5448 u100 100),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2735,Z6830,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z370 71),Z4134,Z7652,(R u71 Z370 71)⟩,⟨(R Z1125 u118 118),Z5055,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),(R Z5653 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2937 57),Z6935,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z625,Z4310,Z625,Z625⟩,⟨(R u28 Z1302 28),Z5171,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5839,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3382,Z7088,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7336,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z4568,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5334,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2489,Z6719,Z2489,Z2489⟩⟩,⟨⟨Z294,Z3839,Z7498,Z294⟩,⟨(R Z1017 u92 92),Z4952,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1879,Z5472,Z1879,Z1879⟩,⟨(R u62 Z2774 62),Z6859,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4175,Z7705,(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),Z5077,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,(R Z5684 u100 100),Z2038,Z2038⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6976,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z663,Z4348,Z663,Z663⟩,⟨Z1379,Z5201,Z1379,Z1379⟩,⟨(R (R u43 Z2214 43) u59 59),Z6031,(R (R u43 Z2214 43) u59 59),(R (R u43 Z2214 43) u59 59)⟩,⟨Z3447,Z7166,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,Z7367,(R u65 Z65 65)⟩,⟨Z902,Z4663,Z902,Z902⟩,⟨(R u65 Z1704 65),Z5372,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6764,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3882,Z7563,(R u71 Z321 71)⟩,⟨Z1062,(R Z4992 u100 100),Z1062,Z1062⟩,⟨Z1920,(R Z5521 u100 100),Z1920,Z1920⟩,⟨(R u51 Z2836 51),Z6888,(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨(R u76 Z482 76),Z4211,Z7779,(R u76 Z482 76)⟩,⟨(R u32 Z1200 32),Z5099,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2070,Z5716,Z2070,Z2070⟩,⟨(R (R Z3232 u59 59) u64 64),Z7009,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4400,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z5225,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨(R Z2320 u46 46),Z6263,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3500,Z7206,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3764,Z7414,Z141⟩,⟨(R u51 Z935 51),Z4904,(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1755,Z5404,Z1755,Z1755⟩,⟨(R u51 Z2626 51),Z6799,(R u51 Z2626 51),(R u51 Z2626 51)⟩⟩,⟨⟨(R u7 Z338 7),Z4083,Z7602,(R u7 Z338 7)⟩,⟨Z1095,Z5017,Z1095,Z1095⟩,⟨Z1963,Z5547,Z1963,Z1963⟩,⟨Z2881,Z6917,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z585 76),Z4270,Z7819,(R u76 Z585 76)⟩,⟨(R u57 Z1253 57),(R Z5135 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2102 57),Z5770,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,Z7056,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),(R Z4482 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1487,Z5269,Z1487,Z1487⟩,⟨(R u43 Z2408 43),Z6503,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3564,Z7261,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7299,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4514,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1592,Z5317,Z1592,Z1592⟩,⟨Z2454,Z6637,Z2454,Z2454⟩⟩,⟨⟨Z247,Z3823,Z7463,Z247⟩,⟨(R u28 Z984 28),Z4934,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1823,Z5454,Z1823,Z1823⟩,⟨Z2743,Z6834,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z392 1),(R Z4144 u100 100),Z7662,(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R Z5061 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z5659 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z6941,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z638,Z4316,Z638,Z638⟩,⟨Z1322,Z5177,Z1322,Z1322⟩,⟨(R u43 Z2190 43),Z5849,(R u43 Z2190 43),(R u43 Z2190 43)⟩,⟨Z3388,Z7107,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z7340,(R u1 Z36 1)⟩,⟨Z875,Z4580,Z875,Z875⟩,⟨Z1659,(R Z5352 u100 100),Z1659,Z1659⟩,⟨(R (R Z2504 u110 110) u128 128),Z6727,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z298,Z3861,Z7518,Z298⟩,⟨Z1032,Z4958,Z1032,Z1032⟩,⟨Z1895,Z5485,Z1895,Z1895⟩,⟨(R u62 Z2783 62),Z6864,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z450,Z4179,Z7714,Z450⟩,⟨(R u71 Z1174 71),Z5082,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2046,(R Z5690 u100 100),Z2046,Z2046⟩,⟨(R u121 Z3057 121),Z6985,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4367,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1386,Z5207,Z1386,Z1386⟩,⟨(R u43 Z2247 43),Z6059,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3455,Z7184,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,Z7379,(R u65 Z69 65)⟩,⟨Z906,Z4682,Z906,Z906⟩,⟨Z1720,Z5378,Z1720,Z1720⟩,⟨Z2566,Z6776,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z326 71),Z3886,Z7579,(R u71 Z326 71)⟩,⟨Z1072,(R Z4998 u100 100),Z1072,Z1072⟩,⟨Z1924,(R Z5526 u100 100),Z1924,Z1924⟩,⟨Z2855,Z6893,Z2855,Z2855⟩⟩,⟨⟨(R u43 Z512 43),Z4240,Z7790,(R u43 Z512 43)⟩,⟨Z1224,Z5105,Z1224,Z1224⟩,⟨(R Z2077 u100 100),Z5737,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3254,Z7018,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z719 7),Z4411,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1464,(R Z5248 u100 100),Z1464,Z1464⟩,⟨Z2336,Z6319,Z2336,Z2336⟩,⟨Z3517,Z7222,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3780,Z7420,(R Z165 u12 12)⟩,⟨Z948,(R Z4909 u100 100),Z948,Z948⟩,⟨(R Z1759 u100 100),Z5414,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R u51 Z2635 51) u52 52) u59 59),Z6806,(R (R (R u51 Z2635 51) u52 52) u59 59),(R (R (R u51 Z2635 51) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z342 7),Z4100,Z7608,(R u7 Z342 7)⟩,⟨(R Z1101 u30 30),Z5030,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5562,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6921,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4276,Z7824,(R u76 Z594 76)⟩,⟨(R u121 Z1270 121),Z5142,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z5776,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,Z7063,Z3335,Z3335⟩⟩,⟨⟨Z758,(R Z4487 u100 100),Z758,Z758⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5274,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u43 Z2418 43),Z6515,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3570,Z7267,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,Z7303,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4551,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1598,Z5323,Z1598,Z1598⟩,⟨Z2472,Z6677,Z2472,Z2472⟩⟩,⟨⟨Z270,Z3828,Z7480,Z270⟩,⟨(R u116 Z1000 116),Z4941,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1831,Z5460,Z1831,Z1831⟩,⟨Z2758,Z6848,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z415 65),Z4152,Z7681,(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),Z5066,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z5665 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z6955,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z647,Z4330,Z647,Z647⟩,⟨(R u28 Z1343 28),Z5187,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u43 Z2200 43),Z5861,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3417,Z7124,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z7346,(R u1 Z40 1)⟩,⟨Z885,Z4628,Z885,Z885⟩,⟨(R u65 Z1689 65),(R Z5357 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u51 Z2509 51) 57),Z6750,(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3874,Z7536,(R u7 Z308 7)⟩,⟨Z1046,Z4963,Z1046,Z1046⟩,⟨Z1899,Z5491,Z1899,Z1899⟩,⟨(R u62 Z2790 62),Z6874,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z461 u12 12),Z4188,Z7729,(R Z461 u12 12)⟩,⟨(R u32 Z1184 32),Z5088,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2050,(R Z5697 u100 100),Z2050,Z2050⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6991,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u94 Z684 94),(R Z4375 u100 100),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1390 u92 92),Z5212,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6083,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3469,Z7193,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,Z7392,(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z4691,Z911,Z911⟩,⟨Z1728,Z5391,Z1728,Z1728⟩,⟨(R Z2584 u52 52),Z6784,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z4052,Z7583,(R u71 Z330 71)⟩,⟨Z1076,Z5005,Z1076,Z1076⟩,⟨Z1937,Z5532,Z1937,Z1937⟩,⟨Z2866,Z6897,Z2866,Z2866⟩⟩,⟨⟨(R Z545 u107 107),Z4254,Z7798,(R Z545 u107 107)⟩,⟨Z1231,Z5112,Z1231,Z1231⟩,⟨(R Z2082 u100 100),Z5747,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7030,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4469 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1472 u30 30),(R Z5254 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6383,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3527,Z7239,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3786,Z7436,(R u76 Z181 76)⟩,⟨(R Z967 u115 115),Z4914,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1763,Z5423,Z1763,Z1763⟩,⟨(R u116 Z2705 116),Z6811,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4123,Z7617,(R u71 Z362 71)⟩,⟨Z1105,Z5038,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5569,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6926,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4290,Z7831,(R (R u76 Z598 76) u92 92)⟩,⟨(R u121 Z1277 121),Z5150,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z5787,Z2145,Z2145⟩,⟨Z3355,Z7070,Z3355,Z3355⟩⟩,⟨⟨(R u32 Z774 32),(R Z4491 u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5292,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2430,Z6575,Z2430,Z2430⟩,⟨Z3586,Z7275,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,Z7327,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4562,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1603 u96 96),Z5329,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2479 u64 64),Z6713,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z289,Z3832,Z7492,Z289⟩,⟨Z1008,Z4946,Z1008,Z1008⟩,⟨(R Z1842 u52 52),Z5466,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6853,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4164,Z7700,(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),Z5072,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5671 u100 100),Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6967,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,Z4343,Z652,Z652⟩,⟨(R u28 Z1349 28),(R Z5196 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R u43 Z2210 43) u59 59),Z5993,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3428,Z7147,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,Z7362,(R u1 Z45 1)⟩,⟨Z894,Z4651,Z894,Z894⟩,⟨(R u65 Z1698 65),Z5363,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u51 Z2522 51) 57),Z6756,(R u57 (R u51 Z2522 51) 57),(R u57 (R u51 Z2522 51) 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3878,Z7547,(R u7 Z317 7)⟩,⟨Z1053,Z4973,Z1053,Z1053⟩,⟨Z1905,Z5498,Z1905,Z1905⟩,⟨(R u51 Z2826 51),Z6884,(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4205 u100 100),Z7772,(R u76 Z478 76)⟩,⟨Z1195,Z5094,Z1195,Z1195⟩,⟨Z2055,Z5710,Z2055,Z2055⟩,⟨(R u62 Z3188 62),Z7004,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u94 Z692 94),Z4384,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5218,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2313,Z6139,Z2313,Z2313⟩,⟨Z3489,Z7199,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,Z7400,(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z4719,Z915,Z915⟩,⟨Z1735,Z5397,Z1735,Z1735⟩,⟨(R u116 Z2590 116),Z6793,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z334,Z4067,Z7597,Z334⟩,⟨Z1082,Z5011,Z1082,Z1082⟩,⟨(R Z1950 u46 46),Z5541,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2875,Z6908,Z2875,Z2875⟩⟩,⟨⟨(R u76 Z577 76),Z4259,Z7808,(R u76 Z577 76)⟩,⟨Z1235,(R Z5130 u100 100),Z1235,Z1235⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5762,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R Z3263 u125 125),Z7039,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4473 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1478 94),Z5262,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u43 Z2402 43),Z6431,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3533,Z7244,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,Z7441,(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,Z4920,Z971,Z971⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5443 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2719,Z6815,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z366 71),Z4128,Z7627,(R u71 Z366 71)⟩,⟨(R u94 Z1113 94),Z5044,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1992 7),Z5576,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2923 116),Z6931,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z615,Z4300,Z7847,Z615⟩,⟨Z1288,Z5156,Z1288,Z1288⟩,⟨(R Z2162 u46 46),Z5825,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3373,Z7075,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z791 76),(R Z4501 u100 100),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u32 Z1555 32),Z5300,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2441,Z6597,Z2441,Z2441⟩,⟨Z3594,Z7286,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42509 ok42509)
