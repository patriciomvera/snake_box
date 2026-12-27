import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s24798 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008922873824018516) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 9150593984532266614870) (lf 12013838499) (lf 12013838499)) (lf 6375989323) (lf 2007221)) (node (node (lf 684626317392527492) (lf 8855401009271242670104) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154468903) (lf 1103473178237517846) (lf 3154468903) (lf 3154468903)) (lf 48934106488855) (lf 3227927)) (node (node (lf 1812127763) (lf 136351656640566) (lf 1812127763) (lf 1812127763)) (node (lf 8120623157) (lf 1103496271203270726) (lf 8120623157) (lf 8120623157)) (lf 1810645) (lf 3490135)) (node (node (lf 10268893333) (lf 819754095073476660) (lf 10268893333) (lf 10268893333)) (node (lf 12027736550504384708614) (lf 7674701301061115166742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 131407411765419) (lf 810733703893778460))) (node (node (node (lf 1138823) (lf 123154362843232) (lf 1138823) (lf 1138823)) (node (lf 810742502000967812) (lf 1080992560946430052) (lf 810742502000967812) (lf 810742502000967812)) (lf 62128917192781) (lf 8121032793)) (node (node (lf 112711552835717) (lf 9150359765465805717532) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 1103486373316771876) (lf 1450033) (lf 1450033)) (lf 122609976533143) (lf 3260711)) (node (node (lf 83417800140907063963435012) (lf 123159664394326) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104466155454618) (lf 5460866824533992112136) (lf 104466155454618) (lf 104466155454618)) (lf 123710025162959) (lf 3178857)) (node (node (lf 6862900449933387776138) (lf 1080962874132430900) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15637995657) (lf 8560262118987189125158) (lf 15637995657) (lf 15637995657)) (lf 62129856929895) (lf 12214919222))) (node (node (node (lf 2483134469) (lf 85772107743256) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1103496267042521096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15101206673) (lf 17249018097)) (node (node (lf 1433745) (lf 9150638988642703196188) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 1103500667102363686) (lf 12282405043) (lf 12282405043)) (lf 66526963769429) (lf 3178809)) (node (node (lf 7822230218758660702340) (lf 131957099724906) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2105535) (lf 5682263784414951669772) (lf 2105535) (lf 2105535)) (lf 7181492323) (lf 3408249)) (node (node (lf 6375596059) (lf 1053942375477182518) (lf 6375596059) (lf 6375596059)) (lf 1044953874766004360) (lf 62129856913457) (lf 1138790))) (node (node (node (lf 1105927) (lf 7527046284777389129752) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1103500665357533196) (lf 24741897609229) (lf 24741897609229)) (lf 48933972254741) (lf 3260681)) (node (node (lf 3288473609) (lf 117659824472116) (lf 3288473609) (lf 3288473609)) (node (lf 3691405351) (lf 1103492971191943216) (lf 3691405351) (lf 3691405351)) (lf 16711885013) (lf 3260743)) (node (node (lf 118209782210711) (lf 8855355984270085161004) (lf 118209782210711) (lf 118209782210711)) (node (lf 55531042086981) (lf 7969849200743446724620) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755045) (lf 702645114081869848)) (node (node (lf 1843359) (lf 9150666036628746534988) (lf 1843359) (lf 1843359)) (lf 44535388872717) (lf 811091) (lf 1116991672963498036)))) (node (node (node (node (lf 155659) (lf 1053958868151468043) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1117010363385938006) (lf 15235080355) (lf 15235080355)) (lf 7449862223) (lf 8121147479)) (node (node (lf 614411) (lf 9150638986443679940632) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1103490770423824406) (lf 7449468967) (lf 7449468967)) (lf 103367511432038939215151126) (lf 3195163)) (node (node (lf 14161191059) (lf 116561923440716) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1103512763877933126) (lf 1531963) (lf 1531963)) (lf 15101305037) (lf 3277151)) (node (node (lf 10268876937) (lf 9150503893848021368884) (lf 10268876937) (lf 10268876937)) (node (lf 14430036163) (lf 8781505945485701529622) (lf 14430036163) (lf 14430036163)) (lf 129207784521898) (lf 954848892238331932))) (node (node (node (lf 1204363) (lf 1117015862219309152) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 9150666053121420951658) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027448525) (lf 1153058410315284712)) (node (node (lf 7527046280383705464964) (lf 7896026204447548293148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795126800) (lf 1103496268921569316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8191327264458147414166) (lf 3195179)) (node (node (lf 117110136283283) (lf 131955757547606) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 7969660047360073564168) (lf 1564735) (lf 1564735)) (lf 1843297) (lf 3457387)) (node (node (lf 1279038238836817932) (lf 9150666023434607001652) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15638143173) (lf 8781541996272953114686) (lf 15638143173) (lf 15638143173)) (lf 7449960551) (lf 13691347020))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 1103512759717183496) (lf 102815948431523) (lf 102815948431523)) (lf 1728595) (lf 2105585)) (node (node (lf 1695883) (lf 112161729380396) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 1103478677137915946) (lf 12550856883) (lf 12550856883)) (lf 12691792317210438565912) (lf 3391803)) (node (node (lf 30238650343447) (lf 7896017206044386557996) (lf 30238650343447) (lf 30238650343447)) (node (lf 4765294659) (lf 6493920523659648335884) (lf 4765294659) (lf 4765294659)) (lf 6778806341) (lf 3187075)) (node (node (lf 1302683) (lf 1008908577824047162) (lf 1302683) (lf 1302683)) (lf 13893214411) (lf 62129454063665) (lf 16644104312))) (node (node (node (lf 581639) (lf 7896017195049270280216) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 1103472078591655956) (lf 95119232770189) (lf 95119232770189)) (lf 121510330785941) (lf 3195149)) (node (node (lf 1187981) (lf 128654940913716) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 1103509463866605616) (lf 34638307581975) (lf 34638307581975)) (lf 16711884953) (lf 3195211)) (node (node (lf 7896026205551489900678) (lf 963864884968865836) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13758931139) (lf 7969669061156398088212) (lf 13758931139) (lf 13758931139)) (lf 1621361843598311524) (lf 819738704125280280)) (node (node (lf 1843357) (lf 9150548947436481200212) (lf 1843357) (lf 1843357)) (lf 114912724033677) (lf 2007267) (lf 100064618643510)))) (node (node (node (node (lf 548883) (lf 1008923973335646294) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1053965465221365856) (lf 55528894341157) (lf 55528894341157)) (lf 16040730831) (lf 974903)) (node (node (lf 1663115) (lf 100066027552796) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1103503964563554326) (lf 12819243183) (lf 12819243183)) (lf 122610110881991) (lf 3391773)) (node (node (lf 12013756563) (lf 136353133035596) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629402) (lf 1103500669920936016) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 14832738461) (lf 3408225)) (node (node (lf 1269787) (lf 9150539922645040398388) (lf 1269787) (lf 1269787)) (node (lf 14564253893) (lf 7969849208440028119066) (lf 14564253893) (lf 14564253893)) (lf 876589) (lf 1116978478555529244))) (node (node (node (lf 1597587) (lf 131950455947364) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 1103472077786349576) (lf 819750800901554310) (lf 819750800901554310)) (lf 132506252353743) (lf 2105589)) (node (node (lf 647185) (lf 9150548916650155622428) (lf 647185) (lf 647185)) (node (lf 16174686383) (lf 1103512761596231716) (lf 16174686383) (lf 16174686383)) (lf 9076798001593970114710) (lf 3211569)) (node (node (lf 117108257235077) (lf 131956428636256) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325111) (lf 7969669054559328321544) (lf 12819325111) (lf 12819325111)) (lf 1585320401457315920) (lf 3342703)) (node (node (lf 86322065875085) (lf 7896161326730020814902) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564335753) (lf 8781650087062056714310) (lf 14564335753) (lf 14564335753)) (lf 131957436268750) (lf 14362001419))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 1103473177566429196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14295916739) (lf 3195139)) (node (node (lf 1433759) (lf 11543543852) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 1103492970789290026) (lf 12550824083) (lf 12550824083)) (lf 119311441764505) (lf 3309887)) (node (node (lf 84023517438318590189256710) (lf 819749696892747820) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13624713411) (lf 7453151215494289850380) (lf 13624713411) (lf 13624713411)) (lf 61029942616135) (lf 3383707)) (node (node (lf 10671579287) (lf 954875277900152908) (lf 10671579287) (lf 10671579287)) (lf 15772262603) (lf 132506789224625) (lf 954862086109429812))) (node (node (node (lf 1630343) (lf 8633895965198249279512) (lf 1630343) (lf 1630343)) (node (lf 96768634470540) (lf 1103489670777962516) (lf 96768634470540) (lf 96768634470540)) (lf 9003002018649834406084) (lf 3211535)) (node (node (lf 11879456905) (lf 112162400469046) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 1103492972131467326) (lf 135801968320663) (lf 135801968320663)) (lf 14832722075) (lf 3211601)) (node (node (lf 1677910037) (lf 1053936877919043628) (lf 1677910037) (lf 1677910037)) (node (lf 13758931077) (lf 7969849205141493235732) (lf 13758931077) (lf 13758931077)) (lf 16644964585) (lf 954846693215076376)) (node (node (lf 1843345) (lf 9150593983432754987092) (lf 1843345) (lf 1843345)) (lf 990904631520952460) (lf 2023635) (lf 1116992772206690358)))) (node (node (node (node (lf 1138821) (lf 1080981565829988363) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 9150639026026098540640) (lf 810742502000967812) (lf 810742502000967812)) (lf 14966972615) (lf 16712130743)) (node (node (lf 81000834017446539126980612) (lf 10469802012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1103489671180615706) (lf 16040452267) (lf 16040452267)) (lf 122609976631495) (lf 3195173)) (node (node (lf 29139004497941) (lf 14227914836) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276699) (lf 1103509466550960216) (lf 105015911276699) (lf 105015911276699)) (lf 12913153249393488019486) (lf 3539297)) (node (node (lf 12550643867) (lf 8634085131775761973300) (lf 12550643867) (lf 12550643867)) (node (lf 15638077639) (lf 8560145025396877279270) (lf 15638077639) (lf 15638077639)) (lf 827469) (lf 12080021511))) (node (node (node (lf 872488965) (lf 1080992562489983082) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 1103486371437723656) (lf 819750800901554310) (lf 819750800901554310)) (lf 132506252353741) (lf 7449862207)) (node (node (lf 81605370723245044590002182) (lf 1080949679992897564) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686353) (lf 1103489671985922086) (lf 16174686353) (lf 16174686353)) (lf 48934106603545) (lf 3375413)) (node (node (lf 117110136283269) (lf 16107044964) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292319) (lf 8191246156226359771144) (lf 12819292319) (lf 12819292319)) (lf 15101321425) (lf 3473779)) (node (node (lf 990878240020267148) (lf 963870382527004726) (lf 990878240020267148) (lf 990878240020267148)) (lf 972891882010476680) (lf 131957436039342) (lf 819211))) (node (node (node (lf 11074183301) (lf 10201382936) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 1103489670241091596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1728707) (lf 3514795)) (node (node (lf 1187857) (lf 136350985551916) (lf 1187857) (lf 1187857)) (node (lf 134152566751380) (lf 1103512761998884906) (lf 134152566751380) (lf 134152566751380)) (lf 14564384921) (lf 3227973)) (node (node (lf 118207768879251) (lf 7822338316140471222316) (lf 118207768879251) (lf 118207768879251)) (node (lf 15235342531) (lf 8559955859918876213260) (lf 15235342531) (lf 15235342531)) (lf 108203214782563847118798918) (lf 3506559)) (node (node (lf 14966579351) (lf 1117004865827799116) (lf 14966579351) (lf 14966579351)) (lf 44535388921925) (lf 1085498367650955440) (lf 1053941277911760948))) (node (node (node (lf 1188959098322862084) (lf 8265096191712208519192) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719403) (lf 1103503964429336596) (lf 3288719403) (lf 3288719403)) (lf 9003002018649834291348) (lf 3326223)) (node (node (lf 14027202705) (lf 12214632502) (lf 14027202705) (lf 14027202705)) (node (lf 1107986125593821334) (lf 1103496271069052996) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 122060556288154) (lf 3391829)) (node (node (lf 1677893641) (lf 8855491092258906521644) (lf 1677893641) (lf 1677893641)) (node (lf 1630279) (lf 7010510428015306260502) (lf 1630279) (lf 1630279)) (lf 58830516477995) (lf 1008889885857349643)) (node (node (lf 2885984291) (lf 1117009263874310228) (lf 2885984291) (lf 2885984291)) (lf 5436465223) (lf 1728691) (lf 112159514984524))))) (node (node (node (node (node (lf 155653) (lf 1008922874092453972) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 117654590095446) (lf 15235063971) (lf 15235063971)) (lf 7449731147) (lf 2023543)) (node (node (lf 106507) (lf 9150548914451132366872) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 1103478675795738646) (lf 4228243499) (lf 4228243499)) (lf 52232641470535) (lf 3277079)) (node (node (lf 10134659219) (lf 12483067962) (lf 10134659219) (lf 10134659219)) (node (lf 8120623129) (lf 1103500669249847366) (lf 8120623129) (lf 8120623129)) (lf 1810637) (lf 3277145)) (node (node (lf 84122774184073) (lf 8855256909476329340980) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736550504854511622) (lf 7969849206241004863510) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 130857656139978) (lf 810733704162213916))) (node (node (node (lf 1204359) (lf 1053965467167572064) (lf 1204359) (lf 1204359)) (node (lf 98967590576260) (lf 1117021358502264932) (lf 98967590576260) (lf 98967590576260)) (lf 12396644407632502292496) (lf 1693419988264484952)) (node (node (lf 112711552966797) (lf 6715425576528734748700) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369121227842879504) (lf 1103489671851704356) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 135804653068439) (lf 3309863)) (node (node (lf 99516071190675) (lf 14362116182) (lf 99516071190675) (lf 99516071190675)) (node (lf 104466155389082) (lf 5534689829625983565832) (lf 104466155389082) (lf 104466155389082)) (lf 14967038159) (lf 3228009)) (node (node (lf 1286173) (lf 1116991671688265780) (lf 1286173) (lf 1286173)) (node (lf 14564335813) (lf 8560289140584953397286) (lf 14564335813) (lf 14564335813)) (lf 7584211051) (lf 12214951990))) (node (node (node (lf 4630618117) (lf 7895909108658213191704) (lf 4630618117) (lf 4630618117)) (node (lf 96218878664867) (lf 1103500665089097736) (lf 96218878664867) (lf 96218878664867)) (lf 16174948497) (lf 17249018081)) (node (node (lf 1695889) (lf 9150666010240467468316) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 1103503965637296166) (lf 12550840499) (lf 12550840499)) (lf 53332287332377) (lf 3227961)) (node (node (lf 7822230220957683957892) (lf 136355146301546) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2105521) (lf 6051198665889813790732) (lf 2105521) (lf 2105521)) (lf 15772442819) (lf 3424633)) (node (node (lf 4228112407) (lf 1080963973644058678) (lf 4228112407) (lf 4228112407)) (lf 1663051) (lf 62129856716849) (lf 15704612970))) (node (node (node (lf 73735) (lf 7895981166252251250712) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1103503963892465676) (lf 26941055082509) (lf 26941055082509)) (lf 1531272257522516036) (lf 3293449)) (node (node (lf 5435957257) (lf 123157382692916) (lf 5435957257) (lf 5435957257)) (node (lf 4228309031) (lf 1103496269726875696) (lf 4228309031) (lf 4228309031)) (lf 14564368537) (lf 3293511)) (node (node (lf 6715326495144419672198) (lf 9150503889449974857772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11953868503918561476612) (lf 6124994653782087483412) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 66528037642343) (lf 10201653272)) (node (node (lf 1286297) (lf 8265105231896812109908) (lf 1286297) (lf 1286297)) (lf 114912724082885) (lf 679987) (lf 918834388602028086)))) (node (node (node (node (lf 286731) (lf 1053958870366240852) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 8855491115348650704982) (lf 15235113123) (lf 15235113123)) (lf 14027448523) (lf 8121147447)) (node (node (lf 1155211) (lf 9150666008041444212760) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1103492969447112726) (lf 7449600047) (lf 7449600047)) (lf 103367511405016791359471638) (lf 3277083)) (node (node (lf 10403111059) (lf 123158993305676) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 1103500669518282826) (lf 34638576115755) (lf 34638576115755)) (lf 15101304989) (lf 3318163)) (node (node (lf 14563877013) (lf 7896161325630509187124) (lf 14563877013) (lf 14563877013)) (node (lf 14430101703) (lf 8191291199919214952470) (lf 14430101703) (lf 14430101703)) (lf 925803) (lf 963856091224653852))) (node (node (node (lf 1335435) (lf 128651921014884) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 1103458883646619656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 132505178595533) (lf 1153058410315284696)) (node (node (lf 7527046286980976582794) (lf 9150539909450900865052) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369155862660497424) (lf 1103500666968145956) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 9076798002144061571222) (lf 3244331)) (node (node (lf 99516339658901) (lf 136353804124246) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228341815) (lf 6124994647185017716744) (lf 4228341815) (lf 4228341815)) (lf 53332690018385) (lf 3162479)) (node (node (lf 156132597465100) (lf 918834386253217846) (lf 156132597465100) (lf 156132597465100)) (node (lf 14564237449) (lf 8781695118660283990078) (lf 14564237449) (lf 14564237449)) (lf 110620845065368920025317422) (lf 14228185172))) (node (node (node (lf 9463472261) (lf 100065759117336) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 1103463281961631756) (lf 129205167038635) (lf 129205167038635)) (lf 5839167571) (lf 2105569)) (node (node (lf 1302663) (lf 116559775957036) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 1103486373719425066) (lf 12282388643) (lf 12282388643)) (lf 12691900407449987498008) (lf 3440955)) (node (node (lf 47832447000599) (lf 8264952087519248678956) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 7010429357724455305228) (lf 5033730115) (lf 5033730115)) (lf 57731139018789) (lf 3219847)) (node (node (lf 1302679) (lf 8634085135074296856634) (lf 1302679) (lf 1302679)) (lf 129206509478091) (lf 141303419363561) (lf 16643981323))) (node (node (node (lf 1122439) (lf 810731502521712664) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1103473178103300116) (lf 97318390243469) (lf 97318390243469)) (lf 117112149942421) (lf 3244301)) (node (node (lf 11879456909) (lf 131953475846196) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 1103512762401538096) (lf 100617327796375) (lf 100617327796375)) (lf 9150593986187843240088) (lf 3244363)) (node (node (lf 7896026205551422750854) (lf 1008900881242652716) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14295802051) (lf 8191029990041315360788) (lf 14295802051) (lf 14295802051)) (lf 1621361844068098150) (lf 837753102634795032)) (node (node (lf 1253521) (lf 1008922871475208276) (lf 1253521) (lf 1253521)) (lf 990906280989769924) (lf 2007251) (lf 100064618659894)))) (node (node (node (node (lf 548899) (lf 1008923973604081750) (lf 548899) (lf 548899)) (node (lf 10773348927598900822020) (lf 1080987063388242016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 13893198023) (lf 7986798679)) (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1103509462121775126) (lf 16040468655) (lf 16040468655)) (lf 122610110881943) (lf 3440925)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 1103503968455868496) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1826911) (lf 3440993)) (node (node (lf 10404224882845061103626) (lf 8265105214304626065460) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15637995717) (lf 7305766428382346068006) (lf 15637995717) (lf 15637995717)) (lf 925797) (lf 1116978478823964700))) (node (node (node (lf 1597603) (lf 131948912345099) (lf 1597603) (lf 1597603)) (node (lf 95668720124038) (lf 1103473177297993736) (lf 95668720124038) (lf 95668720124038)) (lf 15101206733) (lf 2105565)) (node (node (lf 385055) (lf 1008892085149630492) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 1103475378334548006) (lf 11879686289) (lf 11879686289)) (lf 1777753) (lf 3244337)) (node (node (lf 117110136316053) (lf 136354475212896) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325103) (lf 8191029983444245594120) (lf 12819325103) (lf 12819325103)) (lf 193520556769360) (lf 3482023)) (node (node (lf 10537312397) (lf 954863183272247350) (lf 10537312397) (lf 10537312397)) (node (lf 15638077577) (lf 8781650092559614853200) (lf 15638077577) (lf 15638077577)) (lf 131957436268718) (lf 15033491552))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1103475376589717516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14295916691) (lf 3252619)) (node (node (lf 1695903) (lf 11543560236) (lf 1695903) (lf 1695903)) (node (lf 3557072917) (lf 1103500667370799146) (lf 3557072917) (lf 3557072917)) (lf 15101272279) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 8633895976193365557292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14161584323) (lf 7674512144379207122956) (lf 14161584323) (lf 14161584323)) (lf 61029942616103) (lf 3408255)) (node (node (lf 12819095707) (lf 112157031956556) (lf 12819095707) (lf 12819095707)) (lf 15772246211) (lf 141303419117745) (lf 954862086377865268))) (node (node (node (lf 1122313) (lf 918817893578801176) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 1103490770289606676) (lf 95119165653132) (lf 95119165653132)) (lf 9003002018649834406036) (lf 3244303)) (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (node (lf 855784546461073558) (lf 1103500668712976446) (lf 855784546461073558) (lf 855784546461073558)) (lf 14966939803) (lf 3244369)) (node (node (lf 1677910025) (lf 1080958476085919788) (lf 1677910025) (lf 1677910025)) (node (lf 14295801989) (lf 8191246162823429537812) (lf 14295801989) (lf 14295801989)) (lf 1925227) (lf 963853892201398296)) (node (node (lf 1008893188419813520) (lf 116555078467668) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 990906280989720716) (lf 2023603) (lf 1053944574500093963)))) (node (node (node (node (lf 1204357) (lf 1117010364392734806) (lf 1204357) (lf 1204357)) (node (lf 98967590576290) (lf 128649974825060) (lf 98967590576290) (lf 98967590576290)) (lf 16040714439) (lf 16577650871)) (node (node (lf 112709673787525) (lf 10469818396) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 1103473179177041956) (lf 12819226791) (lf 12819226791)) (lf 122609976631447) (lf 3162407)) (node (node (lf 46731190542357) (lf 128657088397396) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 1103512765085892696) (lf 105015911211163) (lf 105015911211163)) (lf 15101321431) (lf 3391845)) (node (node (lf 10671579283) (lf 9150593965840568942644) (lf 10671579283) (lf 10671579283)) (node (lf 14027382921) (lf 8781505954281794551846) (lf 14027382921) (lf 14027382921)) (lf 827437) (lf 12080701492))) (node (node (node (lf 1409359877) (lf 1080992560946429963) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1103489669972656136) (lf 1400875) (lf 1400875)) (lf 123709085556881) (lf 210014640652382)) (node (node (lf 1187979) (lf 1116978477548732444) (lf 1187979) (lf 1187979)) (node (lf 1080961229026328720) (lf 1103490771497566246) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 66526963769431) (lf 3424565)) (node (node (lf 6641530511650192507012) (lf 16643981412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 860289795624386718) (lf 8191291192222633558024) (lf 860289795624386718) (lf 860289795624386718)) (lf 15101305049) (lf 3506547)) (node (node (lf 1302559) (lf 8855401025763917086774) (lf 1302559) (lf 1302559)) (lf 1044949476048404616) (lf 131407344681134) (lf 1138788))) (node (node (node (lf 13221666949) (lf 128653061865496) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1103490769752735756) (lf 1417261) (lf 1417261)) (lf 1728659) (lf 3178761)) (node (node (lf 1140957193) (lf 100067638165556) (lf 1140957193) (lf 1140957193)) (node (lf 1098977826827436180) (lf 1103486374122078256) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 136903762043033) (lf 3162439)) (node (node (lf 100615985504407) (lf 7896125292435443646508) (lf 100615985504407) (lf 100615985504407)) (node (lf 15235375299) (lf 8781316788803793485836) (lf 15235375299) (lf 15235375299)) (lf 108203214782563847118798886) (lf 3539327)) (node (node (lf 14966841503) (lf 1080976068271980620) (lf 14966841503) (lf 14966841503)) (lf 5436448843) (lf 1153054011731607728) (lf 1053941275965161483))) (node (node (node (lf 1188963496369373188) (lf 8855392002071987912728) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3288719399) (lf 1103509461987557396) (lf 3288719399) (lf 3288719399)) (lf 1761367) (lf 3195157)) (node (node (lf 1204243) (lf 12214648886) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 1103500669115629636) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 120960373571738) (lf 3424597)) (node (node (lf 48929945329673) (lf 9150638997438796218412) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687883331) (lf 7969741119849947774998) (lf 56630687883331) (lf 56630687883331)) (lf 13355938164155175485482) (lf 83571944243224)) (node (node (lf 2886000675) (lf 8855491114249139077204) (lf 2886000675) (lf 2886000675)) (lf 6376005711) (lf 1108019663920054450) (lf 1117004866834595916))))) (node (node (node (node (node (lf 286725) (lf 116557561495636) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1053959967663226966) (lf 11476983971) (lf 11476983971)) (lf 6375989319) (lf 991351)) (node (node (lf 221195) (lf 9150593950447406153752) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 1103486372377247766) (lf 7449468971) (lf 7449468971)) (lf 65427317907527) (lf 3293463)) (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (node (lf 8120606745) (lf 1103503967784779846) (lf 8120606745) (lf 8120606745)) (lf 1810589) (lf 3342681)) (node (node (lf 10268893321) (lf 918833286741590068) (lf 10268893321) (lf 10268893321)) (node (lf 98531217821735768159698950) (lf 8191210135125922136086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 130857656139946) (lf 819740903148535836))) (node (node (node (lf 1335431) (lf 1080987063388209163) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1117024657037197412) (lf 1368103) (lf 1368103)) (lf 12396716465226540220432) (lf 136905775456473)) (node (node (lf 6346382602072256233604) (lf 7896017197248293535772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369155862660497452) (lf 1103490771363348516) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 135804116066455) (lf 3326247)) (node (node (lf 117108257235091) (lf 14362132566) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816283967642) (lf 7010429355525432049672) (lf 102816283967642) (lf 102816283967642)) (lf 14967038111) (lf 3309929)) (node (node (lf 15944730714125) (lf 1080962874132447284) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638077637) (lf 8781650069469870669862) (lf 15638077637) (lf 15638077637)) (lf 62129856929871) (lf 12483354682))) (node (node (node (lf 2483200005) (lf 9150287705672744402968) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 1103503963624030216) (lf 102816082665643) (lf 102816082665643)) (lf 132506252353681) (lf 2105593)) (node (node (lf 1302667) (lf 98967589650476) (lf 1302667) (lf 1302667)) (node (lf 12148170915) (lf 1103509463195516966) (lf 12148170915) (lf 12148170915)) (lf 66526426865689) (lf 3277113)) (node (node (lf 7822230220957885309060) (lf 136355548954736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 17181425840) (lf 6124985642184786214924) (lf 17181425840) (lf 17181425840)) (lf 15772442787) (lf 3449251)) (node (node (lf 6375596055) (lf 1116992771199909942) (lf 6375596055) (lf 6375596055)) (lf 99740291179273090748661770) (lf 7584161873) (lf 16107233392))) (node (node (node (lf 188423) (lf 774702705502683160) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1103509461450686476) (lf 97318390292645) (lf 97318390292645)) (lf 1531272257522515988) (lf 3326217)) (node (node (lf 5436219409) (lf 12080414772) (lf 5436219409) (lf 5436219409)) (node (lf 4228309015) (lf 1103500667773452336) (lf 4228309015) (lf 4228309015)) (lf 136903762026649) (lf 3342663)) (node (node (lf 7895918115861830975622) (lf 954857685714108460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11953940561512599404548) (lf 7010438369321756573716) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 66528037642341) (lf 810731504870522904)) (node (node (lf 15100780697) (lf 963886875201421396) (lf 15100780697) (lf 15100780697)) (lf 114912724082829) (lf 1666396739890462770) (lf 954863185621057590)))) (node (node (node (node (lf 548875) (lf 1117009264881107028) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 9150666042126304673878) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027448519) (lf 974951)) (node (node (lf 1269899) (lf 94568469331996) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 1103496267982045206) (lf 11879702699) (lf 11879702699)) (lf 119311441748167) (lf 3293467)) (node (node (lf 12013723795) (lf 13691027532) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1103509465611436106) (lf 34638576050203) (lf 34638576050203)) (lf 14832804045) (lf 3342687)) (node (node (lf 14563877001) (lf 954862083760619572) (lf 14563877001) (lf 14563877001)) (node (lf 963883583311200390) (lf 8191327228716233981974) (lf 963883583311200390) (lf 963883583311200390)) (lf 876645) (lf 85770967498780))) (node (node (node (lf 1597579) (lf 128649974808587) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 1103463281693196296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 15101206735) (lf 1121531563521933528)) (node (node (lf 253969) (lf 8265105201110486532124) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 1103503965503078436) (lf 11879702701) (lf 11879702701)) (lf 9076770979996205891734) (lf 3309867)) (node (node (lf 117108525703317) (lf 15033204832) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228341791) (lf 7010438362724686807048) (lf 4228341791) (lf 4228341791)) (lf 1585320401457315920) (lf 3285391)) (node (node (lf 10537361557) (lf 8633995060882726027318) (lf 10537361557) (lf 10537361557)) (node (lf 15637979273) (lf 8191327255104513048646) (lf 15637979273) (lf 15637979273)) (lf 132507192090831) (lf 14227767307))) (node (node (node (lf 10000343173) (lf 102264782405656) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649251) (lf 1103464381473275916) (lf 102816082649251) (lf 102816082649251)) (lf 14430150867) (lf 3162371)) (node (node (lf 1433735) (lf 117659287601196) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 1103489672254357546) (lf 12282388627) (lf 12282388627)) (lf 14564384981) (lf 3522875)) (node (node (lf 47832447049751) (lf 810742497637990444) (lf 47832447049751) (lf 47832447049751)) (node (lf 5033746499) (lf 7231790286609372577804) (lf 5033746499) (lf 5033746499)) (lf 6778560549) (lf 3416479)) (node (node (lf 1564831) (lf 1080966172667314234) (lf 1564831) (lf 1564831)) (lf 13758980291) (lf 132507192074449) (lf 16644137080))) (node (node (node (lf 1237127) (lf 9150395792063801491480) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 1103478675661520916) (lf 792728653582860428) (lf 792728653582860428)) (lf 121510599237829) (lf 3326221)) (node (node (lf 14026940557) (lf 136351522422836) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 1103489673596534846) (lf 105015642742935) (lf 105015642742935)) (lf 14967087307) (lf 3342667)) (node (node (lf 1253401) (lf 8855446056262632734764) (lf 1253401) (lf 1253401)) (node (lf 117111747289283) (lf 8559964871516177481748) (lf 117111747289283) (lf 117111747289283)) (lf 1621361844068098148) (lf 954846692946640920)) (node (node (lf 15100747921) (lf 8634085149367948017748) (lf 15100747921) (lf 15100747921)) (lf 936861435992506508) (lf 2007219) (lf 1053942377423388726)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804687958) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 1117015860944076896) (lf 99517413499043) (lf 99517413499043)) (lf 14966972619) (lf 7986667575)) (node (node (lf 80999653353768227677749252) (lf 117658213859356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1103472078994309146) (lf 11745452199) (lf 11745452199)) (lf 135804250415303) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834533905444192282) (lf 1103509466014089296) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6510338135) (lf 3490145)) (node (node (lf 10671595675) (lf 9150548929844295155764) (lf 10671595675) (lf 10671595675)) (node (lf 13356277897) (lf 7969849215037097885734) (lf 13356277897) (lf 13356277897)) (lf 925773) (lf 11543830572))) (node (node (node (lf 7158066364012550996100) (lf 131950724382820) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100066766635142) (lf 1103475376321282056) (lf 100066766635142) (lf 100066766635142)) (lf 16174948557) (lf 2007261)) (node (node (lf 647199) (lf 8634085118581622439964) (lf 647199) (lf 647199)) (node (lf 16174686381) (lf 1103478676869480486) (lf 16174686381) (lf 16174686381)) (lf 53332287348821) (lf 3309873)) (node (node (lf 99516339626117) (lf 835684) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819325087) (lf 7010510420318724866056) (lf 12819325087) (lf 12819325087)) (lf 123710025179345) (lf 3359091)) (node (node (lf 14832345237) (lf 8634031089679745056822) (lf 14832345237) (lf 14832345237)) (node (lf 15638143113) (lf 8781695136252470034526) (lf 15638143113) (lf 15638143113)) (lf 1080995317913600174) (lf 15033171979))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 1103478675124649996) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1761491) (lf 3318163)) (node (node (lf 1695919) (lf 128654404042796) (lf 1695919) (lf 1695919)) (node (lf 1387137825643986964) (lf 1103503965905731626) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 136904298930391) (lf 3547567)) (node (node (lf 84023517546408279848181766) (lf 8855256905078282829868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15235326147) (lf 7969660049559096819724) (lf 15235326147) (lf 15235326147)) (lf 57731273252903) (lf 3441023)) (node (node (lf 14966579355) (lf 1053954470105088076) (lf 14966579355) (lf 14966579355)) (lf 8634004080183119200394) (lf 1153054011731804368) (lf 963869285364187188))) (node (node (node (lf 9739988966106397196292) (lf 9150503878454858579992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768634421388) (lf 1103496267847827476) (lf 96768634421388) (lf 96768634421388)) (lf 9002984002601856041108) (lf 3260687)) (node (node (lf 1450129) (lf 117659958689846) (lf 1450129) (lf 1450129)) (node (lf 1107989974220161190) (lf 1103490773510832196) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122060556353738) (lf 3342673)) (node (node (lf 48929945346057) (lf 1116987273641754668) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289221) (lf 7674755343157132083220) (lf 117111747289221) (lf 117111747289221)) (lf 7181262891) (lf 963853888912556043)) (node (node (lf 1335331) (lf 1053958868151599188) (lf 1335331) (lf 1335331)) (lf 1695823) (lf 1859795) (lf 1080966172666970123)))) (node (node (node (node (lf 1335429) (lf 1117010364661170262) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 131948912361572) (lf 94569074278532) (lf 94569074278532)) (lf 16040845519) (lf 136356019486902)) (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 1103475378200330276) (lf 16040452263) (lf 16040452263)) (lf 118211661586583) (lf 3211559)) (node (node (lf 46732801155093) (lf 131955623329876) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 1103509466953613406) (lf 102816351084699) (lf 102816351084699)) (lf 15101321423) (lf 3457381)) (node (node (lf 12550660251) (lf 98962892423220) (lf 12550660251) (lf 12550660251)) (node (lf 15638143175) (lf 8191246172719034187814) (lf 15638143175) (lf 15638143175)) (lf 630829) (lf 12080021515))) (node (node (node (lf 2483101701) (lf 1080992562758418538) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1103490769484300296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 132505178579089) (lf 210014640652350)) (node (node (lf 1187975) (lf 1053928081826037788) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 1103492970520854566) (lf 3959857203) (lf 3959857203)) (lf 53332287348761) (lf 3473717)) (node (node (lf 7822122132367603810436) (lf 16107044966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564849) (lf 8191327221019652587528) (lf 1564849) (lf 1564849)) (lf 9445746397716005191888) (lf 3252619)) (node (node (lf 2080595991) (lf 9150548930943806783542) (lf 2080595991) (lf 2080595991)) (lf 1044953874094915720) (lf 1974385) (lf 1106022))) (node (node (node (lf 13221798021) (lf 131951596797976) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1103492968776024076) (lf 26941055131685) (lf 26941055131685)) (lf 1744981) (lf 3211529)) (node (node (lf 3288473613) (lf 112162266251316) (lf 3288473613) (lf 3288473613)) (node (lf 134152566636692) (lf 1103489672657010736) (lf 134152566636692) (lf 134152566636692)) (lf 15101272277) (lf 3211591)) (node (node (lf 118209782161559) (lf 918828888695078956) (lf 118209782161559) (lf 118209782161559)) (node (lf 8338874188302428700867) (lf 7010438364923710062604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1908841) (lf 1105931)) (node (node (lf 1302685) (lf 8855491109851092566092) (lf 1302685) (lf 1302685)) (lf 44535388921869) (lf 1153054011328954544) (lf 1080962875676033076))) (node (node (node (lf 1188963496839159814) (lf 9150539907251877609496) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 4228259887) (lf 1103512760522489876) (lf 4228259887) (lf 4228259887)) (lf 52232775721031) (lf 3162391)) (node (node (lf 1543675923) (lf 128655075131446) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1103509465208782916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122059885199514) (lf 3490133)) (node (node (lf 5972893717) (lf 9150666019036560490540) (lf 5972893717) (lf 5972893717)) (node (lf 12027664488512300269574) (lf 7231979443291280621590) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131407411962059) (lf 1080947482513244184)) (node (node (lf 11208532131) (lf 9150666041026793046100) (lf 11208532131) (lf 11208532131)) (lf 7449747535) (lf 2040053) (lf 963886877550231636))))) (node (node (node (node (node (lf 548869) (lf 116557293076564) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 1080981565830103126) (lf 12013854883) (lf 12013854883)) (lf 7449731143) (lf 8121147495)) (node (node (lf 352267) (lf 1116976278525476888) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1103489670912180246) (lf 4228243495) (lf 4228243495)) (lf 52232641372183) (lf 3326231)) (node (node (lf 12013707411) (lf 136351925076026) (lf 12013707411) (lf 12013707411)) (node (lf 171531867439128) (lf 1103509465343000646) (lf 171531867439128) (lf 171531867439128)) (lf 15101305045) (lf 3162463)) (node (node (lf 14563877015) (lf 8633995059783214399540) (lf 14563877015) (lf 14563877015)) (node (lf 13893165251) (lf 8560145016600784257046) (lf 13893165251) (lf 13893165251)) (lf 130857655943338) (lf 954848891969896476))) (node (node (node (lf 1597575) (lf 1117015861950873696) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1080992560946430054) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12396716473473078771728) (lf 9445854497302812360920)) (node (node (lf 7526974222789667537028) (lf 9150395794262824747036) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124826914795126800) (lf 1103492970386636836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9076798002144061571270) (lf 3162411)) (node (node (lf 99516339626131) (lf 128657222615126) (lf 99516339626131) (lf 99516339626131)) (node (lf 855786745484361882) (lf 7674512142180183867400) (lf 855786745484361882) (lf 855786745484361882)) (lf 1008928926440472734) (lf 3342697)) (node (node (lf 156132597514260) (lf 8855491096656953032756) (lf 156132597514260) (lf 156132597514260)) (node (lf 14027366537) (lf 8560181067388035842110) (lf 14027366537) (lf 14027366537)) (lf 7584211047) (lf 13691314252))) (node (node (node (lf 4630683653) (lf 94568200896536) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 1103509461182251016) (lf 129204361732267) (lf 129204361732267)) (lf 8855446076609906966672) (lf 17248952545)) (node (node (lf 1433739) (lf 100067101294636) (lf 1433739) (lf 1433739)) (node (lf 12148170899) (lf 1103512761730449446) (lf 12148170899) (lf 12148170899)) (lf 66526963769369) (lf 3359035)) (node (node (lf 1237015) (lf 7527082324569524437036) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 6272559594774731063308) (lf 1597507) (lf 1597507)) (lf 128658095751330) (lf 3506553)) (node (node (lf 6375858207) (lf 8855491097756464660534) (lf 6375858207) (lf 6375858207)) (lf 12175328513094792527882) (lf 7583965233) (lf 16107266160))) (node (node (node (lf 319495) (lf 6715425574329711493144) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1103464382010146836) (lf 97318390292621) (lf 97318390292621)) (lf 1531272257522401300) (lf 3178765)) (node (node (lf 9731940489) (lf 12080431156) (lf 9731940489) (lf 9731940489)) (node (lf 3691307031) (lf 1103503966308384816) (lf 3691307031) (lf 3691307031)) (lf 16711950553) (lf 3162443)) (node (node (lf 7896026202252887867526) (lf 9150539918246993887276) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11953940565910645915652) (lf 7674521155976508391444) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1621357445551800420) (lf 810731505138958360)) (node (node (lf 1286289) (lf 8855401042256591503444) (lf 1286289) (lf 1286289)) (lf 112713566560397) (lf 2023669) (lf 963870384875814966)))) (node (node (node (node (lf 286739) (lf 1117009265149542484) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 123152148234336) (lf 1351717) (lf 1351717)) (lf 14966989007) (lf 974935)) (node (node (lf 1400971) (lf 98966515908636) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1103500666028621846) (lf 11879702695) (lf 11879702695)) (lf 119311441748119) (lf 3375389)) (node (node (lf 14161207443) (lf 131955086458956) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629418) (lf 1103512764146368586) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 14832803997) (lf 3375457)) (node (node (lf 972861642219094152) (lf 8634031088580233429044) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14027382981) (lf 7969741122048971030554) (lf 14027382981) (lf 14027382981)) (lf 876621) (lf 1053928081825431563))) (node (node (node (lf 1335443) (lf 128652189450340) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1103464381204840456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16174948559) (lf 1153058410180968664)) (node (node (lf 385041) (lf 8634040082585348653084) (lf 385041) (lf 385041)) (node (lf 132503030849709) (lf 1103509463061299236) (lf 132503030849709) (lf 132503030849709)) (lf 9076798002144061472918) (lf 3178801)) (node (node (lf 99516071190661) (lf 15033221216) (lf 99516071190661) (lf 99516071190661)) (node (lf 11732412989545260630046) (lf 7674521149379438624776) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 193520556818520) (lf 3309935)) (node (node (lf 10537361549) (lf 8855355989767643299894) (lf 10537361549) (lf 10537361549)) (node (lf 15638143185) (lf 8560289158177139441734) (lf 15638143185) (lf 15638143185)) (lf 132507192090799) (lf 14362402902))) (node (node (node (lf 11074084997) (lf 112160387203096) (lf 11074084997) (lf 11074084997)) (node (lf 129205167022243) (lf 1103472078054785036) (lf 129205167022243) (lf 129205167022243)) (lf 1745107) (lf 3187075)) (node (node (lf 1695879) (lf 123156845821996) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 1103490771766001706) (lf 12550824099) (lf 12550824099)) (lf 136903762043093) (lf 3162431)) (node (node (lf 84022336846697872777953286) (lf 7527091331768779194412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13356277955) (lf 7305577262904345001996) (lf 13356277955) (lf 13356277955)) (lf 13134550210374361710628) (lf 3359103)) (node (node (lf 1826975) (lf 8855491099955487916090) (lf 1826975) (lf 1826975)) (lf 129206375243971) (lf 132507192074417) (lf 819754097288069172))) (node (node (node (lf 1368199) (lf 819738701776470040) (lf 1368199) (lf 1368199)) (node (lf 96768634470564) (lf 1103486372243030036) (lf 96768634470564) (lf 96768634470564)) (lf 119311307415701) (lf 3162383)) (node (node (lf 1187977) (lf 102266795671606) (lf 1187977) (lf 1187977)) (node (lf 135802505322647) (lf 1103490773108179006) (lf 135802505322647) (lf 135802505322647)) (lf 14967087259) (lf 3178833)) (node (node (lf 13745439023113) (lf 9150593961442522431532) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295867589) (lf 7969741118750436147220) (lf 14295867589) (lf 14295867589)) (lf 16712081641) (lf 954846689523597323)) (node (node (lf 1843353) (lf 8855446078252865290324) (lf 1843353) (lf 1843353)) (lf 990906280989769868) (lf 2023651) (lf 1080963973643681803)))) (node (node (node (node (lf 1106053) (lf 117656804704342) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 8855491120846208843872) (lf 99517413499013) (lf 99517413499013)) (lf 16040714443) (lf 16712130775)) (node (node (lf 81000833945388945089052676) (lf 123155772080156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 1103486372645683226) (lf 12819226795) (lf 12819226795)) (lf 119311441649815) (lf 3522845)) (node (node (lf 1220629) (lf 14227898452) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 1103503968992739416) (lf 105015911276715) (lf 105015911276715)) (lf 6510338079) (lf 3514795)) (node (node (lf 10537361555) (lf 1008905279289163828) (lf 10537361555) (lf 10537361555)) (node (lf 14564335815) (lf 8191210143922015158310) (lf 14564335815) (lf 14564335815)) (lf 925741) (lf 11543863340))) (node (node (node (lf 1089541) (lf 136348502524004) (lf 1089541) (lf 1089541)) (node (lf 100067236438150) (lf 1103478674856214536) (lf 100067236438150) (lf 100067236438150)) (lf 14027432081) (lf 17181868252)) (node (node (lf 647215) (lf 1053928081826021404) (lf 647215) (lf 647215)) (node (lf 132503030833297) (lf 1103486373450989606) (lf 132503030833297) (lf 132503030833297)) (lf 66526426882133) (lf 3326257)) (node (node (lf 117110136348821) (lf 15704342628) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292335) (lf 8781505937789120135176) (lf 12819292335) (lf 12819292335)) (lf 15101321433) (lf 3391859)) (node (node (lf 14832345229) (lf 8855392018564662329398) (lf 14832345229) (lf 14832345229)) (lf 1044953874766020804) (lf 1080995317913600174) (lf 1106020))) (node (node (node (lf 13221601413) (lf 10201366552) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 1103486371706159116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14430134467) (lf 3350935)) (node (node (lf 7600842271574581133446) (lf 131952938975276) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 134152566751396) (lf 1103509463463952426) (lf 134152566751396) (lf 134152566751396)) (lf 16711885015) (lf 3195205)) (node (node (lf 84023517546408279781031942) (lf 9150422824656682041388) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624729795) (lf 8191020978444014092300) (lf 13624729795) (lf 13624729795)) (lf 61029808136231) (lf 3473791)) (node (node (lf 12819095703) (lf 1080976068271964236) (lf 12819095703) (lf 12819095703)) (lf 1679437) (lf 1153054011731804336) (lf 98965107015732))) (node (node (node (lf 9739988966106397196292) (lf 7896161310237346398232) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 1103500665894404116) (lf 1433647) (lf 1433647)) (lf 9003002017000365523092) (lf 3293455)) (node (node (lf 1712273) (lf 123157516910646) (lf 1712273) (lf 1712273)) (node (lf 1107989974220161174) (lf 1103492972534120516) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 122060556353690) (lf 3375445)) (node (node (lf 5972893719) (lf 1116987273641771052) (lf 5972893719) (lf 5972893719)) (node (lf 954875284410613892) (lf 8191327227616722354196) (lf 954875284410613892) (lf 954875284410613892)) (lf 61030076604459) (lf 1008889888475185176)) (node (node (lf 2617548835) (lf 1080980466318475348) (lf 2617548835) (lf 2617548835)) (lf 5436465227) (lf 1859763) (lf 963882479503720524)))) (node (node (node (node (lf 1597573) (lf 123154362826848) (lf 1597573) (lf 1597573)) (node (lf 98967120789636) (lf 136347495743588) (lf 98967120789636) (lf 98967120789636)) (lf 1712209) (lf 2039929)) (node (node (lf 112711552868493) (lf 136349911810076) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1103478676735262756) (lf 16040583343) (lf 16040583343)) (lf 135804653068487) (lf 3227943)) (node (node (lf 46732801187861) (lf 136353669906516) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466155454634) (lf 1103512766159634536) (lf 104466155454634) (lf 104466155454634)) (lf 15101321375) (lf 3457383)) (node (node (lf 12550627475) (lf 1053941275965554740) (lf 12550627475) (lf 12550627475)) (node (lf 14564253833) (lf 8191327237512327004198) (lf 14564253833) (lf 14564253833)) (lf 1957999) (lf 12080734260))) (node (node (node (lf 4630585349) (lf 1117021359509012586) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1103492968507588616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16175079633) (lf 210014640521278)) (node (node (lf 1302673) (lf 8855491083462813499420) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 1103496269055787046) (lf 3959873587) (lf 3959873587)) (lf 66526426882073) (lf 3506485)) (node (node (lf 7822230220957885309074) (lf 16643981414) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 17248542897) (lf 5534689831825006821388) (lf 17248542897) (lf 17248542897)) (lf 6913040483) (lf 3375481)) (node (node (lf 4228112411) (lf 100062404050998) (lf 4228112411) (lf 4228112411)) (lf 1044953874766020744) (lf 62129856913489) (lf 835595))) (node (node (node (lf 7231862348606289805445) (lf 136349643374616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 1103496267310956556) (lf 26941055131661) (lf 26941055131661)) (lf 48933972369477) (lf 3227913)) (node (node (lf 5435957261) (lf 116560312827956) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1103490772168654896) (lf 1499191) (lf 1499191)) (lf 136904298930389) (lf 3227975)) (node (node (lf 118209782145171) (lf 8633995055385167888428) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 7969741114352389636108) (lf 1613893) (lf 1613893)) (lf 62129454243941) (lf 702645106632753163)) (node (node (lf 1302681) (lf 9150639015030982262860) (lf 1302681) (lf 1302681)) (lf 42336231399437) (lf 974931) (lf 1116991672695062580))) (node (node (node (lf 10268844169) (lf 8265105198911463276568) (lf 10268844169) (lf 10268844169)) (node (lf 7449485359) (lf 1103472078725873686) (lf 7449485359) (lf 7449485359)) (lf 52232775720983) (lf 3211543)) (node (node (lf 1812111379) (lf 131953610063926) (lf 1812111379) (lf 1812111379)) (node (lf 3691421721) (lf 1103512763743715396) (lf 3691421721) (lf 3691421721)) (lf 1843421) (lf 3359063)) (node (node (lf 5972893705) (lf 819754094939258932) (lf 5972893705) (lf 5972893705)) (node (lf 12027736546106338197510) (lf 7305766419586253045782) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407411962027) (lf 1116976279532273688)) (node (node (lf 11476967587) (lf 1008923970986836054) (lf 11476967587) (lf 11476967587)) (lf 5302214727) (lf 2007253) (lf 963886877818667092))))))
set_option maxRecDepth 524288 in
private def p24798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e211ac06f046908ce0378232846f01bc11b4259811e0962128c08f04a1094e047825284ab023c12a4bbd811e2ef212bc08f04ad189e2fe862688e717fc239416380da058a0b4c06d02d105ae036816a814f022c05340a581160292055c08b0155059e036816682cb01b40b244798bfe11e223ac5ff08e911c62ff847088ef17fc23b42d98c020b6216ec60105b918a62fe86288c5b17f431641a1811a06825e7c601179d2ede0378bb6999b0a7c6344c33839601b40c08c329997150c01a4c6f81d2022c0538c6f03e532de03681cb196d32c603681cb030a32c2637c64b08810206035808098cf06fc03382e918dd012e025806b18cd0e36038838c9993149c663c45509f51b4638586d098ff038463f4cc58c660d12351c2e70d451bb636986ec97b3013c5ec4caf809a32ba040c16d0101330e21a83ea998300c41bb4cbf8396035a65ec03306ed32ee0fe821c8d531aa41204c9f853216ea33ac067193d02e633a80b8997303e420680d6996f06140b14cb581f232ce20780d68ccf199c04c4cb182c6006c61d4caf83060202656c5c3084932ae36d865a8cab018c044865518ad2f5e0318bd699530e642eb4ca78b860aaa652c34d190d310e62180b8984b0a046124ca38dba1ba63a586e89943023c14680d6993f0b8c1174c9d8a2a109a337c063017219bc3a4865b00f2001461342b7856e035a64dc0f503e531260318c9a8dbf02e462481508ce702e433786730e921cf432d86df06fa326e0038078993303d464bc06f051e035a64ac5bd084d324e07a80d699230ba43514c8f85d23182646c43701ad1aae63186aa97af0aac5eb8c2498af0fdc0318c56991716f41554c2b985602e2644c0e901ad19e633c80b8990f15dc1e34c8598c61bca329c0630ca5320e33780b88cbf197c39e86b3055501f6031807c990302e433787490cb601e2613cc27045131fe0b986a298fb2f5c15547378e9a1cdc2f2407580c601d2628cc630d6501d601e807480ef018c03b4c3180c600fc03b46a380c6314438586a3044e003c0028c3098a3018c331868518a1310e621822c98f7174415d4671802a02e433886508d5b1c2c3564c79852616ea63bc06d03b2124c0b246d98e7a1b6263ac1ff04e11b9636986e48ccf199c05c421980aa09a40ff8218978b02e42138bc50cdd31ce14985d4812b018c06d809500ee31c6631866a98df04040a7423180de08c211ec08704791b263a686c898db1bd4369866c8e8b12c40c384a68cb3196437e4231851e08c23a1c7450e8519de33b80b886231d3415e86c906211be63a686f898d7183c28a863e983b074c19d4c0d81d230723a7c7510e9e303261dc0ef187531a620880d68caf039c32b46a9817219c435446a78e921a9a633c0e7010131960fd8557045d1a7e39e869e98c71cf432f4c6180ca02e462481568d8f1d443634c5981a60cea627c6a9189e0a9a334c74b0cd1311e3a586a89887311c34f469b80ce3162333c66f0e92199a32bc08b0096029232ac6e50172195c33c464f8d361a8c32786550cb61b8c6214c5f8ce602e2329c0b90cde19cc32786530cb61b7c621cc4300f1317639e86de98b71a8c38586e298b307ec1144c57869a0dfa62ac34d090e0e12629c17318811a0603280e102e602e433786730c9e194c32d868118a301d4001814e85530aa405c4c4f8e961ac2626c0910816035a622cc450171312e39e868098931a04623c73d0ce5311633a8bd1029d0aa633b82a90d6b195435a4c43800e0dfa60ec08b0366307233ec7490cf9310603a8c1f8172307c32d468b8e5a1a2a61fc211126d30b6616869a987b06f40a74c3b830a020261cc7490d3530de03580808d131d2c34446db8e921b6a61ac0b90d1219c63a58670985730ac33b4c338206058a341c6830e5a1a82618c14f00ea30be33e8c2d8e92196a33dc74b0cf5088e04782229857089c614c6550d45309e35180b90caa19da111c29704a9086e10d801d044530960fd822698470a8c610c0b90d5e307e3a4866e983b014c0524c1b81820cea60cc06f053608c60fe8230982f01bc14d81fd04653056302863d17772eec3114c138bfe0dbc28684709823081c10485fa8cb319643a34c0f82ba0be2606c6050c7d04ae0958c0b8c020b0416c4c0989ae300a603c18f180b0e842564c038c322fd2600cbfb0a5d2ffe100803497fb184431f4bfb8df21d343884bf98bfe1134268850f025a11ca5fbc61709ae2fd6322862b8bfa18aa5f9c43d0bb51bee3a286fa97e3103c07b80d697df17f42b7862697db1bdc37fc7510dfd2fae1908323059e094a35dc7450d752fa615c82b101ad2f9e30a84bd029612225f2c29704a12f8e14a825297c3140c1e883ea97bf1d0c3a2871297bb0c84192808f03fe0a5c1294bdb8942126408a4bd980d603c404042d78c020b5a5ebc69b0e921aba367c7490d9d2f5606180d303e52f4e3708bd18e5a1a0a5e7c2c305ad2f3606480cf0069080610082030bf52dde2ea85dd05262dce20e80d696d72ddc5b5848116e518be322862e8e0f1d243834bcb820604f25e4c4e70c5d2f1e2fe862e978b1d243774bc38246085401a44af852616e2254c4af0be212a25e0c5eb177f144431b4bbd840a094238dc74d0e3511062848636885b10b422080d697771cfc5dcc7510e9d114e228845300692ede10282950471) (q (ReplayFast.packedGroup 6 0xcec31987a30122023c1a28c3305b217dc2c4882f0f8616443cb482f856a20bc2c9858d107920be417858b10691e8e3d183010f3d2dc60628029198e05aa5b0cb71034a2d82663c091011a331a26dc61709b62fd26f8c2951bdf08141194ded851e37a26f5c08704f219da6f4c1fd0465328e1ff834d070a328c1e34de78a6e149a6f2c06703ee19326f1c557070537861ea85031b25377e04484010e2d377614381c718bd376e0e9831b03413766306863c9baf03d46eac1cd01ad374e07a8dd1839e035a6e7c28d04ca07fc1284c5581de31526e6c74f0e7d37160368dc49ad311546b44dcb9b7a035c04683249b930f741ec8b4c9b8f2d540ba8b3e9b8b01c42544dc381ee03a45a94dc187f235141c14c4f8aee313a6dfc059028136f6047829701ad36ee07e810116811b7e03286de9b73030c06085b69b6f0acc04f82709b6b09e40fc825d047d36ce203855106fd36c60e8810b02d536be18d8be49b5b0cc4164831e9b5723ac476856511c936a65dc863a9b4f13a43174b7b85ca2dea6d2c44b096a11923aac44b0ea9368e22584b50a2a30042324da18a2a367e6358d9d8a5e366e38a87588eab12d463584650df61d526ccc13305b1365e2838d529b2b19043144d9388aa13da0a2c105034104fe0a2801b027d1a4634887109b23113c6094d8f889e11c26c6c6450c6d362e07684469b13190431b4d8781da02a26c2c6170c55360e280844f08e5360616183249aff0b0c16d4d638146358a6bec2c305b135ee30d82f69af313742384d778c36057417b4d758c9635ce30086369ae3191c31b4d6f8a060f4427a4d6d8a0a35a26b5c4d9095535a60cc84f69acf1b5c3784d658c9218da6b1c3f3083e14ca15bc44f09e90abe15782b6825b04b42394d61823e06a26afc4dd0a7935761898d5b8d8e1a3a6acc24b1aaf0b0c18f4d55857a0c4a6a9c64b0c6d307614b831b1839354603386e318ba30a462f800b0451353e04484030e2d32260458c888e6b140c27d455b8ab61c7e38f87349a9b015c0534d4b8cd21b726a4c34d1a8f0dfc6a2ccab00f12fc60e78bf08e630194243873117a6055a6a1c601043d350601f8d3f81c201e269ec0dd07be010c04c4d3b821632da69cc52308aa13d269bc1d10216068269ac5bf0aa216aa699c2e5029d34c608882c3034134be0e182e9029d34b608281c9035a0682695c21b043a0b1416c4d2981be010c1f080989a4f18842b541138342044c27a4c4f84ba07e46274c2b810a019c14381bf1855349623f81569a1b00f403c4ccb8a8a332a67ec0f5181a06cc029826b014e33f428685ff1a19348e61c8c249a43143c31b4d1f85d2333a68ec6e506f91aa60438283061a1aa268dcc2d0451319e1748c670d06089a68ccc2d044d345e16082d69a2b10641c64d1380da075c06b4d118cb630e46834c7180ee31c404b4d0f8cca1bd42134d0d868618da685c01b186d342614985cf0575341e1718c24997f01b465f45d38ba618da682c50d0c6d340e19a80d69a030a440ed8cb499ff076c5b9433f867e18da67ec13d028a041c16b4cfb899a11346094cf986920df267bc5ad01ad33360eb806d1999048602282d3024133d6009837e99e710746734cf185be08b2677c27b0aa617042d54b73853e2dca676c2e718790c3e15e830e99d70f8404b436784521a7435286d70dca1c9c1b38381096e15a2674c48702ad339e14f85b899cb0d3c1c64ce386120cea670c47b07190886100822099bf30a4331807c99bb15545eb869a99b70d241bf4cd9881a0e3266bc43f0bb9335614f8cd38836035a668c4350bb9313e13c8c4f047d32e614f80d68e031c042f24caf81da0fa40544ca58d5a08fa643c17900ed320e1518bc90d651aae355807886a70d541a985fa98df0d0431b4c6581de06240268c3698ab013c61b4c4380a606cc6374c2782da01f217dc1650c360bd2179c2f30be60bea5ebcc5b06fd0c1e31083069793318c03c46678106199a5e1c067184d1d460338c428cab0ffc32a474d84f62f5a327c0690c9d1d2e0978bc28e93038c211473d84fa0aaa39dc089190d1ce60448ca48e6701a463247318802315204ac08301291cbe0388cb88e5b17f45e4407980c601e203dc06300f5089e03382268133020c04c423f810e08fa0c9c08503250e06034838086ff01a41bf43c581120f121bec06906f90e160348384870701a41c1422b80ce08aa117c067045d08a60338228845b019c116415780ca055a0a8c06502a1054e032815282ab01940aa414f80ca053a04bc083012d09060438240878f02241e3472b80da32ba348c74d0d211c8e39e87228d871cf436147178e92320a326c7490c991b9e3a4872a8dab1d2437346cd8daa1b3234bc6d50d2d1c5638b87148e031c5c38046fd8e2e1bf234ac7170d291ca639987288e3f1ccc38f471d8e661c72328c7510ca11b4e36987308e4f1b4c393470d8da61c32382c6d30e091bd636986f48e171c2c39747258e161c92384c72d0e111c0e39687028d8b1cb436240158e96005236bc74b0dad1a663a586988bcb1cec2f247358e721792328c7350bc9005632880148c9b193400a4ccf861a06fc141832e984b019c6124c3d8202019461e4c3b80d630ea5f1c08f17c52f960478be497df19045f7462f8bfa18ba054c08b01510b6e30082da87ab02441ea423980de) (ReplayFast.packedGroup 6 0xc4c2e289ce9073384c3248839145307240d048b7916e164c45f4839812209140ce882b01ad06a608f82bd1aba06a2418ca290b26288a415c82b0b161634418482b9056164c41c45b7853216da72bcc9f0bb51f6613387d90046066c6de83450fbb19244d347d984ce024470986490fb200d412181c901ad1f663ec858b0fb9384e6ed8344934f269c4cf858b1341269e2c9858d134d1f5e3eb858d0fb137760718e128d5306fc3544ca781ca329a6e0c0671bb934d60718dc08e6307143984c87880e34d2633c28718cd31fe13d8c7e8cab038c32a474d81c21d325b9c08b16e5026601d8c868083010404c4e21851e388272ac1c1032537de2818df69a4b07146924de3880e378a675c0df19d5375e1488dd6907b112c41e4de7839e379a63dc0f918f534ce0e18d3299af191c66b473b88061cea39cc3ff0e711cce14287329af3141c6bc4e518a0a394270bc05d1c2d205e28888169c1b072c7064d69853a08e23bec5051ad11cb6321872c899f133c3be4bbd852a2ef2729c5571c3939460cc84f89c9f066427b85f90649393604280871aa9392e20e829901ad392616482f496e304745b84e47899a11c2722c4d90951390e14782369c8300bc00d821e9c7f07f411a4e3d8e2e00341be4e3b85ce2e7271cc0e11c3902ce173817301fa00ec71c814f016602b41168c2d00ed38e601d868517a230a4330822d015e321a71bc5f905f138d616183209c670d241c04e3181da02aa717c4171c5b0a642c085b49c3b0b8470e4e0b83f6382a5c8c0590285286e2b28563143527765c889dd0b2a164c4ea49dd972228842cc89dc9723162c2c7858d13ad2d865b08b909c57141c2394b2382fa2c8a714c11f0ea9025601c809496e701ac0738b729c4f02dc05a82270d060552711c1f7050e089a70bc2651bd707fc10e4d9f889e13da6a5c1d502892eee3028bbb0c75351e32485da97fb0c9419d4be3840a2f8a2d9c28705c61d421b2c0490a960d922d8c5b101aa16ca5e2c5ef0bd217d46088b69851e08ca594c27d01ca17245e240a580ae02924f8cb2902e62da2338c085020206f43384811897212f425f89f09003204440084bb0ff9204626084b710212f9e2ab8e16976b17ac2f384b0976706bc0534bb18df21c442994baf847a1ab46f54ba5838a121c0a84b2b83862caa5d1c50307dd02661318098973b07dc1134b8b8bf217cc2584b8583f62f0a34dc2810d352cf60088384967717d42f784ac967318045df4b338dd21a72595c287192120861e88582902f028c1f9470185a6153a170c013000a351a115c22b09d20b843b146158a0635ca170c22b09ae0b84036822b00de0bcc25987b30f5e0ca46cf42e18456138440b822b09ae1ebc3d587b308961ebc3d087b70f7a18545f3853f05c21c0240bc22b09ae205a04bcd4b012d205e0b6806f00da01ac40b8e231655205e0b6806f0c8a01b40118017102e05cc0bc8b63027a14146b9481782da1a62403c6171a911dde2258462845708ac20f807100d61ddc1df477d8c2e1df23f5cc51054d190606780cb00e201b432085268efb01c4036844d09591dee038806d00d62cf45998481167108ae115862f0eef15bc3e285930f6d190622a84ac8c5308bc3418156845708ac32087770196033c26b85270ef617f429886290be605b406580bd03e618dc0da82d90d3108ae3bb80cb019e135c293877b09c212cc3be85310fd620844038817089608aa3bec0cf019a01c403785b90efa2e8c5ce855117491df63be8baf0aa62ec23bec5550aae2ed23bdc06d00d60ebc5c5817316751dde06780cd01961ddc3bd856f09ae0ebc27485b90efa149c2d38bb28ef713a43bd477789d212cc06780cb0eee14c43b48d490be6185c2938b8506522ff43acc7590e2a14b25c2c0cb017a01bc0368b8506561dac190819903e514c630c8d48845714c41158be69c4b141431b4e238ec61ebc0a587a08d331e843b182ff0f3515a6037806d05820be2115c6ff0e1d084e0fb86dd0dc61a646148725042608ac18085689c4330dc00e82389c3f09ec5e146a382e61a8a70ec64f0451386e12c82c9064138660fb8e17851208a270ac37f016e08a2709c42317932f243794e11818603042dd4e0f837a04040ab4e0d83020592705c281045d3826087849d02d506c60d881449c0f140c1e48d389c0b134c29e8dc508591e1e20b857d06b60f523c0ce050f0204743c34e05823604643e84e0380da059401480d69c0301bc119802b01ad37fe30386229bfb186c2fd4cd9877a33641e04dfb89c2304a6fcc1cd1b7937de1e883f09beb186c2534df3814609c2660c01b19811f1e3b887c70b261eea3e3c7830f8d352632286289a3700e433344e58c8a13943154b979a3601e2244c6ff09111f8608d8b708f271f8408f8792970b2e141738b9697db135c6c248358122023c04685890bea13ea2f2c6fd0bc91fe628287d38122023427c47c3818a02ec0f947718ee21e5a3c4c6050c451dc6048808d0b3a16443b887890bea1cd23c4c091011e16243e147838116023c15a82708ee3166c3fc47678122023428088348ec31d843c18767023e1dc23c1c11b02321f4a3b0c7610f0604743c44b71889612e4232483d8c2a052c25c811b09122fb42324835889e13ea3d1c7a3005203140b1816b09b61f32417c3ff1a911e8e5b880c5018e))) (q (ReplayFast.packedGroup 6 0x163c4ae454780aa029a1e1c40b0a79018603083c30c920ad42bd826f04e20f5402a8033043d0d6e1ad85468b532ec4233457b8816105c2ed454188b6067c27b43c3856a19241e1856f0fb10f0e1e18061056a1f5c2c685990c92277c2d4830113590f0e49b82b50c9209241228061078618f42a684f10af6163c4d589d30c22150231ec7d7056a01842c7864913b216a418089aa8b530cc41a24541847616a42a087290eae18f23ebc0610fad18f631e832906891f662ee85d70816327a3ebc7d70b1a16644c347d7930a163c4cf478f86ae104c1ea4267876e01441df419b882e16ea030c0610a060f240488d65056a36dc2f585ed04de09c427b831f0142067419980d7019b009410f4061819a01840cd878f0fb210d4133478f810a020c3ed878f10121fcc6b08d5b1c99099e03082670fae1f662c6858b10651f5e41d85931059099e1e486490fad066e133819b07920244459882b01ee1f620cdc267033e140c1e483cd0492024445a882b006a066c3ec48b584ce22ce18d8194915f0c0447f4839860223f2411c52f17be188a40fc031003e0502364c01f043d1a5e2b18dfe8d1f17d42f784a68bbf169c2b18c148af70cc470d43138c1a169c31d424382060be20cbc5fd1b110656324882280c30334030416f8982119a066c16f019a0654051850307920f3411d8091103e07a40f381e303ba20e4650857b04ea090c2ef8191032e1a3c02e88af0d2e15341a283130b6e13046b187110d923554182884c8bbf028c28184f70bbe2f02457c54d03c620c441fc30510b520e60ca89a68bbf177c0dc481f819a0a5c0ee857a819b009406682588bbf13dc0f1834308b636fc13a457b84b2035c0ff82b304e915362fe8d8c82df140c0cc84f70bf205bc5e04195832a140c2a6419581220f341e4857b0146065c0ca85df04b21a3c146827500ba10d440b47dd97be14ca2f1c6490689177e01281ff055e09d22bdc5030332153627b843b8bd63592030c50300c213dc2f5843b0cce178a21dc06104ce207c28184f70bf217c42f58d930a9a177c333843a8a8315042d4857a8877354c2c6843b0652162c4e6832b05ea270a3c0c5150a5d199e32487188a9b0184133850309ee17ac2248d930cce1e042818d530a99179637e87470f11153632486450fba183c2a6811f10721bf441f88311436273c15e85e48a9b22d425a854c907f1d1c41884b70f1120e66d28465096e28622f2ca171442289c6d2853f0bc91f76505859314091e062f587198a0618da347c259019a00d2333c5eb0bbf140c3ee86368b47168c60a45b78b1a22ca21dc58d107210ec3aa811f0b1622e221dc58d0b16281a133c50309ee17ac31b85f902df0d04190406180c2192c21d883f0d1e099c2818d37103e0f243c080910cce1c642db8d530bda179c17e85df02de22f408f86968bbf22dc45788bd023e177a45eca7914de18e453e48af939e271c4fd832b023e29ba41fc3c9012207c43ec882b08721f5e15a8e568f0b169c6ec47818cce10e40e481a1005e008c12c8ca10532176a21dc091079210ec33387190fae1e041a246cb856a351a21dc50307920f34048819f04921f5c3ec80350876066e04f83f301ea1b2a030c19b06260182365c05d04e90c4e32488391422164c50b419b83360c4c03046bb8aaa2eea2a6c8bf118222f445785150ac6169c5dd43138f0a02441e486670e3220fc21a85e3103e08ec4d38313103e34dc2c686450b16289418082f313850c4e69b8191116e047c3228831098215342c983128a9b0c0417989c0862728844e782bd06261b2c35d86fb05aa153423348b38b1628923c2c83f04920f2404884370fb2005c3c2483f91661a3c41f802f145126661808997860a212a41fc259051a087c13a47ed907e0c043f648b38492140c1f983710f0b087c1a1827480c301843c24823856a0d123c2c0910792199c38c8784903f081414a82588f0b199c1a2828d04b200943c0c1c919411a3e00e801b04b203440d04667818202fc12c802f03410c7618089b484cf04140a141a9897621da030c19b0a060f241e6809104b6067c18e831b049218dc03087d9006a10dc1b883f282df162c2c688b880c3179c2fe83d7002e01b4037814305fa05bc1f187d70d1e01c4037806b00c217f40d48267023e1e44180878484cf29e45378a7114d629cc51681c700860a1c20280db0ccd06a6037806d14ae292c5268a51023e0ba43c2416f80e201bc036806b00c217f41eb87d702de06a43c08267023e1a3e40683010fc9099e037806d00d602543c28a3914660ba451741a994f229d45378a6b145a0fec06f81c7050e346a0b7ca571456292c52d8a5f14c6293452881c702de038c20280fd090e0a1c36f419b83220f241e6823b0122024c1f280a1013e066c13387d91046207c0d4868f0b1a22ca347cd610d1e16343638d55139120e62c5858d1425208e4cb858d1331207e4f5858d13d906a645a81a913951f66122819d01ad099e40f858d1045066e133819b0fb219242f1c6970bc51f6604883450e330a5c6ed81d30046035a34bc58b0b1a27da2f1c9fb0bbf164c4fa419b84ce024c0c8823b0fb220e40178023033e066c12c8dbd0532351c2ef858b0b1a22e40d489cc8bbf351c1a28645106222dc260811f1ac21a4c34786970e861bec363871908ca14cc2ef85e30c46) (q (ReplayFast.packedGroup 6 0x1f8c1828bf50ec91dae3d984c7097612cc400812d0ee51d4e20381f717ad1d3e1828772825b143c096463f8e9e1f9a0a0c79b0fae05043f843118b020f520a0c14103221fec3cd87d70c0601bc036874f05e60ca4198863f060a1d4c188876a8e9f032c01189a7066220da0a0c1410fae1fec06780cb0a4e17c427b850110021ecc4e683290a5e1d3c38749cd8c3e18744d3c06f00da0bca41bc1e303411fee0a087af0a2a1eca3f3c3010fcd1fc618087a08d77155c35d47e98a2a08aa3f1c5150ee51f5e0a087d18f661f4411587c88fa314543d747658a2a206a0a0c61702821d9467d87698ff6166441b47658282186c3cd830119f61f8c2cc87e88283185c3d9806d00d6008c00b87690fae1f7c3e884c10fe21d940a089f08fe301b40358023002e2cea3ebc7690fae1fc430d806d00d6008c00b8b3b13991fc618287d78ed2186c30b87f10fae272c4d347d78046005c3e7c7d702851da630d86170ed21f7c3f882ff09b21dfa3b4c61b0ed21f3c18184d90ec91da630d8301060a13643b44b3b9cb2063a012c61b0ad1008630d807100de01b400b8021004a2cec25685eb0bf2334a328c2bd0ca139660f181429caf192415a85d69c9f13a4601482788f6200440684b5104d3936605821e994f09fc6534c7f85ce31fa26ac61709a929ce0518a729073141441c49c98a1a27225b9c1db16e5010606e80408a3713fc28d4d8f8a02363a706c1031c1931160328c449c470b8c7114e4984fa19dc35a873c99a7186c60782f908ae334a5ebc55717ae2f9a285c50b0415189e15982ad01ad135626a86269c8f182425f86229c430b1c16c4e1b81ee31a2709c2931ba518f631e85d49b9b37343c44dff90a20c1446f4dfd811602441f84dfb811a024427d4df582be0be2513c505144d376630d84ac944f289c27d8d3903aa035a6e5c05b0281115e30d84569b7f38442ed4db783fa29ba675c5af19d6176a28dc51b1b2536a6046808f064935760488d5c9b2b076c1904d8997ba36226c6c40f0a4d362622a8dfc9ae3332427c4ceb851a0a4c2c241d183a20592598c04319d527c64f8817902e22cc26b1c1d10216058a6aec351006903f607e81509aab0ad413a4d53852e096268dc5f905b1340e17c82f503ae0592669c06d0069330e0ae8a6f1af632be14d8232939f273c27d4c8d853e16ea63cc12b05820bea639c2c11bf931b61e683ea85f70bec1794c0f85f2043c2fd4bef824e00d25f5c2c5058e00d25eec2cb17b92f8e02b8cae97bf11545134bdd859a00d25e0c29d0465142e2858d70977705741794bb19bea186c2fc82f4820f041c08485fa975f073c2934a738a220fc2513c50509e9065e2828196944707ec35443338666340a506c50b1aa521ee25f887a937b27f444584b91419269617f885e931b31941dc485b8ac215944d24839833213ea108c21111b120ae21f83be8c2323f4181885a86c30d8446e424d8c1e18444de420b84160b24161824d1072078c415486f91f20c04472482b905621bc4bf482b860220aa3f9c7f31319263e25d89e4863b0c744c74839841616341268a23059220e2511c20b058627b62c688e893930dbc661497993da1d1a3bec3031091082e105850512f217ac3be448989121cfa105c9c903322f74129832517c6082a3becd6512990936513824d066b25d42c88a22849b289c531420b83320c941058321066a1df429181e7049929be30d8c0e94c7166c2c6897a94bf31b42114a5784f22eba528c561125d21fe26284b710fd29360f380d68e1302e43848518944f19142fe8e24944332841a24a1b9b3a18fa50cc511032d285e30b84d717dd25364a6858b0b2216344b949798a0a06646b684fb12f2273a508c4291919282e0388cd2940b014c0a049ff8186149a388c4c510a918ee38887530c75115e22b85fa93f7119408b82d88c77183c28a863a8627145418949f5882a0f52296c41f0a2614b24f6c7150a5d277e18088f293ab0c0447b4979818a25e24e9c40f07920faa4e7c4150a4d0b3e167831e849b0094106824d01ad27361808768939701b4035818e939302340158252936b0c84191808f059d26b6046808f06450b3e16782d1006926ae046808b037102a600e80a8934f0bfc3bf499f86a20f524c3c44d1c8d26161988e4892f303440ed8bea92e3145429647dd8fba188a4afc60d0b4e14546d4494d929a165c2c98970929b28842cd8978917f113c6fd4253864a0c8414b825290df0c1443748bd8bfe14346b248b98bee0c7a030c061116f17fc2808d64916b1404227805d00b211da435c56f1b2920ae181886a8c7718ec415852c83371fb40cd48b3890e2d5a438c0f11c4120b639286e29013145431d47ed98e6177231ecc790bb9018631e83c900c2024441d88090a061fb4416859b032e25ea416c19714451fb6281882d0c9235942f585ed09ee067430f87ed06020c145f48871068a07ac1998dca901318f4459858d0a061924404893a9167018441d88b30b1a1644180895091670184416863c907723a42c68591129920ce21c85d4905b140c6d683311aca2f8c2f38e489057107c2cf85d4901317f431b47f3860226ca3edc5051c9d1f6625b84c113fd1f5e0f181408eaf18dc2f584f68c7b01842c7c58f0c791ca61648331064118f631e859b0b32257a31ec9710b3a27522c7c58d0b22) (ReplayFast.packedGroup 6 0x3fe073817d0f1607943b5831d02ba1f54230818502da0e9451d803b00f612cc0f2817d1d3a1dac3c5831d02ba1e8c0f181eb0fd203540c287d508c2039c1d28a3b07322bd42f585e7094e3a1c0b686310cb6197436d867b0eca2bdc2798a9901fe29641f287fb014e38c45f48055068a37e413740ff81fe18040d28121012a2a8c12d821a81cf05f43c581e51d3a1dac18e815d0faa118425981e30f4606140f58e8702da18c45238e830076132406f80e714ca036c03b865b0db63a445f485d7199a0d123eac5fd0bfe247c2ff89df0bfe180446f44c983ca05f474e876b0f160c740c28a47007612cc0f1816d0c020efc58a84a101c62c7403b852b0cc21c0c44b84c8863b045c25981eb1d0e17a42f386310bd6063c25684ab08321f543fe80d7072a0e6c1d08e971d162bf4230881b055a24241a28b731bf2161418e490995fa18d42ff83f314ca0f84484481b8bfe180410d8e39155d1f562f385eb095612b420c86350bda35dc19b8dfb01ad1e2e0be81e310d23a743ea476b9d3a12cc2fe85eb1d021e2c3b5881a9d430e2c25647d58faa13044584e9f81c603845714aa99552174454f4e9d83de05f274dc245063d3a5e1d0839b162905f60be8e969d3317fc48a4e978bfa217c74b860110913a5e2ff86011bfe130442a811f03d2210274ac24b1b591fce31a86311c0a035a18ec5fd0bfe0c744fc859313f90c7618e85ff0c021fca18ec5ff0c02163418e4e9385360d126a6c1f704f608a2655ccab00f50f9e1f3837681cf0ef41df80e707d2353206fc38f07322bf204bc0df0eca0f7404b4e9195fa3a0c1df8b0701ee111c3b283e316193a3e0718c30916317f430088b09d1b3a043c54da9805a36a2458c9950bfa17fc4f4811f11611fa67438e810bce17ac3f480d69d1718c42ea87ed1d02179c2f58b7701ae106c2534e8981a618c42078b769d0f179c2f581cf039612aa702c5211c0922ae2fe85ff0c02264443e8119115526ae455811d114d1d8608b86350bfe18044d587609d0b058c01782389d07179c2f5838b094e103c1df4793822e18d42fe85ff0c0226ac3c9880e8f4717b43d14e818bce17ac0368071095936a631a85ff003202441f783768f4736a43d149938c6210bc2ea841b077d21de70985d483cb21dc4c984c1098a226c0f288570ac2216244dc8770c02226c08f8a5191ca1584473489b9132158444d489791c6047c44b41e583ca2944496499390ee17f430088ed023a047c42f81e3113d222e08e888a92330e2c20e84a6915b17f42af40e781da039c1df48778bfa17fc48b891f0ac22462434c5ff1225210e2ff860110d2210c08f88768d23011c34847fd8c6a17ac6fd47d58bfe18044568993023e278a3c5c5ff0c021ff43c5811f0fa930860728c20849f092c127821c9a4317fc6904d4b8e6a352c27a4e7f858a0b5a709c41d1c2539461e88e509b2b07546ca4e7d89ba0dda730ce6100e939ee226861b02ba12b273cc5ff0a0218da191c24b06460c7c2fb84f30b1139de2e78e2e9ceb0f940298d868a1f041408484f688ef143c23b4e7385c639ca70dc08f0532386a739c2870459316e1168c5b1c6539c62038e529cdf12cc2ae86210c5e2442736c29904b139ae28684789cd32d345a28b4f1ccf101c0fb834917ad39961a481fb080e2f5a2afc93d127625142af893e9cc724ec10888ec927b24f449c8563126924f62b085651279040608081508227074c18d81129cc331441514e5f869a0ffc1bf4e5d89ba38aa4cfc40b133d396e0ea81a0984309fc6108ca69847021c13c825d1845396613c82aa9c730b4c46f41d1821607426dbc41306ae0e326cfc21b1976362e160805905b135762a98e190d4a1c9c2b342138aaa084c1bf4d579aa20dfc674c00d00262f0a669c35113e9330e1e887349967040c0b34cad853a08da28ec1d702d10f0e28e83c309e928861998a211aad32062d68cb898e303843f58078928f0c144a3464387ee109226ac64309a92fd65f5803502460b622f2c44b096e17942324bad858236dc6614b9f8266138c23a4b8d826e302a5b5c5f305ad2cee19b83448e3f14341f945598e3e15624e6c59f1829269e2bd85ad0b0520de1e984f4900301746ae47fb87ca362a3f8c27b1c711fa65f8840d094d1f9e0728cac8fc7018c64047d781ca0a9c21286f50d6d0d961ec83648fa30b9c61247cf880a33e23c6c3f90ef7120467c477381e601ac0ed8cb28ed3023c14a80d68ecb0ffc1a6837c8e9f0f7c63846bb838a33a2348c34908c20d8a272c5011b3d069e330807681671ebc3e880b30f3601bc03687f105e60ca43d984b31b4104b63f487b28167033c065852702821ecc036806b025a063c05981a709ca1dfc31fc7e30455139625e89f0834f2fd440d40b380da01ac0c780b30ee6131c4f840b380da01ac0c7807100de12ec4f887e30ef62eb45cf8b8d16d61aec059412d8046005c3e780cf0196149c272863f089e1ecc096822b18261da2096c44f0a0213dc0c88117097604b40d386910a5d04b60378b9f00e22eb435d844f0a0213dc3a7812d0f191d3e0118017035a04ea31fc22b089e1f5440d863f0f1604b43a7463f889e1f5428084f70046005c0d1863f0275139622780cf0196149c28084f70f66050401180170a2a1f543b281a30276139431f881a8ecb113c28a878b025a)))) (q (q (ReplayFast.packedGroup 6 0x17f430081e9133610841b08e87148603bc135834486c317f430089890c6a17ac1da83a9145e0fcc24981af09ed011e07380990096079416984b10bfa011c58883b5148205e42c98886808f026416984c903ba079c0f480450c620d1433d80e7009602540f284b10f2617a42fe826b073a0ed41d480470e8a221c1b0858d11120f2c06b8df9053e16123a2c5fd0bfe047448f467b8bfa17fc3bf811d1019011e04c81e505a612c431a85fd07d60d840bc8a3b147e011c51e4361910a108443a426b8bce17ac5728e8104d6170c1b080d6899317f4455811d023e2112169c1e5013217f42ff84c905a627f408f81e311850b4e04a84d901ce011404c80950f2618c45888ae51d0e3a042e18b1b03d60b4c1a2426b81aa03445888ae50b8609aa264c5fd0c02268c2c989a883cb025404c8793008a18c42fe86010bb607943ef84c9068a07ac0ef82d3853e33fc06b841b05a513262ff85fd0c02264431885db0f2621b408d88a70c0217f43ef86350c620d140f381dd053e035c2bd8d3883cb02642fe85ff123e02642fe811d023e079444381e31175079608f811d0c6201142ed80990f2617f42c681e50efe21144448631068a079c0ee8c8083cb047c31880450bb602643c985fd03c61e444608631068a07ac0ef8c80812b17f404c860103ca2652025c0990bfa17fc300804b13d202544ca404b8c6201142ee88ad0095011e1fc85fd0c02011c1a4837d0dba1b5c1ec898910ea04741b144b18bfa17fc30089a9111627f2025c099008a039c3188b19162a136426984b101de0e7c1d58b0715fa0d141a483f9039a0df40f986dd034619a4598804b14c912c62fe8a4702f2217a1b0c91916350c766288ca685a7179c2f5874484d73a0465c8b1a82fb106c65f41218f061dc204cc0990242136413541218132078c0f580450c620d140e680e7022e3a34135889b02422c64180817d02ba1f5408f889082fb179c2f58c0682432b945888631068a180444d879f1632048467f8b1b0bb6170c47541218bce17ac09084a6813301140be82d30602026442542d382fa011430082d30132219a169c2df063905f6073804505a61d84318834502e205e41828303151e290c077817d0bce18c42f58361094e0e842ee84b116310d860368ae5162218c43008cff09422c6c2ed8b030b86329c4c186b305da31746f18ac085a7011407385fd0bfe180416984eb03d2210c182898b02362292169c2d3063a1804182830311b50b4e26987610c620d140e683290bfa17fc3008337013205e4182879d0f32237c3cd88e30236223c0f380d707ea0b4c2ee8dab06c10b4e2ae83b5182a373452082d3146d026630088490c620d1419b8761039a17a404c811f10ae1d8c42081e70b26035c42e89a70b1a20fa1b0cae9162a30546e682d38a2e308204cc5ff0c0237fa022c0e7008a09ac1b082d301321364264867b10ae18042c9885d056a216410d8561155d19ee1b084c90bfa039c022826b013213642ff887d023e21143b082d303ba0c7419e84d901ea179c2f6860105ea0bdc64b8493092e19ec5ec81fd0776017410f467b8c6a17ac5508aad0c722ac420b84f4899317f42ff811d060a247a04cce87163203d42fe80990f263a2c2af409985a62aac7438b11163203d418084c9013237b456044c997b2078c44d40999d02290c74180e30132328432d8d2315a50d86135804501ce0d82258c60110b626742b189a086c30d842fe860111d90d8607a85fd0c0213243b0876b096236ac424867b0c0217fc6ff863502f2291c1d5804b15fa0fcc1b0467b8c022392258c601067a17fc6ff85e70bda18c43f685d50962072c0ee82f7046e025c433811b114512c630082b504360cf43b080f50bce17b42f5878b155e19ec523806b186e2fa4709838b003a006c2588cb704660bea3c5c60114a11dae2fe860116323a1c7458daa899303d42fe860109b22c647438dab0ffa3a2a135c60103ca238204ac11d01290796434817d023e214c0f18894812b17f444181e31161011619e804503ca05b407386010992061c0c28a430ed60b4c55588690436047c12d826b012a29823b5c60111c1132630088e10bda179c17b81e50bfa17fc49583011362047c0f188a883cb214c0bec8690c02047447040ff873a12c204bc1e5156e0b9c54240458bfa01142e78570808b0cf407a80e70bce17b407f8d771af6058417a8761051e325c26480450ed62f640be404580da1d84073804502fa03d42f385eb076a012c1d08b11094e2c0c3f98a61082a07cc58581a3012d05f65218a4902fa28e23b5ca31076a2aaa264c761192e0a3c03683f50ec215743f984c90f121d1c38a81790076215c42a807b0a6619942c980e30dea1664212467b82f20b4c42444c982f217f442f40ff81ea039c2f385eb0ffa03fc01d81790cf62c447408e8701c601dc32d86db0242129c58184c9082a1d94585467b81ce03fc0bc84d9063b17f430088491332217a0f2c2e505c62a0207fc33d01fe0ed451c8e4314660b8c1ce8a33149217f43008a3d0aae27144c084d9133105f62498639148903fe2f385eb148632c460240e78bce17ac25981e502fa1dac3c58e8703d60c740ae87a301ce03fc09084a70a4613262fe84c917d215c2264c6310bfa0d1467f85db0ae104862f486310bfa0e2c2b880d717d233ac1a28c8d0bb5) (q (ReplayFast.packedGroup 6 0x1a843528bd10dca2cf40a944cb86f6101c1d68b4d19f21b845e884cb02da159c17289a28acf05542a5c1c31345132e1d68b4d080e0dec1da8b5519f21b845e88bd91686132c43882df067a2d2c0bb81c302a9132e1bc8e68851703bc61b80ef075a2d341bd840700d6007c0278b4305162d141da8b55076633e45a986dd18ba170c0728c470de6109421383d7112a14ac5ab81cf082a27d43b4849b8ae636d45a3428b914e155c3718c291c3106e64c58b5b030a0eb45a6834909960dec2038a4b06fa1b8c61481b916922f646588b4305be186c19e8b4b05162e745a282eb178a17ec24d84ed8c722d5a0dccb5b080e0dec0778185075a2d341a4837d18ba1bcc20f81cb133a170c07287e716aa109c44a85290a5607cc5ab84f309da06e21bdc47b06f62cfc265c1cb09950dee240837a899703bc0c28d0b02c90dee1da8b5486cb0d241fc87c70102084c2a58b4901ca17241bd8555168a0a74265837d0ace105c5a886431ace0d922b3c0ef00d632fc06b8b3f039e22ca265c54b00920d2436e86d706ca2d4437286650dc61c943818b210102084c20b8b490b92132c2b3470381c601e2265c55116b615545a2829d00de1b943328c5d0f8e0fe403480e51a82266459080ef01ae06ec0e68c5f04fa2d2a1bdc82d06fd084e040800d16aa0eac5a68349031a03bc1fc8bd916860d840248213168a30dc00e8bc0810300345aa83ab169a0d240c68b5b0d6e16fc5a48bd91231003600683790966157420f83b6801b1f1c077806b07f201a4028899f001a0d345a889a70102105c4d4855506f62d1414e8cbf01ae2cfc0dd81cf039a2d5c5a5852b16522d2438186870c4205dc38284ca93530fe44d449a780a20fe45ad8551134e26a61c1848118762cfa4d3c5bf0aa2269a4cfc99f16b615446d985bf134f1b8c3928d26933f03bc1fc808106fe0df42aa847b090211f45a28b3f16ae0a740e58185083a380a040c7c701de01ac1fc86e10dc631745e88c290de602043818b49133e2682381c0ef00d60a4c7098dd701ae32fc5ab8b4b03922cfc6dd82e50d750206370870301de10745ab847d0a56188404084ca93470cf45a549a181ca1724213499f8a562d5c0e780d704ee0a6414e8b47168a07ec2aa8228933b1adc1da8b5893372d541d58b4c933302245a88087168e1adc5ad8299082e26562c085ba923315441b08db3105b20b42b34721810e2e122b5c3b316b217042ab840707622d54310856b0e421b6c61c891893170ecc5a9498993121acc65349898aae101c62e869f12330dfc484c01317cd22c6072870b851239c2369c3e3133d16ae1ff83f916a22d4c0488772862f02b42a9869b0d4a1b4c18b857711622d4218bc5c10f8e09ec67783fd08122d4c5ab8317000a07ec5a382970ee6197c59043178b82154c13d8c7d0451094e13d8067178619dc15481f503f61c2c12d8b470b5636bc5f28573062e094a3fdc55312121fea458c1bb016a22c420f8dc3082601c42e0855304f636f45a3869b0d4a30e4369865b0b5615cc3c783e3169a35041cd8b20916317042a980b5037609ec5a986b7169e01c4209835711622d2c48c8dbd168e1a6c35286f50da61f9c2d583d70ae60f52458c1c7037e22c45ab491996a61adc5a785c112322d040de81c1167e2d5c4c0c4a11b6d24662a980b509e62d5c0e28b3f0216079c6ed8b470d361a9437a85178a2e109a484c00100162e5a337c08907ee19ba461cc7f167d230605681c3167e12840e8816d030a22ee03e8b20916313cc5a048ab967e371c64846e783d6058a35bcca70aa209fc2e180e507f21acc35786b718ba1b9c37a8db30706321c3f38427068e0d3428a857307ae2d444fa8b5691531b8c3318c491b65197e32f8078914f155c1a48407070922961fe80e30b86343c03e486990d20ce465648a385ae302c439c05902792186432849f8b3a21ca24ac59910c1123624a848d0bf5126624c849f182121a603780c510d20d5c6db829d046e05845e0801d112d226e25285fa912f2f746bd486990d2219a44ac88b16ea0f7c5a9488b87c20f645a8488984fa1f8a43ac0e31792190a434c29d083616ec2c485f7041208e40b08d7a90cf106c5e080330719206e0d9881a90b72c7c58385571589210e24080e6908301741bb481b80a6050a409c6f108490f9e02b85ff07cd20361ec86430aee1bc637886e90789200e02d814287cf0d441f3464387b2190a3ffc5ff003a32f23fdc2890cdd09ce33d82728fe7198403d47df81c6109c64280768f3f039c2fe879f1d3212dc499479f8bfa17fc25a84bb123d1e76240847d15211e663cc85530aaa2c223cccac70aa22aea3c9cdf11bda09ca3c8c3e50f1d1e2e0ce8e348eff00441be47718bee15fc5fe41a18992035a088c11103411dae048808f0b111d863b084b70982204a3b0c7ff0976200a3a2c43517451c9e22584b708c919ee00c802b043d132606480c5012202346b844b181160064047802b043e09b21e5c56b0e4e1a921b0cb430a962d32169c527059f13fc27d426b811e02346c0424f88aa13f20acc12502b213440c741e58062116439a80999cb613d204ac04b04920b3a025c035033e26d2023cbcf1afa0164127404581ce17f42ff8601008a02643c9804b012a079416984b1008e2644436817102f2046c453826b16220ed4520426b8c62) (ReplayFast.packedGroup 6 0x2040e58051169a06ec5a4828f192e05f4397841316aa0fb444a8e6e83770a84040801903722d640be8cb118762d54178801d073618843168bc116a617645ad85bf1289020600c8567169606e45ac8b3f03762d5c040841916aa08f41728212847b006403580ef039e1f1c06b829d16b6325c5a4808116aa159c5a586c30d661b0433e81cf03860b940bb8ca702aa2d4c23d8918837708f40dd428b8c722d6a11ec01908361c145e0421382ee0c1a0ddcb5b0032159c31c8b4a80a30eac5aa81b916b20e9c1ca8b53001a2d3a00ccb4503722d64077801916b606ec5a4821317b230dc5a1805106c235742df8e6907362d4a109c1b916b2154c144816d031a06145aa8b3f05ce08f411641bb83722d642a982890b8205f45aa81bb030a2cfc31082e7079608b20ddc213169e06e45ac85c118aa0e545a183611ab900665a281b916b200645a4817d16aa084c5a781bb168e0a2c62a839506c21c92145c1fb04f606e45ac816d030a2cfc1738227047b1a843628306842706e45ac817d16aa09ec006855516a60e9c5a68213030a2cfc24082e718b5084e0dc8b5902fa2d540068b53074e2d341a4855504f603bc61b8c55006e2d0c1b081f706cd05f60dc8b59031a0ec462a8b53073e2d0c1b28b4e803306e45ac801907622d4c1cf8213169d00661498b450f8e03bc11e833d05e605f400c423d83722d545ac862f067a2d2c1718621120106e61d08b4f037216ac5ad8b4b047a2d241d68293076a2d345aa828b168a0b8c00c8cb1167e12040e182510d0e1b947198cf907ea267a00cc06b05e6072c0c28c3b0032006c7098bb102c90a2e2e78e43180615c211ec23d07f2262a11ec3ad169a08f45a2882d06f633e414586e3167e30a439145ab83722d6c14f85ab06f6159c5a283ad169a33e43718c29067a2d2413d828b167e1c8e658818505be31545ce8b428acf159c5ac83a1169e08f42b6c33d1691159e39180ef186e06345aa8c3b167e0a6c0e6806b0f8e15b406b8b4f07ea12040068b5317e2159c5ab86e1038a2f4412882df046d0d961b2800d13351c8e00e8cae8adb01ac07781cd0f8e0a6c06b840d16a6106c5ad85bf08322d5c1fa833d1692039458486210a56109c37987230ada37a41ca836096530e5c5a942a58922379a128c48102ee05520ddc41b01de01ac0478df905322d2c06b8cbf050e06ec0e781c9167e2d5c1748dbb16521a1436886b518522e745a181ff167a2d2419783090b7209442de825b05492cf60ef8bd896533494584c39f16a92b1e3e385550aa62d3c66a8b5a95430c340c94a9983860194174862918be318434f800f045d18a6004800b0c51298659f8a5185da2d2a4fec39116a927d60fc82810451277e0b18b3e8eff11ec243877e8fcf07140e08b3f168234ec3f38b20938b00bc65749b589422d5a169c1db0b020b4a4d8c6a3168926a62b982588023004400981510d0608a24d3c6e10dc62f446148151001e08a24cfc5550b72173c5ac499d80d603c406b4999830e2d52459c5811c210a0e043828318bd02de0ad806d02da0b7c1fa8185164222cc4cc8b4f07fe101c05b8b5116b62d14048829d01ad2666036815d030a22cc59080b107ea056c0b682df1b6e33941c68b51169a00b42018c3101ae2d6c32d829d053230e45a28c25168d246629c85268a6b104429a8526916705746e183f9114f0fdc5a78db716a102de05880b707ea0ffc2038b5116b6024406b8299168e07ec66f82269117061c63b488980de292c03a8077168600dc0fe803f006a0d4c5a6487182da05fc63b8b54810301ac07783ab039e2d341cf83b1169e2d4c1a483f9076a2d643e38081083a035c13b8299053a2d1c66e8b44905b09dc13c827b168e37bc5a247e780d22d24072803d00f2196c36d8c390fce2d1413d81f71162089c5ad82df083a105c5ab8b511bbe1d940e281c108f62cfc6d88b408fcf2d24072803d00f2198c35a865b0db60fd43c68b5b083a105c5ab8b5101121d9423d848708fa2cfc5aa81871d0a07441768b41169606fc444478d9692039413f85c31be20a9c12e8b468eff05ac59f4705805607f45a18705040a0e845ac839506c21c9464b81fd003a2d0c38281df186d1c965a38b43169209b412e88d08e0b08145a3820f01e22d24136825d07420e545ac836111a116ae20285ab16ad132e2658b4502ee1c1403786e10dca2f443328e0f02a605545a08003015a070c0e2808d00ee2d2c5ab8b21053603bc11e877319fe2d640408b528e0b132c5a281770e0a2c8407080750cb619f40a98155002202d41be47058e0a08f40068b588e0b01bc5a98567080e0ffc2028b5b16a22d5c14e809117e1159e67c83a71699132e0bb827b05ce07dc5ce8e270d421a945e886e50efe054a145c23d168a0ed41d68b55169a09ec0bb82e707662d4c3c686e10dc62f446148153001e089a11ec2a103722d6c077806b06f20a746f88233046e37a41da8b47003a00ac1658b4304da2d5461b8c3b04ba2cfc24088cd095233fc6bb41b986f6167c0dc8b3f09962d24145816d0ace2d1413f840701de0eb45a68cf90dba1b8462e8c4717a21bcc38282df05ca2edc5a58b47039a0a6c60c8239168607d412e8ce304791c16035815302aa36ec0dd81c3038a02345a58b5705361dcc06b8b53082a222c3f3456784fe101c2ab82e7045a))) (q (ReplayFast.packedGroup 6 0xfd41e3834d06962d3c5a6839507222c8428cc51900f919d61fa80fb005e106c20e8417169e2d5c5a88e55069a1f7a252c707168a019c0858b41010a043438280fb005e0ca40df86751612260434584a507ea106c20e84170cf22d3c5ab8b510dda39541a6830d13520f1a252c0290046072406b89810d1619d4584810b168206fc1948707168a043c08680fb006200bc22284a516a21bbc4c58aa1168d12960188675094a2cf45a78b0902162d040428705037e1c1c5a28067021a043c01480230392035c22286790dda0d342dd8573078d129633a8b0902162d040428705037e1c1c5a280670062043408780290046072406b84450cf21bb44c0868b065203ec0178a4b16ae1e1c5a88e55061a2d1c4c5857f0ae617ec1e3834d169e1294128478796821bbc1ea850309ed1bbe03385730b02288c5a34445949611145ab840508022d3c5a882510dde226a222c1c914962cf45a783f916a611141ff8b50888b16e421e84450f0e17ec2518526967b128412849818cea2c240858b41037e1c1c5a28067010a1c140118029039202e41fa80d7167a2d5c5b983f907ee2d3c4c08b5096e719d40858b41037e02143828707168a019c58480b90052008c0e483f50e192cf61fd8dc29613008c01481c901b2038c06b841116a519d6011802903922d6c33a80d901c6035c5a9840f09d926a62b9898b168d19d65ad810b168206fc3838b4500ce0214382899f0cee317c6148c5d135211ec5638b4f0aae0e140098674958f128427649a989da1c1c5a2806702162d040428705037e267c62f8c5d0cee30a40188d15169e155c171822f99ea08ba4cfc10d02161024203840316ae2d3c5a88bdb1b6d266e05c868b0325262e1908258923319dc3688cce8fbf0f1c18489a88e931ad41b3470d9b86035a384c15717a61d92382c2770e0a1c1e017823285a7116c1694705968a09ec5a486f1850e268a377c4170afa378228cc17f16a9123629583fb0dea1c344d08b5907262d341e58518850b2c8429583fb01c60a145a4848d16b20e4c5a68c310796196c3838518891b038c03e841307f6038c33286f5084e16f42df84af16b50a16590852b07f6038c1428b4d07262d6403e8c8513410a1659080630a560fec071803f18620a143ef8c6316960f2c2de85c305062d6c7178b46879701c429580e30382071c5a08b4b011a05fc61886650dea1c142098dd716920a16209803f0a560fec3ef85bd0b86339c5ad420980c614ac1fd80e30e2e1bbc382835708263384384420785e2292c24c8b57040e08242468b5b040a2d1c142808707fa038c1c983a1169a2c8403184551822129459f8dc7038a307c61842f180660e346db825101860fd420c8b5116b62d5c0448919168a08145a3857705e20e741d0839316aa2c845a68dc90a560d2c378874885e308145a3828503fa2d0c5ab80e316b20034590803d079607140e38b3f05e22d2a48cc41916ae0fd40fa891916b216fc1cf83618aa60a2411486a50dea0d8248cc39d07420e4c5aa8b21169a3724295803f1bb9201e2b8855f16b11fee03381fb010e038c1718c2b184a2d0434f8dc105062d5c0e18b3f021621c403e4725968e34445a54327851a0c9a391c5571be22d12382c0e3083e2d4444a83f708451b0e1498c688d531a9461c86e50cb60dfc003807a8ca7194c0e389a28ca7038c2038069050a021c38b865b0ca6155c5a28ded0d51194e0438285080e038c32946c18e722d1a354cd0d168508fe07181c9001a2c843548b45051e37b46f88e0104660aec5a18b47083a10540fa825b007a2d6c5a882850aee1aac11f46a9801a2c841fc80e300d207242ab8b5b083a0a4c2da8cf30ae62d2c3608ca101ae2d1c04681fb0d522d02360c28700da2cfc343c1c30d4518b6043825d055118866188b4c8acf0e4c5a640e381c60e7a0e4c1c9073d0eae1cc8b4e864f099463d41c9864e2d140e581c9039a2cfc5a08b4b05d20eac2b38c6717a200143f945c585121fea2d5c0e1073d0d9e13f83668acf072c0e48b3f187a2d02197c0e104fa3984197825b04ba2d1c1848bbc864f003459083ab064d145e5e8866100f9132e6f48b4287b700340b98b2087970fec3f14327875a07345a581c91682081c1028b47064e0c340ef884c875b034411943ab83960e9e0b98b3e8707121c1c1439f801a2c821bdc26505750d9e2e082aa86cb0e3c5a6431780e21f1c06b8dbd05360a445a38b451692021c0fd8ac701c20c5c70f436185120fd420c840d08262d5c5a98b5101c6145c33742f1805e1f1c0eb8a4b0536082410381fd05da344c5a1821302c60fd401e847b02da0bc45a78e0911350bc62a88cab0705094620d838c847b03d45a4421383ae05aa0ddc0f5197d06e61fc803d0e06199437a865b0db6038c0dc8b5b0b7e15442138d3518ae2d4420a851516ad06e61fc803d0e06199437a80e3082e2d442e283db084905f614e85b881df0a7420d85b481030e845ac4051869a0dfa00cc2e5167d00360dc8b5900a22d3c0be8b550032159c5a58621001a32c459f848105ca240440388f4801b06e45ac817d16aa18840288b4f001a2d4c1d38b4d0032159c5a587c700d60b7c0408b4306c203bc59f82f10c5a24ea077c1c309020944265868716921b9414787cf17e22d5a040c019009e07f47264051803206e45ac87c701de) (q (ReplayFast.packedGroup 6 0xa6c5a38b4b05ca0cea08ac0b9169e0144017840716b60a7411c82cd08b60452252c051167e06f404287050d020e7a19dc051167e02140de870500ca2462184c3f507f21c32129c40d16a5069e02882e7167d0546148829716922d1c2d58720821b1ad472c410b80a22cfc011802903920c2205cc051167e03ec018810d071a11ec1298b53072e0e6c5908dc7017202d40588151185e069a05cc031021a094c5a9839b16420e3c5a6803f072e01446e3838d08f62cfc07d80b916ae07140a88bd10fe502e61298b53021a02e40288b3f004600a40e4810b16920c2668080f91696325c1748b44821704341298b5307362c841cc8b5900a22cfc0118029039216ac08581c31696370c67f831716b5094e018810d071a014459f8705004600a420f80e304a62d5c248800d1642371c18480b5038606f45a58b411bae2d2419d8393169a30c433286f5094610942798894894716f42e18cf316b5111601f887507b713cc5a8433b9642038c5ac807d0b92198c33286b50dea0a9c2ce8424861300c4086838d04a62d5c2488051001a2c846e380e308f62cfc07d851702a1094e0718051167e07141fd839f021700c4086838d08f6014459f870501f6094c0a8810b0dbd094e02883a6821b02e416f8051167e00bc06a823905ce2d1205cc051167e019438280fb01720fd420c8413081a106c5ab8b5116a62d6c0e2808901c619e463086f508fe2d541c8839d169a2d642df8642817301440868bd10cc2003459080b9168a094c5a482ef1b8e0e446a08b4c85df16ac03e42d387262d620d3c397071e069a129c02f16d102e60068b21021a2f44330868518521c140b48253169202c405c42538e0a054a0d3cdc70c41054e0a9807882d334fc0a9c005044d04360288b3f006204340e28b57001a2c841c68051167e03ec23d84911b8e054a086c051167e03ec1ed814e8173014459f80650e0a03ec018810d05260a3c148828d16b62d145a58b470386021c05c8c5f01c62d4c1cb839916b2154c7058c2907361a145908dc71a5d043e3418e0a821b008c01481c91925042e5e88001034d006602880188173312c670815680cf1a343688d1e80a301440338b5b053a2d1414f8b4b05322d1c683805100ce2d6c0858b41053e2d2c14c8b47061a02e407d808181021a72033c10f0d3a01440338b49051e2d141488b4b051a2d1c0868b4f05c61cca086c05100ce2d2408582911696043406a8031071a2f6c276410f82162d04028806716920a445a5828d168e0c3405c80fb01031a240c9406780a20354018802f00ce2d140408b4f071a057c11a408181f6042c5a0805100ce2d1414d8b4b052a2d1c18680b90b560214382800d1642018c203899a80cf16ac05c805102162d040428705021e2d5c2048067164205a45a782530aa60202129c5ab0e422d1c14b85b3169505a64c4856b16a5019e05c806702162d04042870518be317433b8c290392094c5a7855717ce1d44009800505be0e14620847b02da05a2129c0b902162d0404287050fc6171401f856716b1043e4cf80670b5602e4028810b1682021438280310cee30a41298b4b0172042c5a0808500a20354018810f169e155c2d9425381aa0a5c5a381fb17ce043c5a740b980a20354060810b16821c140188023005202b40e081bf16ae2d2c67f800d05362d6c5908b45021e39c45a7405182162d04018805105a62d3c05c81c116ae043e250838c817300a401181c900a2035c6e180b916b606ec5a485c307fa03642528b4b0e0e2d140858b41010a094c1698b4f021e2d4405c8b5b0e0e2d140858b41010a043438285531b6e2d6424b8bdb07260e641d08b5516ae2d345a9820916410b4e05c8b5b0052008c0e4805101ae1c1c5a2870501b200347388b20821f02e45ad84030052008c0e4805101ae03642528b4b0e0e2d14033810b16820214086870501f6043c5a782d302be2f6c19d8b570612070461a8e5485a7043c5a7805100620e32087c0b916b61c1c5a285570ae902e601480230392014406b84a516961c1c5a2810b021e04340188a4b0cea15f45a880b9088a17ec2bf8771168e0b7c0af8c250d3a1ba42b640b980a216e42de81c9021604342528b4b0cea00a401180d701b22d0438280fb05de02e419d830917d22d2415586b10d1239545ab84a305a515f62be8581017217ea33ac051094a32345a545758052008c0e4805101ae03643838b450e0a0ffc0068e1d164115b62b983c704a20d345a740b985de2ff2028c707168a02e40288b4707ea019c0858b41010a1c142b68b4f0832104c20d8b5716a22d6c0e08d4f0aee19e432d86ed0ddd15b63838b45017201445a383f500ce042c5a080850e0a15b45ad841d082e2d5c5a881c1069a19e43768575078d15b60fd83f502162d043828be70aae1a9439086e503821e1c5ab834d082a2d4205cc4a51696003459080e10ad901461fa8707168a042c5a0870500a207045ab841d083200345ad8b4f1ca62c82028c3f50e0e2d14033810b1682021438280b90cee317c33c868b18523174376867516b601442098b4f0aae24243c3c3f506fd01460858b41010a1c141fa8707168a019c05c868b0cf21bb433a8b5b18be317407d802f16a21e1c12c83091caa01423c3cb5107ea021438280670cf21bb462f8c630ae61bba028cb5708322d3c2ab80508ddf) (ReplayFast.packedGroup 6 0xe442488b4d071a36dc1ce803f005a2d445ac83071692172443a4307839232620c8c1910cc21b14060817f046e0b7c183419181b206420bec0c11bd22d0c1cf865b0db603046f48b43073e198c35a80d9018602ec1d3833b07062d2c5a4827d191605f21d3c0c11bd22d0c1cf86650dea196c35380af16a60fe43b2837d16a20d1c07a8b43018603045a483a70b6a38bc24d43a796922d0c06c80c30b7a10941eb83d51166126a1cfc03d070b036403c4383853a01bc23e8b57083a374a19dc019039211ec2408b3f05da05aa169c27b0b5600640e48c630d3e01f40b4816d1b8e0a2e16f8162850726841694073969a00fc20f84b300e6128c43a8b51078208be33284b304f616ac6db839308f62d342468b5709422cfc0c98b4b094631fc0de84451681064e59f81c31155055e5a38ddb168102be0578b490b562d642e6841103920ecc1cc83af074a2c845a78b55169a05fc03e81930cb61a9c36d8c3901ee08bc5a28283168e023c70d8cbf02ae2cfc05a877a850703dc20887d1167e1f1c65f422f839201bc3b48de90b6a2d1c5a185731b69064e2d5829f05320a745a58b47168a0b8c6128c390cb60ecc590819182fe01f20abc06b00da03e64618b2081630a7470040af88222d642e684ae815b00640e4847b08fa26640b240118f8e16ac5a480e316a60724039810b0e5e2d3c05880af167e0e9c008848716ae32d40378b450aaa0b9c354822c80230e9c59f87c70b562d240718b53039201cc085872f169e02c405680af01f22d5c65a806f168a155400889a706fd03e61d38b3f0f8e16ac5a480e316a60724039810b0e5e2d3c05880f901720e0c0378555168903e637086e517a2199407c8ba482a31f1c2d58b4901c62d4c0e4807302161cbc5a780b101b20cf45a58151168a01bc3618cb509da2d6a0a8c5550d5239ca085cb210b562d240718b53016200640e48293051e0a345ad8b45168e154c34d86a50dca042c5a78db31bc61aa41a4847b02da2d340b283a31b8d042e59085ab16920a3c5a2829316b6154c1468b470d3630e432d82911696038c5a9810b021e05b403d803f06c9043e00c81c9158e0592085cb3f0b562d241478b4505262d6c2a9828d168e1a6c61c865b0d422f441488b4b02e634cc07cc00300f502e60e480d901c62d4c3e385ab16921b0c5ad872f01ae2d3c2058db3069a2d42015c6a70b3e072414d8df1168e15dc05c8b4f1bd22d0c6da8b49046600ac103872f16a502e636a873880cf1b54360834d08061b6c391837e80a303e4361401981722d3c0338b41003210141ff83db16ad0066085815716b608bc00c8b57021e05440c98b4501722d3c0288b3f00ca1c140118029001a384c5908b490ce6064437186e5185219940b4814900f9064605c8b4f00322d5c0a8806716821d941ed4157821600645ab8157169205440288b3f03262d14087870501722d3c2ab8a991345055e05c8b4f03262d1400c8b570216008c014800d17e22c844588b52821705440c98b4500322d5c0338b4100a22cfc38280fb09e62d44044810b02ae2d6c14f8b4b0386323a0abc10b00ce2d0400c8b5709e62d440a88193168a02e45a78051167e1c142ab8a9919462d2c2bb8297168d042e06a815100322d5c0288b3f01f602b407185ab16a62d240858293051a055c5ad8b470cfe1ba40c8415183262d1400c8b5701722d3c0a880e30b56043c5a98b4901aa042c149828d16b62d1c2ab8e0b166606420a8c0b9169e014459f848116aa11ec0c98b4500322d5c382800d02a22c847388b5a834f054c1da8b2083271c1c14a8b47010e1c141478b490b56014459f806505362d2c0e186790dda0a745ad801916ae06460338b4101722d3c279873916a1043e01180290392036407180d7081e2d4a00cc10f168a27140878b45005e06445a580b9169e03ec0288b3f00321aec625810f168a071424380650e0a31841418b47052a08bc145410f834e064c5a480b9169e0e145ad8557021e014459f81c5090e1c1407d833b0c523182087c0b9169e014459f80fb051a0a445a38b4b05d2043c35d438583262d240288b3f038a02e45a784870e0a03ec1498b09045e318417489a2845f019c5a0802f010e02245a3822f16a1064e0c9839e861b160473643098aae02020c9c5ab032508be2c0819f04b1064e0288b3f0e0a071435140819aa233a41c240678102019a08ac3f91b8502060408b5b022a2d140288b3f037a1c1401481c905262c240c9899d0d462c820c9c08116b6014459f81bd010a02e45a780650e0a0fd420b841d0cf22d445ab86e5069a121c1be406780a22cfc08a8b4505ce019c05c8b4f004600a40e48309094a2d220a8c41d1bcd019e0408b5b022a2d140288b3f037a03ec14f829916962d1c18680670325020608a8b4500a22cfc0de80b9169e1c142ab84070ace02045a485ab045e0ba40a88b4a8103159c05c8b4f022a2d140288b3f037a03ec1468291168e2d2c18682e901021cca2b3c0b9169e04545a2855700a22cfc2b382e70675159e0288b3f022a2d14173822e8a2f315c5a8422f81722d3c2038051167e06f4382808500ca19e43728677185204545a28557045d0cee05c8b4f00a22cfc07d80230052072406c80e301ae2d4c207840b16ae1cc45a84115805e04540c8c5ab16d22d2208ac191022a014459f8707052a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6c3a488a880a301bc00885ab054200345908063039201445ac87c70b92035c1fa834f169e1adc5ad81f5083a105c11c8b5716a20b7c19d8089015a2cfc1768e49169502b624387090eca000c087405180a22d3c00882a1001a2c840e48de9168600f438186630d6a1e3411981f51c01017e13c815280a300442d5800d164237a40aa8b4316ae00f41fd805116b6170c02f839d16a901460e4841b1c0100460068b21169202b40088b5300a22d14147820680a300445a98b49015a01c4028800d164207240588b4301c62d1c34d8c390cb6042c0a88b510122035c149829116b62d2c1fe87fa82a302c45a180e3168e2d24028869b1872196c085801116a602b4038800d164207241fb87fb16960a443e080d6821700445a98b49001a2c841fa87fb1345038e0088b53169202b4038800d1642072465081511c2e104c2de8b4d16a2033e01f8874816300445a98b49015a01c402881c90162196c61c89f51c322d1c5ad841b194102c60068b21007a1c0a008cb49015a00441cc8b58815b00445ac8b4f016202bc5ad80ad168a0e945a68349019d02b605681c9051e3802067c40717ae1d4c0fd8b43064e2d1a058c0ad169e01440e48b53019e2d440588b47011e328464b8b4500da2cfc0068b210a961bc432a40b1969e01440068b2116a6033c5a88c570dc630a4058869b168902c65a78051001a2c845a980cf16a2315c36e86e9015a0724058873916b5033e5a980cf015a07240488c97168a2d3c028810b16b6038c7168b4681c70fe40068b2101c60a0470e4151851a0dea067c0ad0392024464b8b4516a62d3c0088b590b9e042c5ad40ad969e014400880ad019e2d12085c28902a1033e06a80cf0192072419e8b4b050e39cc35286e502162d6c0a88b53196a13b20a8c00d1642038c738410b801a2c8405784170a2e2d4a056c793002201441fa80d516b200345908d0905762d6c2e88b5301c6193c1708be7168a042c5a1803d1a6a1c0c32d86db18ae2d4420a80ad16ad042e6cf8230815b121c0568b3e8173107c44a887506961c0c2d0865b0daa0f1202fc52b1a1e1c0a028c051168a00445ac81c900be173c2e88b5b16a60a242ab8b4f00e2042c650833d0171042e20c841316ae2d44044820880bf01445a2801116b2017c68482bb16b60a441468557169e02e65a38b4b00222d640068b2107322d4c1fe810a80bf01445a2801116b20034590806303920ab405c8b5301c605445a7807107262d3401f805f168e021c14081fb04122d5c20c80d7011a00b40488b41071a2d4425083f7069619c459f420987262d341ce8b55001a2c841e5820880bf00445ac839300e2003400c81c904ca328402f838707160bc45e64151802201445a280b916a6038c12d8b59001a2c8400c81c90aae0fe411f8b5b16ae201c0a88b471cee09945a88b43007a01e432d86db0eca11ec243847d167e2d54274816482a32d5c071800d1642018c043828103f60cf45a581c70b6219dc2b98ca482171c943fd40b996b202bc5ad8557075501460088b591c8601445a985d1100e0ebc601405180222d646f88b47039201445ad828f1c0205445a7800d16422f143298b57047e10542c48b510aee37b45a18e431a2e0ad44748c3f11a901463c98d088023003459081c90f8e004405c8b4500de0c1c6f68b4302a22d3c2a88b5b00a2042a0a8c28f001a2c841038252817300443e381c90aa615545ad8b4f0526282a008c0b9067a0034590806f168a01b40088b3f16960a1c343410f8dca199438140b98f8e003459081c901722d14183828f1bda2d0c0a8810f169e1cbc1038b5282a3003459080190392292c008815102da3a140b2817f0c362d5424781b9982208ca087c00d164200f44178b510816042e0dc8b5281730a2c5ad87c7001a2c840e482890172328406b8b4702160a4434d8b4b1872196c0878b4f080e3872087c00d164201f403c816d007e043c5a683911b8d02e614487c7001a2c840e480d507ea02e470e8b4f0e5e10642098b5316ae2d442df866f06c207040e381fb16822d2c5a3831b1b9e07dc5a140b9801a2c8400c81c9002202e40a886e302da30a4678816285171f1c0068b21039201441498b5301ae038c1fa841b082e10745a78b5116ae315c0448c5d105e00f45a18ded168a37044d141a7936a2cfa0a9c25d054d01a65a78b4504f601a407183f5003207244c48b5b082e10745a88b5701120d340a98d570cee1c5c62f85551852196c62e8b5906fa1dfc23e82df034e2d520a9c0190392071459f800d015a2c843b286e30dca30a4332807d02a605b414541f585422d6c20b8b51083a2d5c1a6808903ea01a407183f50032072411281fd040a2d0c5a3827904ba0e0c316867718be295c2e486ad18ba36d41be837f0af21dfc2428483090e156c59f830b14a10e0e06a81c906761f9a1a7cb490b9216ac20d841316b62d4411981fd040a2d0c6278b46867707140e38a60840f05545ab83fb01c637b45a1803d0676106c2098b5b16a2081c5ac85bf00f221d43328b4d0dea109c29589fc840f081c119433b81ea07247004155839210640aa828f01ea38020aac33b0832292c5a4834f071a11ec2508499167e371c177865b0cfa08d411982df053605540e18b4a869f038c0198347069e0d5c5a68b5107ee37c45e08b4716b6170c406433b8832) (q (ReplayFast.packedGroup 6 0x2e00c81c902ca07ac002c00d164200640e4801100d22d3c0338b530016001420c841b16ae2d6c0e28b3f005601cc0718b550a562292039c00b00d22d3c002841916ae07140868b3e8057002c0348b4f000a10645ab81c5167e00345908019039205b40bf8165092e2d52002c00b00ce2d4c0348b4f00e200ac5a28011001a2c840e48005167e070c0de81c516962d045ab8dbd011a33fc5a38b5b0b8601cc07c874c80e701a45a7802b168a002c0028b3f03862d2c0e480711b7a2d1c03e865b18721f42002c07300ce2d4c0408069169e01c4008802b168a09ec0068b21003207240b5816505be05b403e865b18723094113822d168e00140478db719ca035c5a88b4d053202e45ad407d801a2c84177801080e702dc5a5800b00ce2d4c0408069169e01c40068b21002200ac5a285ab0392043459f81bd038a2d045ab808d092233fc5aa8dc716b60c5c03e8b59072601ca086c47b00ce2d4c0408069169e00ac5a280110b560034590849709422d545ab817f0a560a141698b510de6108c1418dc8816f002c0348b4f0386071c0d3400b80ce2d4c0408069169e01c4008802b168a09ec0068b210b5607240868b47016e2d3401f80b10fc6196c044800b18722d4411384131b7a0b8c5a540b7821a2d1c047808100d22d3c038801100562d1413d800d164216ac03181c9016e317c0448b510826035c14c8b5b00d22d3c0158b4507261efc2a98b58821b0204008802b168a09ec0068b210b56018c0438c5f016f0034590801100562d140338b5318c602c45a68069169e0e4416940b1807e1c0a033c08100d22d3c038801100562d1413d800d164216ac03181c9081a02dc3e380d705322d1c043806718be318c0584067816e01a45a78071081a07243e380d7053e2d2c14c8b4700562d140e381bf00ce2d5c5a08c25185a230205bcb5b00d22d3c008802b168a003459085ab07320e5c1698b590d660d9a040c069169e01c4008802b168a09ec0068b210b5607241fa8081016e064c6e38b4b1b7a2d1c0868b53021e2d6c1c78b4d007e01dc1cc865b16b230e42a9869a821b04345ab801100562d1413d85ab001a2c8404080b703262d2c0348b4f00e20ff41fb8b5b16a2024467f410f821a2d5c008802b168a09ec2d5800d1642020405b8193169601a45a780710f8e33fa086c01100562d1413d85ab001a2c8404080b703262d2c0348b4f00e207241fd840908022d4c5ad8b51053e313205bc069169e02dc5ab83fb165102de0348b4f09222ca403488a6810301a45a78071001a2c84008802b168a00640e4808102c6059416f84a116ae0fec204840116a62d6c5a88c4d05322d1c6128c390cb602c66a08364810301a45a78071001a2c84008802b168a16ac00c81c902da02dc0b584a116ae0fec204840116a62d6c5a887c7189a01f466682990e4901a600c81c900d202d4058808108f6059405b816a80d300ac5a2806916a602bc008827b001a2c842d58e1c81f30b7c00c81c902da05244ef40e3830e0592057c557015d0206058806d01020ffc0718b50810301a45a9801100562d1413d85ab01020c24057c555015e2d6a071c06916a60724626806916a600440158b4504f6003459085ab1ce22d6c05782990aaa2d1c34d86a518721b9432d8381000e34fa058c01100562d1400680f880d30de4008802b168a09ec0068b210b560724458806907f22d6c70e855516b202c45a3808f0532035c0368b3f01c61d74031871718be1f8c339865b0d3e001403e814b044d038e0e1810d169502c60158b45001a2c84008827b07f216ac70e855516b222c45ad837900d200640588b4b053e038c0868b3f1a2602340488b4116a207041a68b571116323416985730dd60f1a086ca4b037a07145a08b5719e6172c277863681c700ac5a281fb010e0fe40068b21002209ec2d580630032072438b8c5f0ce6196c34f847b00fa089c0b6814b01c502c60158b4503f6021c1fc800d1642004413d85ab00c600640e480b10e2e317c339865b0d3e11ec03e822702da0ba4071c165167d02c61fc800d164200440158b4504f616ac00c81c903862cfc03382270d4a30e432d8d3f00fa001c0b6816508f63472033c02b05c62d12028c00d01c62c82015c02b053a2d6c008805116a60a545a382770b56003459080b100ce2d0a085c15516ad019e0068b2100ce038e18e870280cf38fc0fe80371c9901460158011052a2d1c043829b16960a745ad82770b56003459080510b822d641cc83a5169e2d34203803f00f21f8c32d81c7037e019c5ab83db1681014613b829d16b60a545a3829b1696038c2d5805102161abc72c410b810e16ac0068b2100c61a9c36a8717038e06fc1968b571682090427980130e762d42028c29d16b60a545a3800d164216ac2038b4f071e0142071c00d164216ac2b9857716a21b4c5a6803f00f2196c33186db0d6a39642e085a50b422d641cc8cdb169d02c601e80ad84ba320a028cb4d1a820434331402b80de07240288b53189a2d44056802b169d02b60288b5300de072420680ac805701445a9806f039200ac5ab840f015b1f1c06b402b87fe02240288b5300de00442d5800d164202b45ac80af16b609fc01587e3007a132a015c00d164200640e4833b038e07145a58b3f0056058c32d8c26815b00442d5800d164207243e380d70822) (ReplayFast.packedGroup 6 0x4cc4e587c71b3217e416281c317ea0dac18c42c5858a366219ac5ff020e11ac0de407599fe01d42c1432f8c621752196c6310c6a14f2193c25b1a5101ce50a8a090eaa27e2033c07300cd0c7663282d88633114c5cf431788b6116401a4311896e1304490430b94261454503417182e605c4592417996ca05e45964309849609c2183c4b710f50bc620b831085df023c72542eb83a60c6408842e1998a07ac00242d597c214b46b742d38bfe3412112c36904490ade47b8901098223ca153ccf9007e32aa152c6470a1210e42ee83ef01d602961f780a507d50a5614a89d90b3a25d214ac59b0b32258a149ca630669004e27180128523138c6c8428d84f603943f58e8e828700c400f814285170a2c4d5811b02322642145c87d108a047c4364289921a164c4874287938616344e3416f8a662fec0b742858bae0ecc2ed41319a5a146a04cc09909f504960928131006906fe07b81be8507076c29a402b850e00aa140c60f101107961e681e484ff13fc1e141c389c6070a129c3f919f1090620c82a4847f0ad4137423d89a239ea11cc47d0f9d08be28082b6821706cc085422d811636a2114c455144d089e1668c0e844b140c63642098c0231ca103c50313a507ee0748bb2837b01645ff4101837a04020fac5f11c6d072614d8236838f0cac2ef4051839e01420e1c13106e611d20e0c4890c4506fe2088004837310fc27541a987a2352c22d813d00b6014c6fb41a78b12160c14c85b8832721dc2ee41918a1a11c20bfc2bd05a905f617b82f9053606e20bbc331059235da0acc8cb0982056446c4169857e1cda0acc4b5119a130c25a84db17ee218a0abcbad1a2d05561fc842482a700242fa8cc282a3086c63a821e829f332c2c44149803a00bc09e411581d202aa087cd450ec904361c4861b089a17fc1b9839517ba05645378c110069042e0748053014d03e62a2800881c700bc00d821c8173191c220407d826a01f205bc649056a177205ac5af19ed02c66c58d16815f0b0416b8d7b042e057c01a404f80b2013c0c74089806a048c7264081858229ba03ec2171afd01ce4088073098a131c4f14075812210546e840739022280440884c313d101a60348b6702f22cba034c17102e62c9a033c067110a21f425a888280cf019c43f887880cf13040d4405197aa149a00cc5f10bf20bda009c36f1cd500463248d72801b076c293400b84961622004c3d10b11001e4f8817702fe2c8a002c29f1ba9000e2d885b9082e1622000c001000a03d44168b488003001c59f800501b200345908001016a370c4d88003169e003459083fb0215000e08a80048003001c59f800d164205cc00180090cc61ad432d86a7000e2cfc0de8b410002002c5a28011169200146e18013168600645a3820504ea36ba00cc00501b236d402f85730b7a170c6dc8b5a802700140608de8800700040058b450032001c59f800501b2003459080631882000c01e8c4516860b7c0094019949602240428b51168213c4637400b801a2c840038b3f02e60004004865b187219f40038b3f000a00640f387d119da055a004c00501b2003445d4001800a08f400280d9001a2c840318007167e2d2c0e1800918be1a7c38b865b00022d141748168800300040068b21001600f45a1801383fa001406082388017001c59f8b4b038600345908063000a036462980099696001c59f8005017a00345908019010e02240048b4716a2002c5a181ff10022d34009865b0cfa05cc699402b85d2089a009c005001a2c840588dc280172d2c0068b21000e2cfc0b9800d164200240038b3f0386001406c82e500a100065a5800b168a004c0158b4d0032021c5a3820501122d4400280bd10022d0c0428b410012000416f8007167e070c06c800d164201446e380670cb619f41c88b4f0d7613cc5ab4067801a2c841c2800480a3053c61780748057004c0048007167e070c0028dc305be001c59f800d164200ac33e8173029d00ae0068b210cb602c2009c007167e070c0068b2105be00443408b488017001c11282f2800f001407a800b000e2d3c2508b57092e2d540068b21169200ac5a2800501b20b4c379801316a60fec2958423050626846e48b4d16b22d4411780b0802703dc0024007969200ac5a2827b001611ec003865b0db630e402880af0452004c1c04051801611ec003865b0db62d240158b4504f6001461c801903922d4c1fc837d0026089c16f86e6800f0034590800501b200640e48007184e058a003c00d16422d240158b45001611ec00280d905be001c5ab84930a31001e13d800d164200142028dc30e0605a40038d1d0d4900ae5a4800b08f6001406c80bb001a2c840318019039200ac0b1861b05da0bac5a5827d00ce2d3c028865b111221c45ab84050676370c33980010e0501460338b4f001a2c845a481c9003200ac0b182ed169609f4005847b000a036403186db00a22d640c88b5518ee2d5c202833b1c7901462ae800d1642072400c816305da2d2c13e800501b203040318de9168601445aa8c7716ae101419d8c231bbe2d1c5a8863911662d6a028c00d164200f4002817d16b601446e14067801a2c845a481c9003200ac0b182ed16960bac005861b05be001406c80c10176125c2508b5516ae05fc19d88890cb61b3c19784ca8057002c0ae8005018208da008c0f50009))) (q (ReplayFast.packedGroup 6 0x123449e87c709220cdc19c846d07ea16b42ae80b70932126e49b859111a11246246893d0f8e06540f181df0922178c15c8141016a105c2c78503014912662b0859b11a512463e3845b086a16bc2c7448d892224f42ae87c708da123220ac4e5082a120a248c93d0aba192424885d48913345c60584891b3e186c24bce0d05e512463e3893d0aba1244158845b086a395c2c7849703960bca24bc2331be215142c244918c92175a246c33d0bb112162f181df02810fd63e383f488e307a424243618f8e1574238836089130b0468b8d9f05e9121609f81491a2e02c410e4483889e140423bc099020a13ea23ac0c3186d093e5ef8d37049d11ce05f89fe88e307c419e81690bb111be26384bb10a511b619c833708b511ae30f80238046215a1b0c64706c1116e217844301ad111627a86350bf50c46188844488a7263c4f54445922612ec48a415b82b60bca220c6310bb90dd6160816502060b62094c13902510496286837508e611c41b6812486eb14342288113024a0dd423c405584de0154138442d8c8e20ca110c44f044110962cd88d6884707b40024129825200d2110c5ff116a0882113c2271a05108628a8a1a88270d7c16a440d8582302c09b82d68813041409e4403839a306c0f9440187a6160a02ac055043d0ff615c8bf2832705bc0c943f583d6035a136c22b04d90f6e02e8d2a80eb07c406b4017802e01d219ac01706690bbe00b82ee862f005c18b42e1802e0b820dec0170379049600b8124837f005c0df4193802e064a0a7c017029d043600b810c8113005c04440af802e02ba05ac01701690f2e00b8800800b005c00243c5802e225a1e1c0171499025600b80948097005c02541a1802e06821e0c0171d110eae00b8626873f005c5104385802e2fd2114c01704510e0e00b8d888667005c1994381802e2faa1bdc01717b90d9e00b8a1086cb005c6fc433b802e374a162c0171b790abe00b82ae8457005c644416f802e2fc20b4c01719fd050600b8be88277005c5bb4137802e1d2a06bc01701ad04b600b842c806b005c01a4113802e114a066c5110a99032e00b8cc3033e35bc1e8831b029e161c67f843d0137026c5d140bd849622e400540b981660c6c66140b387a233cc2c340099ade39442fa850307a2002408984f880fb005c18b8837006901c62fd806d802e332a035c07d002e1f6c6b68249062d01a61b68190804f042c0d9813b027e04246094025802e04d45f7402392760c1447240218206059200bc017004219145f687ae802f01a40108645019602f4036806b004a005c0118071000e04dc01381f280e300942708020804711ec0348021004618fc3d940238042191400b80270049005e012847b00d200843228023002e02cc1b2862b0be207a409d8e2a804b01a4010807106ce0092038c021025a01a401086450046005c273862b0be607a409e82d880d300840f784db016600840f7822b0f66145401084db0c8a20542cc86150fed009e2838d72804b300c34c402180421edc2c987c5056a166c3ca4021828200843e48069004e1ecc20f80cb017a01c4036806b01721d8c2638025077a001c1af81f3022e04dc0b787aa804b01a43d987c90042009c05c80cb017a0e8c012837b03e5009601080690f661f2401380b90ec6009427540b9883e0e0c3d584c1017213643d7860912e21c4c3a186230f7a15843db40b980e201b403583bd031e0d7c08b85a8804f1ecc20f855d075e009c05c8763058a1eac26087dc81731ecc26387dc80d302e40104025804a01a205cc43f0f8a10cc2ca87a6804301c403587c90042192c05c83bf07760e1425984dd09a60d7c3e287ab0f5e03343a086f90675033634b87bc81731edc0a080210c0215c405c80cc80df14246ba40278c0615a41e2402180d601c401383bf0aba0ee43d981410f9201b41c087ab098200840b48e4500de0eaa010c7c9004e01c403583b9077e15741c087ab06be1d8c01087af073e196472340218f661eac260855d1b8a00841d5c513078a208a1c0c36f0f6e03362cc87a6804f05043e4802709b200941d5406986061e82013c14107021ecc036806b0f5e009c3b184eb08da0dbc23787a705ba01a406684210f89009e3e4860907020ea41af84b309c61eac1cf86fd0e8e188c01380170f6e0f041bb4381896605043e4807100d60eec1c084e309b205a62ae87b30f561ebc304844b0c461d0437c8da5073e045c6058d7d0f421e940b485490f6d0e0603580710776157425987c9070213343b187af1c8e1d1c38a87810f650e0625981410f9213ac01283810fca0c0c3b643818f9201ac03883bb0aba050401283c50f660f0c22488230a260e04011801705b204f42828d6d1a5a364a1e2c60b0f410f0e3d9855d0f120f0c3a085130df20e044fd43c392f21e220a0c79b0f920c143b181ef02810f062b287c50c9233421d5c7a106061d8a066c6491ae603321c0c07100da2e2a037c06f00da07d41c040cd802e03321d3c4e718050e7e4138776870b01ac038843f07760e14013801719a239f21cacc390cb634fa1c8cbab173615545d4438580e201ac4154141828201c403680b309b21904722438389c604cc4e5438180e201b426c8dd886f704dc68d847686cf135c27380b286cb137c26780b286c3141c6af434f904217d46b7433b896e1dda18cc4e3058b) (q (ReplayFast.packedGroup 6 0xdcc304851d051200763c1823f1aaa065414b869d0d32077c0f5845b058a029c365801d0b5a39b228ec609098e1a5c14444c7898e0c0432a44c78b322372086c4c70ece0432280c0d1052e1612175c56105d50dce0f782890a02147468b837308d514763c1823f1aaa06540f081f106620cdc06b80a70862007436580b51aa509b61b2826c8a0307bc28084c50b26099a280c6091aaa07bc08582dd09bd12460f784de88a3113c28040cb83ae032a1fec64907f908f62a1862680d31144034410d821a08f21bac2b50921032e1ba851c804f014c013407d8fa601f205cc0cb017200221b9c3730b32166c4a3469d832a2f5407483648d330cc40ca46979aaa042c16e468d8aba1a2e216855e8d13249c2f2891a838717fc226861b02ba08f40e1817d07120dea343c96b10ca12f44b4449582820ccc1a2437390c20dcc24a46859a5a1882277c83f11d105162778d831b1e0d440a242cf859e334c27b4683859608ca340c5271b1a10742ed44a3894637fa33fc30111e919e64ea88e28cef075406b4675831e072c0b544218c961082339c5990b36253a304c59d0b32166c46444bd897a1e022cec8d10b3a24322c5c0511a5a1392234c63708d201c20e0c609038115f62c5857c8ce30d9c1df464f886a0ee2097c123025e00d22b6c8cd0e4e232a079cdb701e60d442b642898c9e0a2449c466f886a176a2b6c56d10820b6a2cac9db0b322872144c595051104a63b38d8f0252360a330c5970b26234211ac2351c7e39fa32cc8ef0606213232ac59911e10fb61b383ec8ca716642c989ae8c9f166414444bf88b61b2a237c46f124212fc42a4639862224cc49584b5123d03ce1db83bd081603ca2a9c5530c7116de2db88308c8f28244fc8da5142919060998c0a8c7f18fc1dd41d183a20c8231fc1b90779161605a8584829f00d41e9814e88031764047806d080200d2303c6090c0e280a2c0c58107d518f62cd89548c73284c2cb896a86d710d41b7871e869f144c2cf834e82530dac0944307860e26f22fdc5fb12fa164c4ba45538b36164c4b641798272044a0b8c17102f115465c48173166d111e2a9855117250d762f885ef06b903ce0798446893f127c2cc859b12b10d5e1ab8387034d18b62c9859913c1127e4b2859d13a10dce2cd849e8227044c1b9462b8ed602d42ec4501806214041e980988c53079428184c9006916ae3b0880f105212d440e44658df216ac232880a8c4f0f3c2c44621939e13da307c60f0b2e16542c9895c8c1f183c4b9859d13ad183e2cc859b12c117ee2cb859b144917e62f985f901ff03fc25545458a8a085410b80248b1716342c589388bc70c0c47841bf837e0d122d2c85f0b4a2402273cc171bda0d12257c38109cd000e2ec84af0006150c5e645d98b0a161c048806c8b972dac6a4410780b6041a2e4c5f30a2d10b63c1842c8b7f16fc2e2c2e705c62e0a2dfcb7b172916d607082ab18a201da118c23118320d122d9c031003e04f22d8c0c101a207ca2d5c6f90b1a119440245a980b6017416e45a5829624aa29dc53b1ae9168e479814b1225168606a8c588b230b5c16c8059179514ce1958784863b130429942739a620c72045c08f011609ca2c0cdb7077115fe19585a28afb24dc2c989408af30e0416b45759c8632b42ed404381b6010a035c7f900d5079628181e48783030c1e040898112087a0d4c5030351120e16088a2873f09ac1cf404380861d3a025c9ad0095105607b87e8812b26b404a43c181920f02143c2870b26162c4e04167996638840b3414589060f54069814508290d4e1a9856d80b60dda1b9cd7906e60dac09481131cb915ae1de83b701e630da0cdc19b1279131647f830310b90c1e18389e7098a22022b4c50307e60fac050809f07920ccc04a4567823e1c9a2b2c565060223aa2b2c8af1305156e74d80d68a9709ec63844f9833a14b427c85f91b2914b60ce84fa8923124411f448d842e04bc6bf419b8912066a175c2eb06c223ea229c7d908a5099e42b830311f1066e133819b0c92123459c858e87b71e3c36983bc84cf078c0cdc55d04ce066c2c742eb8602239a133c2670b1d074e17581d3063b051416c42678c921f1c2ae84350baa18f420d852d07b60efc1db826706d20e0418e43db8aba2f540c6818b05ba0f6c1dd454983c6137a2a2c2d705ba04d41c040258702009416c452d8a5a14d6180883a8a5b0d8428c451b8c92185228cc51912a216344a945198b22166c4e0451785ae0b6407188728a13124413744f181d209c2277c4831b0513b6076854689bf137c180877c89cf04a416c44df932e236a267cdf1099d041e083813c89b7027c1f74183830607d2268c8eb060a2172267c233051e09ba265c0f7088d131e2808986894b37c45e0858489471304388449989b23a820adc33902b512462a3827089131f1c2ae842d9cae02dc0df8194840f081c29342a5887a10ac06b419b8c8e10b421c819b054911c61e9831709f911b66608802884313fc31b43838066007c10e41d183a20bca1b0c489070624f42ae843f016e0d842488c0b03de11c21faca03141e36944f9438389120ca41fa893d0f8e157423680b7092202c468b821d0066080c1c186050932248c42b892d097e10821c1c6010f8e0e0a244c93d091212461fa848d88d61584473830510b112260ca848887eb) (ReplayFast.packedGroup 6 0x190430d82210039000e009860100060094014807d03d2365c24140258006004c037807d004a000c00981ff018a07a405740c59a2e31546058601141a120c2d98cc10a76336203ec1ef0005009600180131a2e085460580590225000e0098d17181601643008003004a023c014807d027a03146f98343177d03162cc87a880fb004c0018025171a1f0a012c0131a2e0854605805900fa0314012851101460da41e683f0818b004c00180c5015e000c062801300fa031c605811706c2163434440c79a2e085460580591d2a031c01280c986d20482063c1a91815031603e801303fe10b468b8c0b00b2005c2be407d802607fc21680031a2e0854605805900fa18140628127004a277430f8d17042a302c02c82c10c020d84036845706ae019c27586230e821c6c160860108ae345c10784a501e60794113835f06b90316009861f000601f40ff842d13ba302c2418109198216cc16085911a2e016430080af02fa13ac2f780f319b211d40d3407d802607fc2168d17042a302c02c8b8d095e277474a8450802f085413584ae800707fc0098d17175a10b4605812302660164001808f018e03242dc85d901920314048808d022e0d843b0852709fa11243c484650e81000e00981ff085a302c091812b1a2e085402c8017055a09946d680030c52277200bc0131816345c10a840d024604ac02c801706d2081c314406986d208f41e78269048e0fb200bc1ff085a2774009812b1816077c68b8215175a103409180591d2a09cc00b863300d1005e0918d1700b201b41a281eb066e005c2384069862e01f41e9840108e605a419184768027004c0ff842d052d004e0f7801309b200640ae861b03be07ac10f8337067a09b413784991be207d200cc67b04b1004e0f183610c0a004c18886230e8e1c543a086f903fe10b42c9824b113a23ac2b38928802704340ff8191024a0a1c15984e30bfe004c2868c1306de01a466c833f0e560062092c4e30962078c00e850d06de0494034826f19b208140c1419183fe10b4053867b0512138c286836f024a33640fe81838322060c23c421f9aee2eec16584ce83ff0b5c0ff821f0c3e0dd668b8215181618042b882b5032a10fc6a381e106620dcc7368c4304e10c265e08ded0bb50bae06b83ab16750b5e0ff821f0c3e15c421f83730b1a13ba10fc1ef03ff0bac0ff86010582302c16b8215043e0c243c18195025202bc18ec1b518dd02be30d82c105ae085460585b30b2202bc60b82f886130bac3c1821f05d60d840ca833706720ca422d86cb0b3e11bc60a421f85d61e0c0ff840d18160bac10f843506d206540ef833703d61b2c632818b01ae106c1dc421f83fe302c09582c105ae085402c82eb08b2077c2a141ff85d60d843c181ff032a0cdc19c8329116e37fc25185990f1230543a3859f0e2a1b2c20f82a5063a242a0ffc2eb043e07fc3c1815d09b210d412c823f03be07ac36582ef1be217e4537425982ba029c02783c506f6305c537421f843e07fc18882eb06c210d40ca86cb065227320ffc2eb0f061a640ca81df066e07ac0f1801d061207fc12c836d816a12fa10fc4e305d6087c009836f086a27246db898c843f0bac1b6801d05d6087c1b6c6491a41087e17588b5043e07fc184c1eb06e90bae30f85708253133409442978b261342143c1e3003909ae286823d06da0f3c13483f08497279c3c089ee83cb153c29f85930b2904be00481e5025e02f400482258a2200420f2c1e30b321472097c00903c61312090c5111bfa29cc1e78544817b152400440b387520ebc40b40a780661b22004c0090c3e157c184851b05d600261848009117a02f418c84c48013029c2be80a701660c2405e82c304d600245e78d7d008e145c1c180f9025d02f621b80a781660c24281851b1aca137c3fe80b9014e0c044f640b98a0635942f485eb017235bc410841d090902ce0908309017a113c0f2845d063202cc6c882970c221964259857e83cb04842be8429017a04841848593120a2474498832b09820d3a05ec121050e113c18485030852132409081e507a2089412580bd042a0e0418b847705b108960908224889f048421bc5930ac910a6184806f092108962c9863c82430c24281851b0242192426f8225056a065431b85a1039a07ac2f582c5000a08fc13886cb1c820f9404c42258612146c11285350a31089609083090a36089421483010b362312214c309024208942cd88c6844b1924112434f982a0d3c6e64421974e155c5cc40b39b221374059424b8a06002426480bd03ca15e2117c0a104e9089628183d10e3217ac2f484f50e6a20840ea85af016a0a9426d420784d6081c13582c3085210dc199878b0ab5081e1128568817b02841b88df680170f4400580bd0bea02e2059c3d1089e33ec1b7822f19860754103400984963564059800881d303a40524309898e00743048217042a1084144830908b113162c984c488b306543c18459039a16c45ea845b0b761b2a22cc649032a1e0c15a81cd03d60e1428480311aa609141628ddb08b615ec3658459083a13f2184c1950f060ad40e68543080616c45ea822b0611150e1c281eb006202d4200451d8bc6213a210c4c70c0210821b9c7830d9606542d681f10009029e2c688fc803b0a240538373003a1822053c0a710de0a2434b8608852f131418c891c814f)))) (q (q (ReplayFast.packedGroup 6 0x7ac0c58c65066e02bc0be845b070e11641b483b88047157c010860708a6188c3a0873f0df22ee41fa86f9004601be3938922804727ac4f2831313ed008650a8a1f0c8e2824512895f0ded005e60581231a2e02c410e8d9f1bd6080c0ad811303d618ac28d858e8023004c60580b11a2e0b04008864b074e139c24b8c5501960cdc19c833103ea09cc09680170a2e16cc037837506ee0eec6db8d1509f9005e0098d170022192c01040118026302c08b8d170006004410a8133002e008c0ca8329124624b43aa89168047157c03e89170bca248a00bc013181604442c540119a2e0b04001851701c603cc06885f1002222dc30740118a1a304c00884b30abe01f43c487470e2a1a1c06385528027004c0f7801300060e9c0114013802e004c001810d0c3221ac2988c0301660a22086c1e3004502be0ef81eb05d500662788508802f02bc0098003002e115400c861b10d5005e0578013032a0ca40018017116e02be05780130006115460480198046057430d84d90932077c0f5801905d60d0410f40af800604341b0892d124612ec057410d821a0a24044c5030a99009630d8024810310440d3407d942a28244438a25143e12f46cd8312802701f40f7801280fb000c235801300060e9c49d401380fa04d40a28013098204940bb80890c12078c04040138026000c48b4145800624b2009c01300f904d6001892d00fa049409a814506220d8400180af815e248a0a2c1e309c6086c0c8801c826b000c49c80030b2e2342092c07d000611aa03ec07d021b000c49d40c78c0e165c1858a070976208a044c003093502061b0861b08aa0d3c19480808027000c009846a80fb186443580c71806000c27484e109ae01f4194801680fb19140868344802f239444c892d124638a448b4003802e049400187cc802f01f40f7801680fb005c044807d0193186c1608d170c96139c06682f905ea07a42c883370a0e381403a40c583fa0c2203ec017011201f40f480890582049428b806f06ea031203ec64b1a2e00862738c0b092e032c0fa84dd00f9005e0448d17002e02e403480208173192427340698c36302c160860105ea0c74160861b05f2057c4c2864902ae302c05886010b2211a42668cfb0289008604480210256005c3248c0b1a2e139c0ad8497066e116c0348331081a0ad410a86cb03d6062c63280b50b7639b420d850906d2193a034c021002e19240448d1709ce056c0588125000608746f5820303d616141494021802e19240448d171816049400184e700d22e3409381dd18f2008419885f10a0a1a12034c6491a2e139c60582c101720ad403481948173145c606836b052901a610a81110b622f5402881cd045634b4706827108b607d4365830d09f9005e04481250006005c60581230162345c2fd862d0b6e103410a806d094a056c03440178112049400180170bf618b42db80c90a89005e0448c0b01620494001801708121ca431681a90b6d005e09280890162345c00180b90c5a005c2db40b9824a000c2fd4089824a000c3e6808903de049405c855d0d1604d40018125052504d609280b900060224346855f052a19242ae843519a2175415c81df016902e6092800311da02240f181350c92022409280030172077c0f582eb02fa04940018148817302e42cd896e817306ac2c6817f0b3625ec05c829482ff08442cd8293052a255c4b3818302fe25dc35e86b90d7e14fc306871d0ca21c542a7844906be117c16a41ab8386138c14a8191886a0dac286836f0cae16020c1c967023e2282044c12500060224476417d816a10bc365416199360d12044c089026a04940018161032a07840f8833701ae10c41b98148811305840928135032a0ce419b8329056a05f4324800310be24cc48f811d0eaa022449581e701ae15ec114417d916e04d2044c331120e217c194889f023202220b0c1250006166c46c41498b1a250a09ac1250006164c4a24111859236b41988df103a1008616081111816008410a8d168267302c16086190c8a2fb401041258c8a186443582890bfa1c62090c8bf0511044e4a680f90c1d0446160811302220b6c07180d19a06305c6f482f701a20592089c2c11a2e302c09a81271976340a088c1490043008465782431a05008617b82f5075a0082086c6190b622f5419e81bb05ee1a0c17940f389c2300a066c33902c20bca063c0cd0c1d024e2d88232811302240bf820f04ea09bc049823b0356356c18740898d721afc3638695061e06ac11d809304e102066618d6f1a6e075408882f6804b0b346fa4003804a000c2cd879680fb192c706827f05e60cdc19c8074804b000c012807d0b26345c07180810906182411284248103164c30488bd084901f600180250b3623141828846804b00940018d171b3e02040588deb07060224605811706320d8403e851b01f2253203ec5990b36127c2f2895a804b07bc0f180030436007407980c7004a0c4421a81df03d6381c0a080d71a8e0cdc14e8bba804b0d84001807d02ee1e243a387150e82166c2c6821b003a1154012883b069e35bc66183290a4a04446bb4025919623544678413004901f63c487410df218142cd810d129201f44a5410d8ada232c08f888c81e7000c0f1821b05220072063c59b0b26235a057c60500fb145441140258e361be423184670bc21c02009ccfb17f2) (q (ReplayFast.packedGroup 6 0x21ac73c84e90ade0332000c6450bfa389408e84b3142e1384274856f0246022409f80830156000406580a4815702ac72b80b70b3e107c3da80b10f6104ae274875e824313a43b7411b89d20472063c4e90ef1027e53a8a6d0b8629f2003c121000e0c0c063816d0236065c04f411b800e0bfc18180c717ee238408e84e111be239c00b811a8243001c17f8303018e047408d888f09c22fdc46f88e10a2a20f208dc00705fe0c0c063810711c5001e098812b023604c40b680070c4a000c435812100d504c60b6804c8257000c46d412998ea09d2093c3f7084d048e22182b90bb904763228bc70ade041c322811d00d5046e3228bc70ade01ac601811b0243164c47c411b8c8a046c29485bd023b36142c980b882370bfc05281ef0b2624b2083c4ff0a9904160e48e430689005e2d3801681d703ac07cc1ef00f903ae075800301f212ec33c40f9800603ac33f88e081d701f418c831081d3041469681ad02190346012893e8197032c08d811d111d029642b80d1014a022442f40d18b32213a066c42d0b91032642f80a5804a215a050c59300d5027e00188ff013e217204ac095128901ae04d806b12721664044890e813f026c17f88ea813702544a286451272166430a890e812b000c0978938811f1dac2c2408b80061f52038c4ff059d01ae090894480c300f41ca8070809707041728dcc805f066c49f400b8c92140c6b9802f011e002c03084f300d5002e21a8503005e002c047804b0115023e28183d1106a054c07c8587019206742d780b5054a026a045c3ef01160292025c1990096142a045c0eb1b7d01ae6b2804b8bda0c92017c503005e0f4402586370eae0f242f68d9506420b1464f83fc809713cc31b860100c100be33387450bd61cd418d8503107214b4047802f087210ac21e848503e500be2f588390016140c074400b8a06002c01784f90c92185404582b5009609d4137809f048a0bbc15285da809700bc28186490c6e185404584f90016012c122826901a1012e15a85ed011609c418f809f02d219ba017c00b0a0613cc1e4802f1aca17b415a8d9506420c94162809f087a0332017c00b079a0f242798091005e006c168804b1b2a0c9416282af013e09d432486151c81002e28187d300160284030806b01290286281843b09e902562818541001601841e483cd014206741578095042e08ba04ac095006a0c6c10a826e819b09c413a83f304920f2a050c503001601841618601079a150419284f709ca09242f885f5006a123410b80a105ba09d408385d307e5031e0b68073809a00cc4a2893b0a36166448840338b2624ea003c007000623dc06380730c5e13840018033019a35242f98123085a19cc50c85168247164c00188fe818f00cc03980cd1a92185c32280030b26048c21680c71375048e2cd8122818f164c001842d0ca6260c16980c7136d03363178d490c2e000c4dc80cd12fe031c27089b2819b000c6a48617137226fc31784b30be6191416c84e1022e26cc6d280170df2169c31d89c280e7000c03980cc81ab000c47a40c7898614546008b7080fb000c039c12f018d00ce001884a800f00cc003872d10bd00ce0f480030012031a003c03309aa001c026c00309be01ca003c0330006134c02682d905ba0b1c62a800703c2058a026c0330c96013462a87c703c207c403e839f026101f606a807c809b2f3c0984033800607a4019804d024b002447c404d8e5a0334019c72d00060bfc181893f049a23b43e682350c3a01340198d1b1cb900ce26e813902f231940198cd90af2080c19a404d8e5a0c0c0f482ff11da000c0b3892b0b4a049448f844b02361f8425c883d0dee144c5dc86ff091613fc1bc81270a1e04f408685a9120e14cc4a2804d0c7d049e5b6855516c504960928303113d049600188908247000c46341218006159208cc0e11b6a00f4355406d80da1402089c0bd1cc500a60188029005e0e12088c41d1919043609f813d00b22f3a079c3e114be2cc2071ca7b0c6d03461528ba2817b000c05e886e819b000c48040cb9126237c08c88508193067c0a740c78006099a05cc92d1246145449c80c7017214ba063c92d124612d448b84bb024224ea05cc70f17720c4c49a40b3853a37a2058c5150eb20a02057c92b06022382049cd690066094203ec12d0716134c1df407392022694476407184f62e72037c66d0dea05542de857080d3082c12a4025800604ba011c5570fe1008615a8271047e1b2c2c383e509d9005e25a85151b3a0a02009cd6309b236c2008c8f702962482001c0030f76005c00880131a2e02e403440178022186c00982c10c02345c0588c0b17ee055c2b880c9002e033401282f905ea0cdc0108483004608241008071037a0d541ad835900de1a3c1db8773077901be2498bde80471274247802306a615aa011c1e7186e19c2010c61b0c0211341008128802f37c46f681fd1b3e024c0d982708023004c0088d171816045c00b812b0582049c068860306c22e3430c80210006245c31187410df201ba00bc011002604ac5c68d170582302c09380d10c32045c00180170c92139c0ee82fb065207a4039402183d2019a00bc013002204ac68b82c11816049c0688619022e2e3400181e90041004600881ef0026004418c8e4f1816045c0588d170006005c10a8137004602e40ca864902b6) (ReplayFast.packedGroup 6 0x29d2020c181014100ce2598045000211042ff8601008229140198a2f07f614ac0218a2d020606046e5813f140a28ec0d180f31455010e073846108fa28ec1c98a3c8083010c02086f318c6309c0504043952202843188635096614f42fe8601017a022c0c08933004e29e2020c52b07f632540004033948629042ff8a45065a14ac48a4027896a039a000c0010bfa157c2b88b15008a2ba42e38094803f09bc08940158b8601aa009c04501522954527825d14a500064568033008a04ec000839707460ebc0248afd148e2ba45838d3f0cb61b6c009847b19f210142038b1d19e62c7a009c001075e291c01983a3009201145748d3f0cb61b6c0708397160e04ec009840f03b60a0c3fe8b1f0e16054c5624013872e0ebc58383a315fa0d2458e840506fe0df42438a9300261044673401383ae17b409c829b05da004c5db8bfc8003056c0aa813b006618d400a8b1915560e941cc8afb00022b040988dfd02b9000601e804515ca34fc32d86db16060d2463180e100c6179c2f5827b00c2399c00082df163603ec6798b17094e101410980b719f20534547401582aa04ec0198015003e01041d28049008600d4013804504de1b6c61c8053009a17f42ff8d4d029e2ae45598e330472097423d8ac302b214e4075896e80a72a6c34d8a9c809b2b7c55a8add0692052a021c0330276055400a801f00820e9402480350086009e32d8d3f004d010e14d83a50db601340218acd159e38cc11c83491cbe11ec56a837f15a2076c2038091025a003456c404d954a2a8c72f8239154e2ab4048816e80871b6c031804503f2010c56f8add069238cc063847b090203ec54182ed0425010e0708279015901060228ae9155e0ef458380e1007a01e432d86db1cbe2c3436980350291007e00a8155027600cc0228399071e2ba4557804901c201e432d865d187219a46a68ac5006a2b5c08c857301de007c58f8577161900d607b8364803f01141cc8ae907b61e441eb804114c900560aa813b0066011431a863100b60e641c780df15d2012407080790cba1b5c00a8db7071a2c3400f8347006a038c230836307ae0f7c53280ed1b0e0734162826e806b00c458685ff0c02207c0a1816d0346010c40d8a64802b00cc02d838f009205541cc8aaf008a2ba407080790cc61ad432e80df00c604ec31a85e90bda18c423d804d0712039c071812901da014c09180c9161a2b141a5827b03ee005407d803506660834151808104b6088a094caaf008a17f430082750225048e0228ae901c20324562827b0546048c12d8e7514c9032614d841480b7055401980450c6a18c40ab8ae9155e0ef458380e1007a032423d80e7021e038c586805b025103260ab83bd0276032421987ff195e339c09c415d853603dc0e680d682a70a6c0a9415b8bd2179c2f685eb0816103c22241578bfa15c20aac5fd0ae2291a0a9c3670261053e0228adf1a9a2aea013c0450c0201e403d809702da05ec0138a6c829707dc70a414995ae15cc08c414581ce29b209ec13d15d5050651d8a3d1462399c519413d808a2b7456f8a9f1cce2ad204bc04501c2036c52a4049812e28ec0248a3082770114318834482731e6442d40818bd202042c141378f8e04d2094c5ff06a20f8c1bb40d180ba01142ff86010436029c6a1837707d204a2019c601043618c42fe8003014202f4118893b0ae200cc0684135808a18c40df4131814207bc2654097807e00f455140898bce17b417a404581420cf402280030bfa18040448e43012d011600181ef03be011431a85eb1b621882064c5fd0bfe18e2050c601000e17f4064404582560114050412b8bfa04cc49d40f183ee3464686404d8c6a331a022c7c70256013402286350c6203c41d887ed065e267420b8d3881e30134022812b01e2179c2f58e8b0736129c1e08140808b04ac07882b508f6179c2f585d1076a0e84256872b0c02086c2fe80bd008a398c534404d8bfa18040e5804d01a6179c2f5848503b635aa095c5fd02561804026412b8c020ad410d87fd056204ac15085fd09b207bc09885cf026624fc7318a9b15522ac455589330aae14ac5528aad07160cea099c601017904c626c87fd13263a1c0a0412f946628f42ab8a4882570a3c00182368247037413182a28243001c05240cb81960e4206ac08503aa04ea066c2990af62652065c447084100060008de4802b000400a40c78002193205bc00118bd02c600082a8801b107400640af88aa0e2c29184a68157172c08d8c548053146c1ea4019856a00141b286cb086a006200dc01b005102a6054826104c62b22054ca9d04be2a7a019c0a9085a01ac6d38032815310b403581ef0ac602f418c8003004a02e448b892d11f2169c26c84c117420b8c60a4089817a2402043c0af01a902162078676810729dc516817514cd01a6105806904ae030405440018006000409787b8802f076c0d040018002041c3e540018f96047404380c7010e000400b811d0c8a17f40418e250255020e08e86451cf20224090811d010a020c08f8d610d261bec6d284e909ae1dd2044c11d09d22122043c001000e005e08e8bf709c235f408b87b10f6a368c3d64001823a00045fb84e10f7e1ed43d680170f61000600088250fea021c00187ee810f021404382bf06560c54366875b18d62fdc40c4001823a19142fe8e250002))) (q (q (ReplayFast.packedGroup 6 0x18c42ed85d7074a0d343b286dd0dca1ba4332873b15d6350457f402b801a001c51e8a3f146a2924097857719450036000800d087e110c005840f000e011431a85e70c6217ac0078033095a076474981a0801f000421f800b081e2eba006c0010c62000c2ba40078002011431880070732176c00585e9039e04ec088876b016a07ac0504007808a001c0058419000218d42f385ed0c6217f42ff85dd0bae335c2218397006a005c5218a2f1472003451982fd05d20ada006c7c70c6a002c20c8001008a18c42ee844319ae175c00b80350bce17b414e845b10d20bdc5db40078016106400080450c6a18c40068007088610fc1cb838f0732175c0168017001e2bb456e8a8701c205d43e38b2b00862ae2007c00d000e0e5c1c78399005a01140188a8302ea18d400584190002110c21f86310bae005c56d803f00f6196c33e8c3900a62ad4697800f0055014e0038399008a1f1c00086310bae002c021c29d032500c601f8635001610640008007088610fc02286310732175c00b80e1006201e200bc29f002d00c633186b50cb619f4070800d000e0e5c1c78399005a00c4029827d008605d4542405399160002021c001008a18c400383990bae0a74221800d001609f413c8a8515961f1c5db80d505be30f454b4031807e00042de803115022adc0ba827d0b6900c635a80e1000216f413d82aa805b000402286310bae110c00585bd15f62b946a080e10f8e198c0b486b50e7a2bca003c0010b7a011431884410bb63a7c1ce8393000e2bec5728b11007e00b45558d3f019e198c58586b500be0334569402d808a2b9400085bd0c62180410d80c504b6152c5604007805a11ec022800108820e4c31885db001617fc30080e70062001c01b803f00920544538821b1c8201845c84007806200b423d80e7008a00042208393073a3a7c31885db001a002c2ff8601000e196c33e804304363904062825b00a6016c5c8806100b20542030c091014602743c785250169016e00085bd008a020c5368a75051a29aa021c0310002011431885db0bfa180402180cd003d010e018802d08f600340058a7f02ea04042798a94800f18040034031805a11ec000804508820e4c0068043008a3a7c30080310de6318c02d8007800e01da02dc05b0091010e02280010c62176c00584190bd237c414e858910d238447004031808a000474f85bd0c0200c410d825b00b6014c02180010b7a0114571864315c1014e00085bd008a014a02dc63507d6039c0228601006e00fc0a8810b14e1014e56e854b1571010e2a58abd0c862afa018c0490062010402d80010b7a2a2c0298abc8063011474f804900f2196c61c8add15722a8c543827b1c7500b6022800108820e4c1ce8e9f0c62176c006800b083217f42ff860104a2219c6db802d014e012403c86650dea00c431c80451d3e012403c86650dea00c400086310bb616f4294804300b6049c57c405b808a3a7c03c86650dea00042de80410c862afc546805384f605d42da404395162af40ba8b2b014a108c5784031800216f457d8b110c862c2a006c00b08320004022863103b2128401a85db04a2219c016803102d60594021800d0111010e2118088806b002c25081d900020114318843f0d01002e021800b0002000c3d180450c6202840f581e3068a17f43008435085e006401a80bd11b2045410d8012809b00fc00187a30142180400385bd030207ac0c3804d0b6a09dc2178cbe809b01145728a6d08c2022a021c00b0bce17ac02180530955010e0058001008a18c4026804300b62c5a021c04d008a002c00086310bfa17fc02180651609010e3ce8042809b013400580010bfe1804031800701420184259818f01022a243ce8405054e2a1c21a81e308d9020602286310bfa17fc032c43f073216ac09a85d680c3018c005800100c22a3a031c04d001600040228631038a010c23f8487000601845728b0318fe2b040498ca880c30114318805b875e04dc2eb404d8bce17ac522804d145e016c52184ab08fe010a02dca45009a28bc0e2800b000217f42ff805b037205b41cb83a3147a28ec243840519f21b845e880fd031628b202dc04d0016014e1cb8bb4809b02840268a4300a611ec073805a80a7002c0508a4500a6016e0c08a2c80a700040268a43085e000c050811701ce19d423e8031071a28f2019c4d90141002e00580330002011422085bd00a63a7c050816d00b62a345488a8f07f60e741d48a89150e3a3c32d86650db61bd464e825280b702840c380a1006617f43008003017a022c61981e311da227c08f8a7680a7002c0198a2f148601360c380a0808300042de804515c628dc0678ae08017051c00080450882179c2f580ff0bfa18040438045000218c42ed86010016029c128821b04b602cc2de804116262b9c5828ac304f60fe43eb85990255010603281c5090e00042de804516022b7c55d804107f609ec058400b8066000402185fd025604cc49f853f0b3224442fe893f008a110431885db0c6a18040058b17155a0ea473183eb019a09ba005c6130bfe17f448f844b0c0223b402286310bb6167c220855d090e156415e800b120d010e2fe8601010d00ce31886350bce17f42ff85eb096614f40198147095618e2020c045008500ce02280410066010e74f80e5146d01063188635096614f454680410f3e) (ReplayFast.packedGroup 6 0x4e0048294801f00244a1400d80e6002601280bd00121984304851b12710026001807d001202f4012807d0632245c00188f9124612dc22580f9125a02e428a8489009500260f78009063202f2004c0bd03c600240928917125a13040f180090f76226430581eb09b208d449a800f002606045bd85bf1436177c289809b001a146c00c859c8027078c00487bb1132006c0f584d91afa0b645b78a29120617cc5c7832b038e06945ca809b16be02bc00c851b0229003e305801b03be07ac26c82e31436177c289809b0a36115400e8547001e30cc6be82d91452093c2f985f716c202bc2538365011e1e3a007c4550c92006c26c84a9001a1714027838901ae12540e9806d005213f2006c38b1c89002e324800180023892003cd650003002c0038001008a18d431885fd18ca00342ed8013001e11ec073855f01c5003e000800f0c0217fc632800d000e011431885db001617f41838067013e02f40f4828a8027001c02286310002319400685db02ad0036006800b000e000402286350c6217f41d9839b0bae157c5838a931086038a007c00d001612cc0038001008a179c31885fd0c0217ac00783b30736175c256855f160e2a4c2408086801f002c0038001008a18c42fe86010bb602f4045806b03de24cc6328027013d003605081850001002e0038001008a18c4142800700162c6c0228ae5000200341d98015162100360058007163601145728b190b8201aa005c0a1031a0002003c0a1000201142f386310bfa17fc30085eb00fe02f404587cd11da0d140f78169031a078c0c48185113e35ac08f863914ed000602286310002002c003800f0276076c006843f09a614842ed83b9053e08b403a400d802e179c00780070bd6004c00080450c62176c1d784ad074a003400f804d15b90036005813b03b6000402286310bb6103c22182c500260e940068007147a28cc51a8a3b1cca292200fc5e7001e001c2f580130002011431885db075e12b41d2800d0062007c011804d1571007e02286310bb6013457f4017801604ec0ed801f0c6a17b42f5841d053e044466483d319860bc401540138276002c00080450c6a18c42ee85d70782335c2218016801f003c31a85eb003e004c27d402b80062ff2009c01f0002011431885db000e033400586010bd600b40158cc30a6e0ee41f3837104e2054400988d10b1a2352016c00b0002011431885db083a2eba015c02b03da0282015c00b0a3e000402286310bb6001c048841d003e17ac05a80711bce0ee200fc00b09e600ac000801f006a011400581d50c62176c1778007077200b423d80a103da11ca016c5fd0c0200cc043402b8002007c01e8035006e0124006802b0016075404680070b7a01142f48443087e10d404285cd04ee160c6c6847b005a00bc12d8c71027900be0348e30805b001c00085bd008a025c017810f15be2a940168a5a806f000400f803d006a00ac00581d5001a16f402286010432086c0a8825b006e016401d843f075e363423d803f0a962b040738a6a8077001c0058001008a18c42ed83b9083a00cc6f34035803e00f41d286350bfe180401a803a807b02340058001008a18c42ee85d708860a64042403b803e000400580450c620e942ed841d193e01141d2802b1d3e003400f800700762b7c55d8aa504f603c468682df0cb6307461c8e2315dd00ee0228001074a15cc00581d5003e18c42ed8299083a00ac74f822b005e00f41a6803a807b00e401e8a4e80770ffc03c865b0daa0f1a017c00d000216f40228ae1157a2a9c52e827b007a00b61318c708057007c00581d5011a001c00085bd0bd228f451f83ff069a00ac2b98583016a03642218a4110260f5c1ee83d9145628ec02b81fa805700345198007147a000400580450c6217f40178a4700560e9401685da806b029c10c83ef108100ae2fe8007001a28cc51e802f148e28fc0058a3b00560504524802d883a327a015c007147a011451b85fd0c02086410d8a2b02a2096c06e8d3d07be0164335806f145a1b645208691075e290a00fc00b0bd2011431a85ed0c0217ac2c4802b02220c7c016801f0436390413881af0131007e02285fd0c02007c518402d8bda17a400585890056044418f802d007600d201fc045028a2b9201dc08d00160004221808504ee10d43ff83a3087e07542de80450bfa17fc30080d100aa00ec5f1801318e2233c46588d909822b9201ac02d0bda17a4006800b0b1200ac088831f03aa011474f8035007601e432d8c39007e2b6c55a8e23153d00fe00581d50bda0c7c01d8041007d00ee01d8039007a293c0d88a68808309ec02280011d3e16f432f403f801a00042de8ab7156609f454d803d04ba31c201ac5ed063e011431a85ff0c0217ac02e80a7043639040a8884101460262016c5ed000217a4006800b0b1200ac088831f03aa16f40228035005a3a7c01f804115722afc0678abc808300042de827b0cbd00fe022804115b900b600581d5000200ac2e6802c805f1554017402d800e00b41de4035807600fc01c8a7103622962016c001087e002c0198d8c8057002c0ea8001008a18c42ed843f0016175c1d783a5001a001c2f385eb1b1a11ec256802b006200b45648ad91566008e2038022805b000402286310bb6175c1d2800d005a2bdc5878e65157900c60038001009a2bd2016c001008a)) (q (ReplayFast.packedGroup 4 0x2fdc082811b02ce12cc0528001001a0d14007801302e233f408b8015000e005c0088b7f165a2d742aa803901b601e45c3865d07520ebc684866916fa0c9c5c04011800a046c052811d09c22fdc17380110b46368c47a401796f205cc59a4015800a0474270811b00120294007817101d22fdc6db8241073a35242f884fc800f00140048bf70236059c05280010c8a003c2a8800b023a12cc0098105019615bc2d3809a8003001400586450236001c0008402802724946d0892e800f001408e84e102362fdc0058bcf1afa0164003810d0b661024084805117aa0b0c19284f709fa140c02383d4800f00140038d7c801f001408e83b5015500260028645000200143228329068a03d408e84e109d2002c2d880090576145c2f9886a801300142a68503065206541444007836a1532002c00900d6001400340098b260022006c0c3017e030405d800d02c1001e00980150a06001a006c1dd0785002e08381ef0019001600c8017001e006c002824703ba002a00cc195002e003c00d8005048e002c06987830031002e3c1836c800b0ad400580d300361e0c324801d086a176c0028194803b0ad4138801b000e06dc284400b8036005c0078783016a002c010401b800e1e0c15a86490886176c06182e10019005e2c68009801224ea00ac0090bf5) (ReplayFast.packedGroup 0 0x2800102360482000c003000a00240058645023a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24798 : (runProg 6 (evenMask 217) (s24798,get4 s24798 0) p24798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h54 h63 h64 h80 h84 h94 h96 h100 h109 h114 h115 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24798 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4562,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5800,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1992 7),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z188 u84 84),Z4873,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1141 7),Z6182,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2198,Z3425⟩,⟨⟨(R u1 Z398 1),(R (R Z5100 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1398 28),Z6634,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 (R u109 Z2380 109) 126),Z3722⟩,⟨⟨(R u80 Z573 80),(R Z5322 u115 115),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1789 u36 36),Z7260,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2761,Z4058⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4654 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z915 u114 114),(R Z5857 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,Z2044,(R u28 Z3091 28)⟩,⟨⟨Z292,Z4935,Z292,Z292⟩,⟨Z1182,Z6366,Z1182,Z1182⟩,Z2233,Z3503⟩,⟨⟨Z461,(R (R Z5158 u20 20) u84 84),Z461,Z461⟩,⟨(R (R Z1496 u94 94) u125 125),Z6713,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2432,Z3793⟩,⟨⟨Z646,(R Z5405 u114 114),Z646,Z646⟩,⟨(R u100 Z1854 100),Z7628,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2826,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4733 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,Z6010,Z1049,Z1049⟩,(R u100 Z2074 100),(R u126 Z3301 126)⟩,⟨⟨(R u71 Z321 71),Z5052,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),Z6434,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2254,Z3581⟩,⟨⟨Z490,(R (R Z5187 u20 20) u84 84),Z490,Z490⟩,⟨(R u96 (R u80 Z1642 80) 96),Z6885,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,(R u57 Z2518 57),Z3859⟩,⟨⟨(R u7 Z720 7),(R Z5495 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1870 100),Z2885,(R (R (R Z4172 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨Z88,Z4773,Z88,Z88⟩,⟨Z1082,Z6086,Z1082,Z1082⟩,Z2151,Z3355⟩,⟨⟨(R u7 Z340 7),(R (R Z5079 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1343 28),Z6510,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u100 Z2282 100),Z3647⟩,⟨⟨Z538,Z5265,Z538,Z538⟩,⟨Z1729,Z7005,Z1729,Z1729⟩,Z2668,Z3976⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z5750,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,Z1937,(R u57 Z2945 57),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5805 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1997 7),(R u57 Z3021 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4899,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z6206,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2212,Z3443⟩,⟨⟨(R u65 Z422 65),(R (R Z5138 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z6650,Z1447,Z1447⟩,(R u126 Z2388 126),Z3754⟩,⟨⟨(R u80 Z583 80),Z5371,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u100 Z1793 100),Z7264,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2770 u118 118) u125 125),Z4084⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),Z5869,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u100 Z2057 100),(R Z3119 u92 92)⟩,⟨⟨Z296,Z4957,Z296,Z296⟩,⟨(R Z1206 u32 32),Z6382,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2237,Z3519⟩,⟨⟨Z476,(R (R Z5162 u20 20) u84 84),Z476,Z476⟩,⟨Z1553,Z6744,Z1553,Z1553⟩,Z2454,Z3806⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5415,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1858 100),Z7781,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u63 Z2836 63),(R (R Z4148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4752 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,Z6026,Z1054,Z1054⟩,Z2083,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z5062 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),Z6450,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2264 u36 36),Z3591⟩,⟨⟨Z499,Z5199,Z499,Z499⟩,⟨(R u1 Z1663 1),Z6890,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u54 Z2566 54),Z3866⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5566 u114 114),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R u109 Z1899 109),Z2897,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4790,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z6114,Z1108,Z1108⟩,Z2169,Z3373⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5084 u20 20) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1358,Z6526,Z1358,Z1358⟩,(R u100 Z2288 100),Z3663⟩,⟨⟨Z544,(R Z5279 u114 114),Z544,Z544⟩,⟨(R u100 Z1739 100),Z7049,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2690 u20 20) u36 36),Z3990⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5759,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,Z1963,(R u121 Z2951 121),(R Z4346 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4594,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R Z5839 u114 114),Z882,Z882⟩,(R u71 Z2013 71),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4906 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z6222,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2220,Z3452⟩,⟨⟨(R u65 Z430 65),(R (R Z5146 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6674,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z2394 126),Z3759⟩,⟨⟨Z599,Z5380,Z599,Z599⟩,⟨(R u100 Z1846 100),Z7366,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u62 (R u54 Z2781 54) 62),Z4114⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4682 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z5974,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2064,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z306 7),Z5027,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 Z1217 96),Z6398,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2241,Z3546⟩,⟨⟨Z481,(R (R Z5175 u20 20) u84 84),Z481,Z481⟩,⟨(R u96 Z1580 96),Z6760,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R Z2479 u16 16) u64 64),Z3825⟩,⟨⟨Z683,Z5464,Z683,Z683⟩,⟨(R u100 Z1862 100),Z7831,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R Z2872 u115 115) u127 127),(R (R Z4155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4758 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,Z6050,Z1070,Z1070⟩,(R u121 Z2117 121),Z3319⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),Z6470,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2272,Z3611⟩,⟨⟨Z515,(R Z5216 u114 114),Z515,Z515⟩,⟨(R u65 Z1692 65),Z6895,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2619,Z3881⟩,⟨⟨(R u71 Z742 71),(R Z5711 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u109 Z1905 109),Z2923,Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6138,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2183,Z3384⟩,⟨⟨(R u71 Z366 71),(R (R Z5091 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,Z6578,Z1387,Z1387⟩,(R u109 Z2330 109),Z3690⟩,⟨⟨(R u28 Z549 28),(R Z5299 u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1751 100),Z7141,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R (R Z2714 u84 84) u114 114) u115 115),Z4012⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z5772,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,(R Z1975 u118 118),(R u121 Z2956 121),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4611,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z911 u84 84),Z5848,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u71 Z2021 71),(R u121 Z3048 121)⟩,⟨⟨Z270,(R (R (R Z4915 u20 20) u84 84) u114 114),Z270,Z270⟩,⟨(R u71 Z1171 71),Z6262,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2226,Z3489⟩,⟨⟨Z452,(R (R (R Z5152 u20 20) u84 84) u115 115),Z452,Z452⟩,⟨Z1485,Z6694,Z1485,Z1485⟩,(R Z2423 u45 45),Z3764⟩,⟨⟨(R u109 Z635 109),Z5399,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u100 Z1850 100),Z7603,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u62 (R u54 Z2789 54) 62),(R (R Z4125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u115 115),Z5994,(R Z969 u115 115),(R Z969 u115 115)⟩,Z2070,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z317 7),(R Z5044 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1228 96),Z6418,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2246,Z3563⟩,⟨⟨Z486,(R (R (R Z5180 u20 20) u84 84) u114 114),Z486,Z486⟩,⟨(R u96 Z1585 96),Z6866,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u80 Z2489 80),Z3839⟩,⟨⟨(R Z703 u94 94),(R Z5475 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u100 Z1866 100),(R (R Z2876 u115 115) u127 127),(R (R (R Z4167 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4763 u20 20) u84 84) u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,Z6070,Z1075,Z1075⟩,(R u121 (R u109 Z2126 109) 121),Z3337⟩,⟨⟨Z334,(R (R Z5071 u20 20) u84 84),Z334,Z334⟩,⟨(R (R Z1337 u92 92) u94 94),Z6490,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u100 Z2277 100),Z3635⟩,⟨⟨Z523,Z5258,Z523,Z523⟩,⟨(R u65 Z1701 65),Z6899,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2634,Z3885⟩,⟨⟨(R u71 Z749 71),(R Z5741 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1925,(R Z2927 u118 118),Z4298⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4861,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1132 7),Z6158,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2188,Z3390⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5096 u20 20) u84 84) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1391 u92 92),Z6610,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R u109 Z2345 109) u125 125),Z3708⟩,⟨⟨(R u28 Z560 28),Z5307,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1765,Z7218,Z1765,Z1765⟩,Z2738,Z4023⟩,⟨⟨(R u1 Z817 1),(R Z5777 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1984 7),(R u121 Z2963 121),(R Z4532 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z5802 u114 114) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1993 7),Z3018⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4874,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z6190,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2200,Z3427⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5109 u20 20) u84 84) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1404 28),Z6638,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u126 (R u109 Z2382 109) 126),Z3729⟩,⟨⟨Z574,Z5324,Z574,Z574⟩,⟨(R Z1790 u36 36),Z7261,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2766 u118 118) u125 125),Z4060⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z5858 u114 114),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,(R Z2052 u36 36),(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z293,Z4937,Z293,Z293⟩,⟨(R (R Z1203 u20 20) u32 32),Z6370,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2234,Z3505⟩,⟨⟨Z469,(R (R (R Z5159 u20 20) u84 84) u114 114),Z469,Z469⟩,⟨(R (R Z1497 u94 94) u125 125),Z6731,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u109 Z2438 109),Z3795⟩,⟨⟨Z652,(R Z5406 u114 114),Z652,Z652⟩,⟨(R u100 Z1855 100),Z7630,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u63 Z2827 63),(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4742,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1050,Z6014,Z1050,Z1050⟩,(R u100 Z2075 100),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z322 71),Z5054,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),Z6438,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2255,Z3583⟩,⟨⟨Z491,(R (R Z5188 u20 20) u84 84),Z491,Z491⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6887,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,(R u121 Z2550 121),Z3860⟩,⟨⟨(R u7 Z722 7),(R Z5496 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1871,Z2888,(R (R Z4176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4775,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z6090,Z1088,Z1088⟩,(R (R Z2157 u46 46) u58 58),Z3357⟩,⟨⟨(R u7 Z341 7),(R (R Z5081 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1346 28),Z6514,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u100 Z2283 100),Z3649⟩,⟨⟨Z540,Z5266,Z540,Z540⟩,⟨(R Z1734 u36 36),Z7040,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2671,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z5754,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,Z1951,(R u57 Z2947 57),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4576,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5811,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2007 71),(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4901,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z6210,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2213,Z3446⟩,⟨⟨(R u65 Z424 65),(R (R Z5141 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,Z6658,Z1458,Z1458⟩,(R u126 Z2390 126),Z3756⟩,⟨⟨(R u80 Z585 80),Z5373,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u100 Z1796 100),Z7284,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u62 (R u54 Z2774 54) 62),Z4086⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4678 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),Z5954,(R Z941 u20 20),(R Z941 u20 20)⟩,Z2059,(R Z3120 u92 92)⟩,⟨⟨Z297,Z5019,Z297,Z297⟩,⟨(R (R Z1207 u20 20) u32 32),Z6386,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2238,Z3521⟩,⟨⟨Z478,(R (R Z5163 u20 20) u84 84),Z478,Z478⟩,⟨(R u63 Z1566 63),Z6751,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2459,Z3818⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5458 u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1859 100),Z7796,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2848,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4753 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z6030,Z1058,Z1058⟩,(R u57 Z2086 57),(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u71 Z327 71),(R (R Z5063 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z6458,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2267 u36 36),Z3593⟩,⟨⟨Z503,Z5201,Z503,Z503⟩,⟨(R u1 Z1666 1),Z6892,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2576,Z3868⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5568,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1900,Z2909,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4793 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z6118,Z1114,Z1114⟩,Z2171,Z3375⟩,⟨⟨(R u71 Z363 71),(R (R Z5085 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,Z6530,Z1381,Z1381⟩,Z2291,Z3665⟩,⟨⟨Z545,(R Z5292 u114 114),Z545,Z545⟩,⟨(R u100 Z1740 100),Z7050,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2691 u20 20) u36 36),Z3994⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R Z5768 u114 114),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,(R Z1971 u118 118),(R u121 Z2952 121),(R Z4350 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z888 u20 20),(R Z5840 u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u71 Z2016 71),(R u57 Z3032 57)⟩,⟨⟨Z247,(R (R Z4911 u20 20) u84 84),Z247,Z247⟩,⟨(R u71 Z1165 71),Z6226,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2222,Z3454⟩,⟨⟨(R u65 Z431 65),(R (R Z5148 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6678,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2401,Z3760⟩,⟨⟨(R Z625 u45 45),Z5383,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u100 Z1847 100),Z7598,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u62 (R u54 Z2783 54) 62),Z4116⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4683 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z966 u84 84) u115 115),Z5978,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u100 Z2067 100),(R u126 Z3202 126)⟩,⟨⟨(R u7 Z314 7),(R Z5036 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1222 96),Z6402,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2242,Z3547⟩,⟨⟨Z482,(R (R Z5176 u20 20) u84 84),Z482,Z482⟩,⟨(R u96 Z1581 96),Z6761,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3830⟩,⟨⟨(R u80 Z689 80),(R Z5467 u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1863 100),Z7847,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R Z2873 u115 115) u127 127),(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4759 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,Z6054,Z1072,Z1072⟩,(R u121 Z2119 121),Z3322⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5068 u20 20) u84 84) u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1302 28),Z6478,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u100 Z2273 100),Z3613⟩,⟨⟨Z517,Z5218,Z517,Z517⟩,⟨(R u65 Z1694 65),Z6896,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2620,Z3882⟩,⟨⟨(R u71 Z745 71),(R (R Z5738 u114 114) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u109 Z1914 109),Z2924,Z4276⟩⟩,⟨⟨⟨Z141,(R Z4853 u114 114),Z141,Z141⟩,⟨(R (R Z1127 u94 94) u118 118),Z6142,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2185,Z3385⟩,⟨⟨(R u71 Z367 71),(R (R Z5092 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1388 u92 92),Z6586,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u109 Z2336 109),Z3691⟩,⟨⟨(R u28 Z554 28),(R Z5300 u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1753 100),Z7155,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2719,Z4014⟩,⟨⟨(R u80 Z806 80),(R (R Z5774 u114 114) u115 115),(R u80 Z806 80),(R u80 Z806 80)⟩,(R Z1976 u118 118),(R u121 Z2957 121),Z4407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u114 114),(R (R Z5853 u114 114) u115 115),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R u71 Z2022 71),(R u121 Z3060 121)⟩,⟨⟨Z286,(R (R (R Z4916 u20 20) u84 84) u115 115),Z286,Z286⟩,⟨(R u71 Z1172 71),Z6350,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2228,Z3498⟩,⟨⟨Z453,(R (R Z5153 u20 20) u84 84),Z453,Z453⟩,⟨Z1487,Z6698,Z1487,Z1487⟩,(R u109 Z2428 109),Z3776⟩,⟨⟨(R u109 Z638 109),Z5401,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u100 Z1851 100),Z7604,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u62 (R u54 Z2790 54) 62),(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4711,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5998,Z1023,Z1023⟩,Z2071,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z5045 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1231 u84 84),Z6422,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2248,Z3566⟩,⟨⟨Z487,(R (R (R Z5181 u20 20) u84 84) u114 114),Z487,Z487⟩,⟨(R Z1605 u127 127),Z6875,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u80 Z2493 80),Z3840⟩,⟨⟨Z705,Z5478,Z705,Z705⟩,(R u100 Z1867 100),(R (R Z2877 u115 115) u127 127),(R (R (R Z4168 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4764 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z6074,Z1076,Z1076⟩,(R u121 (R u109 Z2128 109) 121),Z3351⟩,⟨⟨(R u7 Z335 7),(R (R Z5073 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1339 u94 94),Z6498,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2278,Z3642⟩,⟨⟨Z525,Z5259,Z525,Z525⟩,⟨(R u65 Z1704 65),Z6900,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2635,Z3886⟩,⟨⟨(R u71 Z751 71),(R Z5744 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u54 Z1927 54),(R Z2928 u118 118),Z4299⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4865,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),Z6162,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2189,Z3413⟩,⟨⟨Z387,(R (R (R Z5097 u20 20) u84 84) u115 115),Z387,Z387⟩,⟨(R Z1392 u92 92),Z6614,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R u109 Z2346 109) u125 125),Z3710⟩,⟨⟨Z561,Z5308,Z561,Z561⟩,⟨Z1779,Z7223,Z1779,Z1779⟩,(R Z2745 u61 61),(R Z4030 u115 115)⟩,⟨⟨(R u1 Z823 1),Z5783,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1986 7),(R (R u121 Z2964 121) u125 125),Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4568 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5803 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1995 7),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4887,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z6198,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2206,Z3428⟩,⟨⟨(R u65 Z418 65),(R (R Z5112 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1410 28),Z6642,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u126 (R u109 Z2384 109) 126),Z3732⟩,⟨⟨(R u80 Z577 80),(R Z5367 u114 114),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1791,Z7262,Z1791,Z1791⟩,(R (R Z2767 u118 118) u125 125),Z4062⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z5860 u114 114),Z917,Z917⟩,(R Z2053 u36 36),Z3105⟩,⟨⟨Z294,Z4943,Z294,Z294⟩,⟨(R (R Z1204 u20 20) u32 32),Z6374,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,Z2235,Z3506⟩,⟨⟨Z470,(R (R (R Z5160 u20 20) u84 84) u115 115),Z470,Z470⟩,⟨(R (R Z1498 u94 94) u125 125),Z6739,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u109 Z2440 109),Z3799⟩,⟨⟨Z657,(R Z5409 u115 115),Z657,Z657⟩,⟨(R u100 Z1856 100),Z7631,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2828,(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4749,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,Z6018,Z1051,Z1051⟩,Z2076,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z5057 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1270 121),Z6442,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2258,Z3585⟩,⟨⟨Z492,(R (R Z5190 u20 20) u84 84),Z492,Z492⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6888,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R u121 Z2551 121),Z3861⟩,⟨⟨(R u7 Z723 7),(R Z5501 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1894,(R u54 Z2890 54),(R (R Z4178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4778 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z6094,Z1103,Z1103⟩,(R (R Z2159 u46 46) u58 58),Z3359⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5082 u20 20) u84 84) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1347 28),Z6518,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2284,Z3651⟩,⟨⟨Z541,(R Z5271 u114 114),Z541,Z541⟩,⟨(R Z1735 u36 36),Z7044,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2677,Z3986⟩,⟨⟨(R u80 Z797 80),(R Z5755 u114 114),(R u80 Z797 80),(R u80 Z797 80)⟩,Z1954,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4582,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z5814,Z859,Z859⟩,(R u71 Z2010 71),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4904 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z6214,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2217,Z3447⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5142 u20 20) u84 84) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,Z6666,Z1461,Z1461⟩,(R u126 Z2391 126),Z3757⟩,⟨⟨(R u80 Z590 80),(R Z5376 u114 114),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R Z1817 u115 115),Z7287,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u62 (R u54 Z2777 54) 62),(R Z4102 u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4679 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),Z5958,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u100 Z2061 100),(R Z3121 u92 92)⟩,⟨⟨(R u7 Z304 7),Z5022,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1210 96),Z6390,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2239,Z3524⟩,⟨⟨Z479,(R (R (R Z5172 u20 20) u84 84) u114 114),Z479,Z479⟩,⟨(R u63 Z1569 63),Z6755,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R Z2475 u46 46) u64 64),Z3823⟩,⟨⟨(R u80 Z679 80),Z5460,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1860 100),Z7827,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2854,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4754 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1060,Z6034,Z1060,Z1060⟩,(R u121 Z2112 121),Z3317⟩,⟨⟨(R u71 Z328 71),(R (R Z5064 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z6462,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u100 Z2270 100),Z3596⟩,⟨⟨Z512,(R Z5202 u114 114),Z512,Z512⟩,⟨(R u1 Z1672 1),Z6893,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u54 Z2579 54),Z3875⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5574 u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u109 Z1902 109),Z2910,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4797,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),Z6126,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2173,Z3380⟩,⟨⟨(R u71 Z364 71),(R (R Z5086 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,Z6570,Z1384,Z1384⟩,(R u109 Z2323 109),Z3670⟩,⟨⟨Z546,Z5295,Z546,Z546⟩,⟨Z1743,Z7051,Z1743,Z1743⟩,(R (R Z2692 u20 20) u36 36),Z4010⟩,⟨⟨(R u80 Z802 80),Z5770,(R u80 Z802 80),(R u80 Z802 80)⟩,(R Z1973 u118 118),(R u121 Z2953 121),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4598 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R Z5841 u114 114),Z895,Z895⟩,(R u71 Z2018 71),(R u57 Z3034 57)⟩,⟨⟨Z268,(R (R Z4912 u20 20) u84 84),Z268,Z268⟩,⟨(R u71 Z1167 71),Z6238,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2223,Z3456⟩,⟨⟨Z436,(R (R Z5150 u20 20) u84 84),Z436,Z436⟩,⟨(R Z1473 u61 61),Z6682,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u63 Z2407 63),Z3762⟩,⟨⟨(R u109 Z629 109),Z5388,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u100 Z1848 100),Z7601,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u62 (R u54 Z2786 54) 62),(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4684 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z5982,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u100 Z2068 100),(R u126 Z3205 126)⟩,⟨⟨(R u7 Z315 7),Z5038,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 Z1223 96),Z6406,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2243,Z3550⟩,⟨⟨Z483,(R (R (R (R Z5178 u20 20) u84 84) u114 114) u115 115),Z483,Z483⟩,⟨(R u96 Z1582 96),Z6809,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2485,Z3833⟩,⟨⟨(R u80 Z691 80),Z5469,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1864 100),Z7852,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R Z2874 u115 115),(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4761 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1073,Z6058,Z1073,Z1073⟩,(R u121 (R u109 Z2121 109) 121),Z3326⟩,⟨⟨(R u71 Z332 71),(R (R Z5069 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6482,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2274,Z3620⟩,⟨⟨Z518,Z5219,Z518,Z518⟩,⟨(R u65 Z1695 65),Z6897,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2623,Z3883⟩,⟨⟨(R u71 Z746 71),(R Z5739 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1920,(R Z2925 u118 118),Z4278⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4857,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6150,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2186,Z3386⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5093 u20 20) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1389 u92 92),Z6602,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R u109 Z2342 109) u125 125),Z3696⟩,⟨⟨Z555,(R Z5301 u114 114),Z555,Z555⟩,⟨Z1756,Z7158,Z1756,Z1756⟩,(R u54 Z2729 54),Z4015⟩,⟨⟨Z811,(R Z5775 u114 114),Z811,Z811⟩,Z1977,(R u121 Z2961 121),Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5854 u114 114) u115 115),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u71 Z2023 71),(R (R Z3069 u115 115) u127 127)⟩,⟨⟨Z287,(R (R Z4918 u20 20) u84 84),Z287,Z287⟩,⟨(R u71 Z1174 71),Z6354,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2230,Z3500⟩,⟨⟨Z456,(R (R Z5154 u20 20) u84 84),Z456,Z456⟩,⟨Z1490,Z6702,Z1490,Z1490⟩,(R u109 Z2429 109),Z3780⟩,⟨⟨(R u109 Z641 109),(R (R Z5403 u114 114) u115 115),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u100 Z1852 100),Z7615,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u62 (R u54 Z2792 54) 62),(R (R Z4127 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,Z6002,Z1044,Z1044⟩,Z2072,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z319 71),(R Z5047 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),Z6426,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2249,Z3568⟩,⟨⟨Z488,(R (R (R Z5184 u20 20) u84 84) u115 115),Z488,Z488⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6878,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,Z2501,Z3854⟩,⟨⟨(R u7 Z716 7),Z5479,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1868 100),Z2878,(R (R (R Z4170 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4765 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,Z6078,Z1077,Z1077⟩,Z2136,Z3352⟩,⟨⟨(R u7 Z337 7),(R (R Z5077 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6502,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u100 Z2279 100),Z3644⟩,⟨⟨Z529,(R Z5262 u114 114),Z529,Z529⟩,⟨Z1706,Z6908,Z1706,Z1706⟩,Z2666,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z5747,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,Z1928,(R Z2930 u118 118),Z4302⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4866,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1137 7),Z6166,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2194,Z3422⟩,⟨⟨(R u1 Z389 1),(R (R Z5098 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z6622,Z1393,Z1393⟩,(R (R u109 Z2347 109) u125 125),Z3713⟩,⟨⟨(R u28 Z562 28),Z5310,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1787 u36 36),Z7257,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2757,Z4038⟩,⟨⟨(R u65 Z840 65),Z5786,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1987 7),(R u126 (R u121 Z2992 121) 126),Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4570 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z5804 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1996 7),(R u57 Z3020 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4892 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z6202,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2207,Z3430⟩,⟨⟨(R u65 Z421 65),(R (R Z5113 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z6646,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R u126 Z2386 126),Z3750⟩,⟨⟨(R u80 Z579 80),Z5369,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u100 Z1792 100),Z7263,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R Z2769 u118 118) u125 125),Z4082⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z5863 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2055 u36 36),Z3118⟩,⟨⟨Z295,Z4950,Z295,Z295⟩,⟨(R Z1205 u20 20),Z6378,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2236,Z3517⟩,⟨⟨Z472,(R (R Z5161 u20 20) u84 84),Z472,Z472⟩,⟨(R Z1499 u125 125),Z6743,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2452 u127 127),Z3800⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5412,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1857 100),Z7780,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u63 Z2830 63),(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4751 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,Z6022,Z1053,Z1053⟩,Z2080,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z5058 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),Z6446,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2261,Z3589⟩,⟨⟨Z493,Z5197,Z493,Z493⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,(R (R Z2556 u114 114) u115 115),Z3863⟩,⟨⟨(R u7 Z725 7),Z5503,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1897 u45 45),(R u54 Z2894 54),(R (R Z4180 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z6102,Z1105,Z1105⟩,(R (R Z2162 u46 46) u58 58),Z3372⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5083 u20 20) u84 84) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1349 28),Z6522,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u100 Z2285 100),Z3661⟩,⟨⟨Z543,Z5275,Z543,Z543⟩,⟨(R Z1736 u36 36),Z7048,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z2689 u20 20) u36 36),Z3988⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z5758,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,Z1957,(R u121 Z2949 121),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4584,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5838 u114 114) u115 115),Z864,Z864⟩,(R u71 Z2012 71),(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4905 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z6218,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2219,Z3451⟩,⟨⟨(R u65 Z428 65),(R (R Z5145 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6670,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 Z2393 126),Z3758⟩,⟨⟨(R Z596 u92 92),Z5378,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1845 100),Z7328,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u62 (R u54 Z2780 54) 62),Z4107⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4680 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5962,Z943,Z943⟩,(R u100 Z2062 100),(R Z3123 u92 92)⟩,⟨⟨(R u7 Z305 7),Z5025,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1212,Z6394,Z1212,Z1212⟩,Z2240,Z3545⟩,⟨⟨Z480,(R (R (R Z5173 u20 20) u84 84) u115 115),Z480,Z480⟩,⟨(R Z1574 u32 32),Z6759,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3824⟩,⟨⟨(R u80 Z680 80),Z5461,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1861 100),Z7830,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2855,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4757 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,Z6046,Z1067,Z1067⟩,(R u121 (R u109 Z2115 109) 121),Z3318⟩,⟨⟨(R u71 Z329 71),(R (R Z5066 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),Z6466,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2271,Z3606⟩,⟨⟨Z514,Z5211,Z514,Z514⟩,⟨(R u65 Z1689 65),Z6894,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2584 u58 58),Z3880⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5581,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1903,Z2911,Z4254⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4807 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6134,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2177,Z3382⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5088 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1386,Z6574,Z1386,Z1386⟩,(R u109 Z2325 109),Z3689⟩,⟨⟨Z548,Z5296,Z548,Z548⟩,⟨(R u100 Z1749 100),Z7103,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u100 Z2709 100),Z4011⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z5771,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,(R Z1974 u118 118),(R u121 Z2955 121),Z4359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4602 u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,Z5847,Z907,Z907⟩,(R u71 Z2019 71),(R u121 Z3047 121)⟩,⟨⟨Z269,(R (R Z4914 u20 20) u84 84),Z269,Z269⟩,⟨(R u71 Z1169 71),Z6258,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2224,Z3458⟩,⟨⟨Z440,(R (R (R Z5151 u20 20) u84 84) u114 114),Z440,Z440⟩,⟨Z1484,Z6690,Z1484,Z1484⟩,(R u63 Z2411 63),Z3763⟩,⟨⟨(R u109 Z632 109),(R Z5397 u114 114),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u100 Z1849 100),Z7602,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u62 (R u54 Z2787 54) 62),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4686 u114 114),Z35,Z35⟩,⟨(R (R Z968 u84 84) u115 115),Z5986,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R u100 Z2069 100),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨(R u7 Z316 7),(R Z5043 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1224,Z6414,Z1224,Z1224⟩,Z2245,Z3551⟩,⟨⟨Z485,(R (R (R Z5179 u20 20) u84 84) u114 114),Z485,Z485⟩,⟨(R u96 Z1584 96),Z6855,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u80 Z2487 80),Z3835⟩,⟨⟨(R u80 Z693 80),Z5470,(R u80 Z693 80),(R u80 Z693 80)⟩,(R u100 Z1865 100),(R Z2875 u127 127),(R (R (R Z4166 u20 20) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4762 u20 20) u84 84) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,Z6066,Z1074,Z1074⟩,(R u121 Z2123 121),Z3328⟩,⟨⟨(R u71 Z333 71),(R (R Z5070 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6486,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u100 Z2276 100),Z3633⟩,⟨⟨Z519,Z5233,Z519,Z519⟩,⟨(R u65 Z1698 65),Z6898,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2632,Z3884⟩,⟨⟨(R u71 Z748 71),(R Z5740 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1924,(R Z2926 u118 118),(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4859,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1129,Z6154,Z1129,Z1129⟩,Z2187,Z3388⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5095 u20 20) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1390 u92 92),Z6606,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R u109 Z2344 109) u125 125),Z3707⟩,⟨⟨(R u28 Z556 28),(R Z5305 u115 115),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1763 u114 114),Z7167,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2735,Z4022⟩,⟨⟨(R u1 Z814 1),(R Z5776 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1981 7),(R u121 Z2962 121),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4650 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z5855 u114 114) u115 115),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,Z2030,Z3071⟩,⟨⟨Z289,(R (R Z4919 u20 20) u84 84),Z289,Z289⟩,⟨(R u71 Z1175 71),Z6358,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2232,Z3501⟩,⟨⟨Z459,(R (R Z5155 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1495 u94 94) u125 125),Z6710,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u109 Z2431 109),Z3789⟩,⟨⟨(R u109 Z644 109),(R Z5404 u114 114),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u100 Z1853 100),Z7627,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2825,(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4714,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z6006,Z1046,Z1046⟩,(R u100 Z2073 100),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z320 71),Z5051,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z6430,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2252,Z3569⟩,⟨⟨Z489,(R (R (R Z5185 u20 20) u84 84) u115 115),Z489,Z489⟩,⟨(R u96 Z1641 96),Z6884,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u57 Z2509 57),Z3858⟩,⟨⟨(R u7 Z719 7),(R (R Z5494 u114 114) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1869 100),Z2884,(R (R (R Z4171 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨Z87,(R (R Z4766 u20 20) u84 84),Z87,Z87⟩,⟨Z1079,Z6082,Z1079,Z1079⟩,Z2138,Z3353⟩,⟨⟨(R u7 Z338 7),(R (R Z5078 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z6506,Z1341,Z1341⟩,Z2280,Z3645⟩,⟨⟨Z535,Z5264,Z535,Z535⟩,⟨Z1712,Z6967,Z1712,Z1712⟩,Z2667,Z3975⟩,⟨⟨(R u96 (R u80 Z790 80) 96),Z5748,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,Z1931,(R u57 Z2940 57),Z4306⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4869,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u7 Z1139 7),Z6178,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2196,Z3424⟩,⟨⟨(R u1 Z392 1),(R (R Z5099 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1397 28),Z6626,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u126 (R u109 Z2377 109) 126),Z3716⟩,⟨⟨(R u28 Z566 28),(R Z5321 u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1788 u36 36),Z7258,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2758,Z4042⟩,⟨⟨(R u65 Z843 65),(R Z5796 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1990 7),(R u126 (R u121 Z2997 121) 126),Z4556⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24798 ok24798)
