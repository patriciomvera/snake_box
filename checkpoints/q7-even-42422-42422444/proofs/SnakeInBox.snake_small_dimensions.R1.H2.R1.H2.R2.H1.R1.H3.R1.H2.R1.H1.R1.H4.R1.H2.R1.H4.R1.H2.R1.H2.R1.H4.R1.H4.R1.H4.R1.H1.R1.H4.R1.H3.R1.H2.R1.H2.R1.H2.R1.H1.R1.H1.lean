import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s31542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 29140078338083) (lf 954865383637680186) (lf 29140078338083) (lf 29140078338083)) (node (lf 12101532530700077023300) (lf 7305658325498614562824) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407411962059) (lf 8781559997477323096102) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 106507) (lf 9329049672) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 1035945569556414550) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 7453160222693544607756) (lf 16040730831) (lf 16040730831)) (lf 7986798647)) (node (node (lf 11879456905) (lf 85769423601692) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 1103496267847827476) (lf 3959873587) (lf 3959873587)) (node (lf 15101255893) (lf 765693303332274196) (lf 15101255893) (lf 15101255893)) (lf 3522845)) (node (node (lf 85231410240267290920763402) (lf 98964100005940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1507504) (lf 6124949611188743929864) (lf 1507504) (lf 1507504)) (node (lf 128108474425509) (lf 8781532967083465801750) (lf 128108474425509) (lf 128108474425509)) (lf 3342667))) (node (node (node (lf 1335429) (lf 85769423388683) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 116555749425224) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416439491) (lf 8560081958509419560968) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 7674728341350577111096) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 116557561659476) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292645) (lf 1035951067114553440) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329751244) (lf 6789149493632830849036) (lf 123159329751244) (lf 123159329751244)) (lf 1949886)) (node (node (lf 12013756563) (lf 8486484144393913319452) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 1103478676735262756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853205) (lf 7674638249566820237332) (lf 14832853205) (lf 14832853205)) (lf 3195179)) (node (node (lf 1286173) (lf 981883682330198068) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 7010429355525432049672) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 6789167515727921758234) (lf 61029808136231) (lf 61029808136231)) (lf 3539285))) (node (node (node (lf 4630585349) (lf 94567329103916) (lf 4630585349) (lf 4630585349)) (node (lf 15637733541) (lf 128650377510984) (lf 15637733541) (lf 15637733541)) (node (lf 1495237412451287052) (lf 7674755336560062316552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211025) (lf 8560199086184591867974) (lf 7584211025) (lf 7584211025))) (node (node (lf 385055) (lf 123154631360608) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 1103464381204840456) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 7453376395475658784780) (lf 14295916691) (lf 14295916691)) (lf 3227913)) (node (node (lf 117110136348821) (lf 94565516623916) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 1103509463463952426) (lf 1531963) (lf 1531963)) (node (lf 12913148743045081579550) (lf 1044916484390502420) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506485)) (node (node (lf 2214846491) (lf 126450682888246) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878448541828) (lf 7231799291609604079624) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 909834881834975264) (lf 131407143297191) (lf 131407143297191)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 9060679734) (lf 13221798021) (lf 13221798021)) (node (lf 15637880969) (lf 112158240014412) (lf 15637880969) (lf 15637880969)) (node (lf 8707854109071898132620) (lf 7231790286609372577804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007219)) (node (node (lf 1695919) (lf 128651921129578) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1103472078054785036) (lf 16040452263) (lf 16040452263)) (node (lf 14832803989) (lf 7674521155976508391444) (lf 14832803989) (lf 14832803989)) (lf 3227927)) (node (node (lf 117658348609670) (lf 1008900882047959084) (lf 117658348609670) (lf 117658348609670)) (node (lf 11732412989545260630046) (lf 134703328510020) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 7231871356900223533078) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 53328528777233) (lf 125351842578486) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023109831) (lf 828737101985218568) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 8560181053094384680996) (lf 62129454227529) (lf 62129454227529)) (lf 3162479)))) (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 981886981401952314) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829174317131) (lf 8781397851398063046664) (lf 58829174317131) (lf 58829174317131)) (node (lf 1071986469458690250) (lf 7674674290458467172394) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1155211) (lf 9329115208) (lf 1155211) (lf 1155211)) (node (lf 8633913990596238000266) (lf 117655798153302) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 6272586616372495335436) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 1204243) (lf 963856087936204828) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1103478675795738646) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 882786895388737556) (lf 1794139) (lf 1794139)) (lf 3277089)) (node (node (lf 102815008792731) (lf 1026919677798449204) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 7305541231908302716936) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 8560181045397803286550) (lf 128108474179749) (lf 128108474179749)) (lf 3490125))) (node (node (node (lf 1597575) (lf 85771236081692) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 119854284357704) (lf 56628540137507) (lf 56628540137507)) (node (lf 8043708269824413548682) (lf 7674674271766769500168) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110620845065368920025317422) (lf 8560181064089500958776) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552868493) (lf 117657073287254) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 123153356292192) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329734800) (lf 7231889365801174908940) (lf 123159329734800) (lf 123159329734800)) (lf 925793)) (node (node (lf 3556941843) (lf 1008892086491807772) (lf 3556941843) (lf 3556941843)) (node (lf 34638441930775) (lf 1103496268921569316) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101305037) (lf 855765299369590804) (lf 15101305037) (lf 15101305037)) (lf 3440941)) (node (node (lf 18143888187405) (lf 8486529193584326639668) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 7674512142180183867400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 7674674281662374150170) (lf 131407277777123) (lf 131407277777123)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 981883684142137396) (lf 2483200005) (lf 2483200005)) (node (lf 12416508041) (lf 954875279242330188) (lf 12416508041) (lf 12416508041)) (node (lf 130306155323595) (lf 8560226073697495678984) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584161841) (lf 8781695123058330501190) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187975) (lf 125351842578443) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1103478674856214536) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8781695091172493295628) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 954862087519248530) (lf 837764096744439852) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414162721943142426) (lf 1103496269726875696) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338081) (lf 828744798566613014) (lf 6510338081) (lf 6510338081)) (lf 3424567)) (node (node (lf 2080595991) (lf 112158239719478) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 675614717204676616) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 909835981346619424) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457381))) (node (node (node (lf 319495) (lf 963872584167505978) (lf 319495) (lf 319495)) (node (lf 1044936279761125512) (lf 1008922872817385556) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465227) (lf 666609716973174796) (lf 5436465227) (lf 5436465227)) (lf 1859795)) (node (node (lf 2214731789) (lf 8053981195) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 1103483073171226636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641470535) (lf 6051225691885624573972) (lf 52232641470535) (lf 52232641470535)) (lf 3490073)) (node (node (lf 2214780937) (lf 1035922479812231212) (lf 2214780937) (lf 2214780937)) (node (lf 12819325103) (lf 1103496271203270726) (lf 12819325103) (lf 12819325103)) (node (lf 15772442819) (lf 7453250300183650320406) (lf 15772442819) (lf 15772442819)) (lf 3162439)) (node (node (lf 2885984291) (lf 128650377510966) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 936823494652723208) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13282196226605860044872) (lf 7010591501604692099110) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 9060614155) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 1026922977675739194) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 7453250292487068925960) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 8560199070791429079082) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155085) (lf 112159515082828) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 1026940569861783642) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 7305604284502109274124) (lf 62128917192777) (lf 62128917192777)) (lf 2007277)) (node (node (lf 1812127763) (lf 85769960620060) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112869924) (lf 1103509462121775126) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1558297154224209946) (lf 1044916484389994516) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227941)) (node (node (lf 120409073885339) (lf 918833287546896436) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 5534689829625983565832) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 738675003700281370) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260753))) (node (node (node (lf 1335443) (lf 963864887317676076) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 123152819290184) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058124478159274122) (lf 7674728314962298044424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 7674737355146901635140) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7526974222789667537028) (lf 119856096477274) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 1053967665184194660) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 8560054939110678544396) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 5704687637) (lf 1035913684256079900) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 1103483074916057126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832738461) (lf 7453376399873705295892) (lf 14832738461) (lf 14832738461)) (lf 3178801)) (node (node (lf 1279039888305586188) (lf 1035926878395613236) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840311491) (lf 5682272789415183171592) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 936842186350477344) (lf 131407277777063) (lf 131407277777063)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 98965107179572) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 981896877006602316) (lf 11879620745) (lf 11879620745)) (node (lf 130306155323589) (lf 5682263784414951669772) (lf 130306155323589) (lf 130306155323589)) (lf 974899)) (node (node (lf 1302667) (lf 125352379449355) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1103492968507588616) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 6124994653782087483412) (lf 46734814781461) (lf 46734814781461)) (lf 3326221)) (node (node (lf 1237015) (lf 918828890037256236) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 1103489673193881656) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 1044917583901622294) (lf 1859683) (lf 1859683)) (lf 3473723)) (node (node (lf 6375596055) (lf 1026938369496236086) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 6789095448238279049224) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 1044949469739221024) (lf 1908841) (lf 1908841)) (lf 3424615))) (node (node (node (lf 1368199) (lf 102262098051083) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 1035944470581657684) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 6051207673089068548108) (lf 5302214727) (lf 5302214727)) (lf 2007269)) (node (node (lf 3288473609) (lf 774704905868115996) (lf 3288473609) (lf 3288473609)) (node (lf 1450159) (lf 1103509461450686476) (lf 1450159) (lf 1450159)) (node (lf 12618104422856248573974) (lf 7010456383720266088468) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3277083)) (node (node (lf 3825475605) (lf 94566053969964) (lf 3825475605) (lf 3825475605)) (node (lf 1564831) (lf 1103509466014089296) (lf 1564831) (lf 1564831)) (node (lf 57731139264581) (lf 7231952421693516349462) (lf 57731139264581) (lf 57731139264581)) (lf 3293511)) (node (node (lf 12013838499) (lf 1026922976333332538) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 6493992579054663139336) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 7674674288259443916838) (lf 61030076604459) (lf 61030076604459)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301926486044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 102262635364410) (lf 15369347237) (lf 15369347237)) (node (lf 129206509478091) (lf 7231916385199915925512) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 7453376415266868084784) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 116555749425163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 1053962167626055770) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553901350691461298487312) (lf 765688905285763084) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16577847487)) (node (node (lf 14161191059) (lf 954848890426392604) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 134704133701664) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960977551514) (lf 6789149498030877360148) (lf 120960977551514) (lf 120960977551514)) (lf 3260711)) (node (node (lf 8043492070650799079562) (lf 954862085102796852) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 6124985639985762959368) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 936833390257373210) (lf 61029942616135) (lf 61029942616135)) (lf 3391829))) (node (node (node (lf 1089541) (lf 94565516541963) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 125351842578504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 7674737322161552801800) (lf 42336231399437) (lf 42336231399437)) (node (lf 1076488969238724782) (lf 8781560013969997512772) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 253969) (lf 119856096542810) (lf 253969) (lf 253969)) (node (lf 1062946280693858444) (lf 126451891175526) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586579) (lf 7674674273965792755724) (lf 6107586579) (lf 6107586579)) (lf 3350935)) (node (node (lf 117108525670547) (lf 810742494550982700) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136309) (lf 134701315244070) (lf 66524279136309) (lf 66524279136309)) (node (lf 105784551419033653416149022) (lf 7674755343157132083220) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375413)) (node (node (lf 120956816408716) (lf 1008908577555300406) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907840311429) (lf 6272568599774962565128) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 891813885987192864) (lf 131407143526567) (lf 131407143526567)) (lf 3277151))) (node (node (node (lf 11074117765) (lf 9060286518) (lf 11074117765) (lf 11074117765)) (node (lf 15637717129) (lf 1035940071998275660) (lf 15637717129) (lf 15637717129)) (node (lf 130305886822541) (lf 6272559594774731063308) (lf 130305886822541) (lf 130305886822541)) (lf 1666396739890462770)) (node (node (lf 1433735) (lf 126451891093515) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1103512759717183496) (lf 11745452199) (lf 11745452199)) (node (lf 186922681532436) (lf 7010438369321756573716) (lf 186922681532436) (lf 186922681532436)) (lf 3260687)) (node (node (lf 84023517546408279781031942) (lf 963864885774172204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 1103490773108179006) (lf 102816283967642) (lf 102816283967642)) (node (lf 106993846205060452603936802) (lf 7305649325995941199894) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3244351)) (node (node (lf 12819095703) (lf 119854821228598) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 693629115714191368) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642343) (lf 8560054952304818077732) (lf 66528037642343) (lf 66528037642343)) (lf 3441003))) (node (node (node (lf 4899086345) (lf 102263910498362) (lf 4899086345) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 981902374027870294) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 6789077436038792790028) (lf 7449731143) (lf 7449731143)) (lf 8121147495)) (node (node (lf 5436219409) (lf 810733702350274588) (lf 5436219409) (lf 5436219409)) (node (lf 1450129) (lf 1103478675661520916) (lf 1450129) (lf 1450129)) (node (lf 14430036119) (lf 693635712783958036) (lf 14430036119) (lf 14430036119)) (lf 3391773)) (node (node (lf 1261038683465875464) (lf 1008905279020384308) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12752191664) (lf 5460866824533992112136) (lf 12752191664) (lf 12752191664)) (node (lf 1603338648727339044) (lf 7305793441184017317910) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3162443)) (node (node (lf 15235080355) (lf 102262635036730) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 6272640657369000624136) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630361895557480490) (lf 7674728331454972461094) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 55528357404707) (lf 963872582355566650) (lf 55528357404707) (lf 55528357404707)) (node (lf 12101532530700077023240) (lf 7674593206973476683784) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 131407411962027) (lf 8560226090190170095654) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 221195) (lf 8053653511) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 1035945570093285462) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 8559964867118130970636) (lf 13893198023) (lf 13893198023)) (lf 7986667575)) (node (node (lf 14026940553) (lf 85769960472604) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 1103509461987557396) (lf 12550840499) (lf 12550840499)) (node (lf 1753300) (lf 792714901499150356) (lf 1753300) (lf 1753300)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 837768494254080052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 6272523563778688778248) (lf 1597507) (lf 1597507)) (node (lf 130307497681061) (lf 7453376400973216923670) (lf 130307497681061) (lf 130307497681061)) (lf 3391821))) (node (node (node (lf 1597573) (lf 85771236016156) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 116556286296136) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206509461699) (lf 7010591485112017682440) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929895) (lf 8560172056890246201400) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95117487743109) (lf 117656804786262) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 1035951067651424352) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 7453232280287582666764) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16510730430)) (node (node (lf 14161240211) (lf 981870488190664732) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 1103483074781839396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853197) (lf 7674674278363839266836) (lf 14832853197) (lf 14832853197)) (lf 3260715)) (node (node (lf 18143888236565) (lf 981883682867068980) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 7231790284410349322248) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 7674611231267590848538) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 98965375074356) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 128650914381896) (lf 12416589991) (lf 12416589991)) (node (lf 1495239061920055308) (lf 909801897828368392) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7584210993) (lf 8781560015069509140550) (lf 7584210993) (lf 7584210993))) (node (node (lf 647215) (lf 123154362990688) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 134699301470216) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 8560181039900245147660) (lf 14698602707) (lf 14698602707)) (lf 3293449)) (node (node (lf 117110136283269) (lf 94566053494828) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 1103483075587145776) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 6272586621870053474326) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 2214846487) (lf 7516782646) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 7305586267904576503816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 936856480001851424) (lf 135805189808295) (lf 135805189808295)) (lf 3375461))) (node (node (node (lf 1105927) (lf 8053506059) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 963886876543598676) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8707854107422429315212) (lf 7305577262904345001996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023651)) (node (node (lf 7600842271574581133446) (lf 128650914381835) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 1103473177566429196) (lf 16040583343) (lf 16040583343)) (node (lf 14295802005) (lf 675621314274443284) (lf 14295802005) (lf 14295802005)) (lf 3277079)) (node (node (lf 2214780949) (lf 1008900882584829996) (lf 2214780949) (lf 2214780949)) (node (lf 1432179320012783646) (lf 1103509465208782916) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15772475619) (lf 7305658333195195957270) (lf 15772475619) (lf 15772475619)) (lf 3195205)) (node (node (lf 10625756950164884652048) (lf 125352379449398) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 963883583311200390) (lf 882780298318970888) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500738633) (lf 8560226089090658467876) (lf 66527500738633) (lf 66527500738633)) (lf 3260783)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 1008908578629353530) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 6494019600652427411464) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 8560172049193664806954) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1269899) (lf 963882479503720524) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 1008926170815397978) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750395977) (lf 6789095450437302304780) (lf 53331750395977) (lf 53331750395977)) (lf 8121147497)) (node (node (lf 1543675923) (lf 981870486714122268) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1103489670912180246) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 891794094777696276) (lf 52232909840411) (lf 52232909840411)) (lf 3293473)) (node (node (lf 120407194837147) (lf 1035926877187407924) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 7453115184498247565320) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 8781541974282720559126) (lf 130307497435301) (lf 130307497435301)) (lf 3178833))) (node (node (node (lf 1204363) (lf 810742500255236140) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 119854821228616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634004080183119200394) (lf 828737104535552008) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143398363182) (lf 7674755362948341383224) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293049477) (lf 1026940571136852058) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 1035953266137808996) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 7305676342096147333132) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 3557007381) (lf 1026906484464451612) (lf 3557007381) (lf 3557007381)) (node (lf 31339772698647) (lf 134701181026340) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101304989) (lf 7305793440084505690132) (lf 15101304989) (lf 15101304989)) (lf 3457325)) (node (node (lf 1279039888305635348) (lf 1026919678603984948) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681079912863791333380) (lf 666607517949919240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 828753594659684384) (lf 128108608643239) (lf 128108608643239)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 98963563118599) (lf 4630683653) (lf 4630683653)) (node (lf 15637880999) (lf 963882477960216652) (lf 15637880999) (lf 15637880999)) (node (lf 114912724082829) (lf 1044909887320735752) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 8560226109981379395658) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302673) (lf 125353654616164) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1103483072902791176) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 5682272796012252938260) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 954862087049461892) (lf 94565516771372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276715) (lf 134701986332720) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510223393) (lf 882787994900365334) (lf 6510223393) (lf 6510223393)) (lf 3359035)) (node (node (lf 4228112411) (lf 1035944469373550646) (lf 4228112411) (lf 4228112411)) (node (lf 47833655337027) (lf 8559964864919107715080) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076843046387410583718) (lf 936857579513495584) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506533))) (node (node (node (lf 581639) (lf 981886982677020730) (lf 581639) (lf 581639)) (node (lf 1044936280432230536) (lf 1026937270790029396) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5436465223) (lf 8559955859918876213260) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 3288473613) (lf 9329115248) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 1103490769752735756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 6272586620770541846548) (lf 52232641372183) (lf 52232641372183)) (lf 3162395)) (node (node (lf 3825475607) (lf 1035922480349102124) (lf 3825475607) (lf 3825475607)) (node (lf 12819325087) (lf 134703462727750) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 7231916392896497319958) (lf 15772442787) (lf 15772442787)) (lf 3211591)) (node (node (lf 2886000675) (lf 128650914381878) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 74773099184136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257893) (lf 7231952430489609371686) (lf 15638257893) (lf 15638257893)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 9329115143) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 1035930176393625658) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291233317385788735498) (lf 7674611221371986198536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 936842187290312746) (lf 15906726117) (lf 15906726117))) (node (node (lf 42333143965709) (lf 112158239719435) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 1035947768579670106) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 7453178237092054122508) (lf 62127843385361) (lf 62127843385361)) (lf 2007261)) (node (node (lf 10134659219) (lf 918820093407363100) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869908) (lf 1103475377529241626) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1558295504352788506) (lf 6272631656766815633428) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 120409073901723) (lf 918833288083767348) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 5682263782215928414216) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 765696601867157530) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293521))) (node (node (node (lf 1597587) (lf 963864887586111532) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 123153356161096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 882780300064096264) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 8560181070686570725444) (lf 16040943823) (lf 16040943823))) (node (node (lf 7527046280383705464964) (lf 119854821228551) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 125352379547748) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839151171) (lf 8560081960708442816524) (lf 5839151171) (lf 5839151171)) (lf 3252619)) (node (node (lf 46732801187861) (lf 1053928082228723740) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 1103489671985922086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8265136760400524181660) (lf 7674737328758622568468) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211569)) (node (node (lf 86322065875085) (lf 1053941276368257076) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 675614713043927048) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288199) (lf 882802288551657504) (lf 135805324288199) (lf 135805324288199)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 98964099989515) (lf 11074084997) (lf 11074084997)) (node (lf 15637815461) (lf 1008918474234003532) (lf 15637815461) (lf 15637815461)) (node (lf 114912724033677) (lf 666609712812425228) (lf 114912724033677) (lf 114912724033677)) (lf 811091)) (node (node (lf 1433739) (lf 125353654681700) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1103496267042521096) (lf 11879702695) (lf 11879702695)) (node (lf 186922681647172) (lf 6272568606372032331796) (lf 186922681647172) (lf 186922681647172)) (lf 3162383)) (node (node (lf 3691175955) (lf 8265096202707324796972) (lf 3691175955) (lf 3691175955)) (node (lf 104466155454634) (lf 1103490772705525816) (lf 104466155454634) (lf 104466155454634)) (node (lf 6913040483) (lf 6272631657866327261206) (lf 6913040483) (lf 6913040483)) (lf 3506491)) (node (node (lf 6375858207) (lf 117655261069366) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 7305604282303086018568) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 6789149506826970382372) (lf 62129454243941) (lf 62129454243941)) (lf 3309929))) (node (node (node (lf 1630343) (lf 102263910432826) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 1053958868554301524) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 6124994649384040972300) (lf 6375989323) (lf 6375989323)) (lf 2007253)) (node (node (lf 5435957257) (lf 810733698457960476) (lf 5435957257) (lf 5435957257)) (node (lf 1450157) (lf 1103466581033435156) (lf 1450157) (lf 1450157)) (node (lf 14430134471) (lf 7305604288900155785236) (lf 14430134471) (lf 14430134471)) (lf 3293467)) (node (node (lf 3825377289) (lf 98960878780468) (lf 3825377289) (lf 3825377289)) (node (lf 12819325103) (lf 1103512764549021776) (lf 12819325103) (lf 12819325103)) (node (lf 55531981545509) (lf 7305739397988488773654) (lf 55531981545509) (lf 55531981545509)) (lf 3342663)) (node (node (lf 15235063971) (lf 1035930175722291258) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 7231862342004387381256) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545429098570) (lf 828753597209968678) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473779)))) (node (node (node (node (lf 1106053) (lf 1008892087498440732) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 112157702848584) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 7305703361494888349704) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 8560181059691454447664) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 116557561593940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 119854821408858) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901350691461298454544) (lf 855760899175350284) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2015470)) (node (node (lf 10403111059) (lf 954848890963263516) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 134705744511008) (lf 99517816152213) (lf 99517816152213)) (node (lf 990912328639266970) (lf 7674593213570546450452) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309863)) (node (node (lf 8043618172539944263818) (lf 963869283820683316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 6272559592575707807752) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 6272640667264605274138) (lf 61029942616103) (lf 61029942616103)) (lf 3424597))) (node (node (node (lf 872488965) (lf 94567329038380) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 125352379449416) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 891787499318853640) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211049) (lf 8560226106682844512324) (lf 7584211049) (lf 7584211049))) (node (node (lf 385041) (lf 1053965467436007520) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 128650914431082) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8560117989505461846028) (lf 14430150867) (lf 14430150867)) (lf 3514795)) (node (node (lf 117110136283283) (lf 810742498443296812) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639543) (lf 1103509463195516966) (lf 8120639543) (lf 8120639543)) (node (lf 12913153249393756520478) (lf 909808494898135060) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3391797)) (node (node (lf 990878240020267148) (lf 1026922976333217846) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 6493929528659879837704) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 936849882931986464) (lf 127008828350631) (lf 127008828350631)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 9060614198) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 1035940072535146572) (lf 12416589961) (lf 12416589961)) (node (lf 8707854109071898132676) (lf 6493920523659648335884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023669)) (node (node (lf 1695879) (lf 126453166309478) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1103463281961631756) (lf 12819226795) (lf 12819226795)) (node (lf 14295916741) (lf 7231799298206673846292) (lf 14295916741) (lf 14295916741)) (lf 3293455)) (node (node (lf 86871553228934) (lf 963864886311043116) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 1103509464806129726) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 8560027923010472411158) (lf 15504023779) (lf 15504023779)) (lf 3277119)) (node (node (lf 2214846493) (lf 123152819290166) (lf 2214846493) (lf 2214846493)) (node (lf 98531217821735768159698950) (lf 738665108095631368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243913) (lf 8560081973902582349860) (lf 62129454243913) (lf 62129454243913)) (lf 3457387))) (node (node (node (lf 9740205138888510980100) (lf 117653516124167) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 981902374564741206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 7010438364923710062604) (lf 7449862223) (lf 7449862223)) (lf 8121147479)) (node (node (lf 9731940489) (lf 810733702887145500) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1103483073708097556) (lf 1466419) (lf 1466419)) (node (lf 16577650839) (lf 8559982885914686996500) (lf 16577650839) (lf 16577650839)) (lf 3440925)) (node (node (lf 1261038684136980488) (lf 1026919677798301748) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 1556664) (lf 5534653800828964536328) (lf 1556664) (lf 1556664)) (node (lf 1603336999258325028) (lf 7674728322658879438870) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195211)) (node (node (lf 12013887651) (lf 918836586081779770) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 6494001586253917896712) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407546245323) (lf 8560172046994641551398) (lf 131407546245323) (lf 131407546245323)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 963872582892437562) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 747672311242735624) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 7305703380186586021930) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 352267) (lf 9060679752) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 1053959968065929302) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 693631310576697356) (lf 16040714443) (lf 16040714443)) (lf 2023655)) (node (node (lf 14027202705) (lf 837755300114546716) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 134700240994326) (lf 12148170915) (lf 12148170915)) (node (lf 1835222) (lf 828743699054985236) (lf 1835222) (lf 1835222)) (lf 3211553)) (node (node (lf 85232590957989897410068490) (lf 837768494790950964) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 6493884492663606050824) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 7674737329858134196246) (lf 130307766132933) (lf 130307766132933)) (lf 3440973))) (node (node (node (lf 1204359) (lf 85770967646236) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 117655261069384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314800843) (lf 7231952413996934955016) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856897071) (lf 8781532985775163473976) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95118293082253) (lf 117656804851798) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 1053965465624068192) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791199888) (lf 8560036924712169029644) (lf 114912791199888) (lf 114912791199888)) (lf 991345)) (node (node (lf 7748434236364146507923) (lf 981870488727535644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 1103489671851704356) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853149) (lf 8560117993903508357140) (lf 14832853149) (lf 14832853149)) (lf 3309867)) (node (node (lf 18143888236557) (lf 1008905280094470196) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 7305577260705321746440) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 8560054946807259938842) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 837768496066019380) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 8053981256) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082885) (lf 8560199052099731406856) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 8560226107782356140102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723245044590002182) (lf 123153356161035) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1103472077786349576) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 7674755338759085572108) (lf 14430134467) (lf 14430134467)) (lf 3326217)) (node (node (lf 810733704834072708) (lf 8633913990591875072044) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629418) (lf 1103489672657010736) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338129) (lf 7305604289999667413014) (lf 6510338129) (lf 6510338129)) (lf 3359031)) (node (node (lf 4228128799) (lf 8053653558) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 7453160220494521352200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394310) (lf 107758448312352) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391845))) (node (node (node (lf 73735) (lf 9329115190) (lf 73735) (lf 73735)) (node (lf 1044936280432230564) (lf 981901275053113428) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8707854109071898083468) (lf 7453151215494289850380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023635)) (node (node (lf 1187857) (lf 128652189565034) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1103475376589717516) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 8559964871516177481748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326231)) (node (node (lf 1543675913) (lf 1026915280557473836) (lf 1543675913) (lf 1543675913)) (node (lf 1432179319744348190) (lf 1103512763743715396) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504007363) (lf 6494019608349008805910) (lf 15504007363) (lf 15504007363)) (lf 3227973)) (node (node (lf 1335331) (lf 126451354222646) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 891787497707929608) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642313) (lf 6789167522324991524902) (lf 66528037642313) (lf 66528037642313)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 8634103149472806371386) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 6789167505832317108232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 8560181056392919564330) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1400971) (lf 1008918475777507404) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 1008926171352268890) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 7010456379322219577356) (lf 62127843418185) (lf 62127843418185)) (lf 8121032761)) (node (node (lf 1812111379) (lf 1035913683047874588) (lf 1812111379) (lf 1812111379)) (node (lf 837768498751226002) (lf 1103490770423824406) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1558297154224275530) (lf 936830091722489876) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178789)) (node (node (lf 102814874558611) (lf 98963563282484) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 630578720930889736) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 8560199059796312801302) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211601))) (node (node (node (lf 1335435) (lf 94567328563244) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 1026943867054456904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478226456714) (lf 8560117987306438590472) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503516619794991923246) (lf 8560226100085774745656) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552966797) (lf 1053962168901124186) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 1035953266674679908) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 7453250294686092181516) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 5704491029) (lf 1026906485001322524) (lf 5704491029) (lf 5704491029)) (node (lf 34638307581975) (lf 1103509463061299236) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 7453367392674450538516) (lf 14832804045) (lf 14832804045)) (lf 3506477)) (node (node (lf 1279039888305635340) (lf 1026919679140855860) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926681115941660810297348) (lf 8559955857719852957704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726957799) (lf 882796790993436704) (lf 135805726957799) (lf 135805726957799)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 98963563118603) (lf 4630814725) (lf 4630814725)) (node (lf 15637733513) (lf 963882478497087564) (lf 15637733513) (lf 15637733513)) (node (lf 130305886871749) (lf 8781695088973470040072) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 8781695125257353756746) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 125352379449351) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1103489669972656136) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 675621310113693716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260685)) (node (node (lf 7822230220957683957892) (lf 94566053642284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276699) (lf 1103509463866605616) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305041) (lf 891795194289324054) (lf 15101305041) (lf 15101305041)) (lf 3391803)) (node (node (lf 6375596059) (lf 116555749425206) (lf 6375596059) (lf 6375596059)) (node (lf 56629748359235) (lf 8781325793804024987656) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870068535266164902) (lf 108857959956512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539301))) (node (node (node (lf 1122439) (lf 1008908580441292858) (lf 1122439) (lf 1122439)) (node (lf 1044936280432214152) (lf 1026937271326900308) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6376005711) (lf 8781316788803793485836) (lf 6376005711) (lf 6376005711)) (lf 1728691)) (node (node (lf 5435957261) (lf 8264916049926136627228) (lf 5435957261) (lf 5435957261)) (node (lf 1369155862660497424) (lf 1103496267310956556) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12618104422856248672278) (lf 6493947549655459119124) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195163)) (node (node (lf 3825393673) (lf 1053936878321745964) (lf 3825393673) (lf 3825393673)) (node (lf 1564859) (lf 1103509465343000646) (lf 1564859) (lf 1564859)) (node (lf 8634112179769926238370) (lf 7305703369191469744150) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227975)) (node (node (lf 11208532131) (lf 8053981238) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 1044909887320227848) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638249700) (lf 7305739406784581795878) (lf 15638249700) (lf 15638249700)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 9060679691) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 1035930176930496570) (lf 12148121765) (lf 12148121765)) (node (lf 113813212455107) (lf 765686709752250376) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726093) (lf 7674674293757002055728) (lf 15906726093) (lf 15906726093))) (node (node (lf 42333143932933) (lf 112159515148364) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 1035947769116541018) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 7674539165976971395084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1941725)) (node (node (lf 10403094675) (lf 918820093944234012) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 134701985955872) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120960977617098) (lf 6493992585651732906004) (lf 120960977617098) (lf 120960977617098)) (lf 3211559)) (node (node (lf 120409073868947) (lf 8412670159695316156468) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 666607513789169672) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041038983332) (lf 792718200034033690) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342673))) (node (node (node (lf 1597603) (lf 981879286095626284) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 1035953265466703944) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 8560172030501967134728) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 7674755369545411149892) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980976582794) (lf 119855828107354) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 1053968764158951526) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839151123) (lf 7231952416195958210572) (lf 5839151123) (lf 5839151123)) (lf 3293443)) (node (node (lf 83418980840616371454885892) (lf 1053928082765594652) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 1103490771497566246) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 891794096388620308) (lf 53332690034775) (lf 53332690034775)) (lf 3244337)) (node (node (lf 86321998758028) (lf 1053941276905127988) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377247941) (lf 6051207670890045292552) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608413863) (lf 891809487940616224) (lf 128108608413863) (lf 128108608413863)) (lf 3162463))) (node (node (node (lf 13221568645) (lf 98965375615028) (lf 13221568645) (lf 13221568645)) (node (lf 12416491657) (lf 1008918474770874444) (lf 12416491657) (lf 12416491657)) (node (lf 130306155323533) (lf 6051198665889813790732) (lf 130306155323533) (lf 130306155323533)) (lf 811059)) (node (node (lf 1695883) (lf 126451354222603) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 134699301978120) (lf 12819243183) (lf 12819243183)) (node (lf 186922681647124) (lf 6493929535256949604372) (lf 186922681647124) (lf 186922681647124)) (lf 3211535)) (node (node (lf 3691241495) (lf 954857686519414828) (lf 3691241495) (lf 3691241495)) (node (lf 104466155454618) (lf 1103496270263746616) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181475939) (lf 6493992586751244533782) (lf 7181475939) (lf 7181475939)) (lf 3522875)) (node (node (lf 10671579287) (lf 117655797940278) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 7453178234893030866952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 7305676355290286866468) (lf 66527500755045) (lf 66527500755045)) (lf 3359083))) (node (node (node (lf 1122313) (lf 102263642062906) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 1053958869091172436) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 6272568601973985820684) (lf 7449731147) (lf 7449731147)) (lf 2007221)) (node (node (lf 3288604689) (lf 810733699665920028) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 1103472078591655956) (lf 11879686289) (lf 11879686289)) (node (lf 14430134423) (lf 7453178241490100633620) (lf 14430134423) (lf 14430134423)) (lf 3326235)) (node (node (lf 3825475593) (lf 918833285130797108) (lf 3825475593) (lf 3825475593)) (node (lf 12819325087) (lf 134705744511070) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 7674674279463350894614) (lf 57731139018789) (lf 57731139018789)) (lf 3375433)) (node (node (lf 11476983971) (lf 1053944574500208698) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 7305649318299359805448) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 8560118003799113007142) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506547)))) (node (node (node (node (lf 1138821) (lf 1035913685262712860) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 112158239719496) (lf 15369412773) (lf 15369412773)) (node (lf 129206375243971) (lf 7674638242969750470664) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 7674701319752812838968) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 116557293224020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 1026943867859796064) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085573325) (lf 936825693675978764) (lf 123709085573325) (lf 123709085573325)) (lf 16510730430)) (node (node (lf 12013723795) (lf 963856089681149980) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1103473179177041956) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410617757850) (lf 6494019607249497178132) (lf 120410617757850) (lf 120410617757850)) (lf 3326247)) (node (node (lf 8043618171440365453450) (lf 963869284357554228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8338874188302428700867) (lf 6493920521460625080328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 6789149501329412243482) (lf 57731273252903) (lf 57731273252903)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 94567060668460) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 126451354222664) (lf 12416508069) (lf 12416508069)) (node (lf 1495239061920104516) (lf 8560181037701221892104) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913489) (lf 1044942872669569092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 647185) (lf 123154362925152) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1103458883646619656) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 7453340366678639755276) (lf 14698586323) (lf 14698586323)) (lf 3178761)) (node (node (lf 99516339626117) (lf 810742498980167724) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639541) (lf 1103512761730449446) (lf 8120639541) (lf 8120639541)) (node (lf 12913153249393756454942) (lf 8560199058696801173524) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424565)) (node (node (lf 120956816359564) (lf 102262098051126) (lf 120956816359564) (lf 120956816359564)) (node (lf 1026937276964839618) (lf 6789077433839769534472) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805726941383) (lf 1044936275599491104) (lf 135805726941383) (lf 135805726941383)) (lf 3342687))) (node (node (node (lf 11074183301) (lf 7516635147) (lf 11074183301) (lf 11074183301)) (node (lf 15637881009) (lf 1053954470507790412) (lf 15637881009) (lf 15637881009)) (node (lf 8117504253868195217548) (lf 6789068428839538032652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007267)) (node (node (lf 1433759) (lf 128650377510923) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1103464381473275916) (lf 16040452267) (lf 16040452267)) (node (lf 14295916693) (lf 7305586274501646270484) (lf 14295916693) (lf 14295916693)) (lf 3326223)) (node (node (lf 963857191810515078) (lf 981879284283686956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576148527) (lf 1103490773510832196) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772459235) (lf 6272640665065582018582) (lf 15772459235) (lf 15772459235)) (lf 3309887)) (node (node (lf 2214830097) (lf 123153356161078) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151171) (lf 747672307484590088) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755017) (lf 7674674287159932289060) (lf 66527500755017) (lf 66527500755017)) (lf 3506539))) (node (node (node (lf 79174032212100) (lf 9060614216) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 1026938370301657174) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 7231799293808627335180) (lf 14027448523) (lf 14027448523)) (lf 8121147447)) (node (node (lf 11879456909) (lf 1008892084880850972) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 1103489670777962516) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 738671705165398036) (lf 135804116066455) (lf 135804116066455)) (lf 3473693)) (node (node (lf 1269787) (lf 1035926877187260468) (lf 1269787) (lf 1269787)) (node (lf 1556656) (lf 630578716770140168) (lf 1556656) (lf 1556656)) (node (lf 1603338648727093284) (lf 882787996645490710) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3244363)) (node (node (lf 15235113123) (lf 918836586618650682) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 6789149491433807593480) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407546245291) (lf 7453376409769309945894) (lf 131407546245291) (lf 131407546245291)) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 55528357404677) (lf 981886980865081402) (lf 55528357404677) (lf 55528357404677)) (node (lf 50033081294923) (lf 8560036922513145774088) (lf 50033081294923) (lf 50033081294923)) (node (lf 129207851638955) (lf 8560081977201117233194) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 614411) (lf 8053653515) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 1053959968602800214) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714439) (lf 6125012663782550487052) (lf 16040714439) (lf 16040714439)) (lf 2023639)) (node (node (lf 936845489248239752) (lf 837755300651417628) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148170899) (lf 1103472078725873686) (lf 12148170899) (lf 12148170899)) (node (lf 1835220) (lf 855765297221861396) (lf 1835220) (lf 1835220)) (lf 3244321)) (node (node (lf 87421711769747) (lf 1008905279020531764) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 6789032397843495747592) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 891795195900248086) (lf 130307766132901) (lf 130307766132901)) (lf 3457357))) (node (node (node (lf 1335431) (lf 85769960259595) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 117655797940296) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 7305739390291907379208) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076833839) (lf 7674737348549831868472) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112710479126669) (lf 117655797940235) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125925) (lf 1053965466160939104) (lf 130303739125925) (lf 130303739125925)) (node (lf 123159329751184) (lf 6789167508031340363788) (lf 123159329751184) (lf 123159329751184)) (lf 991329)) (node (node (lf 1220629) (lf 1008892085954936860) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 1103490771363348516) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305045) (lf 7453340371076686266388) (lf 15101305045) (lf 15101305045)) (lf 3375405)) (node (node (lf 15944730714125) (lf 1008905280631341108) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 7453151213295266594824) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 8781415875692177211418) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473751))) (node (node (node (lf 4630618117) (lf 98965375221812) (lf 4630618117) (lf 4630618117)) (node (lf 15637815463) (lf 954875278705459276) (lf 15637815463) (lf 15637815463)) (node (lf 121510062301387) (lf 936823495592640520) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584161873) (lf 1044943972181196870) (lf 7584161873) (lf 7584161873))) (node (node (lf 1187979) (lf 123154631426144) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1103473177297993736) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 936825694615896076) (lf 14430134419) (lf 14430134419)) (lf 3178765)) (node (node (lf 954848892909928580) (lf 837764096207568940) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629402) (lf 1103490772168654896) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 792716001010778134) (lf 53332689952801) (lf 53332689952801)) (lf 3408183)) (node (node (lf 6375612447) (lf 112157702848566) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276964839556) (lf 7674521149379438624776) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9076870068535266394278) (lf 1044942872669356064) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424613))) (node (node (node (lf 188423) (lf 954865384912748602) (lf 188423) (lf 188423)) (node (lf 1044931881714614408) (lf 1008922872280514644) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 1140957193) (lf 9060679792) (lf 1140957193) (lf 1140957193)) (node (lf 1369121227842879504) (lf 1103478675124649996) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761367) (lf 8781325800401094754324) (lf 1761367) (lf 1761367)) (lf 3408153)) (node (node (lf 3825393685) (lf 1026915281094344748) (lf 3825393685) (lf 3825393685)) (node (lf 11732412989545260630046) (lf 1103492972668338246) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007331) (lf 7305676347593705472022) (lf 15504007331) (lf 15504007331)) (lf 3342661)) (node (node (lf 2617548835) (lf 126451891093558) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 909801896485847048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040712) (lf 6789194543922755797030) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 1026922977138868282) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 7305676339897124077576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 7674755355251759988778) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1663115) (lf 112157702848523) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 1026940569324912730) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 7231817308207136849932) (lf 62128917192781) (lf 62128917192781)) (lf 1693419988264484920)) (node (node (lf 5570207763) (lf 85769423749148) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 1103496267982045206) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 81370168950804) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195173)) (node (node (lf 120407060603027) (lf 98964100153396) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 8559919828922833928200) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1044917583902130198) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244369))) (node (node (node (lf 1597579) (lf 954857688331354156) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 1035951066443415624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058123378647646346) (lf 7305793433487435923464) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943847) (lf 7453376426261984362564) (lf 16040943847) (lf 16040943847))) (node (node (lf 6346382602072256233604) (lf 119854284357643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1053967664647323748) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 7674611223571009454092) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 3556941829) (lf 1035913683719208988) (lf 3556941829) (lf 3556941829)) (node (lf 93696104730989123407855654) (lf 1103478676869480486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803997) (lf 7674728321559367811092) (lf 14832803997) (lf 14832803997)) (lf 3522861)) (node (node (lf 1279038238836817932) (lf 1035926877858742324) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 8781316786604770230280) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 891803990382395424) (lf 131407277777095) (lf 131407277777095)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 98965375549492) (lf 9463472261) (lf 9463472261)) (node (lf 12416589989) (lf 981896876469731404) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 5534689831825006821388) (lf 112713566560397) (lf 112713566560397)) (lf 974931)) (node (node (lf 1695889) (lf 125353386246244) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1103490769484300296) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 6051207677487115059220) (lf 1744981) (lf 1744981)) (lf 3293453)) (node (node (lf 954862087519248516) (lf 918828889500385324) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015911211163) (lf 1103512762401538096) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101296848) (lf 936831191234117654) (lf 15101296848) (lf 15101296848)) (lf 3440955)) (node (node (lf 4228112407) (lf 116556286296118) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 6051225685288554807304) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 1044943972181000224) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408231))) (node (node (node (lf 1237127) (lf 1053944576715079738) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1035944470044786772) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 5682272791614206427148) (lf 7449747535) (lf 7449747535)) (lf 1108019663920054450)) (node (node (lf 2214731785) (lf 774704905331245084) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 134699570413580) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419007622332438) (lf 6789095454835348815892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244315)) (node (node (lf 2214764553) (lf 1053936878858616876) (lf 2214764553) (lf 2214764553)) (node (lf 1564847) (lf 1103496271471706186) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 8560081966206000955414) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 11476967587) (lf 981886979388538938) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 6125057697579801018376) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 7453313359374526644262) (lf 1925227) (lf 1925227)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 774704907143184412) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 1053944575440011322) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 8560054936911655288840) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726061) (lf 7453367408067613327408) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217805837) (lf 1035944471588290644) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 1053962167089184858) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 101553901283135817486237712) (lf 8781343810401557757964) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16376496348)) (node (node (lf 12013707411) (lf 8412670146501176623132) (lf 12013707411) (lf 12013707411)) (node (lf 1387139475112755220) (lf 134703462531104) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 120960977617050) (lf 7674584206371291693076) (lf 120960977617050) (lf 120960977617050)) (lf 3227943)) (node (node (lf 6862900449933387776138) (lf 954862084565925940) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 6051198663690790535176) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 855768595756744730) (lf 1892455) (lf 1892455)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 1008900883859898412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1053967664244621384) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 7453376393276635529224) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 8560199085085080240196) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046286980775231620) (lf 119854821228555) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 1053968764695822438) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107586627) (lf 7453313345080875483148) (lf 6107586627) (lf 6107586627)) (lf 3318163)) (node (node (lf 99516339626131) (lf 85769960947740) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 1103496269055787046) (lf 3825655861) (lf 3825655861)) (node (lf 52232909938767) (lf 8560181044298291658772) (lf 52232909938767) (lf 52232909938767)) (lf 3309873)) (node (node (lf 120956816408724) (lf 98964100481076) (lf 120956816408724) (lf 120956816408724)) (node (lf 117111747289221) (lf 6124994647185017716744) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 882806686598234144) (lf 131407143526599) (lf 131407143526599)) (lf 3244383))) (node (node (node (lf 10000375941) (lf 102263909990454) (lf 10000375941) (lf 10000375941)) (node (lf 15637880997) (lf 1026932873280389196) (lf 15637880997) (lf 15637880997)) (node (lf 121509793800333) (lf 6124985642184786214924) (lf 121509793800333) (lf 121509793800333)) (lf 679987)) (node (node (lf 1302663) (lf 126452897874022) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1103509461182251016) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 6789077440436839301140) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244303)) (node (node (lf 5838921751) (lf 954857687056285740) (lf 5838921751) (lf 5838921751)) (node (lf 104466155389082) (lf 1103509464403476536) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181492323) (lf 7231862349700968775702) (lf 7181492323) (lf 7181492323)) (lf 3162431)) (node (node (lf 12819095707) (lf 119854284357686) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 7674539163777948139528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 7674611236765148987428) (lf 57731273498697) (lf 57731273498697)) (lf 3391851))) (node (node (node (lf 4899020805) (lf 102262634921995) (lf 4899020805) (lf 4899020805)) (node (lf 58827831861283) (lf 116556286525524) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 6493929530858903093260) (lf 6375989319) (lf 6375989319)) (lf 2023543)) (node (node (lf 5436088337) (lf 8412526031313100505116) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 1103475377126588436) (lf 11879686289) (lf 11879686289)) (node (lf 16577650887) (lf 7674539170375017906196) (lf 16577650887) (lf 16577650887)) (lf 3375389)) (node (node (lf 1261038684136980500) (lf 963869282075590708) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 12819308721) (lf 1103512766159634536) (lf 12819308721) (lf 12819308721)) (node (lf 1603338648727339076) (lf 8560117995003019984918) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457353)) (node (node (lf 12013854883) (lf 102262098165818) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 8560027915313891016712) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545428901930) (lf 8781478932684030279718) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 1053928084040663068) (lf 1204357) (lf 1204357)) (node (lf 15369281669) (lf 1035944469373550664) (lf 15369281669) (lf 15369281669)) (node (lf 129207314784459) (lf 792708307516522504) (lf 129207314784459) (lf 129207314784459)) (node (lf 1067481769849749676) (lf 7453367412465659838520) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81000834017453136398098442) (lf 116556286296075) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351106279510409228) (lf 1026943868396666976) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085556881) (lf 8560027917512914272268) (lf 123709085556881) (lf 123709085556881)) (lf 2015422)) (node (node (lf 14161207443) (lf 963856090218020892) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 1103475378200330276) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101305051) (lf 7674611227969055965204) (lf 15101305051) (lf 15101305051)) (lf 3162411)) (node (node (lf 8043618172539877081226) (lf 8634058110177997701172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 6789068426640514777096) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 6494019610548032061466) (lf 56631493189671) (lf 56631493189671)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 94566053412875) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 126451891093576) (lf 11208532105) (lf 11208532105)) (node (lf 1495239061920104460) (lf 8781541966586139164680) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913457) (lf 8781695121958818873412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385035) (lf 123152819290123) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 1103463281693196296) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8560172032700990390284) (lf 14295916739) (lf 14295916739)) (lf 3211529)) (node (node (lf 117108525670533) (lf 1053936877918666796) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515701) (lf 1103478677137915946) (lf 1515701) (lf 1515701)) (node (lf 12913153249393488019486) (lf 8560226080294565445652) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3473717)) (node (node (lf 1302559) (lf 102262634922038) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 7010438362724686807048) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941351) (lf 891820483057057824) (lf 135805726941351) (lf 135805726941351)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 9329049654) (lf 13221666949) (lf 13221666949)) (node (lf 15637815433) (lf 1053954471044661324) (lf 15637815433) (lf 15637815433)) (node (lf 8707800064226900869260) (lf 7010429357724455305228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007251)) (node (node (lf 1695903) (lf 128652189499498) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 134699569905676) (lf 12819226791) (lf 12819226791)) (node (lf 14832804037) (lf 7453160227091591118868) (lf 14832804037) (lf 14832804037)) (lf 3227925)) (node (node (lf 117657878806662) (lf 981879284820557868) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638576148511) (lf 1103496271069052996) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789635) (lf 6789149499130388987926) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 6509830173) (lf 1035953265466703926) (lf 6509830173) (lf 6509830173)) (node (lf 127008023044291) (lf 792708304429383688) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 7674737337554715590692) (lf 66528037642341) (lf 66528037642341)) (lf 3539307))) (node (node (node (lf 1138699) (lf 7516782603) (lf 1138699) (lf 1138699)) (node (lf 129204227498147) (lf 1026938370838528086) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 7305586270103599759372) (lf 14027448519) (lf 14027448519)) (lf 7986798679)) (node (node (lf 14026940557) (lf 1035913683047727132) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1103490770289606676) (lf 3959857203) (lf 3959857203)) (node (lf 1108003719927611542) (lf 747678904554356756) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490077)) (node (node (lf 50031738724379) (lf 98963563135028) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752191664) (lf 6051162634893771505672) (lf 12752191664) (lf 12752191664)) (node (lf 128108474425541) (lf 8560172038198548529174) (lf 128108474425541) (lf 128108474425541)) (lf 3260747)) (node (node (lf 1351717) (lf 954865383100809274) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 7231871349203642138632) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900137643) (lf 8560199068592405823526) (lf 130307900137643) (lf 130307900137643)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p31542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196235ac7ed0cb115663e0855880331ad400c46b18d620062357c6af00311aae35580189e970d0c0e582c706c13cce0348f329e8f07047a34ea3811a3a8a74dc08d1d353a760468e9c9d2301747484e6980e639a2214c08f085102de04480b681670224059458f8ce2163a191c675064510ae047842a885f023c217423980e208e2145c08d05150a0e0468282850b02341424287811a0a1a730c08d1cc10a26046828887cb01cc1f2415b80de056a0b0c06f02c102c604480b0815f022405740b5811202d20afc06f02bd0576037815c8b1b19c42c645958ce216522c8c6710b21164e338859289cb19cc27243218cea0c82192c67506490c7e33a831e9caf022c72b4199811606620cbc08b032d0676045819c87cf01cc1f343e980e60fa21f1c07307c507ce33a81f29cff0e4c73f4e5380e2394a7a4c2e31e013b4e0378ed29e8f020c08681a303013d162b480369e23185434b47598e7e1cae3f5872a8e67157430747178e2e1fe43ac83648e431ccc390407d809e01b407d807c9e1b16241e0471f8e3e09ea378c0830de10d9e788836687d701cc1f546f1830a1bc413e47238cc61a7a378c7230de11d763dd875c9d8f0b2c0348ec68e373c3438d4ec783960d0c76383670e2e1fe43ac4f438cca1a7a3c0c75f0f011bae40486ea9d133b1c1398e889e8302040758295008a0262783c0191e0e1c6a77ecefd04f9398e0468e629e7f015473646d9852a03ac762422d80d208b2062c6d901893cf60828f3b88fe038a76fcedf01393ce617880e29e5f01cc7974f378ed21af235cc065010e1ae47924f358dda1daa2a2c54509353c7e1c48f1e9dc33b840624f33858a3b1a798c1051e611dee405877a9e63023416880e2885b023c2164f2f89f20572369c065018a1b4c40486bd00f6001c7654f2d8a8a14f2218c08f08613cae03882d301c53ca61fd849480130194004807a9e4b11a403283891e493c9e0328f2587ea0f5a360c6c10ff21cd417646dd8dba0312791c0c50da6202435e807a9e43138c2834f1f8be2104a78ec50b0a813c6e2a38e769e330fdc359c0650d653c5e36980c49d973b2c1164f119e2203123f7c80d0fde196273ec05d1cf93c5677b87349e27151c24d4ee19dc208c2788c6d90eb71f943ad4ed58032031476a86ae8e4b1eec39247658ff21d92787c1131dfd1dce3af87729e1b1eec3794f0b9d7e3c0a76fcedf01891b5636a80c49daf0d0c0628ed7030139de062849b1cee1b4a13cc34304f13c2604282788e9b20343a647238fca1c8a779c7950ebe1b42367c7250f761b3a155c08901fa0aac77946b78d6e1e52783c7bb0d691eae40687aa8fff20043ff46db8db603123ccc80d0f313c1617f83129d0f0bfc1a3471f8e3e3a1c1734f0385fe0c42780c48101c51c4e07d87129dff01bc0ec815a9deb0bfc77a4efd818a3b543904efb90121c7a77cc7f90e2d3bde3fc86c09dc7019c0628ee302b13bd618881f9068d1d2e407874a8d93202c3644ecf8cb23b3c3e14ef380b202ba778c80b0e413b8677087169ddb01a47764edf8da62024363476d81d60a5417447138112013c05746b98ee61ade06286b90db91ab6389871b0d5a1adc35e87711dbd1b5e36b80c48d67031436986d70d5a1acc35e876d1dbf3b7c03d4eef8ff21db2776c1eb04593bae1c484eb07b50bae17580c49dd302641738ee78d921cce40587329dcb023c23e80e28dc31fe43704ee38dc23b863fc86d685d71b6c17587378d6e1cda76fc00907ad3b763f286f09d133a241734ed19da21c4a76dc8090e251bb640586ec8ed320243b44ed9818a3b5e3768ed590161b520cdc08b03353b4e089815a8dc71b8c3f287189da3202435e4ecf901e1fb2764c08d1d913b3635b871a8faf20343eb4ecb8e36031435b86da9d930b6c143419f8116067a763c1eb0455067e08d819e9d8b0b9c062873110121b4a761c21d1d193aee045819e83f33aec3a541f783ee07e43374ec182fe06aa75fc7fd0e77203439d4ebd83e200da3a2c80f0e893aee40787389d7312bc26a47f182ae0cc23d4c7f10cb11bee37d879b90021e6a37bc7a9101e1bda374c123024219ba35dc6bb0dd13ade3d887bf0ea53ad640787a89d6714ac0dc47a3901e1e8a758c35506ae0c241424eaf86263ab63a086bb0f3e1352755cea50cdd3aa61898ea78df61cf6400873c9d4b00c4019856c9d4314c47504ea383fa0b741424ea1814e06e274fc65d1cc93a7616d82829d370b6414244a98a5a18641da845a8943128406784a89d3312b42694e97803e00cc1df4e9586aa0d6404681ef05b60a12749c36d06a93a4618d8117028939ce1c98e729d1f023c241839308613a3633a833f063d3a2e1748e898e263a1e40487308eaf20243ab4e8580e60f9434483e29d071dbc740c7e50dc507ce181831e83e307c40f9866e9cff01cc24183e29cfb0c740a24e7b80da01f23dac8090f6939e624a87691cef20243c54e758d0a17b2739c08f090610a2735c08f071a39aa738c07307160f92737c06d08fe0f92736c06d020601f2735c44508fa10a2734c47f07c5399e30e865f1ccb14c434b4e6385ba0a1a730c1f50505397e20585f68f8b20343e24e5d8cbe187472dc5290d2d396620585129caf048c0cc4e55897e130401b4e5383ea0b6411c4e4f8916393a728c48d09222952727c3d30801) (ReplayFast.packedGroup 6 0x41f6044808d05e60ad283dc273069217d47ccc7d50ea1231e7cc88c6a0e709cc0bf8da49b270224046808b1912364c0d48cea9f9f11c47e748ad82fe22b2838c08f0116130c28e4d97811e20d47dc883691771a9c45d4d078d4e20da64dcc9b1b2d230635386a5118115662ab87a88033156400c4c9ba0e2341c0d38c9a9b2f41cc6cb50798cea1a5a83bc67d06020ce41898f1f066132560d481a3192941d63528872a0e733c40d48c8ca0e3068c0d28c5ea0df016c059506d83f607f433746ab80d2079c355506b88ea0e242d083daa0d310ac2188523204d419e04384730f7d419616581d30dad418e07580f516f9418602b905f81fa0a8c059505d83ae0d3c0cb505b9cd6145c26f854d0a0d416624383e8a0af0b44150905583de0a0a829c5e30bbe28f2828c5d90bba175451c504f8986400a826c5550af540ee81d80e301160d62825c437086a3182824c6110c2a10a2823c4870d35411623583f51e6e0f62821c3970d3616dc1f250418a161032784c2911e1140fe02e814a9e1302643678f08a07b170411c503b811a0b6c07150398c2a182a81bc455204502a617b861d01520ad2390c2bd05ce1c84784427b857a07a4147827aa06b11e42cc83d6a067075408d815ca04b120c8125031869e3a72817c2ad01fa02ca816c531015a06f2815c5530af140a625684d4a04f130c28b414f822a065a0a4c14f003e0522812c39307c90f1e2bb87c70fb10ef61de8023078d408e07f80b2a0430e341df501f8e860c4280ec41f1f71406e1818358a0331e643e28577202f194c2695015897a1392809c3b509c9404610e8324a01f0ed42c9500d83f23c12805c28106b140262ae8608a00f148c20f8514a00b1494801c1910a2d40062b080369fff020c0438fdb095e1eb43cd84d49ffb04fc2724ffb8ac2157c01b4ff9897a14527fbc087010a17da7fac14106453fce14d872b0ea13fc6171863891b304cc0d7472f8e5e0a7246ac8d911a93fbe24f854e9fdb0a043054feb85020d4a7f4c2ff06913f9e0f782849fbf021c0408fde9fcb021c0428fdc9fc70cfc1924fe185e60de27efc48f087d236635288d89fbb15542fc4fdb895e144a7ecc0690ee23bbc76686d71faf003c1164fd58a623a84071808903713f4e1c583e29fa3016c0584fcf87120fdc7e6c3d71e6f3cdc03d4e8380ce13ac3f38e8302b13f2e0d480989f93158c3044fc78a5606f27e2c04f01613f0e16b84810c713f0626185149f7f075408d81969f7b1a1c34e4fbb83aa056a7dcc4c30a3e1452399c6130e653ede0cb819b024614527dac0e109493c1e783822c9f67044c787815f09f61a7a7d8c03f00f53d162b58f449f5f16dc2de866e9f5b3e940624fab8a5e1a5a7d4c397072a19ba76bc085058e3b5a77ec085058e0d0c77e4fa782021fda768ced104593e963dc853e9f4711fc1f24fa189f2057a7cfc48707c93e7623687be9f3700ac0ad4f998d5223aa7cbc38b09f239a27cac06f03b2038a7c9c6870d3d3e4630a860e9f1f18cc34d4f8d8aba1632763c3271d8d3e2e2a9857a9f1314240c24f878686072c0c04f8586d6038a7c1c1011cf53e060a3814f022e0c7a7bfc38507a93df623f8e889e9307640378f489ef713e40ae803307c53de61c783c29eef007c73d4f75845a005c1eb4f7385fe0d127b8c43b01351b06360807a9edf162c34b4f6d806a0f02745c2bf0b3618fc745822c9ed713ac0ac4f69806208927b3c73705d93d9629686969ec707c41124f619dee01ea7afc58904d53d7635a87389eb719141764f59870a0f5a7abc61705653d56171848701c53d4e3c584949ea303fc22980b29e9f1624405c38b07851c7e14882bd010a202c003871e9e9b185c15a4391810a0a3c0f4871e871f0e441c7866e9e7b07343df4f2988b21a5a793c6870d353c7e3a287389e2f0abc34b4f1382963bae29781b89dd30afc770c0eb008a0a544054edf81d63b6c39882bf052a0b9a765c0531cf539f60898e7c9d1313e41f447178e2e08aa407cef904551d5e398875706c920360348e888e3f0af438f480b81023ba236cc0810db120260408ede900301a476547f980d23b823fbc0511cf51ae623886b88d5b01ac3564279810a09e23fac0f31e511fce2368f128fd70b0417647e9810e3c7a3f3c4731dd51f860398f3c8fb711ac793407b80ca01ea0c0c083030108ae034822a813b020404e427b810a09ea0c1c08303050616041818487af01ac1eb409981020262207c087081d0f5603583d487b701ac1ed43d980d60f62117c069045d08ce0348232846301a4118415980ce0562206c0870819104604384108137020404d409f8102027a13ec08504f9104e04384128f5320043d447d190021f423a4c8010e911f1e40087c68f0720343c146f9901a1be2358c7f90d611c463fc87108dbf1fe436f47bf90123c5a355c8090d551de640487e08ec320243bc47558ec21d523a1c7610e851cbe3b0872e8e031d8438047b18f7e1ec23cfc7bf0f3d1e263df87888dff1efc37f47d58fd61f6a3c3c7eb0f0d1dde3f587768f931fac3e446b5901e1ad23dec80f0fa91d7e3af87e88f771d7c3de47958ebe1e523b3c75f0ecd15663dd85588fcb1eec3f347d38f761f4a3dcc7e50f711c263f287088d5f202c357476390161d8a387c80b0e1d19663fb86588fdb1fd432c47c18fe6)) (q (ReplayFast.packedGroup 6 0x158c2e246cd889e06061c68428800b0d0c14886cd030200140098f088d9b1bcc76e87250d9a09e40038098a11f142c0c24f09857a3c2283ac1c90222056280fc06703a21b6a768c39b0cdd3ace0d9814e9b4f148c20b8fc09b4b06e47e38da1822a3aea6cfc4850c020e6c21549958faa1eba40fc7bd0e71194633c867b0cfa1944327864d0d4e1a9440f87df0eaa276c4e98f9306b626541b689d7137a147c8138d9b82fa0d1a4cacf931e4e0b8c1ad837106da279442f885b137a18dc3178345068e038c4f4827302fa05fc4a08901014a3aca40fc9db13a63e4c793862105c6366c1b889e510be216c31b862f01c627a440f85f3081624044e3849f1a85207e1b689bd06b6265440f87b29b373c9c31089e513ae18bc7dc89e9080a17ca4cac2e30c420dc41b689e510be216c4de86370c5e038c0bf89e920f617d472c894104de02a44e349178e721d0c35a88070ae21a3a47bc8f7025604c448b48f791ee04b44ca4d978d0a1a6a6cac3a51b2715542bb4d918c9e19447574d438a56153a683c4c30a2a409427f4c998746178c2bb4c8f8d2a322e0dc81b700ae02ca642c43d18df1e243e54b138b1e16340309020878f15541e385f291bf0c1c09d83229197188c2ab85f29177016c05b48ab97fa37ac1f88dec90d315542bc8835a03e1f32416c089011a0bcc10a82b081a7034c83a8878902f3b4403d4643825a40a2069c869108a20b440b835d1f36210441488350a52424442088eb0a522114414830101a60234016808b02fe22ac47282731b42350c1958d9b047222ec6d285b1048e369c3218d9e917702340458273162618ec83d85550d2e186446948ab8a52185441d88a98ce61a5a41acf9b01a6023c044808d005a022c44a8097115209cc4728819117205fc41a82390ac618bc30848a9811202340458c8902fe206445c4869902e231a419c35b0d3920b64328817902e1a9442f481786ba205c419882d212619cc43486970a4e2302434c6a50812022404588b102fe21a413988df0c2a224404b833b191521a6046808b115120ce40b882d1066424c1ae8f9b211e21a4352808d011620ec45888df02fe09cc454c33b1b4121a635280d501a6023c044802f011a00b404588911162025c0bf8c89106a09cc11c88df0c5e158c824860c9077023c0468733011200bc00e8615193120de31086a09067205c41688c10a3e14a4419909304e61a9444886a5011e02240468097195a102c4584833902e20b446085290a3e20ca41acc8b18de0cac6434833811e0224017801d011a022c352882311be226c45888910e6605fc04b83c511960e9c64747ed8fda20be3cf84d2905b2114460482b8a62118240fc75502fe0d1a40cc51f211d205e352883a86bb3e6c19a835d103221a4455882d067e207c415852f102d20ae415830100560074046808b105e052c09883130e721d043a2879f1152321426a481f867e20ac1808335103e20bc6839086903f22ec40bc409106a0cfc415808b102e207c095817f1996055c41986a70a0220da683c08f011612ac257851b106932661e18462990b12bc41986a71b2d22ee4228d0691570bcc19a8089011a0ad415886170c3607fc35288cb11be155419f884f1e061cfc3e485790bc62202436c57910d71f2439f4869a0ea0d72433c2190561215e17e812b0625212617e8312903f00ac00e833f028920661ae8f9b103e206442b48458112022c75948198cfa0cd4047802b003a023419f884505fa3c4c0a2881902560c4c39c87410f461e7c353886d1092219c204886b0a0221a40ab84b109da334c66f850b2129212604784d5205212bc4348fb910d5207e19f8f1306ba424c015801d067e05147cd808901163264642835d067e22ec0bf908f109205fc015801d028a3264139828d011e0224046802d103e1ccc09582251156081467e81a518a922ee015801d028a32641398f9b011e023404586951b2222ec0bf860f0cd214746c94d91805600740a28c990112022c642d0951b2231bc0b18c849b230a4414981a91b2a093c6c850958112022c6288291052633b41278ce8991b31bc643832d191922ee40f851f1175364e35288b09a0315542bc4c99811a364c64c81a5034e340264ccd930112023462c81a31931424e3528822915b1a94465481f915a207a845c40b0be5420e2aa82730be922a618088a88813023c0458521081122a634181570662334c1a18cca8fe31a0c3f8435d866a21e4432835d211620a40bf88b9212614844509083060204cc18987410f3e40a483888a8a12721e41ae908b105205fc848c8b9211f023c0458518a11b1d043cf9028a117022404581b90a56231a844c4af210f04c47575085862642063a187a09e270224015801d01163c4a1aec08900560074045835d10520cfc789cf13036933ae1ad837c881312f428d435d86ba10240d0808900560074046808b067e051442a812b18a233a41498cea88130684044802b003a0234045824f067e051442a812b18a233b41488cea86bb21941808841210a0d741af8408902712c472c440990820224046908110820684409808f011201fc015801d011a022c1278215056a051442a86170c3a04ac472889518a233d4676809308123b12842c335011202341a3874f0e7a0bcc15881ff1e06420e19f88549f3703447cd508185e60ac283fc5a90cdd) (ReplayFast.packedGroup 6 0x124e014801b09260efc27185cd21d6036c064806f19a2222c1fa84a519c213ac45286a51145222e668801b0052124c03683bf09c643ac2e6806f172213ac44580db019201b425288a3091a2ea2668c01b0052124c1df84db00e601bc666c68709fd124e86b8492972f01bc03681c703a22eca249c5cd21d6335c2498b97199a334467f83f702d2344267fc4eb03a2150c23b807100da018c5d48b99175a11142ce8ba70fce3e943b74cd18b9a43ac66b8493172e3334275854308ee01b46688ba921fe114c5bc8b9501d243f2668ccd70b9a43ac2498ccd09d6074423b807104ba334467e8453089e346c6908d39010e0e2486f4cfd82d2314a668c433199a074412e825719a2039c01d816900e2018c67f83d119f933460b48d02999b01b4219806f172233841fb845319ca313c66681c719a2097466a4cd180de01b45c880e700760fdc672807119a2018c1e88257199d2e5e24990eb0b9a01bc5cb84eb214233825cbc4930b9a43ac23b8cd700e201bc5cb83f7218e42846708d1b03a2436c633844f1a720e2412e8d21010e437e15f80f100c61b5c03b8eef1b0a08a61ed801304523b8a86dd0a10866436c073803b00e2346c03183d121bd431e06d80c9218d2e5e03690a11751124e2e690eb08ee335c037806d07ea0fcc5c88bad09d62e5c1da84930a86141a249c06d21fe43a40378b9103a210cc03184930d6e03e487346b78d6e1262249c49321f943fe040808716f2113c5d350fd80da43a40378b9103a2018c7d64b97a1d60fd466b83f300da2eb487485cd00de2e4427581d100e22e6423b802900360f0c7e688bd092617b42cb82571fb22e5c1ed81e70022200245ec8bd0a02228a878c1e7045543ae87584e321e134163d08743062d335e85a90f109c634140378cd700da05a45cf50fb8f7614fa87cc6510d1d43be33384fe9ddb2da41fd8b5c9b0f07ac4004d7d840a0c5c687c86b0af930ce1628eec9857036c06484510949307e29483be87a30afc0f38295101202741e886cb1df208b25fcc07100da0afc15e8bf8980b18bc34e4b8d8052006c3398671078517362e68d0f00e601b4014801b1afa361c2a68c2b18762fac5c68c4b07de43ba5c6c06d171a097460f4b8d80de01b45e481c315aa036c06480f5094a435c6198697086601b40388c05057e01cc61d80d900c6009c6e6861d0c2a11546218285171a11c460a80470522202286bc4e321ad361e6be8d0f00da00a400d8d87188e0fb4877d0ef1865435e86b84e321e543d6012801b0cea43d287bd079004a006c454814aa1eb19cc0a54d8780da35f40398c3a9afb361c6be4dcd81b6032422484a49b0f0fc4039806f1b0e05a46e64d7d9afa343a879c02900360f0c30c83bea1df138c87750f18052006c877c3c3077e186486b4d7d8052009400d8d7d09c60f0c1df81471b8b19c46dfc6191cc935f60378d7c9af336fc6bc4dc39b8635ea6becd7d02d237126e1c1691b8517362e688c391861a9445e488d911a123445e50eb80e601b45d28d0b80de33740b48d0a9a1f343c87550ed81b603242524d0f80de343c67150eb80da2eaa874c06d00e22e6415f90e784ba2e72872c68f0d6a1fea2e6c5430b993c861f78c308b9b173406d80c9094e3c82871c55b0b1d438614a8808a1af009400d814b028e19d47324f2180da3f346234d85857e018c36d8ecd02a608aa2e6cfcd00de17347908d8507e2435c86cd0a102d235ea86bcf211b6f036c06484a71b85361606d80c900e636142538dca9b0b036c064807300de129c0b48d848b9b3f3406d80c91b6e17341fb90c7894e34fa2e6cfcd01b6032403990c68b93173433185c89b6f3f3406d80c900e636dc863c4a71a6536de6db8fcd0052006c1f890d7214234bc28384df21b20f0486390df84ae345a863d0dd0d4e0cfc86350dd8c3a1a5a86cc0711a3615bc1da85891a2e00fc0f390d9051a0824388873504ba348407882bf05cd4366064801b0166319c86c829521b7097469050d98d4e20f286bc029003619cc33883c315f936de7e680db019236dc2538d229b6f3f34039850709c6435a6b8cd7102d236da86bd0a11c4e0fc471050d580220f6a869c4df0d2d434628a81989b7f05a46df50cf80e601bc6a681651a15433625d90138a5a404a865c61d015a11927e6c4911f9943260f3909aa18f20f44288205119d4316102857ca18716141e04fcd8d4e239a003c017000e3f32860c07300de01b45e583f3178542fe039806d17da0fcc5f250bd8aa615da695c073217a0fd41fd8d2aa17b01cc0368ba507da2e8a85ac06f00da42d20a9c15502a63b5285cc61b0d2d3d767ae8310906b20d48154f159e2a0ba285acd49216a42e485dcb9f02d62e4285cc06f00da05c485bc163177942d60378d4900da2ecc5ca816717c135266a4817502d205bc66b4d499a9234140b68ccc9a9305940b98d4882b308cc3718158903b399440e50b3978e058c5d450b18c2610aa687c16502d2343a857c06f00da2f245f58163175542b62928191036d42ae0b4816f19c142a61b6837ca14f149434b50a5a1023c126dcc07300de01b46b98c2702d236e2851c55b0b95428606d909f8192129a84ec1312051426e15f88008d5b1ab411650998242045c0db509783aa3cba84ac5250379424e0f39091859a08b2784c4950de73d843c746318c62))) (q (q (ReplayFast.packedGroup 6 0x1b485f815300922fda0a9c06d07ea2df42278be70712021c0388bdd217e09745ef82bf01f211ac08580630d9616245ed81e70d5e054c38a822a8d97021c036807117ba09745ef82bf0d5701b40388bdd00c617b42cb825717f62f6a1e6c07717022f4402183f500da0f3421990bf04ba2f7c1fa90bf00da01c45ee80ed00c605521e6c02900ee2e045e880430216006c1e0856f01020fd4038806d17ba42fc2c4825d17b62f7c0f382bf052a08243868edb0d560f3411643d181b600a400d844d21620f020aac25717b6079c15f881507a21b2c0aa880e97f7079c7834b8984ba2e225fcc54d0d2d2fde12b8bda97eb01b45f183ef04ba2fb25decb8d17792fbe040808719452f4603b812721692ef661580db0192114c2518b8797061a5a22bc0290036115c5c34bad852a02625d1cba307f60ff47224ba39c620ffc7194b89849e163a5aec3fd16b92e0603b8b89024e433c5c04b8980ee05bc5c04b8789be0efa40dcfcd10352e160d480e901352e0e014801b0a4e307a5c0c06d00e601dc0378bc302c62f92451c58d0b9b19a427244938b3a0afc07a8fd907b6004400b909a8633141c28282298a5a12ec272407781b608a406484a7092601dc5d6807300de08a445142a780e601b45f18be907da2f92114c07709261734039806d054e08a418c8be500da2f8c03683ef17da2e0412e8bde970301b45c183ef17da2fe45c08b178d2e0afc036806f17662e5c23b806316fe2c5c6e690630b2e2f9c7ec87e697070fb40368be8917b43ec04082bf01d61b7218cc22900ee01b45f04229854e150c03b84930b9a01cc03681c704522b2c6138c2508ee0fb4614854d06322e0c45e8b8697071b4406d80c900da018c012808101d2011c36e82cb058a12946118c0d0866026c0d081a520ba2f4218cc06d00e6309c0378bbd09d611dc87d4229854e01dc24985cd17022fe4114807300da30bc5c18b89008e03a40e3854f06321a5a5c1c54f117b2dfc34b431981b60364064807300da018c01384a50866187430a8449050a30dc6078473058a202414882931836093c5fa4229892601dc5fc85cd038e0a9c2a18bf70a9e0c642808b7f0452222c27588a50bca22f2114c07709262fe45fb854f04522dfe06d80c908aa1292114cb7f00ee01b41148b8e96ff0c6428085cd092601dc5fc8bf70a9e0a9c0e380db01b20324036802704ae0974252861d0c2a1154142888b045213ac5c28b8316fe0a3c4184319892601dc5fc8bf70a9e01b418c8ba307de43b422a822916f1204603980710d12172a18cc31909ce140a18cc49300ee17341538503004a006c0a58319028e2fe45fb854f08ee071c06c80d7004e43b430e861508aa1124408828503723ee475d835317f60ddc036806317de1b7483180e917092fbe15f8bee97f711dc0e3854321f52fe6012801b0a9a149c295814717592fde03b8b810d2d2fce037806d17820fb45e34bf187e63c825d6c06d1a562ea25c0c06d004a006c33a867302962afa114c0e90102124c03b82a70b9a071c445847700da08a461a825704ba2fcc60c81e7008a426c1e68d84845303a404085cd092601dc15381c7111613ac23b806d00c60e140238b81049e095c61082bf0dba36143b982289703011c1f680e908ee071c06d80d9019201b4031802717022b5c5d68c4917ee333434b84a50866187430a8285182e0b14149880897030fb40748081038e222c275847701b60364064806d004e09745c08b9d159230745f88ccd03ce1a5c2528b170c3a18542cb828510022fbe1628c0a970303a40408477038e150c03182bf1f592c5e06d80c90d2a153c25286190bd9222e06d80c900de01b40318bc116f60fb41f7804701d22f1c5e584a504ae09742198bb507a22eea153c07709261734039807100de01b46008bfd176e2ffc23b81d107da0fbc6018c070a9a2f740368071158e036c06c80c900c6009c34b84a504ae0974219861d0c2a11545f78bfb050a2e0402680f517f2438203bc07300e201bc03b82a71ac605a46d742a780ee0a9c4458c7d0a9a2c5c2a6807300de43dc668c16919b92c5e0398b170d2d31f606d909f1117222c1fd807700e601bc6998c7d199b009400d84e1028e14ac28342a791160ff41fd807700e6334466b8ccd03d6079c1538cdb04ae377a153c0d900e6006c0138e0d1bc20a9c18e82850c26089266dc0db01b203240398027094a095c30e8615050a375266bc0731a15334603b8db8999b222c1fe807700e601bc6668d8902d2373a666c88b008201dc2e680db01b20324039806f004e095c12e8ccd1b9a1294219861d0c32185422a82850bda20442cb8cd11ada36d47028e1903a203bc162847310013346039806f01e20afc11687151d9a1b246688d59102a31fa668d01f02d211cc6e44ccd8d2a01cc0378c7d8a9e228e28388a30a09205614a809c902320443528814911701cc249807700de35e203cc80321f101de249806f07e235c444583f1092601bc03b8cdb02d2342203bccd1199a14a403c807707ee0fc424985cd21ea31f434b83f109260fdc0b48dc700e236b42e684eb03a211dc6e68dc1010e0e2412e90df1b6531f6219807100de018c6b08d7f1a96071c87b845518fa095c12e8d5707a235aa668c3f507e2124c03790d91b6d3336876888a91471374666488b87ea0fc4249806f1b85) (ReplayFast.packedGroup 6 0x2fd617a82b897e7174c41a4bf181e63c225f7c52b1b490016160800497d713dc8214be780c23c325eec1cb1dad2f6e0e58efc88af121422b410f81ea043a5e8c0f91eb52f160349064977b03cc8224bb783a23a0a38fc0eb0e3d1ae607986b89037122440d40db8c2e036a40ac04510292e5e1fb8bf0970b07348474b838baa414a5bec0ed1ee12dee0218fca84f30b1c13c47f381ee1fca3f5c0f50fd51fa623887e88fcf01ac3f34b178a4a2e5a276c46909d928d60218b84917f14c4865483b8a5220ea457c11b212d225e2e9902a910f0b8481e487f8a4a413a438c11b1f751cbe19f90108dfb184c804454b8c063a8a2a4c2d91cc106b60d688870c26232444b872f0102021c04286171072081414e8a350e5906b644388970e5e10cc04180870102021446e88af035a32b46498b17075620e430f8bef16f61d445c08871069e32f434f868710ba40cc1968c80835b22bc44b888711ba1cbc2198695010202145c188390c3e2dec37e8751170221c40d6882116fa2e34747842d085e32ac23e838d195e32a41f6887e835b020c04081ad035e04cc0938899176a11f42a788bf0a92152c6634bb5885a10ac25e838d09c92df6041808107562eb4070848509060a14143803503fa10bc0c88517190e325c648866516f92eb6216842b006a0e64801828896ff1a5434d86a10cca0d3c28b40078b42001a457c897110e2374397843316fe2c5c45780fd1072187c5bd8751170242a443848af91ba2c5c39784330d2a020c043906f016a02cc02b88390c3e2dec3a887af170221c45cb88af0a263f6c25584e511312e5e0c8851896ff225c44388dd0e5e10cc0418085175a033c216842b00462c5c5bf8b97016d2eb646e872f0866020c0428b83016a02cc0108023085e10ac0708285172f2e3441c861f10e22dec17f875106912e3634a8191170f145c33683589707237458bcb170e5d2e0604180851fd12dfe06680cf050a00d42154b7d8b42173c46a4b7b810e0204042872b0f0e1f5414e84410bf207fc1cf85510aae16442f588d4962f021c040861b11923f943ee8a358f1211041d1887e917b199c1a94887910e225a447c2050539221e45e872f010e02045bd8613162e185c443888f091a0e8c21f87850f8e28d2443c5e10bbe221a51ac57d040a28d25bdc6a511c522f60438085117a1cbc04380810fba1e2421f848d111f1a94443472f8e5e186444786a511251cbe39788c9162f1a9446848bd8bee232c3108d9711a91cbe0408085117a2c5c447861511ba20e47f282050e5e1f7a58bc61d111d28d6352883e917b22f4352883f0c3a224a45ec081010a081414e87270f7a3f9435288930c2a238a44bc84d0d4a214a446c55d0c26163a445d0490c1520c607f80b48d5b121416e86050c71001e00386ac903b17842ed85e51559206e1fa8ba290230d641508e94901f29c41d38a5a900b174c2f085df147d1c4651d9051146908ae0f382cb04551c3607d8fc48d97147c357c4bd0a2d1aae2b380368a9b0e2c73444ed870e10d420644a38b5e3e7a22bc60520d10eae0fa8e9a809b01341fc8575075505ee08d8efe82a718542b4841d0c11036e14082b281930b0407c864b1ced01de02d80ae80c7015473d40498b424242014c06f00da01245c0806300522ecc06d80c9094e0fd40378d4e805301dc0b7806300922e0403b812701b60324037806d0052006c0bd8b7b0352115c2518153178e0efc40d84df0379115e03b804900de01b40bd8b7b0352018c09383d1103642845e343d18a6206f20bdc06d009201bc5608063170242840a98bc708ae3f34794888c821f06a45d6406380922e0403b8063021e0fc40bd854d00de1a5c615816f1a9505ee0378b8d1615043e031806f00da01245e88b811582043c5fc41558a162f12087c06f00da2f245cb8bb300e22edc6158b7f1115018e037806d00922f445c0807700e2018c014801b02a605545e38bb708d60fcc860825d177603e40bd90f307a216142808bc50782021c22c861d04ae2dec5da8043052a079c41e810f106105ee0248b8102a62e345c3410f857e0f4c1e5867b213608b434787150ff6201435787a30d76043c0bd81c709d905565c0804900de01dc09383f52156353a0a9c06f17e60fc41fa8d7a821714b4272404980ee0594024807717a22e04038806d02c6042c0aa854d17d62b0c0a942a78cbe196c27f415580ee01240b182a682a72f8c5fa8bdd07de2f7c58b81528217141409380db0192141c25d84e50a5a128c153404980ee058c5e8810b00922e040aa8076879b12bc2694155824e036c064807100da018c0b28bdd17d22ef412e8b7d17be010c83183cd094610cc0aa43cd80da01c45ee80630a8642bc0e8847709d622f2085c049170201dc085816500da0f346158be8879b2e340b290d3171a00a400d83c3077e43cc1e6855b1022140a1e6c07100da054c1e6859d17b90f3644b812d1039054e0368bec8217058c03b404980ee058c5c083f500ee2f44093806d079a054c85f8b7d04ba14142838bdf01f21b2c22790cd17ce021c1c48bf717020fd4036807117ba0afc5e890bf00ee042c02486aa8d9701b40388bdd057e0324014801b078202cc2b78589051a2f6c02481e704121c4439a82e682a70f345c08bd100ee2e0c1fa8b8d0052006c85f81530782161434b415387ea)) (q (ReplayFast.packedGroup 6 0x145a7c2d0990cdd2e1e1408f85032214945c34f859b8a157430b82810c16183c2428429071a08642c9436986d23e128afc61722bb14ac34b514b814a0bdc15a5141899210aa0ddc02b037536be34485c68327417429581930ce61a5c6d7861ea1ef140482e4d0f9a1e0c426d7d14b20ba0db41bd833521ee45046d7514ba0ba14ac0c986730d2e452c30f914120ba40246d7514ba0ba14ac0c986730d2e452c30f914110a241746d7c8451b5d32662aa8c98a2b717542ef89aea22b0d4c34e826f0c42445287bc6a521ed45660c8851aa2af25ac10289b0a2ab10d45f8515387160f9a8a8c9b70bc2263a8a7c5550be545361358ecb04c936be8888daf2289452e0c983030282452619f8320a28f175c55c509f8052221282fc33f06f5413e17e91129d4344dc18f4c93874e3a820c9d141032506ee00e814b037512667798498832741240c947c392e208144db454b99260f32266c555040a0bf43e14193a222064c82e904f213e14ac1b6837d06a60b441428021004e00d4266914520be06f42a5865b224545165bf8d42a2873b3c44b511186ea06241aa4ea1874a28722a5c36d0a9619d40a54daf86e6321c1a94a63895e12c4531454b8a961a725bfc49f093a038a0c9d05d213e14ac0c883551e1a064c58b8daf06e6009c5bf8ea12222038a4cac9951cb125ee19e833b12f541368268310a283199c808513f8d1219bc355c5650d55245e33e8916a27b159c11a85caa2770ebc27251398d0e141289bc20d043600da89ac81f222944ce54f91318d522aca897cef3092944b63b086c6999b333488a491785fa0ce435a87ed122e1fec18885750d1d3d7617e83391eb944ae84084d6a2530e9c1d28a1aa24f0bf419b8dcc9e3f3c7c1895125a24a1f2a826c86b209944963cf83cc9927324c82651238c3e1a5a890c0c50f7214e2741c4af0bc23a0a827c031209d1f0e35a87c31a01447e17e833702620c4a88ec2fd0d061ea288dc17d036d446635884750efa103288bc05d1ed144562aa85f4a227081443446e78e761b9a888c4170a31443e2428db7086144364ca85f2887b102c21e510b840a377a884c3a7105d3abe17e84af1d5d441e246843ca20b06dc0dc80570295440e0988c0ca20304c46da50ff823e057a87ec6850d3943ee2628d56a1ef00a443e50f5843a1642876c47d085943ae3cd83cc9b9b04c46e6502b86da40aa874c3a11d31439e84e89a6a1c31a9c84850df8c421a6a86dca8d0d522a6a86cc1ff0b21435e2ad8590a11f423c28950cf8ffa1a3a865d08f1cb1431e3c3879ca18312bc72c50bf804200d41df49cb8cfa19e44e550b58ac2083c2c950b18b42426a857c30906a542861f185c8a13f022c0168f0ca13b1aa44db5097934e424635289a4a11f05f46b550858aae188c2fa49778cfa19ec4bb50658bca176c4d8506386f6093c1be498b8bca262a4c3c9870bca269282ed0490a09414e045808d06ad414625d8d56a09f0634786430986120c2c01b41bb811602240dd502b86ae0d54046902a995f3a3c2168caf09fd35ae6b59010a0931a1c8084d059a0a118a815c667205541161b6837aa0870b44142503d8cca4042815c36d1d620d5c16e869c8a970d4c2a5866ea0230db434f5009910a218419b8028a0070ed4800c38d08553ff633883090ac219ba651c4ab0cae328c2724fcd82fa39627e5c5cb0b8e3f1624383e29cc30e342174a379cc2177c2f28a369cc32abc2f18a4097f72fec7304fbb82b613fa7b8c12b181d3d6e04b8ea89e5303f40574f2183661392786c35906aa0b6c1424f098cd60d4a783c2fd066e0c42768c73d0f8e0c54768857a9d530bf409583371d5206ba77ec12710913b5e344866e9da30e7c09384e4915314844544ea381ea43222d2c3270fb21f442d24e9b8a4212f474ac06100ba1392417c82f1b253a0e1d28d95105f20bc3e54e77895a29ea734c06107852eb61d39018971b00c41424b7f8d2a2e345d6848516fd39861b688bc9c631f4c3b84e19826635ec8264d799af21f2a0c9c19306ea3d0c28b4e0585fa1a0435a497d8cf225f26f0c5950b1e0ee48004ddf85fa0c426eac86b062d36be0c88dae9b9b421484e47c1895a1f026e4c44118de15ea6e1c86b1b25370602c80b69b730bf419c83109b6f0e647684db5862635e43a04db3812e11026d7c5170cbe1a5a6d6c6650a2d369602c80b09af71f2c3e687430f3e35ec18a4d8584320aca6bdc65709ad35e63cf84d89adb05f48134d6b8cce3a4a6b1c47d085535861c98483085522f645e869e8def1bdc7ed4d598df640a26abc6870cdd26ee782831305fa26ea695c2f31cf6099a688c5df0bc62632685c5df0bc6243a682c43108fa119267fc5df0bc2290a66dc52d076e3ff266bc33913c133363ec87c71b25331e08a8144997b3adc1a44a69997a1aa43528a68997b299c3538a76995f037c0ad4cab8066008c0a54ca9a102134a651c12706250cbe1ad832e992f0bcc15c439b873610c2649c79f0f95324634285ce990f0b743504c818ffa1cec3cc831318fb195c26a4bfb86da2fea613c2f304320ae2612c7d90e7a0c5a611c0370616131c33746f78dee236260fc65b0d2d30767f481f91e05306e3d487d90bf130660999028981f0ce44244c0d9a0a1362605c5e11b292ffe0fa82d905152fee350869f0d0a1ab25fbc2170571) (ReplayFast.packedGroup 6 0x78c38187b50222150c3658bab1cd611dc6658ba68223044407481f50a8648442808be70382078c38187b50d9639ac0b491f30382338c66f84771995044607481f50a8648442808be70382078c38286ed19aa2e646778111030614247358b9c99df2e441fb8ce499ab03a40fa8543242214045f381c103c61c1437686cb173239ac5ce818319a704240af4b9d973a0fdc5d58ba18a162e9a5cecd410a1634f25ccc06b01d207d42a181c103c61c0c90880810d9639ac5cc8bab1a5234ec2388c9b0f7d2e6603580e90382078c381808108ee1efc6698ba105820b2c5ce82471731334e73580e90382078c38187b51936349c665c50b0a79326e1658c9b04ba0df264dc37f048e05d468c4be78a9a03a40408543172633cc03283f719f633e40e3847703c61c0c3df921323e633c4910837a83eb07d490e8cf509c6140464d81a50352149c33984db17ce47cc0b48cca97cf06a48198be7199f071c0e18ce297cf40cc2a681a103521b640b48ce308ee337236cd0330a9a03a40b486d8975f35042758d368db3075c0328cdd07ee33945d78515088a11f41c6900121a22f9c66a8ccf0db23b146694ce783ae40cc032854d01d202040b48ce319ba0fdc6728baf0a12145429c844508fa40043dc90d1018a335415e8cd38586334c3028ce6975f066434b801f0066114486141f5a43a138c280854d01d2484464d81a5035219cc5d28b9320662e440e18bab09d607d46774b9b8a1206620fac54d174a2eac23b806b0102150c1bb8bf9173a3eb415d82bd057e0b0c5cd8b99175e0d3c0fa85fd051533b68368e9c9937138c64d81a9034a48442808cee99d311f42524c9ba422068467a921d0a4e19cc28084db09c6153464d837d0d2e434422880e101be11f428a8fb7033200c400f8033242e04841e083530c360a12668ccd11749326e0d281a9012233e45c98c9b19e6071c23b806507ee33ec910825d19da1b6412b8ce8a4430b0412e8ceca1a31a5c2288105094933d627185270ce61a5c90e84db242214042938cf52442489422881a9034a068490992230c2e487c80090d0a44b114400f80330782186c911c6a51436025c4a5522188a2058490fc0cb01be129267ad21d08a206a40d28a1d012e253422886172002290c50e8501144e149c26d89c502ae1454515840b19ea40cc66f500188fa400290ec5270a9d486e0cb9219803e483a90bc033003e185430983c0a42b0c041a350bb866a4112677d215217640cc6775215866a05d485d9033172547760b890ba977747745dd8b9ca427332c0b48b92a177352485d52118a4e018c081854e8e4307a414787208723316c62a839118b1483e01983c0a41b00d4019830d071d482e48086a5120548260b1816b18b93b1604282bd051e3b12903c59703ce08b23b3c7670da14816028814aa40705840af80cb1eed4806241839307d53f667ec83d7002247fe00b8800a3b7184c8ed51e58ab647928fec47b0c5947ee0338069066547e603e8262a3ef147c28b51f58226057a8f9c1d902c147c60998848a3df148481351eba3d6254278ac0f11e2a01ea8f6c2fd067237328f5c6a5129d125e2348496a3d3018411251e78aca0f7c2e551e58bd6163a758c3550cc20d5c0468e650c2a18747584f2380ca3c8a026c4350099478e72985c30d354786238838907a9477e08681c1030507f6143828303fa18227b5c1d11ed547760b7816919a9476e2ae860a8d5f148435751d986b61a7a8ebc0f100f547560be8e86a3a706443368354a3a3199480251cf8602366a8e6c6050855472e1f88e3aa3930bfc35a4f1f85fa3c7c19951599fda0a047844fed8c2e3fb2087c043021d2f461618bd0a01f14948ac48158c32403a075c0eb10292dee0748b7aa133147c813480d8a4a426222fc2751019117622f869508b908ae193822aa38f014c75e51c585ee0bbc07151c38a3e153a8e0c05f1d2e051a287c4b102fe143a8dfcfc30d4146f60998f04a377017c1df51b99d823a9c78251b793d61a944f446fb895e04b426a86fb1d8146d61bd91b386e20dbc07151b186de1a7416b837ca35f0ae415b82ef05152fd60528bf4a35b182c2a485cea35702240478462a353022c047851aa34f40947d1845aa34b19943338124a34703ec05951a18abe0ecc2c6519f84e63dca002c0eb000946762ca858f0abe0efa5ddc16f02c62eea8cdc5bf0cdd466625784d6a2df0eec8b75197897a130475d5195837a06e408a903ea16f017c0a54be1898a0e7214cc27305312e7e6a48be1216e2e7a8c9c81f0be946463a188070d1d463e1d984bf09c94636045808d06b146060479180a133063c84c50a185a20a1a6d7cdaf2141462e1688282a31309cc1a24b7d808e2df28c3c1ef051146161818320a307075c75d5181871a00da8bfc48709fd45de8bb893c87330e642144e77830e06da531ca631cee29928bec18b0a2d45ee1c59170a2f3047c3375177930a09cc4da51758b1e19ac18f51738b1e19ac2af8561064604de09b8036a2e30c141838036a2df0ecc8b74f5180b63d4270dc4fb09ea19ba6b7c4c322c9193e6b784eb1c35134e32784d2a2df050446f8323060a00da8b6c141064920ae056882aa2d70c343375169822e046433751678c2e1a5a8b2c5250a2926e617f82fd13712f6e0f58bdaa2c702940dc516181c602945f750998996)))) (q (q (q (ReplayFast.packedGroup 6 0x361a029c0531cd91d7e00b80488c53111480041e58c7e166c15f81e5010a020c0078c5918a23a2c116834f05b60a3438e82870ebe17bc31441e5857e01a440086db05d607940f587e5051a316431490311d3a17bc1a58f0c8007166c0018ed68ee31f943c940038006003c40b46c197a21664161864508d61cc43bc862a8013316c161864508d603e41fa86c118d6430c3b886c3001240d2861c5990fca18aa360c2c301f20fd40038c570c8a090462a803f0d81422e0e68c68a0ff0124631505b904618f431f8c6718b60b543f0500da01a3a1a80dc5ad20fd2c1680d8ac302da2c1280dc17502d62b026aac4bb182131de27b84f30cdd31c66388293051e31da638cc71052235527aec4fd0cdd3cd6292917c9ae335c40ba816d1a9534e68258d2e8de71bcc69c843918cd1bce21d843518c9125e07986f3092d053602b814c99a3016c338867319a13bae02f814c99a30e346684497886a125a76bc2cd0da53b0602d8c429d5b0d640eb83529c8739ac3374d4987e2371a656c121032d2ece08187f6973f390c1334b959a922e7c8ee8b9502ce2eca644c3f507da30d2458c5572115226e25d8ed690e705fc83d486f8cfa3d72433c4af108f3ab418a4823905a208c423484f8c32213a42fc4af025a1352045c273011e0224046808b012e32b4644840b02fe21ba411c8670d4a208a427c52d076a46aa411c8230112022c09381b52035208e433885f061e0224045884f0e721d043a586ff1e6a21cc17f8eeb081222c406880c7005600740458145104605fc760834706b63e4c0ae8e7b2425213e19e884e90bf0cf444d81311182206445884af09aa1e843a1884f9092217a423c867109e1794423501b8256208a613c61b184d1436205910d0a19345614982911a293f8630e8e649f5b199c33585c4905b3b8441680d29f57025c2214fa38e96467a7b6c4b11c092e8e2e883f7174530fe2ce8c3e9e6b0db4829486790ce23ae7b6835c90cf219c4758f3506da034a433c8eb01120234829886701a53dbe31c869c9e6b0224046886686bb0d7479a4f6d86da0bcc0694f6198aa15d46304f4789c60f0a79ad0531fc2034a1aec08d01160d5c1ae4ee1811a022c80d4ecf8fce3cd45c248eb91a623ac2f08888979f1a142b18bce9bc318646f04ec5a04a3e8c2304e6b806a00cc1864e4d8c321632721c0211cf53806258840b223a1f642f945cd8a5a0ed42e688149bff105c28a4dfd811a023c39940db8502036c6a0c2b701fa02c2108c5610422205269ec6a70d4a276a694cad71a522dc2693cd27133133961fa83fb19c934ee1fa8b269a6b1984348808d0112463415a80d29a6319cc2814ce599ca2db2694c3f516d926a68ad89a90bb226aa693c3a7132533ee8bf869a99f303cc0788b4899eb110c637857c99e719541884cf1a38a0df2674c44b01fe33a2677c0f905cd339e767857699cb2d8c0308c42969f0b3415f8b4e99c7079c66fc2bf0459336600b822c99ab28843528a2299a7114c1de4cd1889e0f12667c5531c09332e0998910993701544054c438ce219cc4054c3b8d5228ca61bc91b026223ea60ac131136130467cf84fe97cf0bfc5ecc27306912f56317860a97a719cc7d548338c4220ca5e7c62f0b892f260108f6c977f015c05b4b17883e2c5a5d8c6850c5e171a5d7c54703c52eae03280f1057a03125d3c2c11dc12e9634a81b89743147c2958198973b1a5415a404f809e468a5ccc05920452e4e30c85948233045408c8516972314bc272490b8b3a3f62484c28d06820a0a383c689227a479c01b400788f2001a073c0e700f51c1616e828a87d311fc1f446dfa3661a7a203c3a30aed0f3e32b84ee84e309c46ff8e410b423932138c2711bfa166470042718b3a166c721411189c604420fac0310289055601783c0826b41b4141411189b604440b880e9242207d40488fc70086150c0b183cf0a02020429386730a9e153409a8bc917862e7c0e3806b08ee078c38287030dda1b243da87bf013205545d88271080e2ee436c8bbf059e0b045e68bbb0902434236cc1d7069e3eda203c2c705222efc1bb8bba84e3071c36c8e6a82ab2f240be91df20b6055209ac5010a4e153c2a684db022203a490881f50086150c1e780812066416c09a81c103c61c1438186ed0d92477c7a3809b0132101c36f806b04e21efa36fcc3b0a1630da203c407188611dc61b4271851a0d0415d82710dbe30542858c108dbf0a0c018815e826b03a49088501206604441e7804303ea020429385430ce6133c5ec8bd317aa071c035838903c61c1c38286df0d9202641468cd30d6204d40f28201061e2f3c7b791e88db3142429e43cf82de0446293854f0a0204440e081c7199e40cc67c411181d248440fa80911f8e04441e7803b0a86078c7b08706879f14045d584db0a9a24245d284eb172240cc5c986cb20b62e84485411181d248440488fc70a0207d429385430ce6044481984db1732333c0f183cf0e062e445d587b508ee13ac29f43cf97320fdc035903301d202040f18703079e05a4671847719ce2e743df43cf87ee01ac819854d01d202041e786d90f7e2e742758baf193634a25ceccd9193633925ccd0330a9a3342088c5010a9a03a490881f50a862f9c0e081e30e061ed408886cb1a6a39ac69884731995044607481f50a8648442808be70382) (ReplayFast.packedGroup 6 0x6fc91986d286c303dc62942098b2e0d841048b7888af08ac63183930192315c16582c518be31640eb8456809b00e463380c918ae01a40df80dd18ca1bcc1c384950f1e1e343c587650ef61efc026840f058a0afc62a85ef18b2316c0f782a1050908261158c6301be032c10483e486c3165c1158c63037e037c30383e5204a0e2c6328c61010e0d82303c0c92466315a1b0c0411e4508ae01c8c670456313c62980f708d607546288083037e032462b806903b2317c16587bf0f1631a42a3836116f20fd424a8433018a1ee406f853d0a12142c6328f230302010463043618192315c034803918ce08ac6278c5301ee11ac0ea8c51010606fc0ec8c5f05961b5c77780cb1cf601549018c6109ce0fb47bf422ba43a00e46338c5301ee11ac0648c5700d206fc0b48b790456317c0eb8c5101060d8430386d71dde0f641f982328c0f032462b82bf18b6314c1b1c16916f2096c83a8c5c86c3314c0b48b790192315c2ce823398d608be1309208845700e46338c5308d603dc0b48b790192315c165800f0b3a31ac12c8c5504663e5a01cc0390c0e316c67e8c6b06c62de40648c570196096c1288c5d18aa08ac0f38c5f03b2313c195822f1cde08260118e7a8073181c62d836316f2314c01c8c4f04b6482201cc0c918ae076462f82cb03aa31441b18b790c0e316c1288c5503ce1c643ad87150e1e33f463581bf0196037412d8c5d1e7e39ec1938ec71ec2008401c836118b22424104460781be032c253921f0a52032462b82bf19fa31ac1b18b7901ba3cfc73d8ecb1ec22e4c0108023007231540f38e6f045a1c543878209051a0a3c62c82850c2a118c302860718da36bc31f8aaa9cdf165c2ce8e6f18c533f61b18b7918a6032462b825f18b60afc07a836316f2096462a8c530192315c1309209189e07640ea90f118be31446348ef901062f1423b8cfd18c543c60648c5703b2317c1308c5d064e43c27cbc26118b90d8e1b1922699fb11ec2398c6d18ca0e4c251436399fa313c62980ef03aa31440418c690192315c1658069037e037c06584a70a863e5c6318477018a1c243ad87b903c60d8c0bf853ca46f03bc62952338596489a7c4c4f91f8a00cc7d04f7da0da0a2a66cc28b08620d047c440c998a603245bc8249048a482462781d906fd03260df8169000605d40778c4f18da31740ec81d5049608f41218c5f18a231a46358c5518b60b04041803f19b203246338f7d18c60fdc23b8f229efb17047be40c980ca0ffc23680c899b331a406f80cb0a863362916c0df0196129a915c0f518a533662a38cd8a45300d41f24cd9894e319a176c2c32455000e62985bf000631ac0ba8c5d05da092c62b42ed81be16fc0b48c4f1f2e318c07781bf00ca076462f82cf03aa314404180c50f721b6c3f286d71df23bbc63482ed23fa17bc66c84e72451336666c83daa45331a462881bf01be141428185430d9614f42858c65086210b41c684bf02153e5e27c8fd307c6141428183951d13149c27242ed8b2e16847448c6280070bb462b9225059a06fc62980ef1f2e000a176c06500ea06fc1769229189e07546288c53010603bc0ba87bf18ba1cc49164f9787ee0ff41ff8c6318c23e5c633475789d60f62176c2ed03ae314c6288c69010605a49198b7885db06fc62f82cf246a0934122824918a631ac62d8c5d0c7e03d4194875705d948d667e8b78a46711ec126824518d6316c161863f01ea3d9c80f52318b824162917c32904863172916c24318b648ae31f82eca4532de4167922798be0764912cc53244705a462740f381e63c8a800c48707d53cae41180bb0576041479587e1090211f46318c6d18ca16641228b790476400462a5221847631522a2c46b007e0ffc6c386c50f2a03cc63486470a89484631e864518d647a61238c5a902f31841c288168d8309141268c5b0d8231aa83ac16b18a53d5662d871784be31aa119c32918a6070c1198c5703ce0b2c38b423386b60cd4122837e839f092462e4159904616742cd8c631eaa31b2007c1cf00ce0cb400686d71dc63be40098232801b003400781589df702140f5909a8dc708cc3719074977b31b42dfc47b18d10ba604285c118c601ac2d88c6b01ca033c06580cd018e0ba45bc810322b6319c6298c5b08d6192c15e828f21860baa174c1e903fe170463185b118d6165c07280cf007e0fdc03d8fcf0d7a1afc3618c651df616fc387873718b60af4147827b04120ba42f78f610c960e346338445085516fe0828c670b7e11ac2378c630b8231b22dfcc53020a319c07280cb007e165c0428adb23d2318c5de84e724220b2463685b90b7e45e4627921d89d631a28bcc15d023a45e2908c06502d21efc62781c1206631428f4cc5301ca019404285c118da0b2486187bea3bf319c8eec46d18d1468e0ad8c4ea33f139c2758ed69e3711b478d517f86ee31728bec5ef0515456e036810101c544f60e282c10f7d443604282c70dad3cc615f82c518b63cc462c50d18dae430e0e38c689f4b314c2a381c7010e0fcc635825f18b603dc235806b04b2093462a8c5703ce0afc84d80c507a63e9281ac03f1b0d400601f8fce9daf05746274e3188ee31a26c3c0f300f52f4607c864b0935205e2cc8c611ec20fbc81a8e310bcd1df61c487e90efa3bbc81a83ef07ee318479f8b788f27097c2e44779810a)) (q (ReplayFast.packedGroup 6 0x16ae08d8c5101060a8423382c918ae01a40628edd0dba1e040c1810900623194208828b06822e1463444fd9cf62de2208cc6508ce020c15080690dba1e042f786fd0792142c63443c988ce00cc00f841308220e1c21983c118c1060e23381090062121c2428c6318d231942858b8507120f2205ec2c918ae01a408d8c5101060474150810900620d6c0e580bd03c216ac76e84fd08ce121c24286dd18c631a463287810a162e141c483430306104a27ec5ab1dba02f40f0811b18a20d6c1648c57023e04740188adb09fa165c7d78c630d6616ec62c46b383960a84084803303d60d0c3bc8c33030a11c438a850918ca3bc421885ef04f916ee317849689fb02f40f0811b18a2020c15081cb0592315c0348033023a047c2dd86dd0f0216ac76e835b021200c456d8c690d6631942858b850686316424b86030bde19bc209838918c613f480046b398a21acc360c4310856148c28b46b380d217bc3028bdb18b116ee56d8c6908ee11cc6318c6508af400422b8f5c8b5700cc08e811f017a046c62881cb01060a841648c5700d207840628c6915b611dc6318faf1f3d0786012802b000603941b080e30902319a05ec11b18a2072c1ad82c918ae04741508109004a00ac018800318da16ac072836101c6319c23f847d18c631a463285a10a1602f43f1877f23fa1fa40c1c5ef092e316205ec36118ce31a423e8c650a1602f476e87b9030614f40f08c528b5731b408d8c5103960b2462b806901060a842dd85bf0dae3bbc2d584e709f2318c2d091ff07b516ae08d8c5101060a840e582c918ae01a42df86db0fca00cc63485ab0b420f9c63145ab854247f42f785aa8b77000c2dd868902c116ae08d8c5103960d6c1648c57023a0a8401885aa8b77165c636811b18a2072c1ad82c918ae047c08e82a100622b6c33785630b57125c62c85458b7e1de224bc3550515002623c86c116f200241fa82470d66166463542c9823e04740188adb04720b2463183098b76170c33742c995b6047c08e8031047216e4636859702363144150830900722de41648479021200c41b080f118ce316c23e824718ca31a463583890a160fdc1eb877d0ed63164376877b170a0f2620983ab868245f2164cadb0b7200e41648b78807331b423c806b0792020c01c824d18a6316c63581c101ea1b6c39b82ec86132b6c08f811d006208e42dc8c6d004a00ac00180e306122de4360810318cd0c2601580250006038c072811f023a00c411c811b18a20a84164cadb0b7231b423c85970106000c0b086890cde16ac63583f721161aca150c2bb05420b2463680310dea18bc11c42f598ce0ba6081923485930b0c62d82c905421bd415d80310472091c5e742c98dea0ba41648c6c85d300c444342c980560aec01280030592319424180e305860be462d42cf804a00ac0818f3a8593101415086f5057600cc00f8025005600c40018adb0472221c2b18fc90b6a170c63686fd0c22185430b8c6b059e0b0c1418c5f18b60c2482d87e1047609143378c6718aa2de472a83ff007e125c1e28c6085431bd415d8109004a00ac00182e918da0b3c16482c318be316462d8bff07560d3c1a082a118a2315412382f5048a31ac0718b791e5600fc63383ff0a8a361c63186bd09061bac6348b8518c90ba637a82bb00620ba411c470f87ea3e945bc42e98c6e1bd415d8025005600c400180e30e1e0a2c62c82bd18b618e417492208e1f00ac15d80250dea00cc00f8adb06121c3c31c85b98b72466a387c03306821bd415d81090062047c2658123189e10c46288c650472165c2e08c631d9e31a237ac2bb0066007c012802b0006315c16682cb057e0b146368c5f18b631643718c670e1e456c6298b790e2e0c241a786f51022315431c803f18d21a642a38765023e488a3b2c597018602ec56d866f1f5e406c6318c6b07ea3f3c5f88c650866367a37acc6918ae0b1462c82cd18da181463285ef0596317c38b834f18a20d04387802518a61b8c63380c3018204242a3850b170a1bd43c087bb0826104429c83892096139c7e98c628e2f315c15f8c5b000600ac15d870f0596317c01280e3058a316401882f71d391c3e62b82cd18da12146328c69004a1b8c63382c518b20b2c62f80c301820aec08480310c660a2c1a0834f18a2142c5c286f50f7614f42a38c528dc70b34636800309023cc2369c6990c0619ba303c7b90a81115e242860120d10bae0e38f1a8483456c91a422b859a13ac2d086e2841331541208c6a837f091c63540c9890e000c16b915b10461c5a05fc2bf01ea070c0f3822d0e323b343dc8c6908da407c2a38779010e316463286051cfe3a3c27385090a71013616b8f008073097c12285c8801f021414782ea800731a40018b79009a00e463383610456318c0648c57037e037c065846d1d9639ec62a802300aa0f94630859707f2003c8648f548007013401c8c670456318c06f83fb07fe31846358e710b5e000c636404d8072319c8ee860716f208ac631803918ce314c634854706c2082400780c918ae06fc06f80cb1d9639ec62a802300aa079c86483e318c2200462d82cd04be31b463584570099003e01c8c6706c208ac63180c918ae037c0438083017e3194628839303aa075c6278c5f001e139c1f1460798a6181c0418c5103aa488a303c03918ce0d8410480c918ae) (ReplayFast.packedGroup 6 0xe60068c63017a313c012802b0006119c23c846b18da319c17082e901c500260be80bd189e003463182a10012049401c824b16f205b462e40098012319c06282df017a313c012802b000612040a8400982fa031416f81850b2e02f462781c9010600346318067054211ac00486dd18da1dcc2d88c6b07e61d5c6344185801a02f491581e118b6091c09240c5818a31ac0c2922b23d1061605e8c4f0b2e317c0628c6b0b6231b40c28067001a318c23c81c90542020c36d87e5038231640e78341039a2ffa0e7c0bd189e020c0e482a100ce0d9a0e0c0bd189e020c0e482a100ce1b6c3ae8f4a830b02f4627832904963172062cc5f02fa003463180bd189e009401580030ba2049417080c508ce11ac0a8c2f501c5031605e800d02fa174409282e103c2165c62781c90106318c03382a10212031474081511ed631a20a8c0bd189e0724041800d18c60a841948c5d04923c645bc4125a34a3eb42e286690249003605e8c4f001a48d2007c2d505b6316c62c922b0ef1003600680bd189e070405e8c4f18a6070c0c2815100ce0a8400181cf059e319c1b081e518ae170411f824518da315462d9211001e478c62c41e5800605440c280bd189e314c0e181cf059e319c1b08597001a2b6c1958c5d04b609541308c5b18aa31ac86481e5010631b462885bd0b6e1ba20e7c59705aa08dc16d8c5b18ae31649158efa830b047c5bc800d017a313c0c281c198be0cb419481cf18ad061608f8b7908ce00940158003030a038c1718bbc830b040c8ef4151806605441f241838542394c62c80851e45054605e8c4f003e033c73d9234801b02f462782a1021200cc0068467090611fc6348c6518ce074404383611dc6139c1f3800d18d202f4627846703a211fc63383610542120c632808700ce1b6c3f28ecd090e31b42cb815118d616d41188c5682a318f4315400d803e0034633811f1cda2de208fc0bd24490036634836100660f942cb83e3098e139c05e8c4f0542042456d81d108da3b8c041800d18a2315c0908308823702f49178c4e817b0a84084803315b6046c08e811f18a2020c05e8151030631b416b82e305ba0b8462d8c5f18b2315c915834300d208240c28c6318d2115c6328b8508e63b620c2c0bd030631b41708c57030a0b7462c81eb05420b5c62d822d0b3a31ac1718c5f1e660c9c62e811b18a20d0c91582570e4231520c2c0bd030631b41708c5700d2046c62882e318be0b7462c834303d60b5c62d922b02a2038404182a1021200cc38a8ef91de21bb436b827d030a11c42f781c0841302f40c18c6d05c2315c16e8c5903d60b5c62d922b05c6317c070811b18a2047c08e82a115b6165c7d78c630d661c6c1164183817a060c62d82d105a6316462b82090e2a0b242cb8c328593082438a80bd0306316c1698c5705a231640f5907f017a060c62d82d50c4203840198fbd07d5082608d8c51017a060c62d82d518be0b4462c834305a6315c0f5815101c20a8408480331de21bb413e81850bde17c40e0c509086231920c1c1c118c6060c62b80bd01c200cc11b84f907d507060c18c5703822de4032811b18a202f416f8c5f05b231641a1922b02a2020c15084790db61cdc915872105da08220e0c11b18a202f40c18c5705be317c16c8c59068648ac390823f18a9060e9158c6908f6060a029c05318cd060e0a880690236314404182a10dae3bbc36d8ecd0006060c63185a10092005c1ed84e702c1060e05e80e100063dea0a8c11b2116314205ecc53017a31b42df811b18a207041d5818318ca02f4636802b004a000c0a880e301ca0b2462b806901060a8408480330062031436d8edd0fca1de43168c590bde33621d5c3ab18c6060c632859709f248021d5c18318ca02f4636802b004a000c0a880e301ca0b2462b806902363144041811f054200cc2d0847918a6070436d87e50d8207362f7862c830702f4636802b004a000c0a880e301ca0b2462b80690236314404182a1021200c423a818318c6168462981c1018a1b6c3bc8edd0fca31a462c8b85075618b20c1c15100660f8c05e8c6d08ea00ac012800302a2038c07282c918ae01a408d8c5101060a842738c69039a142c30380c4817b00ac012800302a2038c07280bd18be0b2462b806902363144041811f023a0a84084803300622b6c34c866f18d207340c18c6508e6142c06286dd1dba1ee43c08b850a820d0427383c9051631643bc85970c710f262f78563082640041c48c628307180436041518592315c27e818318b207ac23380bd00d2046c6288083023e054415081090b56318c241848718d214746328c6d039a142c2f886db0dba10443788ecd0f023ccc1e4872f133e41dc54c45ab8b76319c1648c5709fa060c62c846700d2046c6288083054216ac636848518d231940e6850b018a1ee479645ab88ce046c62882a10b5516ee27e818318b2119c06780bd18be0b2462b811b18a20a84015847f1e92318c63685ab98d216840e6877889fb0b2408d811f06c20784633847d0a3a13f491b8b7889fb31441b08c6708fa3194634850b08fe31b462981b501ea316c3c98c5318ae0d84633847f18c616840ee89208307046c628908b08ce0b2462b80690236314404182a1003e031436d86d70dba3b747668eef0f02060c63685ab090611f46318c670b421d7c06787db09f9))) (q (q (ReplayFast.packedGroup 6 0x5dc37388488593183c15b84850d9902f605e881d0542178c2ee8aaa854320741508ab28577196c86e42a18ade20748a34153806a0a0c14482dd02a50a5e7fd859084fb185c14082b6848b1644335832284830e9c2bb423f876e042a119c26f068908c60198023028908be117812d026223e2117c9190256265a116c47d089610b208fc11f1966327c1478cb0845724dc09589b682cf059c6708d7502e62f1a0b3c167175205b4691416782ce059461442098ce242e20f2c5630aba17b20f0c61d0949073e1628778839b0a5c3ac83108393186c2c941c18bc615f20dfc6672291061630b82810c1d060e20f8f9082b303fc05741518c3a20aa092c61b0432479208fc11f1c0e0a4c6ed411f852a0a446ec40c98896408c0118d62818303dc7ce40bd8e222e0c4028a44817718547e440b986060c8a029c5470a7d013602083fb1b0d00261fa8d86800702f40a88c6b104601b4001804d18b6094412d824518aa317462b8053017602e41b08c67001a31b42cd90930e321d6c00480c10fc100260268c5b04a231541228c5700060544635882300da014c1b08c67001a31b42cd90930e321d6c05c80bb04b63174004915b01830b5462f832706c90026631804d18b6094462a824518ae000c0a88c6b104601b4029836118ce0034636859b21261c743b9800908fa3194634906b0fce139c76b4053809a316c1228c5702020544635882318a601b4004800300a6456c233811f01821b8c16682cb18ce31b462f80c9024605646318c6518d20fcc1c4854707ae1dbc3dc919f0a7d047e0a88c6b1046000c0268c5b00a6456c233824518ae314c036811f18da00340648c6718c631a41f9859d038e3f6208fc15118d6208c001804d18b6014c8ad8467048a315c034825118aa314c2cd90931df243446358c570b36188404388d518ca120c2e44053809a316c1228c5702a231ac62982bb05ae0b541688c6d18be31642cd81c50a8901360a88c6b104601b4001922b009a319c081811f08fe038c15d805318da060c11f8c5700d2166c09282ed18d21cd439b847b1df23f5c36d418382a231ac0298c6d104601b40268c670206000c08f847f01c60b9462a818318ae092416f837e83070544635863f057648ac629859b03ce08b47458ef9051e1cd462c87eb05b6317a029c15118d6208c036804d18ce040c001811f08fe038c91582e500120b8416e82e318ae316462f805318aa0e44390845f065a468a08fc04d18ce040c915815118d6208c629806d0006318c08f818318da120407182e105ba0b8c62b8c5918be02140f581c51c62426a0c1cc63009a319c0a88c6b0c7e014c79f881680a70134029411f82060544635882300da000c2ce859918ae31b41708f00817f1204253404d98a602fc62b8249009a482462740bf82a231ac0048003017e313c08f81831e5e318a0c1c2bf08d60fcc2ce8bd10f1e3bbc77c8f74817f0afc915815118d6314c0e180bf18c611ac1f9890a817f314c0e182bf00d20544635864b245602fc8ee8f670db502fe0438c6509060e4c629815118d6208c036800915b639fc8128e8509e6165c8e38c55017e365a0a8c04d189e08bc6294125a186314a091c48505ae456a08fcc530a8e31a208dc46b07da3d62084c55d0b2503162d78e71094618e42f683970c26164a05ecb7918a6488c026c0090006056a024c38b094500e60e39066801b04140264009801a318c718800918d1005e0f590b08013002462880390062005c62b82df04722b6c09181210b72365a01cc01718ae003463180250056000c62f8049017a03941b0922b18ce316c02682d318da00e42cc81be817b317c0068c63021202f462780491ed61b943b986e1002e315c0e884eb00ce0a840188ee3221a004462c83db05b2165c11c4049802e315c05e8c4f03a2003463184eb0542046c1948c5b18ba48ac124823d00922de462a803f00f61b140c18f230ee6165c86a40498496092463583f716f1005e629801718b602f41b18c4e802f02f462781d1001a318c275811f16f2314c2498232801f18143824009801e002463680bd189e00ac00182d703c209040048c6d017a313c0e48083001a318c03382a108ce121424086dd18ca31a463387730091003e0048c6d017a313c0e48083001a318c03382a118b648ac00786dd0ee6005c242848118ca31a46338049871213ac38783d4802f316c91580bd189e0724150808300ce003c36e87bb18d2003463180bd189e13ac0048c6d039200cc56d85410a7e14242858c65086210a42fd8c530d2e151c2238c66801f00347188c628013002462b80bd189e07240068c630542168423c80170092316c91580c5065a003c62f4049802e0034631800918ae02f462782d105aa316462f81eb065a08ac6344017801a318c0048c570b4202f46278017245600e462d832d065645fc62f4017801a318c23c800918ae168405e8c4f0392020c03382a10db61b747668773018a012400b815707b503160068c6308f202f462781c90542020c0048c570b421fe201cc00d18c602f46278109004a00ac00180e506c2038c633847d18d22edc63240098062002401c922b18b60b4c11c4039807202f462781c90106003463182a1018a31b409282d905be316462f81c106523174125824918d62de42cc8f18824b00240188238818b002401882e10471) (ReplayFast.packedGroup 6 0x2afe89290bc91cf006c1f591b491c31a1460248d78d4a27e2467ca1d0d4a286a461ca29116b1a9451548a58d4a288244eca3b110b1a9451c487d85023c240c24875816e22ec02b84e490c302dc45d80590211216e8e9900e8db308145f9441f8a46107c0c186d90a3121665118c931475180628f86690cc61454300869a90a32094337483d86160c0c0a2482580363d1237dcccb14451b3e00d8ea08cab18d434e45bfa022199428f828597f61452120c5030d0e409c4388d068443006c2df41e98d0a0ca434d835b0c420d1432a85f482eb18bc6cb416d869e066a04cc045052607a404c86cf04f104de00d813d026d05ae089815c81b32f2c0ba8d5081af05b40b58bec80e7088430d917480e31854294907880df05047fa866d172101b60b48163157d00a60968240804f19cc012c5270d2d006e00d88c30d4e1aa4473401b8052006c352833b10b5006e43080d700520cd4039806f0df6009445285010d0e227400d84ff20f219b48798ec3119e0e945e0402580520cd403880d709ce055c428802507a6316c46b4025907a0364037806d004e2384142802510ea09cc5dc850301ae00a4293882520f101c6038806d05e63182412c06f07e20fd40b9882509c630ac6704851805201cc037806d178605d46a64825866a2f0237dd00910a1035e014888506762162014c029213e1a9443e402586061ac200dc89d01ae01bc03680250036147c5d0852b116a35ac412814710ea05fc09692130df531ae290901498d314242144c678c362f4a632c6230c0d318e056861d0571318610a826298bf05045c88c5d8cda0c825e0c06f00da35c45e0816b17c5316e039807118b3158c3178c9098af154c2e9857698ab12f472b4c538d4e28c240dc81b125131463418a268e431c8462491cb1c89313e304860f05ba04d261bc2db0edd206e35489368e43206c3908c3c9847055c1138332914718641da852d11452ffe3388ffd18452fc62b081ed0b1d069e5f881a7034a34325f8c003034632725edca190bc227e251bca37156233fc55d4bc7812e000a5dec3c3077e18648714bb7931e2ec6352898c8f271a9451e45b98b7204cc3c940398a8e00e23b8c6a7153918ae24d87710c5511e623c83d88c5711bc16186450c552eae2348437092a3bcc04e4b859a0201e63e48078970739542724b798ed61d8c1d6449b88de191424d4adb830a12147f649b589c605224d9c4852399267e0418f3c807311a407b80391ea50d360eb834d195920be785868e8bab175441746ef8ce63d92358c36d06a5175e71f8e0b0be238da0f5c1c703a23542086cd15000501a64a183371279013e4b589710ba6259a002cd23009e46142eb8fbf1b5201bc19283211f360c1c0028e150556415c11d8cb91c1237c402181a703d601a40868383226d043608680830d621bbc7c3899e800b0c8418385d7000a267e77f8e1c800b0c8418383251a46013c8c285d71f7e36a44d9899f1972069c0028e0920aa03740ad499f809e01644cf80ae8baf348c2eb8d74933f36ec69180fb1369013e19282151a4636ec0b78c29133e013c29881b710e2058c6ba49b582de30a24cfc99f036926ce10a8324933f461469185d71aea42540cf45d782c636ea253c085057a1b5a230c105094d09061d38d79048101de230807708b5072610c81c8880f175c2a98406932b12142154921873e328a485d1911e092426343838b208e0f923b6c0eb1dce1db244dc62f1f91055600e8154906b0224158482b8e1a0ac2015c02b028920760998810842f01847a7420b8416085c01b48179d2e3baa408d0a51d711fe661b812d025626623f5cd1122a11fa66568eab032d1f9e90c84e4858f0b2c1638de48fcb394c11c82e123b51f8e6cf85148f27420418a47818986409c343869f1aae075c656477f9a0e1df67df90268ef3130c79391ef0d0e1bb47df84ff1a0e18bc6b0476f8cce19843368f7c8ecf342c49547658cd6199c336906d17fe1c142e3475f8c5e222a3aec19d0a351d6e3548a608eaf11dc3ab472187e6322238dc6731135072e0428baa832715bc0c940058396001238cc3ff20690aee29482ba8247023c09147178a5a44ea388c51f1bfd1c3e2b18bb081cf00ec07346f58d12479a378c5291fdd1bb62908ff88dd7184c7c6419f83aa067a374c36f190d1b9e1c5839509c9153673f854d08c11b9602e8ebc8dc7016c1c6844f07811b861ad87f08d9b1cac14f46c182fa146a359c3010fe11966093911a8c5b156c40a460793661a944da45bf841e0a5a2ddc61b05e636122dcc13309b116ae7c786de8a8b138c1b3454180be3d1a1b2c36518e231d229fce6b1f5113f60ab83328927017c2718e970295120e17f831488eb375444b44679b56357c0b48bfc85bf0b7c11c445f881626542f944578c2a3992084c6130211112e18087ee8753130c8034047808e0ea43b3809a888f08143e2873b19e615e2208d12914420e8c52343eb85f20e021f1c2f9020d0f5e2a9867f0cb10f2617f8d0e876f1a141d5c6370d350e5e2ea8834872301cc8bd419d8a2a06721b3c05f19560f0a1b2c09118e2354c14a8d6486c73ea41f14361863a40fa1a1c13318190ca6342869e864f3c3c7c9432388fa10a217ac47320810bb60dc8057036d0ba6139908485b317d47cc834485a704540cc42cf80ae02c20bbc12b066e)) (q (ReplayFast.packedGroup 6 0x19cc34b806f0c3e06fc37186650cee1a1405e88df024e04e409f8ccb23ee470c376817d08fa17ec25286a1020a0d6c1c0833513e22edc51d86a5121627da51dc9f919e63bd24f8c9f11476242c4c44ccb9a86487c8118ebb0371237e7e38b911ea241bc8e180cb19951b8e29786730d2e187c3718139027e237c34d85fb0dd9237e6a1869f2046460c0dc41bf8a5e19cc34b861f028206fc371c84523621a6c42c863319e119061db84e9867e239a037c4110a5e19cc34b806f0c8213a433286770d0a39d44fb8a45131a02f4371833d024e242a274c4110a5e19cc34b806f0c2e140432086650d0a39d405e86e3024e47d46a183e90d4a27e451d8a27148627144c78a3f05fe15540ab83370626363c6c4873909d23812371cfc7172201f415782ad17920df416f82668c8301bc29786730d2e185c42286e3027e137446f864123861a6c37684811b3e27d6721842a91bf21140d980a5055e27d42f68d011a551b8e29786730d2e3f1c0db80ab055a0df41b891971a1e2e42037c52f0ce61a5c0a08fc7036e0abc15688df00de0df437186ed2305118625d8504882b105423043c9840a0f22687d20d07811a8e7318ec90d45342e3178e6299e733cc4c74d0183ee0b8611c82df05c21a8a132c2691f06099267fc13f027219cc7358fa90a0a13fc6498a3d1da6037406f81d91edd22d645a89f886c7172c7e58e6b06c533f6132915b04d1332e29786730d2e332c8cb81b699e708144a64cf19a86038c670c0ff1f8d33660eb88591a8611545d24cd583ae06da665c52f09ca3f1c0db845900b6483c75d4cb38d4a270a142d03d050932b68298c8585f23212208c411195341242814c9f867e41125c1c0fd0169006e00d8b82993b006c8da4bff80362ffa372c01b0dc9082e00d820a8b57006c2d5429780360a5a355c01b0d55324e00d913e9923006c772400d80360032644c01b19e1321e00d8ffa990b006c79c46df80361b7a383c01b0e0d31d600d90ae98e3006c8e24c6d803646ca630c01b22e5316e00d918086d3006c1b44c57803645c2628c01b22dd2dfe00d8b7e9857006c8b04c05803644da5fdc01b1bc12f5600d903a9743006c7ea40e38036038a01bc01b006d2afe00d8e54947b15a487d4457a1ba115c0c948d7a3ee450428c477f8d0e1dfa440cfb70a31216690f8d42885b12ac32b8d9b23ed104621684111102291461d888910b122063528411085a314c44088598a461bc43f58240882333542088859119f30ec522485988221fb63528c528823227446b842d1032216450d8a45082219444e18301119e245c05e8d970fd605d4194862105f229041ad91c30aaa0b6407f87ed04de09cc255894b23ee2bcc158817d131a07fc77a4917975a433a467c33b138521662168819113a235c3528a1d10b2271418088cf017a18ec3f5817506520be4521835b2386155416c80ff04de09cc4a68af305620e044c781ff066a4132467c51f110a365c0ba862114860f1c884840509561452442c51f048120763a691d5036d1fae00d8685076e1b7a382c1330672204237dc35b1d0d0b6e145870505b61a72324c5632359177e1ad88e085330a647b982e519d5175630a8bd48ae304c419b8810885b33542168649104602f42b88a2b13f2291451d85d5138a177c4a68a3b104602f452285d50fd61a1437d869d06f6188431783351486442c13991348df728ec41180bd148a17543f582050df5177e48b89f88bab1a1419f8af3138a0dec4a68301157e24440bf869b02ea1884521855520f515c605e8823116a22142ef8a29095e17543f5881d129608144e1833910de442c2b88ca8903b177c514882313860ce451e88cf103a243a51ec5df18a51756257833f13860dec1ad8a3d121e05fc90a874f02ea17542aa8a40947b28f46294af3867e2f2a45ac9f10bbe27da324c42d113a235c45a8a2b148a12bc324898f05fe245c4a6820517422bcc34f4ba18cee1a1451f855322852bce4e2820511121bee1ad86fb157f30ec51ec01b06de0dc48a246fb92221bec0bf848303f2485248bc9171876196c4c788891456233c48886fb0d3e05fc1b8819b13df05245794649948a30ec5228675138a245c4a684af0a521a5c30a8a430aaa09cc3248301068a0b643a786210f523c9c62849178c3a396c61d48b5885a227446b88b50d4a28a44c689c3095e19f419c89170ae71a3c41787fd0ae64062467c2bb015a190245ac8d70cea1a9451484af13860c046298e5b0c2a1874520894b0aaa09cc2ea874f068a19261ad905e8c83006c5f780cb01be1b7a15bc61d015a0ada2eac3010cfa1ea22a5c01b06f60dc48e28380885b233c66a8abf0baa1a144f7889d074e10b45148a41148a12bc2aa86410d16152c3f681ff05f60bfc746898c8c83102c1d38a3c885b22d400d8abf077a175444e83a70c82208c51b840b076e10b432386490c7638d470b8e39243e0032320c3a71742102c6c983c70c8232125d0c6a5148528f686f83c693eb006c1db852b0d2e458c1768ba5236640bc1be49ef93ea27c44f789f713f212bc2ef91088bab22741d38ba1145229045228a3d095e175255fc175119e335405e889d17420e9c5148abf14792e865d083a718ae449445a48d791ae27da1ccc6651f1e0e625f9c6331e4d2f2e17983809787091c1c04bc1a1d61e125d0c6a5147d) (q (ReplayFast.packedGroup 6 0x1744353868d0dea07fc14c852b0d2e186472183a1181a049c7e38b999732153a721c1ff0bca271c8f58a5d1bbe32a4831873913f60d6c7d14299a0ba276c4b08aa51416377c139873f0e721cac3a582988deb1a1433890d721c6186437a8bbd195248325decbbd2376016c7e346f5873e41744dc91008687179421686a7068623e449d89a50dea087c7158991016e025c71b4e39a41a0efa71bc22f1c6b05240014e2b8ce2361630c8e5a8ebb3e4c3788c6c8deb24ec47c85d121ae438c30c8991102e22ec04b822f00050d0e2e8842d0bca1a3435386850ab61d740ff8e2b05fa377c3a0879f068636141db81ff0ab6208c2e8839f07fa0fe41d0858d12261a544738133108e08f412a8eb91496052437a8ba9149e358c7e043438ce239341cf8343079a3a644938923123a14a4718d0110f0138ae4808343073e0e8472689c68ebb174486b90e3073e186440b88bb0eba0bf41178db48ebb2504480875d138d387e1e689a08ebb025c099800289d3147c3ae442d80de17942f18a6b085a29f42f285e313c2208c1db91ed09d226aa54ed1bd02664232216c823085a0cfc0df88e6885b01bc2f285e30d1225ec53589ab13c204c417e86a70626421c54e8739095e3e4c3a58a8f06b640442168a0e916b1a9c45a4e1d819a08dc8a64cd799ae26aa70bca130bba27da705c5dd0bb2252a3f1c6690fc61a6a704d0231749381e800869a9bff0ec47264de1a3b61ccc6edc633085137668b481469bab016402e81bc9b5f156c851838b1f95341e2908d069a2b174430c82290a5a363c8d091a71a2a32f267ec61919f936a61da8e4c9317366c2ec898a9b3726342ee89ae848b08741224d8f8a5e174430c88a3172604e451b4d87898235926c2c33d220535c64c88607081626826b2c21f041e00da6a9c49d0a9d091641185d10b2209146a8c55f0ac21c42680c01f0776340451bc5d1234219c4411858d0cd2198c51b4d2b82722e4268ac113028a01746804d119b4a0ad2680c8230ba216542c78cff8776321a67ec8230ba216541d88bfa99e7147c34b4ccb803e02ca65ec4bb09fd18362618f3483fb07f43064cb798d6486c357451b897a14843ae81150a3532d655f866e982319cc25e866e981f1454349866e8e23050c3884a3b82761aaa51bc6e509c928be2f1806e945b1a9c5504995867a26924c4c6a7124d1c4609d8036884314543888d43084210946b149218272006a3b8c6a50ee1211e2568133108d22d651685e51539227630a84a4835706ac08881ae903b0c040ab87f120ee1d1c093881c912f05fc754488984e61042403d06d05111b0620286c08ebf14843bc850488c309cc60d4411881612c40bf8cbd0a250f5e3538a2e84cb24843f7406f80de10441328a45121e1a9c3288a3108c22edc19e812b1386303c1eb8743100e1a3c19480bc8d9712c45144461948a1044037890f13860cec82f83d78a0228941ad836d13ee1acc3a3874d242a05f40bf86cb1451099644e806f08221aa43528a33122214045138265176e271419b82fd0d06055c3af873f0e721d0c3e487450e961fc4199835b044e0f5c4fc88b506f60df412e82f3129a33cc5f3889708c10f5e2df8a2b09621ad41eb8555147e23845214265a0be22244e284110a02289c037891106b60db44fc88b5242a1d3c3e387490d660cd413288df876e239a45ac17d02fe1b2c515475f931e215c4e24265913a10442f68a3f112e07fc7468325060a050c1bd82df04c917f630a86ee88c3290c3878a3e889312ec6494409819a3ed21f1c52d0ce619bc88784db08b501be03784110a5e19cc1f1845711390f8e037836d082214bc339869707c6187c808866706a617f435043e380de0d1e17990a88247048c0fbc1f7086e10d465a41f79c3e10ec65b4123997238ac21c8e2080df104403781b309ba104403781b30272029489c8409082214bc0dc817d00de06cc0a08f130272029409f81270ce61a5c30a90dd1ec61d7c4f88d6f1e4e062c6d386a30d3e33fc20284490c421b7c438835b06de00dc68384ff03ee324c06282fb024622d451b8cfd068e0cd43a787510e7a1f54782914f1311048e1f18123023e1182412c0d318d91d7e208806f036604e4052850488c32534352894a8813104403781b30272029426e8673014e050409c85050d0e1a7c7878460814b14bc33986970c2a02940dc875f23060ca4204475fa38611243764409a3063aec06e80df075718e435042afa3061a7a0dfc687075506ce29786730d2e06cc0de8459063106ce7e380a588aa350a037c4110a5e19cc34b806f014a187c157813911be06cc0df89f1037106ce25d8687027e050409c852f0ce61a5c04481b3016640bc41291ef019a033c1be8d57026a3c3c735888b0ebe3042157c5050a5e19cc34b84bb1722485c0db89f1037f35bc2fd8f26814b01bc89c8411055e06fc29786730d2e185c03780a5097a102446f8d6f1e4e33fc4ca48df80de1412052c411055e137415780a505e6237a4f8d1831f25237e20881390a5e06e4371d18306f9118627f904717d631dc36f802d0619029620882af00de14bc339869701120294156837d0a0a3c3c67d8c6c855f01bc89c806f082214bc157846109c90abe208852f037a06fc20886730156343a0dfc411028214bc0de8411028214bc3398697055e3f8a037c4110a5e) (ReplayFast.packedGroup 6 0x94518421384460a64037841107ae0294345898b04261e4c2ec8a411436155c2808a250bc60db42df8a29106e38022f1c0a505321a2c111898b0822084c3c985d91c1614bc5208501144a055c33986970aae01bc1eb82fd06721dfc139881d06b60df43b382f92142323c0be887120f6166c6ae44118446084c20880a505320d8c4c5868b0672178c2ec8e0b1482286c2ab80970a02289442b8ea90e7205f470286af0d95178e14c80a50f25084e14c821288230a64052898b0d1601bc11185d10a5a18641da88a31b52165451b84dd022a154433181ff0d4e21bc3528a311a2a47dc3658a24853302944c585dd0bca178c11180a515560a6463385e50bba02942f18aab0d4e2a841eb852f0ce6140434b841106da42a48df8d428823179405285dd13ca2a040ab896906722ad42f18aab0ba2385c139881d06b60df41bd906305f2096c850869f191e198c43885911772454c1fb8d6687af0ed46c74299814a17742f285e31556088c33982990c361a9c0128aa0853317942ee80a5125e27944b482230532296404b89870bca17740528223125e279455a86a715420a6452c8501150225a404b82fd1c2e09cc2088ea9152605f435742998bca17744f286a71542149c2f18aab0ba218641da88a31b5234045c984dd028a04542a8850103fe21bc54084b123ee2a4a111c0a50ba2088c1eb806f13160a6430d82190b2a0e7c3f6836305e6186c3f147ed814a1a2c17e83390fd91c1628f8704902f344415947ed826636d23f1cc63057202ac8ce42239952088a1b1c90d0bb2243a111c0a513160f5c11180a506c60a64052877f00de029434582fd067217443c985d91c1629040988e2b0a5636d41898811073e1cfc39c8a290e561d2c38290d918191c1633187e286c70f5c11180a5053202943bf868b06721e4c2ec890f0e0a2a74514836314491dfe70b85d913e51a2e4e085d913850f5e1eb80a513150f5e2ee85e50bc6088c05283d706720bf45558a6f1c5629641d0910087af17742f280a513c90d8e28f877e8533287c2ec8a208447051c109c0a507ae17646294147814a17742f28a2c814b051c09280a500dd051e052806f028e19cc41185d1053214bc35286a70d1a28c4280869706c6050434582230426162c00d43638d4a0edc3428bb7172e28944e1806f0ab627dc1b1881d06b61d9a345c8230ba2314486b4299828e029403788b5053217440a380a500de276c2ad87ed0d4a2edc520894b1436243c17e8685076e14040d9868b144a27dc4448a288fdb02943f64299996602960528125014a051c14c85e50bc6278429382f315e60cec4d5881712560df41ad850114fa20748548a0e94cf1874377481785fa0cec42b87390e8a140453e8ceb0fe11a2e2938ba4814b06cc0528299028e149c3399123116a1a2a3b3c37b04860df2345c1470ce60a6429380a50d16448c2ad88230ba21a141db850106c6239c11a823d21ae0eec1d98abf1f0a00da345c1470ece22d40a385e5053202943b3855b0ce61744345868d102e299c303893b13060c041398685076e14041b18a791335299e40b867305fa299c49988ef120a09cc34283b70a020d8c48e8a79844e055c19987470e9a1f5c0f44a678ce6299c0958685076e14041b18959044e055c78f4a6794ce19cc04b812b1d5205f43578685076e14041b182271e3e055c501817f14f12e9646b8c1117470d3434f4a6785fa19cc42b8685076e140439c836314961d14611481793d225044bf89bd12020bfc139812b102e0c4a3b3ca670ecd2e5e1db836d205642a40c48cac814b02940d9c685202102962e8814713b60a645338767036604e40524a67904619024edc55b1b511d9e2f285e3155e27844b28a0f0ece335c4d5827310ae205e39f87390faa1d2c0f44299902e049414c424598a2091214cd05d0531261e754817d2055249e19e897e8533205c0a38299116b208c122872f1d8622961d983050e210a662e88817028e156c6d485e5114a1a9c4c38995053207fc86b85050a5e156c33984bb037e355c8018fc1092606dc09089f0914b174440b81470ab636a42f286a712c2276c5298a0b130e249c04b8ea902fa05fc3578a8a902f178c45a44498ce6112237acba3172e30bc1fc8c38885b03fc6d24147885a04940a388a5104619040a385e512aa265c4e6833914e610b42e886f5102e07fc6ef873f0e721cac3a58a690a56303465489fe902f438c30c8a690d0a32a472146f5828e17944aa8997139a0ce4539842d12321a9c53386f503fe377c39f872b0d0a38ac5238097053a09cc80889fe8deb17944cb89551232174486b90e30c32205c45d8a47012e04ac001434384e6329a0a3c42d0686051c283821d0ba2435c87186191d2e2ef4011838d067e16361bd838103e640bc2818ba51f72460a0a3c42d0686087419f85d121c6186486b8e97064a017c0a3434386862ec4352858d068610b42e88a411386252c19c86a714621bd429581ff1bbe1cfc39c872b0e96303465489f6981b09cc5f3829d02fa02440dc458d868610b42e88bb70d0a156c352858c97331bc43f5458d8ce2270c487833905fa04cc8f88db50e820e7c3cf858d1d7240a434a8a291c6228921a1c5e50d0a10b433885d10686303435389a50a5632a434b86191c862e648ca4e438ce2435c9068bbc981b0d0c2f2842d0ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31628180c507d62ec2062c50305562bcc41681550a060aac106842306122ef4062871107162f3c3904423977a023c1c687108613327c28180c5055620b41068bbd0e2215a482b86110c66239a155c1550d1a031428186eb05560c7c192826d04d220b4336830500de050c17882f90e2208e41848e7f0846107425286f48557055410682ab0e420554155826b041a086c062868d0a06387441686cf0e220c2473f8bce8613158c33a839d0612170c9188303026a1842155c0c50556140c106821b011e1c4421181550dd639fc20e82f9094a2faa155c2f905e208ec155820d0436055434680c50a06229441686cf0e2215a41ce859b08ba327c8c5459b8ad20e742e4859b0d2a153c282459b8cea3f24307859b0606462a452c61518011a3610a868c82ab031428181551149106e35489ec82ab141427180710e5e055420d4af389c60c92452c0c50a06079462281090bda0c7c1828325028620b438886670cda07cc27090790c2e2f0c131918b187e0e742fd85ce88bb39fc61743af9cfe416437e40c58a062bcc282852708ba0c7c1928767060a050c83c8711018a0ebc452861e818b2bcc3b383eb018a30b42428c9c985b117418f86670d350316616845d04c60bc4281831f04d22bcc19281430cda1d9c18287110cd6199c1ce80c50d3530b622e831f15e60c143b3837b11be0b7a604cc2d17f91176281845d15e61414030852709c60c843b38c5714f241e41d9861e8ecf3b84069445d95e6141428185271812050c6228c51043a08343b3872120f2316c22e47678a0614142938c09105a0c6c3b34c5b9cfe2faa628c50515e619d41c0837b05aa087441683710be1311610e85ed105a237a388cc570e21302662e84e4980314b4231425184a20e022cccf8f1049036606c8c010b32302261fce7f0b5e184261bc10918b61cca2e4c4a5243e1f8424085c8985f41643084c2d9bda0fd46f8459b8b364162611c05f1bb116f602f83c28b373f142de8fa881b3166c61f40d781ae0362606c6a50d4e2a925fdcfc30d352ee635289c68be32fe45bf861e8baf17c42eb83f117712fae37a806e97b325c435489628e4309ac1bcc2df06f11bd637a872097ab14a42a74bbd80be018419245f1988a305c2f88c4c88bb187c794845c9773392472085f11c192ec67658e7b02860c9253cc4e3075e29e25d7c1e71dbe337a2b3c6190ddd159633585650ace1c463888320974b47cc34f4ba38a3e235a5cbc3a51af236525c9c32907552ad613989568917122c5304aab891a0e847d54aa78b12229418f441b91be17b2108cabb0d522a9a09ec3bb027e31aa02cc84f076a04f200dc5cd109e0ed42968619231e341402c801b042202bc06780ff086212a2168c033032d0ade63182b705a23df20c7cfc1204e106c0c78036953b194c26b45a78c3619c4853432b8b4e0cac2774a938aaa339a540c3b518d529e611f832094df186c8ae4a3b827e04e464348bf917e316c0a84a2d824a086430d8a2c946f3a946ab48f597660fc4616412d825a04c447a4a2d85660ae472991f8943f057c73b8160943720544278d510b9927ce04b826f0539262e33e898a93bf27045f5423f8cda08fa412c36d1049115e2988456893703e424d49099212454a3b2c6610ec9014e2368052931303dc4c449d18e2e2fea40ec6671039215e19b885682db075c0b649c18d0e411a38bc55f1bfd12fe1a58c36890f12fc38b42c98592182a062c4870189262e19c8f1e81eb03d489e40c1838e0302029c1c700a50b361ff8ce481b7185c06d4007859a001a4c4c1c7175d261e8298c7492fb17ac4ed494b9c4638a41f68e2c921b0cfc2f5855b043a43d4397805f1f0123f62f590d6916b38f472383f1189521be28d842b01be053c357481d8cda2e8c8fb43c580be0f12403c0df196d1dfe342877e8c6f18dc64e47ed96fe153a3f1c3df19791e4e256830121c91dfe3558cb4879f1c446028324847f0c14388823f18ad0dd60ab83cf0fe10dce1ba837317a91d9e34286cf067e19d474683210cde086c51d46cf867e19b426084bf0d9d1b2e10c868d85e609b2345c52b1f8e04540dc467b86022f62315c115029518364f08a6b23da29f22f1d1f50005177635289888bb346fc1be458d8d4e2692230c4810d3510467c98ff11e4d0f5e33d867d13a10ee617e89bc86c719f433c89de86870c0483d42998cfa25f209ec6691a56321a09bc13d0436083409b42458c1a130c4068fba827b0c7c192813d18ad04de09b8c570641084e07c862a828f017401b40a58d4e23f2039c5d1014a084c05e8073014a051c10980bd043a208c2e88299077209143c985d91d860cfc397866b060a0c1c8ba8137027a43d41c686a70b1a28c2122c21d1046091214cc147014a02f410986750ba20d8c1eb85d91c16290414c8a1b012e1a34761833f0cda199c3358303100e43d41a1877e85330a6405e43d7814a1e4c0a3c0a5017a084c2e8814700e70cfc0394147814a084c05e821d104617441eb83b9028e091410e8ec3067e1cbc3358305060e45d409e90f518b616321dcc8230ba218645c983b918c10f5e2f285dd014a25a44978213017a2ad414c8a59012e1744761833f0cd60c0c18290f51c2e0a24346834391760d0a14cc21d19fa0c1c761422386021182109c0a504460a6403782130c3619cc3c985d90d4e) (ReplayFast.packedGroup 6 0x14cc343864920220c32299c5330c2628de3388696826b284c09a8521050a1de209aca1302120ecc1dd84bb0aba37f4338868720a22ffc09a4423818a284c28081091d2e42fc2ae86712092108c18686489427140c50986131151284e5098a1b88460db4309855d208a2e241be4a13821219c430990d2934b1ff439d85dd132b1a9c3528d3d10ae2692164c6a70d4a265213ec2810591036e06d805b04f904d6338866d0cce15743098c4f1bc210a4070813491db120403b44238c2604242ae90bf1d2e23b431a8423050630da4f2c93b11de3dc44a049c19fd20d24180897e929727ec5058a031426393c4fb42cf84760b3c066828a86a7410c1bb8352805300a43268916921b1744446807291eb292404b895691db476c37e828301c20602472d01b1f5e2faa463c9c10de9112622482889183037c215487989021a82420c7fd21f10e6e3528a5281730e6c05c482d8d4e23b2319c6350c66038a122c687048a35ba16dd06d05b520ae46088c6900f0d247ed87e784de1f8e20287328efb2a8c3548ab88ecf1aa454f475b8d4a2732397c68f0d4a1ff44ff8bad13f519fe39789d50cfe279a397c6810d062a0a00dca8100351c6e293918e8e27256c04b8a4c8e231aa4551470786e2065a379c75b14a91b962e886eb00e50eae06e80df06e20eaa367c6e920a91aae7c98cd922b919564f0815714f919262618d5689d338a471188f512950946128921909d1190604b8cf48c1f183c304863520a9022e472882910f2210444a808b117118de6f0838d0e651806729811e8b33376c30742459ac209122b4c4bb0fcd15962638a368a93255c5248097123513fe85590b2816f37045c18713016a02dc13380cd004208e2262c4111a85116e7c9850288930a0c74e86548847008c01086350c660a0c214860e883f066c0eb869e8737036c02b827c82b32eec6818bdf02ca351a057cd0500ae0564057845b019e0e6a004c03f001110763438502882b0434689418fa0e2063a1efc40700dd0f760a783cfa43e470a05dc6150d0a18bc05d8e7f0c910e763009007083e3d0a1c8c68506310de633c867d0d4a27921a1c6151cb50cfe81286ec864b290c50e840b14550c8612d882a863f3cd407143198ac640e42a485c6860f0fc46c442ab9b02362c1f88bcc84d321c435742519cc2201c5da423f852625ba106ca75156a28020a9c56902a6083211dcd410565087672882aa842b05fc1a1420d883a3e420a1ceb914e104ee3548a8c818b0cfc062413785620ae430b8f7c818b03141288381018a3e9c19240c58276050c19f837b0cea457466c813b067e050c1c0837b05aa0314422813707d6083401984c501c63b0c0ad83dd21dd083609d833f02860e041bd82d5018a1404422813707d600cc26280e302b60f746a184ff16fe324433183bd17c1050e106813b067e08540a1420d82760cfc10683210282141a106c5070cce1d9c09d833f018a14bc0a08c5f072206dc4388cbc828745b4283413b8286085419f83810ece0834062833f02760fac178814306f60874129823b03e62dfc0ec8b94847701bc280823b17aa0ef211dc6f509f22e52106c13b018a0cfc3b3814320be083418d825307d6087411d8bd5093a31b211dc67503e611244ef8c7683e712942408f2682870cfc1c082f3067e04ec82f820d05e20c9418f866b0cce19d40f98c23028624342c9869517f6153a0a1c82d0c82050a10dc9670bc225c20a1c33f0285083628080c483e70fac18f86670b31050e2f682688277141c0a181f3018a12ec19f8675105a29e427b83190276083410d86e506363ea210dc33f063e286c18285ed0e420bc4134420d87be0c1a0a1c1f3067e03144168a79063204ec0a1821b043a083460285ed0e420bc417c8beb245a056c6488cbd0cc62f8210dc33f105a29e406284bb063e286c3358305047e01bc2f6839d0e42105437a414383e60cfc4168a79063204ec0a180c5097619d4649882d084507ce2838379105a0be40f980c5067e0f3c106821b04761c421e7c0c503e60de417c882d067e0c9418f814318ae08ee1ee8c9c83e7141c11d837905e2128419f81f304d208741e7832100de176437a43cf867e0de4178823b03e609a4106882d04361c4401980c50cce1bca134c31f04d20c1411c41f3818a12ec41682530bda07cc192831f154e050c333866b09c2042462b8be10d1a1df465e423b905a0cfc062823b07be141c183c5650e360c1c18283ce847708ec2834449877a2faa11dc82d06f20cfc06285650e360c1c18283cf0046112411d82530e0d112641680c5067e159438d8307060a0f3c011837905f2128419284e311fa01bc37a82470c6e1aaa1bcc507067e03141bc83250e5e08343678325043620b422446f386f63bfc65e44498642108e1bd8c57060e3bfc2114379867e1124182831b04c60de4224833f028620b462b8667018a0f7c1bf8f0f1979112609d8143105a0cfc062831f1d86112410686cf8bda1c82355c6890d56173a1c8cbbd07211a366578033085d176627191c088233c9c24084108b9340947cf86fc8b871bcc69c8d2c8b37158c38d448f88b6409437a445d80660f0a211c6670fc50c266e38c3502d235fa062c0c50cea0cfc28288450a560e04281814118be06f45de915d14f240ba155ca45143a123c51940c5867e03120aacc6d0bb1)) (q (ReplayFast.packedGroup 6 0x6487c87fd0e761e641ee88f70d4a200c4d543dd818a43e43fe873b0f321a941178803132e134c4c840b7816e044606280c8816f108c1ee80190bda01bc05b85011976149c6de854f0222487c1f4816109d235dc0b18d248b1b279418b820513750f7687c83dd0846149c2a780190bda02dc3fe873b018a120490f84a50d4a222c08189e50c02099a211c0c5003217b405b90f90ffa1e6444286a5045e108c2c6488b85f20bc447580e287bb0f741bb86a087bb00642f68f270a06149c35086730d2e0f7430f4611888e1a944c1899b0d6625fa1eec36d06e20dbc293869b0a9e198c1ee8611019e040c1338e53047200d44454611992218447298b9f1d390f7629386e907ba32da2eac56f079908466068210805b008401645638ac6175246bc67320a10f8e60883e286eb1a0c1ba47798a421de23bfc6730efd0bae0628f6281ef03dc17542218d0e341a016c02d04410b461688d62855b2fbc156915c903f06f408a91828e4718e434f84850cca4592374cdad0d351aae14088bc8cd305fc4c145f9895a43922d3c6a513550c7e422852b08420c7a0c2c18515b610a2128c527097a098c128811e8a6719cc30b802489a70e9c269891689a321ac86243cd874601ba167c2e306f90a5e7358db684471a9411740ed81da2eaa100c1651a99063602b82ce827b19a451d8b90826b14bc09f81bc825f332c5f741298a56322a08fc26318d50066062801901930cec3528926803304bc06480190a6634f2064c0191a7a1a94097890d018a047c00c8135027a14048db897f0ca226f487c890b0ffa049c0648128827b047c09a812f018a40ac0c6820114a904be00c8d3d023e19c429590b90032088c08f8135018a2434338813d0d4a46dc4bf8651137a242c87c81270ffa04bc094413d827a2952111c11f026a0064062890d0b4e032487c81270ffa1cec3cc86a5100625fa09ac019149e34f200cc0190c36047c5e981348033006408f8297079a04d4297905d0cfa0314486867121c21a943538c0d14a6282c5458961081609cc34b84d10d5623f45508557044617e440f8ca28d5739842c28e1089a31ba414343cd823e0a5c00c83cb848a141209ac90d018a00648708135026229a214bc613023e19c48538bd31435006608f867114de1a9400c4201827e211482290a904ba124c14b413da05641141b690a9031a097485b87230b2104be422852b1f26153c20881bf0d560dbc6784019827a047c527890d0cfa1a3c3fd87a30e8a1ff43d587990e9a1cec06288d705fa47ec1e6850100323bf4094c7ab0e9a14ac0db817d14aa04a45f38a0713f6204c5014129929e2574409895880330bf439d856f12da237454b8a85109204a409781570962377c52084ef0fde08041e983cb00310f362958a131092049c0db817d132a2f9c52a8a07079a27ec4ff84d11cb1295629581b706da42a40c48cad10f2350a4cac13114e5235e3d587990a5635c430389950a02112c4cd85eb11fa1a140ab8ba51cc2363209ec11f149e243433e868f0ffa14ac06291c30b7e032409386a50e9a1cec42488d68193470c7e380c9027a408a064d1c31f8e03244e0cd6f0a05235e49d860713060c04139834513820d6c0be887911ad26564d08991132e26543034a4f823e292e338861322b9291e0df86de879b281c1e689fe942725b44a78955132a25724e9ce1f132d265686086591d71252e3528990925f1a944cb492382663644640868e90df12bc099912b23e11b3608082b885171b3439f4263846221ba08fc28b0a0e0a2c08f861b192e1c3417981250b76394c1318335018a24343388cf30d4a08bc328868f0ffa1cec3cc858d100721241898c7d139916364cb8eb913410a2e08f861b192e1c3417981250b76394c13180c5121a14cc35289230b1a0cd487c82f3215216ec338861b0dd2200c3bb87fd0e9a09bc17981250ede0a2c2b090b520a20e7c4a5837d06b63dca491c11f0c3619c486981088a67186c33880248847248c1178e37026a240404b8940826b0bf419c88e70625047e08f80c5121a04d4195c6a50b1a34f419c90f90ffa177439d833923e229a209ac6a5023e04d4062890d0ce2108c4978923065614ca491ca47138e248c489492f938628844878923867247c4473cebf21f114ce29989e9139a24044a089d70742102c1e690c71b6514ce19c90f90ffa1cec11788488847265c47c8991131a0e84195899113422f04509432b903a1c143248502823f047c062890d06560b2487c432b823e177408f87fd0e7603144ca411f8d4a04d4062890d023e108c195411f8a021a9409a80c5121a17ac34288fd03660edc3518daf1176034c4738335048643e408f87fd0e762792195c5010ca21f3c1958a5d1496293c4c88a59138e12c419c85571c0a14ca3e7c9011246247449788f912660bf4258855706724392299c7fb21f10cae28086510a6643e452a89d30f4a1f3c19e89af1342266c4c6897f0aae12c41e9832a93a729542808651067a112a299c5010ca21ff43d58533089629e44eb89d3081612c472c908f02fe26f253cc73b10ad112e3d589af1342266c4bf8d710aae12c4847844b130514ce29987fc94ab181c19c91b6942724ec6b88db28a671cec3038857236d108e1d584bd0b7e47dc0cb86ed0066358c8e14135818a19c42ae81091426108c09a90bf1d2e) (ReplayFast.packedGroup 6 0x17e65388133126117760be86fa821b000c08682951a39174e11886e68b4f17845cb4573825623c22a6c17f1d0d106613780911e9907f6067841911da07f2243c231090d135e4b181df11e101de30a80cf0832127403b448b936e174c4d844639cfe1534231421d843a2aa42458a4489ab17b437a4135815604d2017c01d005e0f0c8d544b5811a20d220bc73b0e9a105a247c0c50383080c0e044598ade01ba223c0ad0c2a325c2989194838303240e043df8cca1082110c687097633ea0e0c0a5038214c41ef867321ba08821e8c5ed091d08861ef81c1014a17f422582211f261412110c0a507be19cc0e084570bfa14c42b7836f06e214140bd806f044206fc4128ba121f2029c3fe83d10fae049c09c89f11ade3c9c2028621229e181c25a84470cfa24fa110c4bb17a60dc41b782210bda116426a918302720f4222cc53103722e8422c845500fa231a26ac53108b23c82259c5310c3a307c8088e67015a40b40dc81150966401c8c144b58c0e111c485894487bf0f7c28344b3983e1a7a1efc1c1014a0f7c225c8451a861bc43f5849d02a90f7e2988f110cb621146a186f1093a1b7a1ebc531015a18748ca8c9684cb452c1b441c1814a43e43fe87fb0e761d343a283d7088e1a940e08397129e271c179884902620f7a0e0c6510d4e1a9487c87fd088e1fec3a2874d0e761f140528bad03820bcc1ef8a691a7a14bc5e982fd0c2e2a942aa82651b250f7e295837d21520d6c1dc841713fe26f428087f114050706052856f12aa25044b08bd30a02187c1ef81c0884718cc8ac44179e0a196474341c185fa25640e085df0fe10f5e87c87fd0f8a02942b786a521c226445d6899717a60f5c30b8607193201ba1ebcbd312fe26443fe87c50ade187c1eb8bd30ade187c280899b13221fec3a287fd0f8a260c03786b3080e0d6c47089ae87af0db447083df135d05ee787817b036d04be094812f1d75029606280c901490e4665285a11985029605282038ade28ba08fc62f072102960628079014a19cc29690dd0406047c1eb86a50d4e34f4827896087af080c87042078d823f72101c0a50406299c03c420384061a9421188408407029408f85ef0ade140403786a512fe080c0d985bf2056266c1d585ed135e40cc0cc83d30066055c1f38d88840701e408f80a50a021a944bf89770aaa10cc426893b1336212c4c190f9170a09cc18087fd040e080c3f787d7096612d425885f522323f72052c0a50bba4384052c0a500f20f5c2d380a50b7e13521ebc2bb2021029605285dd21c2029620b80a507ae19f449186a50bf10f5e491875a814b105c03c80a507ae19f417e85290c3a41f486e856f0d4a15cc3ae83b70895105e05280790c3a047c2aa841720fa135c497867d0d4a260c3c9899a882f1a944bf40a5823e105c30880a50caa1a9c49189528cab444c35389b8814b029417e91131059184687084178b4e01e429480d3023e15542f790f909aa1ff43eb86f10fd60eac4408405082e17cc636883689af1d746d384d4823f01e408f861d0dde047c26b86110d4a29cc49189328c2318342ee8079107616343528651077215cc49185f993fe08bc48545739232241448e85730bf102a630e852910761a5c330865d0151135e26b86068c1b0db435544d7a1c2135c03c458d97e61d7208fc58d0c22183408f86a512d918462c686070c1b19cc03c852d1e2116362c6860d0bbb17744918a688c1b163487046018a523c4432d90108b1b16342d3c11f0d4a255449188ee8b1b01e430384d7873a135635284d3a1f2265c4d087fd095e1e6411784d481530a047f58adb01520da2225c149045e17b458140798ade031403c418586060a0480581851d5a0e6e0198198872f1a9c1cd4079945e112c03c839709a600a40ff8bb905fa1a944348a5c872f05d42258079072e134e19c8bb8872f00a40ff8bb905fa0e5c3528a588897252c03cca2f019201e21eec05d1ed205121dcc2ff0771070608f896880f301bc01481ff074601e40e043d78d4a24020c6c18d235d0f361d384d6823f111c4204029803200a43b88019145e1a9c0628029023e0cf44d290f8823f00a406290908053031400c8029023e140451786a5003201cc2e889ab1256278432a812b1316089c38780bc823f047c00c83cd0b4e1a9430643cd80520064517411f803200a403980bd016f18bc7934029803200a428080c5016e1a944bd83d72322047a05bc019016e00a435280c507ba0bcc299844b06f2194434787fd0f8a1cec2698d93079a271c42b891289a724cc42b89e8889703141bc865112fe1a3c3fd85010e8a0df44cd835b06da1acc4c143dd86f219441ee90cf08470de439d844713c90f761bc865112761a3c3fe87fb0a021d1419481b306b61842014c0c501921a940628019045e00a421183dd05e619441be836d12161cba1eec019018a00a405b80c503660f72211ca6b124624aa1eec22f0ca246442c640299356265c47c8029132102de06280c9016d0de619d8926816f031400c80b706c61a3c3fe873b0d4a047e49589ab10ae278205bc019016e0f7429980c50d4a0de434787fd023e14041bc868f0ffa1eac39d84230b7e1f3c09588570626271c4eb89e90cae432a211c5010d1e1ff439d82510f9e04ac42b890b1379047e28087c5135e181c85e844b073e16fc08f43dd818a))) (q (q (ReplayFast.packedGroup 6 0x55c6a183a30c5235fa053c12b10ae077c0d840718efa01c449880c51362029c556915703262adc1038a711c320e9451f420783262adc06280a7155a25ac4f389b10a4e28fc2808a8305162a5410385bf14290a2e34184b1054213320d5c3a3147d064e06280a7155a455c4b589e713620bf403881ab14b602cc0c98a950a020a2a0c9c07112d624c406289b113ce06ac52d80970326225c50a41ab8326285406280a7155a455c4f389b105fa01c4498829f06162a540bf8315035612c44634315825624c2185c0c5136201c44b589e7203a0a2a0d5c3150e721d0475a86ff0a2606bc0d584050122229214fc0c5014e2ab48ab89e713620bf40388a710bf20c543a0879f073a3ae454a41938326180452d4193818a26c40388931025601c44b58931018a26c44f382fd014e2ab48ab8097062a1cfc3a0872b0dfe223c0d7826f02fa050e1b68356816710cc53885f9101e0c546bd87410af61e7c54e40a7814e02cc5418671018a26c44f386970a4e064a053c0a7152a02cc54189e7018a26c417e896b00e224c43098619156e296c1d58889142a4114815836d03320df4018830b06a502ce0538a95018a26c4038893113ce04ac42b87410f3e14040a140a7818a26c4038893112d6279c053829f21324074059429f93ce25ac03880c51362029c145ca831262215c3a0879f0c8629c425e839d23ee02ce52d817d1eb5029e06289b100e224c44b589e7156e16fc50a8273014e02cc541828b0036146c19b8857080a1cfc39c87d50e8a17dc359862106b61a82145c5bf142a2adc4b5827301662a0c4f380c51362064e8938a708167279c06289b105fa01c4498909902fa0d243a7873d10ad029e338896b00e224c452d809713ce03144d882fd103a1c143248a83066e3aa46e6817d0d5e29c2038c3450efa14ac4b588db061e02cc7158aad10261cfc39c872b0e96064c03886151f8e06dc74f8091014e05f4447828b04de3354319903883271df44b58ab703260a7c50a48139c562ab44f38337221502ce409886715060c3c556915713ce0bf43be896b066e055c88587390e8a1fc41ad80b306f60df4438824f04ba02f46ad486790262ab418791570efa219c4378a71110a447c4f348858e7e1d043e4879f202e15ea437c5010ef9219e280880e9027296c4f382fd0efa25ac5258ab710ce29c419b886f0e9e1eb414f8a15110a049c18987390e8a204c463c5011505204e4f3833705fa1fc41ad80b302fa064440948858a5614040db90ad150605f4409c813152921be4f383370ce20bf429588db0e7a1d246ef884903fe049c7e38501036e01f454188710fe22e541ad915d06fa40bc12e801f00b604f42c8486794b6279c433873d223d219e267877d14962adc4b5874f0f5a0a7c50a90490b7e40ac5318fcd1529081e4b5827313620bf425e855522ae3b443a787d9040e19ea3f1c1ff05e63d5a1ebc26f0fc6144a1a2c0c513610a7e17f827317ce0d140be835b0165082e64b8cab041501c603885fd07ae01c44d88e2b155a455c093829f142a120c39f87c90bfa29c451f83a5054215f214fc071136238ac55691570bfa29c458b89e7152a0bf4433428b93620dec19a837d05ca14ac0de902d012225ac14585fd1c5629c45569157053e1ca439e8c15062d0a2e4b58ab7032628541398ff317cd064e6e28193155902ce1be837b0a5606dc09381b901fa0244176833505ca212c4b580b31c562ab4102828b062d212e179837c90830cdc4e7462b91ee123c3fc42e38a52197c32d85170d361a7c0eb82e316fe470a1c3c38708720bd4896809a8a1b138c85b44dba04618ac0de448b891626b21e1c4db07851056258850c821b043420a41f5804207d2313c627081d07064f681c113c120ee6438e4c87b33dfc1ec8e250b4237aa41ac52b06fa40c40dc482f8d4a060a22cc459105b0cf419b89c488b303145db427d8d52060e0c1827d1059060e0c1890f148a1164039806f0c2619c4353915d1461116603786710306243c5228dbf003211642dcc36d20c5116652289c30cfa01bc3388183121e36fc00c81ff018a20bc4c64183905a060c13e8a4511ce09f452281a108b200a40ff812b062d060e5228c53148a01bc0398613004e29140d08459005207fc13e8a2102661a9c18b8a310e821e7c60c88030b72174403989c300de157430986eb16260e7c7dc81828b73291413e892288b320ec41a8a451076288422c8a390ba224342dc8072907711642b38a38906f186451b482f905e27da2dcc6eb138607fc1cf85b8906b09f45228923144109f652283391385060e4378a2881b7186c2ae8b870502042413e818301b520b6062898c900728943528a268feb04ac0ef91b88fc309cc8c98f048b730bf42dc47d78b2e2eba3e7c1bd03720454902463d83de03141124577866a0bcc516443d8aaa396422f87ad0f5e1f1c3c385770c7a10f23ccc2050f311f161028f8a8f3303144c0411b887639e408d47938b5e41623adc469086a1fd222ec01f08b91cbe6868be902ca353a2e9c5d307cd1c3e2e680188447088c3fc45cf8fc2173a37dc031003e0892373cded08ee37ca0d3c1a71b32069c64a8cf68d83186c08491ae8caf19c4537453584de4212286c5350a19195612c8592872b48041f383950a29184651f8a8314e243a452d413d99fe04f20d8cea70361) (ReplayFast.packedGroup 6 0x4046f38dab05860af46fb8de5136618142198e8f01d628d42918dd31a3204640f7814682d736ac076c0ed02de3462087c1a51b3903b603a80cb021d002e18a8df108da032c005878d0ef61b240768de701fa04046508dab086e28d468c810f88ce13e40b540ed862a37c459882c105860af46f48df71bca03b4650843701d6374c0f7816d1bd60184087829f1b5505b62768b7d0a12142c0d0816d1b39043e06780c7071600dc1f28e850b6e45a2076c0fb17fa36ac0b784671e1e346204ec04d1bd5002e02283151be2039424a8437086a32846f580fd1bce0b0c0054001862a37c46f9846d008a000465080fb01fa2ff46f3809d09362f440338df71bea37bc024875b1bd502765fe8065062a37c423680e50f16267c23388af1b39019e02283151be2039424a84331ce6011418a8df11662126c5e88df71bea16bc6cf86492401000618a8df11be611b402280e5019e02040008d5f00ce07443df86dd0f161eec24a8433087610dc6f58def1ce6142429c84e71fa500060008daa80172f446fb80491be9000604083151be237cc2368045019a0274273810f0ec20304032800100162ff40808de71cfe37bc21b80ed081e0a3414a82910bde374c7f38de4821f011418a8df101ca033c3c5849508763f4c6f5409d9be6071c04083151be211b402280e5013a1efc890878b0a121254219843703ed027602284f910f5011618a8df1019e2cc4022809d1bea0ffc1fc8bfd1bd6040407d838b1fa6379c6508dab07ca139c27c84f31be6192c2a381c71abe019c14582c105860af46f48df71bca3ebc1a5810e85170c546f8846d0102039435b9121086610dc28481f79ce637ba087c2bd1bca18bc3b2409d808a0c546f880cf013a01243c985af09ce0a2c8128df3020203ec0fb8de7194236ac08786c70f6a014a04ec045019e37dc04e8deb1ce216cc34d409d9be60c546f8846f01ca0fec5fe810101f6379c6508dab0c8a10ec08785470931011618a8df1181237b408080fb00d60fb41f98de7194236ac6f58df50102027436380451bee0b0c0608df2808b37cc6d581c7008909ee1c689b308560f046f285ef0b1209ec6e9409d80aa043c21984371bde0e3404e83bf09c63462087c0eb04b2374a022c3151be211ac0358345008a37ba04ec2a1021e16246e9404580aa03ec65080811b5604046f380e504b2374c022829506a61b1c04e8b7b1e8210cc68c81a10bb10d4e1c6831501ca2cc407a87bf1bd20af46f289b30c0a1ab422684bf0b5a16a42f583e31ef10d1602a80fb194202046d581011bce0c546f8846b00d6039406780cd166210dc1c482591ba6011407582950d8e20243b080f5057a103c6f48de50bde18e425f86990bd6406c1c783c2862b040c185c0cb040d0bbe5fe8dab08ce05bc68c816b09ce13e41ec8dec857705ac68c42a187821504219829f946a3462145cbfd1be230241fd8e711bd5081e6d58bfd08ce05bc7698d1883bf2c0c34b41b1840a15e44358f0283571c5c6b289d082a300cc90c8c6b085102ce71585670a0d01c68de87391d6a1d2c7ed87e71fd100963be81ab0166009450a80710a520aec0a88e2b14ce437439f8aad015219843ea9115156d06ae0598025142a01c452d86ab156e1df40a887391d6a16fc8248a951506102c258908e82a3054449880c51362215c4f34151816601c40a882ef06f905460598025142a01c40a880df03120d541ab866705023dba0a8c1510166279c06289b105fa009450a807111b632240678423156e1a7c333865b0cee474434386b11fc22a54541826f0962306c84785550f5a2ab43cd8c670c2105460598025142a01c446d840510fa216c55b8a950816296c0a8819390f23222059c02506da2852012c1b1156e03144d88193126201c4059861b0ce21df47158cf3004a296c54a8a71081605fc0d58fdb1d6e3a1a0d8c0c5136201c4059861b0ce2064c498877d1c5633cc2998a5b152a29c42fc817f03563a1c3a787530f361bfc3d89199035e10e47ed41ab818a26c44f3835b1f2606aa0c9cab900e202cc30d867122ba1c42059c193018a26c40598a9514e215c44f3419380e2064c299877c816701c40c98617016622a453840b3868a0c3c26780710326185c55689e711b602cc2928c1f1f1e152c19a8c1510921d043cf8447101e1362059c4cf13ce02cc0d5d127150502ce556830f0326279c180834100e21a1c1d484c31e4e296c05987e304fe180c3568c0f0a3a04841864193955a0d0455b819314e206ac20280c51362077c10386770cfe0a2c26181b085172ab455b819314e203144d881ab080a0d040ef82070cfe19dc0388a950816296c30e828b08220542145ca9513620d0449885f9083e05fc3be89ef1cb5077e25781df1529081e2aa89e723921ce488f41df895612b4541868703633f046b786930d3e14741b887e883572ae40c98a71155a1df455b81ab152a06c428f8ab70e9e1f648a78621018a26c437485dd0d4106ae55b84af0356296c0d887ad0a2605fc225893083631f1c6058a3e835712bc1d3843d02fa05fc498852b037206dc04881270882431c1e64193955a2adc2aa89e7060201c455c80c51362299c52d8193152a1df42808a830cfe3804258863b03562a4a0c9c3410dda1df425e807114ce296c0628aad13ce14048fb8a832066094451f80bd0bda)) (q (ReplayFast.packedGroup 6 0x19a2025c6130d2d011e01c852717a614044cd84b10086264452582090c0e01cc1bc90f90ffa1eac72c817d191e06e4022c0ff1a85010e2b38039891e26aa00ac91f07a62442009c03500460892008c9a90915003e22a81e1204500060008daa80171404401400982261432000c00100122ff40058d5f02c61fdc68c400b90e200245fe800100163ddc68c800100c636740d18ecb00fa03146e98ca1036a003c6fa825f1bce2e9c77f8de8801f374c6f5857502be012c27384f91bda1b9c1c283ef1efe04b45bc400b80122ff400087f6801301d40b784671a32044c7d0800b00ea37cc0b78d1908ce044c0778ded002236740098009001e133c27186af1bd622ac0208385018a05141188057194206941c38047087637bc21983231be1003e0628148801303140ec81a101ba03446f981c7022603bc286815f00ea22ac6f58de91b3a1b9c6f6811300ca2cc427384f509f6003c6508057001221448368496802701d43738ded02de3464233811301de057427380c50a1a37ac45580411e6e3dfa008c07510e2119a005c00b194201d40b78d1908ce044c07782071e1e21c48fa8fa101a203746ce84e71bda1b9c0d280111156017c27180c5029500466ce8de91be6003c6f5805f09c6052c18d830318ae374c1c1838d01320f546f78de50ed6142c3b7877b0bde104a007c38507aa1dcc36280e6801719ac33380751be6071c0b78d1908ce044c077806500022cc402b820703b207546ce91f51f42002c0588e911bb2205427188ab00dd002e3738ded09ce020c6f480dd00ae02240d0800903f600dc1c1800b07aa3bbc36b82c11bce0a8c8248282801730244558453243d00266f680831bca0b1c5ee910d0db600540098eef0e4a09e41ea828d18123d4445540018002328407d830a800337cc6d583151be2151c236804501ca002c24a87910e1226240078d191b56000406581a1034a0022005c3151be210ec0058dea801f0c546f88df31b56151c236804501ca010c0d480111bd6002c897809a8017000418a8df1019e10cc21b81811bdd0006284800f001636740008ca1034a36aa000c0010cda142400585170a461a54357851d1b3a003c0d080c71b56068c68c811700ae2efc0a6831b0606315c18284270319002e065800b194203ec103400b8002003c0d081210196065c1a88de5010a0d346f482c71be6074c01c8bfd1b5606a40058d1880730c546f88df308da011401d80f2801f003c6d54011887644bc5be400f9be60c546f889891be6071c18a8df10a8e11b438187b50a79002e028883c80130b4c6ce4001862a37c46f980010a8e36aa000cdf3000237b40048ca11b56002c040806b062a37c4236804501ca033c0e3800f01ee030436a878b00223bc424a8bfd086610dc21d81011bde37ac6f380550c9609ec6fa400f80160c546f8846d008a00445fe81011bce0b0415e8de91bca00e43c7878d1dde1dec364800f1bde0e2421b91e105ea10342758d9d0a12357c1a7819e801f0c546f880e5019a181402980eb1ba607bc7f3800f051a0d3c087809e80a710cc21d89b3071a37aa01cc045062a37c40728b31092a2f4421984371bea02746f7401180ea0c2a005c06b062a37c4236804501ca37dc0058de7020236ac5fe80111bde0e2421b849500721e3c3c680670ef6189a008cdf70016379c0808bfd1b5601ac02283151be2032c00880ed0fe61e2c3da805308ce05bc27382ba81db002c6f38dab038e04045fe83151be211b402280e5019e189408d8deb00ce1e3c3db84950a7a10cc284818080cf01140658eef08f21d5c2738d5f02de0aea008cbfd1b56071c04083151be211b402280e50196030436b878b1dde12540b784331a320bbc02f84e32041002e040806b062a37c402282c30c8a03dc6d54009800237b40358df3008a0c546f880fd1bce36ac0058def010e00246fb82c30c8a03da004cdef01f62ff418a8df11be6011400880091bd50046236804122a900266f78dab038e03f46f380fb17fa0c546f88045019e03340048de5057a1ae42cb86390e6601ba004c05b1bde36ac07e8de701f62ff418a8df1002200241528f5f0c7900265fe80091ba500461c4808700d60c546f8846d008a033c06580cd16621af43b480f51e4a0f546f4859709ce13ac31c8d5f0d32180c8bc400b9b56071c07e8de700d60c546f8846d008a039400586bd0d8a3bdc3b48795094e019c24a849b1bca0e0c21989b31bed002e6d581c701fa379c03583151be211b402280e51662002c24a8bd1093610cc6fa8df7013a379415e84a700223bbc033409d93661ab42d68db6802303f46f3806b01ca033c00883850daa37ac778805b04f5019e02283151be203f46f3849b1bee11b40728495086636ac0e380fb17fa033c06583d50fb6139c27585971abe1ab46f281cb0f7214f4284842900660572005cdab01f601ac18a8df108da0114072878f0f163bbc00580c1133e00442338d9d07aa139c819400b81fa379c0678b3105820b0c15e8de91bee3794302800b08561a646db400b81f62ff418a809d1be1000618a8df11be611b4000800b1bde0e4c0768ca101f603f45fe8de705860af40338df71bca1e3c4d98ef7013b113c04e40ed9be600040058def062a37c423681190da21e540338de7020236ac0768bfc823337cc000800b1bde0e4c063816b17fa) (ReplayFast.packedGroup 6 0x1c0c39b87b50a7614f432780c305cd057e28f815f0a2a20646a1810f0316064c1b785bf02ba33c475980c516fe1c14406816d0d2219cc105416da2be27d20b5ce6b0855057e25e84c30a05057628f83df08c1052e28f82e321b9051e28f85bf021e046428a842b0066065c06591c30fd6055208cc66509961c1c34f410f8a3e47dc28c86e90cbe132472e848522ce10aa04dc80d0a3e21541428d43089626040a389990ce612f428086ed013610844c784a5133a2ed46b086290856055c0668103027e00d47358db7021e1dfc34c802502320aaa0a3c51f050a26144c083010896350c30381470ea2052c01284110aae1a043e0899c82970edc1948ba306b6473a0a3c4cf0896264c3c3898f0742441c20289c0825b123420383a3024331bc221411b890626fa08ccc65136d043e19487230d41040619b89dc81fb268c492885713b10296052894281ef025c05340f5825624a2079c815003103b625e851718d63a6c66340db85a23eda06bc16f040103261fb83fd1c5d03062af859280e305fc03840b186d60df2052c79913c5027e330835880f3031442a833500f2237c012409d818a439a03cc0790b2e17b42bb80790bd600940628069136e17444c08335208a261404e860722ee029204ec0c500f217ac2bb802521ce030442a8981016226741d7815707a602740b9817117ca480c6a6409d818a01e4060898110aa15dc2f58025066a411487380b1133a055c52583d30a060ebc03181e5130a02740a9839d076a20544d1809f1aca05fc66e81151a8902760318069013a218404b85e318fd02c6525806300d214042c687f9029202744308bc6814b0c0434085570c460ba42d282d8813f47d487f810a813747d450f407980f2019c19b833b018a427203cc06700a60cdc19d80c5134d019e029806713ba0cf4062897880ef123c4bd4067818a019c19e841a80cf014c870898080a7031403c805310aa0cdc432405380ce031403c80c1066a0fac02980770fee39ec280801f00aa1fe4052809b035602c457e83a5135a0cdc4f1409b80ce031403c83350a02014c03e809900c6027404b8bcb00d101de03380c500f20cd41f5805300ee2f2c04d4077813e019c062807901820cd40298bcb0a520324076833713da278c2f080d7190a369c03b850113b2036c4f540d7866a035a076c0c9066a26b44db85e101da321406bc37b03b2035a076c5291b4e01dc28089a30c0e036e74180a481930cd41c040c1905a263a058c5291e22116405883370c0e26dc2d389ac816327ac4f685a713c502964208998813f01e40338335018a0fac02986710d96361404dc06900c602d404e8097013502764c983371391026e28080998ff238d203cc335018a0fac0298063014a0cf419d897b108625cc03c86cb127238ac05a8975012e02642f28378813303140338053171e05cc2808e3480f339ec765801f03560062033c0c50222019c19a8079066e215446f40798222019c035c865066a237a033c0c501920314033805300c6009433f898113aa01ac4e786430f2e01e417f90bb137d01e625688470d6a07fc2ab855313d622344f1406b80a6018c0628067130204ac4ea80250a4e27142e983d300d634dc2ed89ec80d7009403389c523ea01ac4f685db01ad01ae2938bb30a9d019e19d8337018a263c19b833b018a26740ab802500a60f4c28185270ba6019c0358173045641946c492031879019e02980c5004a26741e985030a4e174c8fa80671b1101ae01280c5133a0f4c69b8067a0ca26da031c063066e0cec06288fa80c7240c19e80c511e5003e0dc82ed01fe003a029c33506f60e0416a884500a614ac1f58bcb190a3e5466a81d71a8606e40948bb308aa2c1434b4053866a0dec06780e101aa037c6a18b7f179612041b6804b8d3604bc023c665063d010e03e87ce807300e40298613008e26843388043132e012c3cd90e122ba217c47c404b8096260c01c805312fe0c0402389a10086265c032817f00c623e2032c7ad0e9e201a029c3790c0e012c4c18047134200e4021899721c2014c47c817f00ca1eb48608e2b1321019603987ff21f1014e87080730c0e012c4c18047007219c48ae8dc50c3600646b8893b230e161c1398e1121da350a025c0530072012c303821901b5014e01c804b0c0e184c338805322ba4382031ca4b21c1014e1bc90e111f224ec0258607008e00e40218053121a1b940ff839f13a61e743958601132227cc31b4053808e010c269404ba1c217bc0398047007219c46c28d710086265c02389a1095e423c3d687ff00c5011e87085bf0072438428f82091276012c30380470032260c8c3827300a623e44c190e10a3e012c303804700e600e400c81ff132219c402189971276370404b829d19621ca439385810ca21e043a587bd03d225fc4cd89af060212b42ac4053a1c2014c292804700720064021867122ba375429291c309b63822029c525041200e2025c0390c2619c467990e0808f148c41b80388087438402180390032011c4d0897f0ca21404382805304d2266c376898d06f239fc0ab868f0ff61d143d1804b06b61fc41ba82fb07a6304434289ae80970ca44d783d31ae6095c6c440478086011c47c8501133612c4293867300f226ac02587ad0ffe014c031c37921f1014e03981751b35012e4c885090096181c6b88e59211e)))) (q (q (q (ReplayFast.packedGroup 6 0xdf41bd833505ca020c040808505fa0bcc41f81cd040a0a6c4688727149638ac75a88e31cb2224a035c0c510a5017e02f88b7018a214c035889f018a23140d6885301022f4c41380a710c501ae0988ffe80d303140d6405f8106020406288c510a601a443b8b810ea61bfc02f882711b206b4454889e80bf0314429806910ee2e043a887d50f0e1cac040808500be23444478fe5107e238c25988931fbe23a202fc0c50ce2017a034c0c5207a41244538069200a209a034c853010602040d688a9113e04cc6ac88d880cf031402d405f835a429a015c6730a0d007600e802a80b7016c19b833b00f1016e02d833d00be01ac0124063866a2f2a02fc05b067a0cd4033857713da01a40318dc507d6411402f808d86f6001c1b8812e80d3016c19e89ed00be016c19e80670aee01a485d89bf067a001c4ec89ed02fe030c743835b0119030e0bf834102560cf43a787510ea61cf43cd87d50dfe046c17481af03fe27ac04b810910be27241da89ce811b0cd41bd40678b2e17b4033405f8d52040202dc04b00f1015e73d80fb0379014627f872e8047008c0d28020804719cc01086170d2e02340c982f70046028c5fb40238ce60084028803717e6185c45485fd0852226c1f280c50d2e02340c982f70a021a1c01184a1056a3784386806f1a1e135201bc0c50185008e7c980210ce6185c34b808d032617f445481a917e601442808687097610a401b889b07ca008c06284bb0ce61b4c08e80da8047185c44d82f7019a031437e806f1a1e008c09b81a301fe1352011c2f7054a008c12a838080a31834010c02114ce015c014821900a2008202bc02118ce014624785010ee1008634384bb0ce60084028824510fe336c15b81f102150146028802105e614bc1be817b0ce614bc86e82090d0e031425d90a906fa04d46878b9102721b8c8b1822118d9014601080c51e25008e25081068043140453384a109761a1c1a380e50042031400f830d0ce60b6c0118a670976014402d80a309ca1a54179881680a312ec17982b1173a3a52011cd570046008402f805d00ae014436081d50ad9039617990a901c9043e4c3839b06ad03965e582f3066a299c2808687018a12ec273828d0ce60b6c3bc810f0b76107c34681971a1e045c34b823b102e0ad42168257047a033c07286f5043a14fc1f284f909c2165c0e981d703b20b14173815883b336c468f816f1825075e39a87311df21ed46198e131b62368c70781c708e63c720e9ce031bf20ff460141178ce603143438a67179612ec16d85bb1a1e1404087869509ca12840a2811703a607564728f2683a7051408b856483a3123c3b841a9806a185c2b5827f0351072e28084a0838b0c4408c41ab8d2a1392091c12311221a9444a408d811202341798b9c8353166430541a58c2e2f4a0d1c07d0d9a39ea0cfc311212d065e515898f13f228cc3fa891081db031474d810b01d9064e5f986870dbd063e57d8696831715cc49e41818d6605c620b874682db1344885416b80e6057e87c87fd0e760c5c025415d890e02ba0a8cd4b17c60594684414b85fa1b62054c5330151051e1cb86f28063001c157402d806200b208cc039136d043e12a83208217148c0c740b3826605fc8ec900c812b086405980188127102c0bf91b9201a3c140e2873f0e721d043ea8eb50e961bfc72c85111fd206bc32984b7097209d413b8095012617cc23d8ed48203040403c40db8d0e19cc6aa80c39cd628f204dd08310664622025c6a50071011e1c88cc880831c4c48f403b95ae005e5b683f116c5001e02580c30b7e147c8e18007002e3c9c34d86e90d4219941b888250a2a065c0a786f10062036c81891db02a2140a00bc0072386012c2df851f002e032c378803b02ea036c5d1403b800e147c2df801701962204066804b0c7217ec0138240802f001c8e1804b0b7e206428f87eb0dbe199428a91f7002e037431a814f01b618a40858240802f012c40c87eb000e005c40c804b079e038a00bc39d0c71001e8e1800706fa1a7c35082d7020a011a003c1a12386012c06185bf1032147c1ad8371104a0dbc67880e50de2041408180ff024e1c14062838103720cd4787817d0926043c0a38d971e4e1a6c08c83950cb6307c267814b08560a1c2f8803507060b7c003825701e600ec8068949002e0d9201dc09b136d005e5028157137d001e2b7859103fe005c0ae8041007601ec35f8763075a38fc71980071bf50576039802502ba3bd44db9065131d05764fc85db1431005e00b807301b2009200bcc4b187a30846268b8f182e301c0f584770102005a0a5c5ef0c2617fc03780bd0bda01046108b8f0e3e305a020c04102d20c1c18440419a92373a01dc03b008232fa0a3c10f10320dbc025837119e2030c41280c50de21c142df869902322f4c60885fb02d504668e1851f1956140c12080b71ac5043e3768fb90a05012e06185bf0a3e038406780df238611f424e848100962202061c5bf1032147c104810f018604640a58515028e0edc21280c504a209020a3c51f0b7e043c06181190a2a20640a5814722ce196c34d85ab0c0a0bdc8e180ff1e99030e087851f04120a3440c85430a1206846a1818b03260dbc5bf80c500de05746788c7118da2ecc43880e50926057c342841d1cea0cfc05e88b503d6030c0f18dcf1b8e0fc45f640c38e16) (ReplayFast.packedGroup 6 0x140c73a826705be2f245c885d7024e181c4858a0c818f0dc4425404580ee01141b88f93013e140a022c077018e03b4054836d025e01145f740a98a562114054837c818f01dc06386a1108a0dbc08d40c7818e211408dcb7f1a85031e16b82ce80ef046c062848f00ee02f435281c11256031401c90f914f21ff203bc1b301da123c6cb862f00e601dc34280c7083e342c352892b151e283c557907312c901de6cb81b3091e22b4317807303a20edc34280c503320df463686f1005207fc03b80af818a43e43fe86a50e7602ba0ccc2f70dbd031e2478771018a031c014819904b2095c12986fb06fe0dc40ad83dd1729066612b8bca818f17b41db85290332031c1ae88eb1a6a43744124199973217b20cbc54f032b0edc342849f0dbd064606282970861046e062807681db123c07680070ee102c60ff80b0815f02bc01c40b1818a02c2076c0ed000e141a076c0ed0ace0062076c00720ba03b4635858b17a6046a076c191000e138c37580ed1b8a0f2a076c19109c61bac2908007018a07d413180ed0a0906462908671000e161c2c08bd30f021412058c2c9018a02c487c411b800e0ed43af40d98f76046a061c0d9018506262588106830b0bf4062805b10921ce43a286e10d3d05662ab845e816f0ecc060409392921a944a3406b818a266414688a114d2273c17e8a77012602dc2c6802500b61b645368a4b0a9201aa049c0c5133229a44e782fd1e4e18847c9835b000e29948248a01051a228453a820d23120b643a885570faa009472f81bf0eba292202fc05f0125053602f8ea2826f017c864413580be407a098c05f1789046e02f86dc822f017c400410f94be254413989fc82172fe478b9036820f1d2c75a817f07ae3fa2082c3a500b64402058c6a70ffa1cec05841018672275a07dc0cd019e30aa072c0e505260a5459f40e5963e0a4459040dda20a052206dc5af0bd903261b0831d222d030e6038c3d0b42313205cca99126a285c2878a868163425c4dc819e815f0ee40e240a98d4200342a740a794da2a444d68eaf13c5021606e836b031202c40db81b91d6241841ab40798a56350c03c8a19018a04640428bd3014e037c0c4800e814f01e450c8d43108a021a03cc0a7010a01e2053c52b0a020314544811900b6027c1ad84170e8e1acc4f6409f9a860df408288450fd621e45e9889d02a9021e1b686a1001a42a2042ca77026229dc042837b066a021c50c8811000e2a6a043ca77010a0c3c0438a9b13da0dec19a8eae810f06440434085810a0db450c408580f20d6c0428a890a560c3c4f6805b0301021e406852b22090216295850114ee031402d8119010a0d6c0438a19102240346b68a9a810f031408c89ed0a0229dc02d887f1d5e2a6a042c50114ee021450c887f15363ae43d08743018a046402d884913d902166a1837d020a031408c805b0a0229dc4088a9b05e2130c18f4083800e2a7a040c19b0332007c087407f90b22fba032c17f23321e6c032406b90c20262023c99311f6025c49e401d803a0c7402e855b02920514339868522d1007618e81490a4e08640fa801d00ba2afc0358875028a0454118825504ae0cd40ff8127136a140437585d30d5e10bc03f8081004a011c2ed897115762a6c53089370816025c0648b8a808f049c0ff8335063a01ac4da81490a02095c375805d028a045411886af043202040128527003a174c12a807f0dea10bc0fa8abf10ea19cc73e8e91047a020c144830917f2160c8b490630d3209c402385d70872297a041c6eb1e190206372815e80ff060c352802514860c944c786230aae30942f9406b863a052429382190462095c30c83b51b521bac00380ae80d3299c0a480ad2329017e034805f00fe01a4035805f010643e4062884d00be243442e81ff0432020441c408380be0314034808306720462041c06910b9020602f8081010a0a743ac8db880d701a4035805f00ff123c4644079818a0462035c0c50ffa1cec37c884d10ba017c19c8083010236e442481ff024e00646e285cd1042236444c40698d4a017e03c88d10ce201a402f8083010e33cc45b806b0f6201fc289889f09621404453406b91d201ac47180850ea61f740538ff7210a21dc31088d506da43f203cc06900d6238c02f8fe50fba01fc013889e80d701ac18781ad013e20fc0548079104e017c041808701021a5c6798527116e1bdc44f40a98102021433a86910ce619c4429889f11a201fc396888e813f01e4413805f010202142998617113e01fc3a980a710ee02a414080b919e619d404f8ae510a606540a6813315ed02e644988270106021c04088b71fb61ecc38088d910a6061405c85510aba07fc46883a71b91029e041808506920c04431407f80f2209c02f8083010e020437f87b111b23f6c42988b70cea33ca03cc05f00fe020c0438079014e031442980c311c614cc8af889f0cba036c43b8b810ea61ec47ed8007116d036e56d861705020992061c0c510a601e406d88d11fca1f7c3aa8b810185036e053865700bd029e41f80a711c601e41ad805f0a56020404280c510a6036c393873905360b941c0833510c6447c17e889f0a02229c3f88747082e030a06dc0830e962f9c061c36d10ed029e41f805f0102021452588d1018a214c431888f040a1ca439e8f0680f301ac431805f000e22dc7c988a70962)) (q (ReplayFast.packedGroup 6 0xef459f849f08a60dcc15c8ec88053196c3398507000e1a6c31780290b2e002c33880f1164e0fc45928195077903c6078865b0d36120400c800b022203fc36f4111801a1a4415c8017052a2b8c56f8aeb057e079c0e38477022d005e338867312de25c44af89571d06259a004c4810016003413381110012005a088c5c12452221a080c0dd0076002c00686710cb619cc5ba8b2b0d362d2c2f680d50b62165c5b58b3907e22ebc5b08cd315dd037656b8ac315aa0374076c24b005503760e3867115ae17b42cb803b158a00345648ac7175e053455e847319d22b42055c673054e140a045c67308b500be33984f90a0500a6330918d001a12d4349865f235219c433986910cea00bc0558029011500ee06e803b04ae08f432d865d00c2310c2e5800900d319c405e403b81ba002c12b803b01ba095c0348ad704ae196c34d8f89162205a458d406988fe03740768f890016037434986710ce619d4036836101920524034811522c61292076c6710cba196c2e880bd047a171a06fc3f700150376006838081b70fc400540d58ce2036a03ac0f516a9005e03a80d1002d00ee01d80d181a22d7456740d187de0fdc56640b187fa0fe4569407181ea2d42015c0f5159500360068d3080131a4c348867515ae2c6c0b7816903be0024588400d81ea02c417c800d0486091c5ab882301b9003601582f10162197432d800b01a2035406f83e1001a172c12e807081a3222c05882f901a20372036c0ed07fa01b2076c151159a05bc57e402b85f2096c3fb80ed005601f47e340ed8d2619c433986910cea052407640dd8cb6291a006c65d0cb600342e740b1816219c42f640b18ce202f407a80190d2619c433986910cea2d5c1bb8b5b16360bcc058824304b6029459d8ad7065a05bc58881df022621c406e40f58cea016a076c62b031d02c6596824f16ad01c65658b5507ea2d4a036cac100da2b0a005c82f001501be2988815076a087c10789211ac9002e22c80c5131e03b4488800b144602c420e8a2b016640444fc400b80de02c4080855d01ea27e40c180c5131e03b44888459145601c440a81ff1e061ce43548107146612c4005407181da2444038894d143a025c07a89f9145605fc062898f1d522712080c0c5131e03d44fc82ff00e22534076891108b2060c5218101143a02c451588890d52200c2808a328203006c4be8127004a155c31187e081eb01c40c186a900de0db451985671f26001c0138a1d100628ac30984b1148606cc815802502fa188c0ac407184fa28cc03889f900de08242938ca880e309f451980ed122203144c78459110601c4521806f000e08247158a2b0a4e287402f8133144501c613e8a330a66288c0768911018a263c22c806f000e01c451540ed830603b461d40f3824a16ec29a802481db03b4525806e81db290c062898f017e27e42958543030611644e2806f000e08246e28a2b129a2874192807f012203b439f87511e0a196433d40ed84e61cac3c387d5053610fc17482131cbd02fe1b6852b010b021405440b1800e233a057c25504c2163a055c52b037500be294802e813b1e8c3a282fd1eda055c199859f09dd02562a985571561019600c809c80972754544895b029629fa022c0f5212d00e60628e388033011404a80ab00960064069803900a714a46a9875c8073019402280190156012c07680391b8a031403980530ce23c9c05784a9065502be242819080cb02ac03280bf1e4d019602580530072011400c8dc500ca03cc28340658032011401c80ed1b8a0314032805300720114025855b0ac20b8408182f900e607fc2c0826b066a02ba055c04b0072011400c8dc501da040403980b1018a019603280aa82030114080855b0096034c01c80190a520eac0af836f0fd9040600c80451b8a00e402580530a0603ce33880c501e6006c107916909ba45aa055c073018a0caa032c61901e614b438783b502b9012e02990108073014c8088039008a02ac084839f0aba03cc00c8dc5018a03b402583390d4a055408083b9139a26f409980648073031402280191b8a05d4055890d0aba03cc08886a500720ee402280c5007200646e2868f0ffa1cec1178312822319f433c89cb0532248c47f40ab808a083c00c8153008a37f40558d870a06011400c80ab02a637f42638d64815700640228dfd0aba014c33880c50cde0c348b490130156163428340ab808a006402986710aba0314337830d22d2404c281401980a6011433880ed018a006405581110c2615743078399052e07c42248de0822301140558073003207fc08880ae82bf014c34f40ab808a16e400c405380a601140cf801922721a140768a4b0a5616e46ea83ab0156408c6a14053808a44e406281a3008a067c00c81ff22721a14343866501da031420e85270b7206946f083ab00a616242728127022205aa029c19b02c201cc069801903fe014c0af8127234a35920d2c045033e1b3c00c41a384621c6c20e419fa27238ac022415580720ce4480411b8c261954375410b8c3e2f4a055c1b91b4206f2043c0ff00ed011602281d080ef207c0dc404580ee350c03b8045018e2114076808701f602ac23086de8157123c03b8845008a031c076808701f61fac1b18bef015602b4031852b018a199432d8687183e459c156810b055201cc0aa822d06fa120423f807d00de) (ReplayFast.packedGroup 6 0x2400b8fe112be03144d1805b14ca28244618013074a17841e440178002002422b80139b8a2a42006c48d00150026461800d00262a4400489d9018a268c00b895f00b6178417e814b2216444c012873f0e722a6434287c90e9618bc862869d07460d6c1b68a51141208cc2b14017801a004c54880090bc2005c5338a51074604ec00b800d00262a4406285331532370c07e4017801a004c54880c51346276417e8a65020a230a009c00d002629442b380c5001a03f43a0879f13462494095801314a2002445c8a65205229ec35480531519004e006800902760034009895f0a8600344928097001203144d189d905fa22cc461848d002e29942808a7b0d06016c07e812b02ae1cfc39c874102ee1e1c3a287a30d76076c0ee8443087e1fc4199817905960fc4278847301b214f200bc8c3001a2494062800915561e1439e80fc802700340628009002629444618209091a309c04880fd0d521cfc54687870a4e110c1d08a64802700240068e2b02750036352800980322a6a000c0010ce63c9c2814001801600640008009001a1a4c33886730d2219d412a807d00860ae43fc803d01322bd457c829504c2086c0ef400181ea0024338867300262d54005800107f20fcc5a88c9b16a500060068b43001219c40008b56802700240068b430ce2004c000c2590bda2c8c126859700022ebc03e8ae8802700240098f3f16a1004e3388b57017a0024081800b001a0fbc5a985c1229900260058029002e002400686710ce6004c5698ac7005e2b340158267158a17b40f3859719be2ebc38e8abd0ee63b046688acf15a211ac1c48048805719c43398013005e2b340048ad31cd20e2c56783f300562b5a017c00900262b4c1fc8ad7005e00ae12b802a805f00240098ad307da2b3c1fc8ad70ce217b42d78ad908de165c01480f9002e2b1c562802f026e2b040e18ac28027002401d801316be0fc45b4802f161e05a458c4013801200ec33886730cea0ef422e803f16d20fdc5b8804d04ae39a40308b55006a004c45f8eeb02e62c02026c67100122dc42f68597007e2da400b8b37005219cc5948ce3175e1c74576877319a22dbc1c484710093140c27383da807f19c433983bd0012005c59b80290d261a441c58ec11cd23b1457687d7165100ee01480170ce219cc1fd83f507fe00ec59d8b33166a0ef47608217009210cc5718b1d167a0b0c322876c80770fd41fd803f059a095c03886730cea085c01d403f80520fec00b8009001a19c433982670bda00fc0398b25071600bc2de8b0702ca2bd201fc597057e0fd41fd800d19f2338c38a8ef91d9a1b2401f8eed0b5e00bc5b28b0b08de04d45b0403f8ce219cc33a83bd08ba0d9c21980eb007e2bfc575816519a22c345b38eff08d22dac0988b58807f19cc33a867106ce0ef434986911d82118c00184f902ca2b72014c01700120034338867316922b245978cf900521af476d800b07f60fd41ff8b45168e2d3410b80490bda2c845a79206807b19cc33a81488053003433886730cea01345a280291f62039c03d8b2115ce00f402d8af9168603246558149015a0f12014c00d009a2d1434986710ce61a441fa83bd168e0e2c76085bd08c62be427c81651611005e00480170ce200a401f80bd16e100fe12580748053005c036808b0052394c1258069001a2d34596828f168100a6045824b00da0034004802919f2005c3488e530566013c5a68b2d168200fc15e8cef0e6a3bdc03d804d1a5224245b1404f8ce20064027408b80da003400b86710bda09b2036c1ed002e196c1704029802e0034076802903da08f43904029802e03b456b80190ce20034564800915a6192c55986750d222b143e18e530565005e00b802901da2b5a014c0090cea00a42da824b001601b433a83f50077016c5a94029801200a400b8b7101162ddc2e0803a8117197432d86750c4217140458b2d047a016c5ab408b8c8a0b0c338867301160fec5b183bd1d8210cc3b68af0811700fc33a864502320b0c3388f1523ae08143628ab30f2a1a9c24d40739a762ca2036c05b16a900ee694800a8053005c004800d169a2d2456485b5168e0fd400540178052003400b823d01ea2d0a014c029001a005c564800916920ffc2cb8b210e321b0c3e9803a8053003400b80090c8e2d2200bc0090052005c31f864b16e6170406f8b68802f00a40048016807717a410185e6802f19c4339800b01620fdc1ff8b6916be202c2e083bd1d8201845b9843315da005c5944029801219c43398ad30c96002c05883f3159a2b3c1de8ec1101617042198abd00c22b64562801785861db2004c0091046174401d800d0ce2196c33986750cbe002c05e826d04ce08d419a82370116005c068847f0b82141c1be806d024e052401484a506d20c7c631831900e6029c2f0807880530034338865d0d2203fc5fa88350c1600a4039821a802f00341be80090ba200ec006826701161a4400686710ce60ef422982b9088a02f411b800b10461a4c32e86750a0e140c0558367093a127c5bf8fb90b8233541b486090c563b24039810d002d022e005800d0ce219cc01780d106fa117477f4029801a03945738ae1051e2b92004c1010cb61a6c24080dd0016022c01d800d0ce219843398691001217b406a85b10b2e18bc2838029168e2c5459783f108ee03bc0e38b45039e))) (q (q (ReplayFast.packedGroup 6 0x2c62ae811a80430f44005400f8d2a003a003c007002302b4032400780ca008402f80fb0c1a012c08c80070012102c0d980250022188c2ea83c6804300840d98024804303ec65481190c1a012c31185570c3600840138101212e1054058800882bf1e1c3998405087d0076033800b076a18642ca88a3003a13a20aec0d501f647ac2a981b081b305b406c4155840a3c0c39f87390faa1d2c04dc2ff0135054e17f82fd0191054607d820523d501fe20580768033006403f405f8032017a024c019009100f600c803c8077006401d4035803200d2035c01900d503ce00c80f2808b0064022414d8032206a087c019021d011e00c804680f3006403c41498032062a020c0190081026600c8098802b006400a4025803200920a1c01911e904ee00c9176826f006426b413580322f62099c0190f8504c600c8d26825f006410e412d80322f6a092c0190455048600c8854822f00644324111803220a2086c0191511041600c89d48207006450241018032267207ec019139103ee00c899281f3006452640f580322982078c019122903be00c893681db006447840eb80322612074c0191301039e00c899881cb00644ab40e3803225c2070c01912c5037600c8aa881b300644ee40d5803227f2068c0191431032600c89be8183006450040bf8032250a05cc01913d9028600c8906813f00644ad4095803224f2046c01911f5022e00c891e810f006448d404b842200640628607010e24d40038009011a019c09583170e72022c2808a870962012c50b817f1dea0d6c4f583290d060274012404b8032012c0458527041225bc0438935018a181c8158e2b13d605f47ad8a5e811700640628607010e24d4033808d02560c5c3a0879f14ea022c3218a1720922a1a046c0190096021c49a80c50c0e023450b836d1c5627ac52f837d05ca0bcc063896e811b00640628607010e24d40958067000e0024025817f1e0a022c39c87410a4e1d2c37f82091fd208fc0d7404b8032021c49a80c50c0e017c025820512de0bcc1088007011a016c0048a17025605fc048cceb2019012e00c8211000e00240438935011a285c0bf80c50c0e27ac17e805f00b604ac42b8ea901163bd460e91b90e7203a4280835f1d6a1d1454380b9009612c429b8ccf039d023600c89eb000e002402f8087126a03143039049150e12c442b8739199e06cc012408b8032001c00480c50c0e021c49a808b14e9021e1088087005202446e28095066a0fac0464095812237140148007010e025420e809f025204bc0c38030813f001c0488dc5005214ac04380cb17de0284811854e812b027c00c80870a022a1c2958a17018a181c1ad818113d5024601480710896187a043c0bf042102161b68084810718641d880c08103145400440778d5e0022031c3a1001500a6295820900c6008c179837d06b62f2c19a80c500522114295800b0032017c00390a906e20dbc03b807f01f6038c04883b7004a04b403c407f949a27f44e481811325018e29582f306fa00fc66c82f306fa01fc422800721520dbc07d850301c60edc262405f80be018c496853100ea112c899406380c628440629131153e020c004808114fe140402d8094810344c404180090962018c508817f018a26b417f805b02564034189835b0e721a7c1948677004a02744f1405f80be021a031c05f0102021a02fd131153e02b4031805f1259025606289ad14da022e20e80b2810f017c496808b019244c454f8087012a29fa043c687010d017e52b80c5135a017c4b3809713c603dc7548083001203440bf8a1080bf03144d6812b14ae016c55988cd13c60bf442b87390e960bcc0688a110d52020c004817f00be3aa41a484191561034652b80c5135a0db41be82e505e6259c06380c91259031e42b80970e7e3aa4395817d053609bc0a14095818a26b44f18095224e29b204ac0c91422278c06289ad0a5e44c402d8a9f03020d6c04f408b81a244ca031c34713c603144d682fd00c614ac2a188d31422020c04a80c70046022c53f837d0d06055c1ad8171066103462a18082812b350c20e84612362031c61540878a56350c34f8461010e2092040c0c5135a2acc3b38ab313c60db403d80071f262ac4815800914fe12c40d980250756025488e80a90fb214d404040c995660db48088667222202a43b340bb803229da058c61b115102b630e806c8157081418b40a7908a338436f4039800e0022000c001007102960008296806f000401b408b80020ab203fc00122bd01ee000834280eb000478840738002386a038c00122b901b60008e5a80d3000486e4061800231da029c00119d9013e00090fa809b0004337404b8d0613f2024c9030d06247a021c00122cd00fe0008696807b02944f689e308ea260201dc04b133900d64ce812b123d00be0008e9505d500ae07081fc805300047f040178c262fc43f240138bb6002a004c019118600040148a91002e004c528800907462a6c2f0848d05e61aa4546852b22be0df48548a9900ee364c048812080532a6c00080170c360024354915d1519005e00b80130012436c03f8029243e03fc0974017802600241b6801720ba00a66a18008802f128490f80a88027005c54d813b001237140008a090012004c54d80c500b63f844af850113460bfc4618a910bc21b64889802501762a62009ca9b0002) (ReplayFast.packedGroup 6 0x1aa00ac0150096031402d808d0016482c42487390de2044401c87eb0b1a0094021808a802b0314046800101da016c715920b00be03bc17e8171222500060148015000202b40784001802a00a4062800100b6002c01a873f0e821f543cf8049009614cc00d8086809300a407780f300be00e42aa840b0be6232c3108d97004900d6424920a802b0314000800d00b6002c00a90a90061005601a80c50002003402d800b009242a400a40498e721d2c024807702fa024200ac527018a000402d800b0a0208240648103002a017a01ac00d00690126675854c806b0314000805b001600e405690a9083a00c434f87390e820d6c3a5879f0a9a035400d80c0800300a40004033840a21b40554015807212c417e88490d061ce43a28ccf0d6a1fc40128555002900c60a98312804f482c2a680c88023011c008401f80d2024a00dc06309b1003600682f905e60edc4128328801b0bc4006869511d6006c30a83ab0fd9006e00682f905e6006c05a902f0236007c018401b804a0be400d802702361a2c018c859005700e4054836d02c9009e179804901d9006e01c802505e6031402d800b0342009c04a801b017e14043408849013e00d439c4027834200e401282f3018a016c00580270cee1a1c015809b096200c404b803301f900c60d0800b05e6009c20e86870056026c062800d0d2a00e401282f100b6000c0fa823123ea08e401880fd007a184c2e9806c8063002c1f3803080570094062805b0232011c07481010006055c8fa8c7904ba004c64140278342009417882f3018a016c0058027008e03a4001809903ea08c428082391c0e04045d2815718f231fc639825d0b3a320a013c1a101360bcc06280270a02003401c802505e2016c0058ba50056025c00181f5046208e47038031007a184c036c173009605ac2058cc0806321240ab873918fe31cc2cf8f6c8057061407e4027801a1a5401282f905e6031420e802b0036012401380988057046c34580850061009e17981a10286006c013809a801b009417c82f3018a01c4015806d016a0124059800d007e149c04c8143004f025c89380fc801b01b403882f305f202d4013800c81670bcc03882f9016a031404d800d0a02040204dc0c505e60be405a809d00b6002c42481f90135027607e8105012e140404c409b85e60be405a82e50082026c07c80c70205026e062850120920264034c09701a9010601c817f0a9a3aa41ad8f9300810126062803905f2016c0058111011a03bc90588490e7e1ce43ea8043011641240c980a105d2012a021c681018a023402d803589620272019c849013a1ce2015c06d05e601c417c80b5004e006e062809500b6002c05f88490e821e7c0768039083a039404c80b30c8601048248092801b0bcc0628071008e0262005c00d0016031411140158bbe012a006c1271f8e14ac2a780ff00e2003422a81f2801b140c005c127001a3a2426086650a4e049c0059011006206da006c5270a9e049c0058fc700523d42005c1270a02031401a8039024a12c4005808d01d20034025801b0292005401283ab0c46155c021802b10e603aa015c04b0c46023400d80390a4e0db4815817d173631540ac801f0066139407d8987073e0ed4009826f0055010e31180390a4e0bec18080eb1d261ac40be8c5504de056427280fb073e0ed4009802b999a017a00ac08d0036003407481b301d60c0400a401b8072149c0348130802b00e404681b301d604840258501006a149c0a48889032e03ea006c1750a4e010c280803501d2055c341808d024200e42588025001a1804015817301d613bc180817f0f4a1d343d583490a261bc413784050dbe198c7c8400d804a149c02181490a0200d407481570d06023401c84b1024a03ec09385010a4e174c0098173001a13bc3d287a70f061ddc7d58181073e035c87f8e888017049c28080c5006a00e4258812500ce149c095920b0092055c04d805f0412052400d855d02ea0094009809d002a1ce43ba8f0703fe042440a839f01e20034005401b8a4e08248c785010072012c00d80f102d6102c0a5868503661a8c5d280a104e635a20a5c527018a00941d585d3002a05846c1409b8256140490582fd009203140928039006a019c0c187470fe20d6c42581490296442c012873f0e721a140d988e10faa1d2c050809b0095060e17e8501006a12c4033873b0fde442c2aa81490a66012a073ccb91c2a0a546ee40a5834e0532051c0a301f50046074801101d5028e0748095011a10cc04b801101d635ac1b69049215221c40808b8302ae31ea008c067007202340bf92150e9e1d4c3a486ff0d6606bc08085010445001e29487ec8003000401c80648003004407d800701d602340bf806502621a5429380e7083a12bc0c18607014a00947c7812101d21a0400380eb060210740cc837d06b631b490a874f0f5215442a9805f184e07240518000814b0edc44d80a518d1060e08c800701d6048420590c10f5e1ecc3ea8755119600941db819906fa0d6c90a80e88263001c075817f01f6046402182090c0e017c0988023020212c42ea843c826303ec0738131095e10f2005c40100150606201800a82f30fbc00541778922002a0b9c3d3001505c62f0800a82d7142421741698a12066a0b2c5091d750026292800882531484004402b8c2a00aa08dc0290251)) (q (ReplayFast.packedGroup 6 0x3e002852d018a000c011868700be12ec1b6805300ea005c00d4007800a001c062800300be008c007868717a6185435180150037012c6eb813b02a621a200ccddd002f000c02f85010046005609a820500c900160628004801b425c06c80e0800b0014011800300be019c005800d0a0204d4032801b028d0036001800f0a5e12ec0938b910ad22f2418685ed0b36042a005c00300be140409a814d028e17540328147040a1902002cde3001a04a425d80050102000c005805e801b378c001805f002a0034005c38d0016175471d40159c9600346f1800b0816012c007803680170314001800b00bd00366f180058006017c06280051c761754005c02302a100162a283c11a7e015400b400380161404866812f0942001400a807d04aa096c1248c27001a000c68b8d211a36343414a8ee9034204da006c4bb00160034002801504aa00742808018803b06ac2ca4019818a0eec26f8057003100560058501219a12840978051001a002c28090cd025e128427d84f9002a2ea469f80df1a6500564388015002f31240b78dd0802b01dc00a817901be30c45eb83b3003a31a40b58631090a005c0618024802b30e40b78dca800b019c006800b0a02433409784a11c5a00140b38c2901be13e4713400580fa019c0058501219a04bc25080051a4636ec0b18d7510e206d400c400d8016003425d84e50b0a2f4c005800d002a12ec27285850a024334250812f0afe02bc028887100e604740ad80cb1fa2029200ac00b001a019c25d84e50b121404866812f0942005403e825f1b76309c0738136802b348c614816f1b7500360058501219a04bc250800d0b120964033825702ce13e400a400d825214bc34a800b0a02433409784a1016e0314006801f004e137c0848c27009605ac20585c3198a025c0a44027801614048668146803f14bc280814c801b002c866852f0e1a031434a8501001a164c00c800b0a02433409784a1175234bc06d89df1a650036005852f219a008c45d400b803e0174270800b109e18641da800d13b620ec38b8e4d234e044c3318cbc801b007c0068e910b02235a006c00b0c32213c00f805d02820164006806f1cd6013a005c01f004e050409c85010016208c09e905d041e3594186804e8017138c280812f0942009c09c814100ce007c0148e2d001616042c382591aca003400a8e6b00c100a62718501025e128425d80270272050400f825704aa00b471d8c4920ba036c415830d1c8a04f427b804c804f138c00f80271b823a44033805d024e1404250812f018a07d40a28231022a00a4375859b0b9202c412b801480533c3401440278432007e19384e1003e18641da862d102a020c33191a71979007e000904909c6042409780c5003e07d4118806709c2049c25d802700522efc30d818c805305340258c2700ca00c439f8135028e1e1c04b807f087d009e08a819d1182053a00fc139027e43dc0a08023064e034c64384e311fa235c73586871aaa3c9a00ecc410a16311a00cc0450d52049200ace211852036c7134013a09a012a004c0dd01ea038c004801301dd002600a800900bd005600780d105fe038c10283110e7e1ce43e48745017200542be87c50af6174401285510c9a1a1431785c70d3a089c19740158baa03d2004c613001e034417f8bd3007e02ec8448008802703dc05c40118002141a007c00120b900365e98ca88017022404781228003004c0088007001e00540628001001a016c0058039215200c40a9873f0e721d043ea87450e961e7c00c835b0a9a009c3f880930206140442f806a8033012c35083290c4200942ab88b1021e17d2009c0070022003c00a8001018a028c00c835b019a033c5c940078de20314000805b0016001c08b87eb004a38ac01e4007818a0004007801500221bc400c805b0016212439c800d2152034c3f580250072012c2ab8f6d07560bf4294854f000e1274208836f0a060fa436f810d013e0dfc3318012803300e40258121012a03a408c87eb004a0eac2ab8623042a03ac1b68d6b117a1a845cd82dd1719004603d80108027016c36c801300be007412b88148023003c00a80c50002003402d800b007242a400c854f0a4e0df41ad801100621ce43a0874b0f3e153442f80c08033003c0008831091205d400690a9002a03140058019003e00e402d80e9017e032404e80310962041c39c401f80160314000800f002a003485481750912006401c921f02d21024418805b005200c439f87390e9600ac00f8189008100ae41884891d52000c0bf81f501aa0a0c0af4029801a42a401c800f002a0004062800b0146011c075835b000605fc7d981f50472323200cc02500b6017c05e803d02ba175485e87cb0f9a1e243a1844310ae011a007c001001a031402d800b0a56350c1be817b0032292c02f807902ea003c0128805007a1a1c73a83e90076055c0b98d88803717546be4019889601e4025800d06fa0d6c29580c500b6002c01c90a9001e19dc3428687004a00642ab8623002622c43ec873d0fa200c42d181730201003e1b88d4300e2118400780a7022a00aa00ac001001a031402d80150036012c07680c5011a482c07780f10016212439f87390faa1d2c01c90a908160284465827303d2009200dc0ed01e20314046805b0016482c42487390e821e7c01c8175004a010c04585010036) (q (ReplayFast.packedGroup 3 0xc00280bd0d12017c01181b302e2038c06281190ba2047c09681550095001e03385010006017c0028171018a046405c80f505fa1754011811900be04cc0048012800b008c2808003000a12ec343802f0a5e14b4097800a800b000c02f8005091203142808023025e001c007852d2092081402d815310d20034025839f0c2a119403e8175004100360078007001a05b40bb80b8801f038c0bb80e0800f425c0bb8118800b031400281cb0006017c377861d08a218542808229009604d4032812700b615540194005818a016c00280c5000e121c00c800300be008c0078fbd2092005c6f1824b0bda128c62c8d0b0035) (ReplayFast.packedGroup 0 0x20044282800700ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31542 : (runProg 6 (evenMask 217) (s31542,get4 s31542 0) p31542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h91 h94 h96 h100 h108 h111 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s31542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z869,(R Z5549 u124 124),Z869,Z869⟩,⟨(R Z1839 u44 44),Z6811,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2757,Z7622,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4504 u100 100) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z5808 u120 120),Z1058,Z1058⟩,⟨(R u71 Z2013 71),Z6911,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z4963 u91 91) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z6150,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2269 108),(R Z7070 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3458⟩,⟨⟨Z620,(R (R Z5325 u91 91) u124 124),Z620,Z620⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z6718,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2590,Z7271,Z2590,Z2590⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4111 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R (R Z5669 u100 100) u120 120),Z908,Z908⟩,⟨Z1908,Z6837,Z1908,Z1908⟩,⟨Z2825,Z7743,Z2825,Z2825⟩⟩,⟨⟨Z284,(R Z4584 u124 124),Z284,Z284⟩,⟨Z1103,(R Z5844 u120 120),Z1103,Z1103⟩,⟨(R (R Z2077 u100 100) u120 120),Z6961,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z430 65),Z5031,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u94 94),Z6358,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2380 126),Z7123,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3519⟩,⟨⟨Z652,(R Z5394 u120 120),Z652,Z652⟩,⟨Z1723,Z6739,Z1723,Z1723⟩,⟨Z2632,Z7333,Z2632,Z2632⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4248 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1000 84),(R (R Z5702 u100 100) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6869,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2886 64),Z7821,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4664 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z5962,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z7016,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353⟩,⟨⟨Z485,(R (R Z5219 u91 91) u120 120),Z485,Z485⟩,⟨Z1447,Z6486,Z1447,Z1447⟩,⟨(R Z2427 u63 63),(R Z7170 u111 111),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3569⟩,⟨⟨(R u7 Z707 7),(R (R Z5449 u91 91) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1761 u100 100),Z6756,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,(R Z7462 u80 80),Z2658,Z2658⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4362 u91 91) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1016 84),(R (R Z5750 u120 120) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1974,Z6893,Z1974,Z1974⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z332 71),(R Z4714 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z6046,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2175 108),Z7048,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3425⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z5295 u120 120),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R Z1574 u32 32),(R Z6618 u111 111),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2542 121),Z7219,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨Z773,(R (R Z5496 u91 91) u120 120),Z773,Z773⟩,⟨Z1808,(R Z6783 u80 80),Z1808,Z1808⟩,⟨Z2678,Z7550,Z2678,Z2678⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R Z5564 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1874,Z6817,Z1874,Z1874⟩,⟨(R Z2766 u125 125),Z7647,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4508 u100 100) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R (R Z5814 u120 120) u124 124),Z1074,Z1074⟩,⟨Z2030,Z6920,Z2030,Z2030⟩,(R u121 Z3058 121)⟩,⟨⟨Z387,(R Z4993 u100 100),Z387,Z387⟩,⟨(R u121 Z1279 121),Z6190,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z7074 u80 80),Z2295,Z2295⟩,Z3472⟩,⟨⟨Z628,(R Z5357 u100 100),Z628,Z628⟩,⟨(R u1 Z1672 1),Z6724,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,Z7276,Z2602,Z2602⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4116 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R (R Z5684 u100 100) u120 120),Z932,Z932⟩,⟨Z1919,Z6843,Z1919,Z1919⟩,⟨Z2848,Z7752,Z2848,Z2848⟩⟩,⟨⟨Z289,(R Z4616 u124 124),Z289,Z289⟩,⟨Z1112,(R (R Z5850 u120 120) u124 124),Z1112,Z1112⟩,⟨(R (R Z2082 u100 100) u120 120),Z6974,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u12 Z443 12),(R Z5040 u124 124),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1347,Z6382,Z1347,Z1347⟩,⟨(R u126 Z2388 126),(R Z7142 u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3530⟩,⟨⟨Z663,Z5403,Z663,Z663⟩,⟨Z1734,Z6743,Z1734,Z1734⟩,⟨Z2640,Z7357,Z2640,Z2640⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4284,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1004 84),(R Z5715 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1953,Z6876,Z1953,Z1953⟩,⟨(R u64 Z2896 64),Z7832,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4683 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5986,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z7036,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨(R Z489 u76 76),(R Z5233 u124 124),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6514,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u64 Z2464 64),(R Z7192 u80 80),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3575⟩,⟨⟨(R u7 Z716 7),(R (R Z5462 u91 91) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z6761 u111 111),Z1765,Z1765⟩,⟨Z2662,(R Z7468 u80 80),Z2662,Z2662⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1020 84),(R Z5772 u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1981 7),(R Z6898 u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z4723 u120 120) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),Z6062,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2200,Z7054,Z2200,Z2200⟩,Z3437⟩,⟨⟨(R u12 Z551 12),(R Z5304 u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u96 Z1581 96),Z6634,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2550 121),Z7232,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3642⟩,⟨⟨(R u1 Z817 1),(R (R Z5503 u91 91) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),(R Z6788 u80 80),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2691 u20 20),Z7588,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3963 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R Z5575 u124 124),Z897,Z897⟩,⟨Z1895,Z6823,Z1895,Z1895⟩,⟨(R Z2771 u125 125),Z7676,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z247,(R Z4544 u120 120),Z247,Z247⟩,⟨Z1079,(R Z5826 u124 124),Z1079,Z1079⟩,⟨Z2047,Z6925,Z2047,Z2047⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5000 u100 100) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6226,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7080 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3491⟩,⟨⟨Z635,(R Z5370 u120 120),Z635,Z635⟩,⟨(R u65 Z1695 65),Z6731,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,(R Z7293 u80 80),Z2610,Z2610⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4218,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R (R Z5690 u100 100) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1923,Z6858,Z1923,Z1923⟩,⟨Z2863,Z7798,Z2863,Z2863⟩⟩,⟨⟨Z295,(R Z4640 u120 120),Z295,Z295⟩,⟨(R Z1123 u94 94),(R Z5858 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z6980,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨(R u12 Z456 12),(R Z5049 u124 124),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1364,Z6410,Z1364,Z1364⟩,⟨(R u126 Z2394 126),Z7152,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3545⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5410 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1744,Z6748,Z1744,Z1744⟩,⟨Z2646,(R Z7429 u80 80),Z2646,Z2646⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),(R Z5730 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1962,Z6885,Z1962,Z1962⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z324 71),(R Z4687 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z6006,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,Z7040,Z2145,Z2145⟩,Z3380⟩,⟨⟨Z493,(R Z5266 u124 124),Z493,Z493⟩,⟨Z1490,Z6538,Z1490,Z1490⟩,⟨Z2507,(R Z7200 u80 80),Z2507,Z2507⟩,Z3594⟩,⟨⟨(R u7 Z723 7),(R Z5475 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,Z6769,Z1771,Z1771⟩,⟨Z2666,(R Z7481 u80 80),Z2666,Z2666⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4411 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R Z5781 u124 124),Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6903,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z340 7),(R Z4935 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6094,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R Z2214 u44 44),Z7059,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3446⟩,⟨⟨(R u12 Z558 12),(R (R Z5310 u120 120) u124 124),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z6682,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2563,Z7249,Z2563,Z2563⟩,Z3649⟩,⟨⟨(R u65 Z845 65),(R Z5526 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z6795,Z1822,Z1822⟩,⟨Z2735,Z7592,Z2735,Z2735⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4068,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R (R Z5584 u120 120) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1900,Z6831,Z1900,Z1900⟩,⟨(R u126 Z2815 126),Z7712,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R Z4579 u120 120),Z268,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5833 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2054,(R Z6934 u80 80),Z2054,Z2054⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z422 65),(R Z5018 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,(R Z6330 u80 80),Z1317,Z1317⟩,⟨(R (R Z2345 u111 111) u125 125),Z7097,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3503⟩,⟨⟨Z647,(R Z5380 u124 124),Z647,Z647⟩,⟨(R u65 Z1703 65),Z6735,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z7302 u80 80),Z2619,Z2619⟩,Z3708⟩⟩,⟨⟨⟨Z35,(R Z4243 u120 120),Z35,Z35⟩,⟨(R Z969 u91 91),(R (R Z5695 u100 100) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,Z6864,Z1931,Z1931⟩,⟨(R Z2874 u120 120),Z7807,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4644 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),(R (R Z5866 u120 120) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2102 57),Z6996,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3328⟩,⟨⟨Z473,(R Z5193 u91 91),Z473,Z473⟩,⟨Z1398,(R Z6438 u111 111),Z1398,Z1398⟩,⟨Z2423,Z7158,Z2423,Z2423⟩,Z3563⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5424 u91 91),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1757,Z6752,Z1757,Z1757⟩,⟨Z2652,(R Z7446 u80 80),Z2652,Z2652⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4322 u91 91) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1012 84),(R Z5744 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1969,Z6889,Z1969,Z1969⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z328 71),(R Z4703 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z6026,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7044,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z519,(R Z5282 u120 120),Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),Z6574,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2530,Z7208,Z2530,Z2530⟩,Z3609⟩,⟨⟨(R u71 Z748 71),(R (R Z5486 u91 91) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,(R Z6776 u111 111),Z1790,Z1790⟩,⟨Z2671,Z7510,Z2671,Z2671⟩,Z3805⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4416 u124 124),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1044,(R Z5793 u120 120),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z6907,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z344 7),(R Z4949 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6126,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u108 Z2224 108),(R Z7065 u111 111),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3452⟩,⟨⟨(R (R u12 Z570 12) u44 44),(R Z5320 u91 91),(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6713,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7265,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R u65 Z853 65),(R (R Z5530 u100 100) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,Z6806,Z1830,Z1830⟩,⟨(R (R Z2744 u54 54) u61 61),Z7607,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z871,(R Z5556 u120 120),Z871,Z871⟩,⟨(R Z1843 u44 44),Z6813,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2758,Z7625,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4505 u100 100) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5809 u124 124),Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z6915,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z4964 u91 91) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),Z6162,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R Z7071 u80 80),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,Z3469⟩,⟨⟨Z621,(R Z5337 u120 120),Z621,Z621⟩,⟨Z1659,Z6719,Z1659,Z1659⟩,⟨Z2593,Z7272,Z2593,Z2593⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4112 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,(R (R Z5670 u100 100) u124 124),Z910,Z910⟩,⟨Z1909,Z6839,Z1909,Z1909⟩,⟨Z2826,Z7746,Z2826,Z2826⟩⟩,⟨⟨Z285,(R Z4610 u120 120),Z285,Z285⟩,⟨Z1105,(R Z5845 u124 124),Z1105,Z1105⟩,⟨(R Z2078 u100 100),Z6965,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u65 Z431 65),(R Z5033 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),Z6362,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2382 126),Z7132,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3522⟩,⟨⟨Z653,(R Z5395 u124 124),Z653,Z653⟩,⟨Z1724,Z6740,Z1724,Z1724⟩,⟨Z2634,Z7338,Z2634,Z2634⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4256 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R (R Z5703 u100 100) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6871 u111 111),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z2887 64),Z7822,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4666 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5970 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z7020,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3357⟩,⟨⟨Z486,(R (R Z5220 u91 91) u124 124),Z486,Z486⟩,⟨Z1461,Z6494,Z1461,Z1461⟩,⟨Z2454,Z7176,Z2454,Z2454⟩,Z3570⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5451 u91 91) u100 100) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1762 u100 100),Z6757,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2659,(R Z7463 u80 80),Z2659,Z2659⟩,Z3775⟩⟩,⟨⟨⟨Z88,(R (R Z4363 u91 91) u124 124),Z88,Z88⟩,⟨(R u84 Z1017 84),(R Z5759 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1975,Z6894,Z1975,Z1975⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z333 71),(R Z4715 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),Z6050,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2177 108),(R Z7050 u111 111),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3427⟩,⟨⟨(R u12 Z547 12),(R Z5296 u124 124),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1577 u32 32) u63 63),Z6622,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u121 Z2544 121),Z7220,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3633⟩,⟨⟨(R Z782 u32 32),(R (R Z5497 u91 91) u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1813 u100 100),(R Z6785 u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2680,Z7559,Z2680,Z2680⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z891 84),(R Z5569 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1879,Z6818,Z1879,Z1879⟩,⟨(R Z2767 u125 125),Z7665,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4518,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R Z5820 u120 120),Z1075,Z1075⟩,⟨Z2041,Z6922,Z2041,Z2041⟩,(R u64 Z3076 64)⟩,⟨⟨(R u1 Z389 1),(R Z4994 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z6202,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,(R Z7075 u80 80),Z2310,Z2310⟩,Z3473⟩,⟨⟨Z629,(R Z5358 u100 100),Z629,Z629⟩,⟨(R u65 Z1689 65),Z6725,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z7277,Z2605,Z2605⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4192,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R (R Z5685 u100 100) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1920,(R Z6845 u111 111),Z1920,Z1920⟩,⟨(R Z2850 u63 63),Z7754,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z290,Z4628,Z290,Z290⟩,⟨Z1114,(R Z5854 u120 120),Z1114,Z1114⟩,⟨Z2083,Z6975,Z2083,Z2083⟩,Z3317⟩,⟨⟨(R u12 Z452 12),(R Z5044 u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1349,(R Z6390 u111 111),Z1349,Z1349⟩,⟨(R u126 Z2390 126),Z7145,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3531⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5405 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1735,(R Z6745 u111 111),Z1735,Z1735⟩,⟨Z2643,(R Z7413 u80 80),Z2643,Z2643⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4301 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1005 84),(R Z5722 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1954,(R Z6881 u111 111),Z1954,Z1954⟩,⟨Z2897,Z7835,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z320 71),(R Z4684 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5990,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z7037,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨(R Z490 u76 76),(R (R Z5255 u100 100) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1484,(R Z6522 u111 111),Z1484,Z1484⟩,⟨(R u64 Z2474 64),(R Z7194 u80 80),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R Z5468 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1767,Z6762,Z1767,Z1767⟩,⟨Z2663,(R Z7469 u80 80),Z2663,Z2663⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4392,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1021 84),(R Z5776 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1984 7),Z6899,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4724 u120 120) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u32 32),Z6074,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2207,Z7056,Z2207,Z2207⟩,Z3441⟩,⟨⟨(R u12 Z552 12),(R Z5305 u124 124),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u96 Z1582 96),(R Z6642 u111 111),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2551 121),Z7240,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3644⟩,⟨⟨(R u1 Z823 1),(R (R Z5504 u91 91) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R (R Z6790 u80 80) u111 111),Z1817,Z1817⟩,⟨(R u84 Z2696 84),Z7589,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3966 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R Z5578 u120 120),Z899,Z899⟩,⟨Z1897,Z6824,Z1897,Z1897⟩,⟨(R u126 Z2803 126),(R Z7679 u111 111),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z262,(R Z4547 u124 124),Z262,Z262⟩,⟨Z1082,(R Z5829 u120 120),Z1082,Z1082⟩,⟨Z2049,Z6926,Z2049,Z2049⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z415 65),(R Z5009 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6246,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7083,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z641,(R Z5371 u124 124),Z641,Z641⟩,⟨(R u65 Z1698 65),Z6732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z7295 u80 80),Z2611,Z2611⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R (R Z5691 u100 100) u124 124),Z943,Z943⟩,⟨Z1924,(R Z6860 u111 111),Z1924,Z1924⟩,⟨(R u127 Z2865 127),Z7801,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z296,(R Z4641 u124 124),Z296,Z296⟩,⟨(R Z1124 u94 94),(R (R Z5860 u120 120) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2097 57),Z6990,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3322⟩,⟨⟨Z459,(R Z5051 u120 120),Z459,Z459⟩,⟨Z1365,Z6418,Z1365,Z1365⟩,⟨Z2396,Z7153,Z2396,Z2396⟩,Z3546⟩,⟨⟨Z683,(R Z5412 u120 120),Z683,Z683⟩,⟨Z1746,(R Z6749 u80 80),Z1746,Z1746⟩,⟨Z2647,(R Z7436 u80 80),Z2647,Z2647⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4307 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1009 84),(R Z5735 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1963,(R Z6886 u80 80),Z1963,Z1963⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z325 71),(R Z4688 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z6010,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7041,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3382⟩,⟨⟨(R u12 Z496 12),Z5270,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6542,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7203,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩,⟨⟨(R u7 Z725 7),(R (R Z5478 u91 91) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,Z6772,Z1773,Z1773⟩,⟨Z2667,Z7491,Z2667,Z2667⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4412 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z5783 u120 120),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6904,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z341 7),(R Z4937 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6106,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u108 Z2217 108),Z7061,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3447⟩,⟨⟨(R u12 Z560 12),(R (R Z5315 u91 91) u100 100),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u127 Z1594 127),Z6686,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2570,Z7250,Z2570,Z2570⟩,Z3651⟩,⟨⟨(R u65 Z847 65),(R Z5527 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,Z6798,Z1824,Z1824⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7594 u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R (R Z5660 u100 100) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,Z6832,Z1902,Z1902⟩,⟨(R u126 Z2816 126),Z7716,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,(R Z4580 u120 120),Z269,Z269⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5835 u120 120) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2055,(R Z6937 u80 80),Z2055,Z2055⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z5019 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R Z6342 u80 80),Z1322,Z1322⟩,⟨(R Z2346 u125 125),Z7102,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3505⟩,⟨⟨Z649,(R Z5387 u120 120),Z649,Z649⟩,⟨(R u65 Z1704 65),Z6736,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z7320,Z2620,Z2620⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4244 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R (R Z5696 u100 100) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,(R Z6866 u111 111),Z1937,Z1937⟩,⟨(R u64 Z2883 64),Z7810,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4660,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5869 u120 120) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z6999,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3337⟩,⟨⟨Z476,(R Z5205 u120 120),Z476,Z476⟩,⟨(R u12 Z1404 12),Z6442,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2424 u63 63),(R Z7160 u111 111),(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3564⟩,⟨⟨(R Z703 u94 94),(R Z5425 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,Z6753,Z1758,Z1758⟩,⟨Z2655,(R Z7448 u80 80),Z2655,Z2655⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4358 u91 91) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R Z5745 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1971,Z6890,Z1971,Z1971⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z329 71),(R Z4704 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z6030,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2164 108),Z7045,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3388⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5283 u124 124),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1553,Z6594,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z7213,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3610⟩,⟨⟨(R u12 Z759 12),(R (R Z5491 u91 91) u120 120),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1791,(R Z6779 u80 80),Z1791,Z1791⟩,⟨Z2672,Z7520,Z2672,Z2672⟩,Z3806⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4477 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,(R Z5794 u124 124),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6908,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z361 71),(R Z4950 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z6130,Z1235,Z1235⟩,⟨(R u108 Z2225 108),Z7066,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3454⟩,⟨⟨(R (R u12 Z571 12) u44 44),(R Z5321 u91 91),(R (R u12 Z571 12) u44 44),(R (R u12 Z571 12) u44 44)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z6714,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7267,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u65 Z854 65),(R Z5539 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z6807,Z1831,Z1831⟩,⟨Z2748,Z7610,Z2748,Z2748⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5557 u124 124),Z882,Z882⟩,⟨Z1871,(R Z6815 u111 111),Z1871,Z1871⟩,⟨Z2761,Z7636,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4506 u100 100) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z5811 u120 120),Z1072,Z1072⟩,⟨(R u71 Z2019 71),(R Z6917 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z370 71),(R Z4976 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R Z6174 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z7072 u80 80),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,Z3470⟩,⟨⟨Z625,(R Z5338 u124 124),Z625,Z625⟩,⟨(R u1 Z1663 1),Z6720,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z7273,Z2598,Z2598⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4114 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,(R (R Z5677 u100 100) u120 120),Z915,Z915⟩,⟨Z1911,Z6840,Z1911,Z1911⟩,⟨Z2832,Z7747,Z2832,Z2832⟩⟩,⟨⟨Z287,(R Z4614 u124 124),Z287,Z287⟩,⟨Z1108,(R Z5847 u120 120),Z1108,Z1108⟩,⟨(R (R Z2079 u100 100) u120 120),Z6969,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z436,(R Z5034 u124 124),Z436,Z436⟩,⟨(R Z1340 u94 94),Z6370,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2384 126),Z7135,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3524⟩,⟨⟨Z654,(R Z5400 u120 120),Z654,Z654⟩,⟨Z1726,Z6741,Z1726,Z1726⟩,⟨Z2635,Z7341,Z2635,Z2635⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4260,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),(R (R (R Z5705 u100 100) u120 120) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1951,Z6872,Z1951,Z1951⟩,⟨Z2888,Z7825,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z317 7),(R Z4667 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5974,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z7022,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359⟩,⟨⟨(R Z487 u76 76),Z5231,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6502,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u64 Z2462 64),Z7181,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3572⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5452 u91 91) u100 100) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z6758,Z1763,Z1763⟩,⟨Z2660,(R (R Z7465 u80 80) u111 111),Z2660,Z2660⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4364 u91 91) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1018 84),(R Z5766 u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1976,Z6895,Z1976,Z1976⟩,(R u121 Z2956 121)⟩,⟨⟨Z334,(R Z4716 u124 124),Z334,Z334⟩,⟨Z1182,Z6054,Z1182,Z1182⟩,⟨Z2187,Z7051,Z2187,Z2187⟩,Z3430⟩,⟨⟨(R u12 Z548 12),(R Z5300 u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1578 u32 32) u63 63),Z6626,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u121 Z2547 121),Z7227,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩,⟨⟨Z811,(R (R Z5500 u91 91) u120 120),Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z6786 u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2683,Z7568,Z2683,Z2683⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),Z5573,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,Z6819,Z1893,Z1893⟩,⟨(R Z2769 u125 125),Z7671,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4526,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5821 u124 124),Z1076,Z1076⟩,⟨Z2042,Z6923,Z2042,Z2042⟩,(R u64 Z3089 64)⟩,⟨⟨(R u1 Z392 1),(R Z4997 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u91 91),Z6206,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7077 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3488⟩,⟨⟨Z631,(R (R Z5360 u100 100) u120 120),Z631,Z631⟩,⟨(R u65 Z1692 65),(R Z6728 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z7281,Z2607,Z2607⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4196 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R Z5687 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1921,Z6846,Z1921,Z1921⟩,⟨(R Z2851 u63 63),Z7761,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z293,Z4636,Z293,Z293⟩,⟨Z1118,(R Z5855 u124 124),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z6976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨(R u12 Z453 12),(R Z5045 u124 124),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1358,Z6394,Z1358,Z1358⟩,⟨(R u126 Z2391 126),Z7146,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3533⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5406 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1736,Z6746,Z1736,Z1736⟩,⟨Z2644,(R Z7415 u80 80),Z2644,Z2644⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4303 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1006 84),(R Z5723 u124 124),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1956,Z6883,Z1956,Z1956⟩,⟨(R u57 Z2939 57),Z7842,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4685 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5998,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,(R Z7038 u80 80),Z2131,Z2131⟩,Z3376⟩,⟨⟨Z491,(R (R Z5256 u100 100) u124 124),Z491,Z491⟩,⟨Z1485,Z6526,Z1485,Z1485⟩,⟨(R u108 Z2491 108),(R Z7195 u80 80),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R (R Z5470 u91 91) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1768,Z6763,Z1768,Z1768⟩,⟨Z2664,(R (R Z7471 u80 80) u111 111),Z2664,Z2664⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4396,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1022 84),(R Z5777 u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1986 7),Z6900,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z338 7),Z4930,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6082,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2212 u44 44),Z7057,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3443⟩,⟨⟨(R u12 Z554 12),(R Z5307 u120 120),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z6646,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2556,Z7241,Z2556,Z2556⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5506 u91 91) u120 120) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z6791 u80 80),Z1819,Z1819⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7590,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3967 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R Z5579 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1898,(R Z6826 u111 111),Z1898,Z1898⟩,⟨(R u126 Z2806 126),Z7692,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z265,(R Z4548 u124 124),Z265,Z265⟩,⟨Z1088,(R Z5830 u124 124),Z1088,Z1088⟩,⟨Z2052,Z6927,Z2052,Z2052⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z418 65),(R Z5010 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6306 u80 80),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2342 u111 111) u125 125),Z7084,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3500⟩,⟨⟨Z644,Z5376,Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z6733 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2612,(R Z7296 u80 80),Z2612,Z2612⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4224,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),(R Z5693 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,Z6861,Z1925,Z1925⟩,⟨(R u127 Z2866 127),Z7803,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z297,(R Z4642 u124 124),Z297,Z297⟩,⟨(R Z1126 u94 94),(R Z5863 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2099 57),Z6993,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3325⟩,⟨⟨Z465,(R Z5052 u124 124),Z465,Z465⟩,⟨Z1394,Z6422,Z1394,Z1394⟩,⟨Z2402,(R Z7155 u111 111),Z2402,Z2402⟩,Z3547⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5413 u124 124),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1755,Z6750,Z1755,Z1755⟩,⟨Z2649,(R Z7437 u80 80),Z2649,Z2649⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4308 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R Z5736 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1966,Z6887,Z1966,Z1966⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z326 71),(R Z4699 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z6018 u111 111),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7042,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R u12 Z499 12),(R Z5274 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6550,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z7204,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3596⟩,⟨⟨(R u71 Z742 71),(R (R Z5479 u91 91) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z6773,Z1787,Z1787⟩,⟨Z2668,Z7505,Z2668,Z2668⟩,Z3801⟩⟩,⟨⟨⟨Z141,(R Z4414 u124 124),Z141,Z141⟩,⟨Z1038,(R Z5784 u124 124),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z6905,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z342 7),(R Z4940 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),Z6114,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2219 108),Z7062,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3449⟩,⟨⟨(R u12 Z563 12),(R Z5316 u91 91),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u127 Z1595 127),(R Z6702 u111 111),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2576,Z7252,Z2576,Z2576⟩,Z3652⟩,⟨⟨(R u65 Z849 65),(R Z5528 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,Z6799,Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),Z7595,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4102,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z905 84),(R (R Z5661 u100 100) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1903,Z6834,Z1903,Z1903⟩,⟨(R u126 Z2818 126),Z7736,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,(R Z4582 u124 124),Z270,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5840 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2058,(R Z6941 u80 80),Z2058,Z2058⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z427 65),(R Z5026 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,Z6350,Z1328,Z1328⟩,⟨(R (R Z2347 u111 111) u125 125),Z7107,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3506⟩,⟨⟨Z650,(R Z5388 u124 124),Z650,Z650⟩,⟨Z1706,Z6737,Z1706,Z1706⟩,⟨Z2623,Z7322,Z2623,Z2623⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4246 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R (R Z5699 u100 100) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6867,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2884,(R Z7815 u111 111),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z306 7),(R Z4662 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5954,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z7003,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351⟩,⟨⟨Z483,(R Z5206 u124 124),Z483,Z483⟩,⟨(R u12 Z1410 12),Z6446,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2425 u63 63),Z7161,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3566⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5428 u91 91) u120 120),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1759 u100 100),Z6754,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2656,(R Z7451 u80 80),Z2656,Z2656⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4359 u91 91) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1014 84),(R Z5747 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1972,Z6891,Z1972,Z1972⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z330 71),(R Z4711 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z6034,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2166 108),Z7046,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3390⟩,⟨⟨(R Z541 u76 76),(R Z5289 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1564,Z6602,Z1564,Z1564⟩,⟨(R u121 Z2538 121),Z7215,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3611⟩,⟨⟨(R u12 Z769 12),(R (R Z5492 u91 91) u124 124),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1802,(R Z6780 u80 80),Z1802,Z1802⟩,⟨Z2674,Z7526,Z2674,Z2674⟩,Z3808⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4502 u100 100) u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1049,(R Z5804 u120 120),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z6909,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z363 71),(R Z4959 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z6138,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,(R Z7068 u80 80),Z2235,Z2235⟩,Z3455⟩,⟨⟨Z599,(R Z5322 u91 91),Z599,Z599⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z6716 u80 80),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7269 u111 111),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R u65 Z856 65),(R Z5540 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z6808,Z1834,Z1834⟩,⟨Z2749,Z7612,Z2749,Z2749⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,(R Z5563 u120 120),Z883,Z883⟩,⟨Z1873,Z6816,Z1873,Z1873⟩,⟨Z2764,Z7641,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4507 u100 100) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,(R Z5812 u124 124),Z1073,Z1073⟩,⟨(R u71 Z2022 71),Z6919,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z386 u80 80),(R Z4977 u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1271 121),Z6178,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R Z7073 u80 80),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,Z3471⟩,⟨⟨Z626,(R Z5356 u100 100),Z626,Z626⟩,⟨(R u1 Z1666 1),Z6721,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,(R Z7275 u111 111),Z2599,Z2599⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4115 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R Z5678 u100 100) u124 124),Z917,Z917⟩,⟨Z1914,Z6841,Z1914,Z1914⟩,⟨Z2838,Z7749,Z2838,Z2838⟩⟩,⟨⟨Z288,(R Z4615 u124 124),Z288,Z288⟩,⟨Z1109,(R Z5848 u124 124),Z1109,Z1109⟩,⟨(R (R Z2081 u100 100) u120 120),Z6972,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z440,(R Z5039 u120 120),Z440,Z440⟩,⟨Z1346,Z6374,Z1346,Z1346⟩,⟨(R u126 Z2386 126),Z7139,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3527⟩,⟨⟨Z657,(R Z5401 u124 124),Z657,Z657⟩,⟨Z1729,Z6742,Z1729,Z1729⟩,⟨Z2637,Z7342,Z2637,Z2637⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4268 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1003 84),(R Z5714 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1952,(R Z6875 u111 111),Z1952,Z1952⟩,⟨(R u64 Z2895 64),(R Z7830 u111 111),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4668 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),Z5978,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z7028 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372⟩,⟨⟨(R Z488 u76 76),(R Z5232 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6506,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,(R Z7191 u80 80),Z2463,Z2463⟩,Z3574⟩,⟨⟨(R u7 Z714 7),(R (R Z5461 u91 91) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1764 u100 100),Z6759,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2661,(R Z7466 u80 80),Z2661,Z2661⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1019 84),(R Z5771 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1977,Z6896,Z1977,Z1977⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z4722 u120 120) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6058,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2189,Z7052,Z2189,Z2189⟩,Z3433⟩,⟨⟨(R u12 Z549 12),(R Z5301 u124 124),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R Z1579 u63 63),Z6630,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2548 121),Z7231,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩,⟨⟨(R u1 Z814 1),(R (R Z5501 u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),(R Z6787 u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2689 u20 20),Z7578,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),(R Z5574 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,Z6822,Z1894,Z1894⟩,⟨(R Z2770 u125 125),Z7673,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4543 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5825 u120 120),Z1077,Z1077⟩,⟨Z2044,Z6924,Z2044,Z2044⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u1 Z396 1),(R (R Z4999 u100 100) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,Z6214,Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7079 u80 80) u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3489⟩,⟨⟨Z632,(R (R Z5361 u100 100) u124 124),Z632,Z632⟩,⟨(R u65 Z1694 65),Z6729,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R Z7290 u111 111),Z2608,Z2608⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4216,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R Z5688 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1922,Z6856,Z1922,Z1922⟩,⟨(R u127 Z2862 127),Z7797,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z294,(R Z4639 u120 120),Z294,Z294⟩,⟨Z1121,(R Z5857 u120 120),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z6977,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R u12 Z454 12),(R Z5048 u120 120),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1363,Z6406,Z1363,Z1363⟩,⟨(R u126 Z2393 126),Z7147,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3534⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5409 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,Z6747,Z1743,Z1743⟩,⟨Z2645,(R Z7416 u80 80),Z2645,Z2645⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4304 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),(R Z5729 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,Z6884,Z1957,Z1957⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z322 71),(R Z4686 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z6002,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z7039,Z2136,Z2136⟩,Z3378⟩,⟨⟨(R Z492 u76 76),(R Z5265 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1487,Z6530,Z1487,Z1487⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R Z7197 u80 80),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,Z3593⟩,⟨⟨(R u7 Z722 7),(R (R Z5471 u91 91) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,Z6765,Z1770,Z1770⟩,⟨Z2665,(R Z7472 u80 80),Z2665,Z2665⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4408,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5780 u120 120),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6901,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z339 7),(R Z4934 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1210 96),(R Z6090 u111 111),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2213 u44 44),Z7058,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3445⟩,⟨⟨(R u12 Z557 12),(R Z5308 u124 124),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z6654,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2560,Z7246,Z2560,Z2560⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R Z5524 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,Z6793,Z1821,Z1821⟩,⟨Z2719,Z7591,Z2719,Z2719⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4056,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R Z5582 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1899,Z6827,Z1899,Z1899⟩,⟨(R u126 Z2807 126),Z7706,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z267,Z4570,Z267,Z267⟩,⟨(R Z1097 u30 30),(R Z5832 u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2053,Z6931,Z2053,Z2053⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z421 65),Z5015,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6322 u80 80),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2344 u111 111) u125 125),Z7090,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3501⟩,⟨⟨Z646,(R Z5379 u120 120),Z646,Z646⟩,⟨(R u65 Z1701 65),Z6734,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z7298 u80 80),Z2613,Z2613⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4228,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R Z5694 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,Z6863,Z1928,Z1928⟩,⟨(R u127 Z2868 127),Z7806,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z298,(R Z4643 u124 124),Z298,Z298⟩,⟨(R Z1127 u94 94),(R Z5864 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2100 57),Z6995,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3326⟩,⟨⟨Z472,(R (R Z5054 u120 120) u124 124),Z472,Z472⟩,⟨(R u12 Z1397 12),Z6430,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2412,Z7156,Z2412,Z2412⟩,Z3550⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5415 u120 120) u124 124),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1756,Z6751,Z1756,Z1756⟩,⟨Z2651,(R Z7445 u80 80),Z2651,Z2651⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4316 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1011 84),(R Z5741 u124 124),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1968,Z6888,Z1968,Z1968⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z327 71),(R Z4702 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z6022,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7043,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3385⟩,⟨⟨(R u12 Z503 12),(R Z5275 u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6562,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z7207,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3606⟩,⟨⟨(R u71 Z745 71),(R (R Z5485 u91 91) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z6774,Z1788,Z1788⟩,⟨Z2669,Z7507,Z2669,Z2669⟩,Z3803⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4415 u124 124),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1041,(R (R Z5786 u120 120) u124 124),Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z6906,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3018⟩,⟨⟨(R u7 Z343 7),Z4946,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1222 96),Z6122,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u108 Z2223 108),Z7063,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3451⟩,⟨⟨(R (R u12 Z569 12) u44 44),(R Z5318 u91 91),(R (R u12 Z569 12) u44 44),(R (R u12 Z569 12) u44 44)⟩,⟨(R u96 Z1637 96),Z6710,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7255,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3656⟩,⟨⟨(R u65 Z851 65),(R (R Z5529 u100 100) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,Z6804,Z1828,Z1828⟩,⟨(R (R Z2743 u54 54) u61 61),Z7596,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R Z5667 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1905,(R Z6836 u111 111),Z1905,Z1905⟩,⟨(R Z2821 u120 120),Z7742,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z271,(R Z4583 u124 124),Z271,Z271⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5841 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2071,Z6957,Z2071,Z2071⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z5027 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),Z6354,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2377 126),Z7113,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3517⟩,⟨⟨Z651,Z5393,Z651,Z651⟩,⟨Z1712,Z6738,Z1712,Z1712⟩,⟨Z2629,Z7332,Z2629,Z2629⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4247 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R (R Z5700 u100 100) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6868,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2885,Z7817,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z309 7),(R Z4663 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5958,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7014,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352⟩,⟨⟨Z484,(R Z5218 u91 91),Z484,Z484⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6450,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2426 u63 63),Z7165,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3568⟩,⟨⟨Z705,(R (R Z5429 u91 91) u124 124),Z705,Z705⟩,⟨(R Z1760 u100 100),Z6755,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2657,(R Z7461 u80 80),Z2657,Z2657⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4360 u91 91) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1015 84),(R Z5748 u124 124),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1973,Z6892,Z1973,Z1973⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z331 71),(R Z4712 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z6042 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2173 108),Z7047,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3415⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5290 u124 124),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1565,Z6610,Z1565,Z1565⟩,⟨(R u121 Z2541 121),Z7217,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨(R u12 Z771 12),(R Z5494 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1805,(R Z6782 u80 80),Z1805,Z1805⟩,⟨Z2677,Z7547,Z2677,Z2677⟩,Z3809⟩⟩,⟨⟨⟨Z194,(R (R Z4503 u100 100) u120 120),Z194,Z194⟩,⟨Z1056,(R Z5805 u124 124),Z1056,Z1056⟩,⟨(R u71 Z2010 71),Z6910,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z364 71),(R Z4961 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),Z6142,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u111 111),(R Z7069 u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3456⟩,⟨⟨Z609,(R (R Z5324 u91 91) u120 120),Z609,Z609⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6717,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2589,Z7270,Z2589,Z2589⟩,Z3666⟩,⟨⟨Z864,(R Z5548 u120 120),Z864,Z864⟩,⟨Z1837,Z6810,Z1837,Z1837⟩,⟨Z2755,Z7621,Z2755,Z2755⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31542 ok31542)
