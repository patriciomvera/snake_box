import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s36763 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 8191210134026410508308) (lf 90117)) (node (lf 10671579287) (lf 1116992772206690358) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309471) (lf 8265096193911231774748) (lf 105015911309471) (lf 105015911309471)) (node (lf 794709) (lf 8486457146985404858440) (lf 794709) (lf 794709))) (node (node (lf 79791760605869320014209030) (lf 3178833) (lf 828753601639006240) (lf 79791760605869320014209030)) (node (lf 56628540203047) (lf 1117004865827602443) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 1008918473160097832) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1103463281961631756) (lf 1892455) (lf 1892455))) (node (node (lf 10403094675) (lf 1143997877296545816) (lf 999906881764573252) (lf 10403094675)) (node (lf 8707709976289488437388) (lf 837753097467265048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 981886979388424244) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 828752500516749320) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393365) (lf 136347495235595) (lf 12416393365) (lf 12416393365)) (node (lf 105015642841239) (lf 9372062965723380514840) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916691) (lf 9150611981338590085174) (lf 14295916691) (lf 14295916691)) (node (lf 141304358756543) (lf 6493947545257412608012) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597573) (lf 3375405) (lf 828753600967917590) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 1008908580441292858) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421881) (lf 9372062967922403770396) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321423) (lf 8486457149184428113996) (lf 15101321423) (lf 15101321423))) (node (node (lf 1155085) (lf 3309935) (lf 7010510435711887654948) (lf 1155085)) (node (lf 3288670247) (lf 1008926172627337306) (lf 3288670247) (lf 3288670247)) (node (lf 12027628456416746422278) (lf 1035951066443415592) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365720617126) (lf 6124949611188743929864) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 83418980732527781374738436) (lf 900805692213133323) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 954846689523826712) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323533) (lf 981901273039798324) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 828755799051681800) (lf 2007267) (lf 2007267))) (node (node (lf 120409073885339) (lf 981879286095626284) (lf 120409073885339) (lf 120409073885339)) (node (lf 136352328261814) (lf 918820090991247388) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023647) (lf 8265096210403906191418) (lf 2023647) (lf 2023647)) (node (lf 3162371) (lf 6272640659568023879692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 6272613645666841002010) (lf 4630585349)) (node (lf 1335331) (lf 981890281211904064) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545776) (lf 139646432870440) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457250336) (lf 8486484175180238897236) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 385041) (lf 3441023) (lf 8191120071929467584550) (lf 385041)) (node (lf 12550791339) (lf 1117015862219309152) (lf 12550791339) (lf 12550791339)) (node (lf 44535120453701) (lf 7822257251347178405932) (lf 44535120453701) (lf 44535120453701)) (node (lf 8120999977) (lf 7453151213295266594824) (lf 8120999977) (lf 8120999977))) (node (node (lf 10256632915856673923078) (lf 1116978477548142603) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 91880723694654925561987088) (lf 8412553050711841521688) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7449731143) (lf 1117019159478976564) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 1071957875511640072) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214830101) (lf 112159514787892) (lf 2214830101) (lf 2214830101)) (node (lf 855787295844221098) (lf 9371765730346996776988) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843401) (lf 7822320312737077985344) (lf 1843401) (lf 1843401)) (node (lf 3211529) (lf 7305586274501646270484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3522881) (lf 6494019610548032061466) (lf 1105927)) (node (lf 29140078370853) (lf 1035937872303685643) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 1116994970222805032) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 9150612001129799385178) (lf 15369789603) (lf 15369789603))) (node (node (lf 927837191354269830) (lf 83572212269080) (lf 7674755353052736733222) (lf 927837191354269830)) (node (lf 103915460059301) (lf 1144050654123114616) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399365) (lf 9150539918246993887276) (lf 14027399365) (lf 14027399365)) (node (lf 130857723052202) (lf 6125012661583527231496) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1261021641035644936) (lf 109960491499560) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 837769598262853778) (lf 9371846792941266337816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436448841) (lf 8412634131997808754742) (lf 5436448841) (lf 5436448841)) (node (lf 17249018041) (lf 6051198665889813790732) (lf 17249018041) (lf 17249018041))) (node (node (lf 846764701413179532) (lf 139646432870411) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823350956087) (lf 8486367050803601473564) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117015867118911640) (lf 8486511185782886891584) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3326223) (lf 8191075026037589147668) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 8191246162823429537812) (lf 548871)) (node (lf 14966579351) (lf 864793387331960843) (lf 14966579351) (lf 14966579351)) (node (lf 140200551833759) (lf 9371900838335818137628) (lf 140200551833759) (lf 140200551833759)) (node (lf 696349) (lf 8486484168583169130568) (lf 696349) (lf 696349))) (node (node (lf 900803497552822404) (lf 3342673) (lf 7305703374689027883040) (lf 900803497552822404)) (node (lf 88859811120685952419553286) (lf 981901273039798283) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907571875973) (lf 981901273039798312) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 1103503964429336596) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013723795) (lf 774704907143184412) (lf 1071965575314260038) (lf 12013723795)) (node (lf 4228259887) (lf 954846689523728408) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 954868679756480564) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452463) (lf 7674584199774221926408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393353) (lf 94561490010123) (lf 12416393353) (lf 12416393353)) (node (lf 135802505322647) (lf 837755296490520604) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569923) (lf 7822284280641524072506) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708850118878) (lf 7453178237092054122508) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1597575) (lf 3178801) (lf 8191102048734865047574) (lf 1597575)) (node (lf 106113677910169) (lf 1035930175722176523) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744825) (lf 1026915279751708712) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070927) (lf 8412697194487219961932) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 828755800930730020) (lf 81000833945388945089052676)) (node (lf 2751766537) (lf 1035947767908483083) (lf 2751766537) (lf 2751766537)) (node (lf 12027736546106338197510) (lf 1117018059967332392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913040457) (lf 7010393326728413020168) (lf 6913040457) (lf 6913040457))) (node (node (lf 117108525703317) (lf 954848891969896476) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 1116976278525083672) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027697804) (lf 1117009263874179124) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023635) (lf 8191120055436793167880) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 1026915282369413164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136352328261784) (lf 1026906483658752028) (lf 136352328261784) (lf 136352328261784)) (node (lf 2023575) (lf 8265123232001670463546) (lf 2023575) (lf 2023575)) (node (lf 3227907) (lf 828759097855049740) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 7305631313796454940698) (lf 4630683653)) (node (lf 11208532131) (lf 1035933474257109003) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 954863182198259752) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345490641) (lf 8486511196778003169364) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 647199) (lf 112159246352395) (lf 7453277330577507614758) (lf 647199)) (node (lf 26941055131685) (lf 1035953267949748324) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 7822284272944942678060) (lf 44535120453641) (lf 44535120453641)) (node (lf 598057) (lf 5903633718300100444168) (lf 598057) (lf 598057))) (node (node (lf 100615985504407) (lf 94560953106443) (lf 100615985504407) (lf 100615985504407)) (node (lf 105564995961004) (lf 7379562404179991855128) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966989007) (lf 8264979114614571089974) (lf 14966989007) (lf 14966989007)) (node (lf 17114800375) (lf 7305793433487435923464) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521223397525) (lf 119852807651339) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 7822257242551085383708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1646745) (lf 8412634137495366893632) (lf 1646745) (lf 1646745)) (node (lf 3326217) (lf 6272586620770541846548) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3342661) (lf 828759098794573850) (lf 581639)) (node (lf 125905692565667) (lf 1144024265575612488) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734143692867) (lf 1008911876090232872) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859779) (lf 9150612004428334268512) (lf 1859779) (lf 1859779))) (node (node (lf 5435957261) (lf 864774700667502616) (lf 855785096081817648) (lf 5435957261)) (node (lf 103915728511141) (lf 6862891440528599253016) (lf 103915728511141) (lf 103915728511141)) (node (lf 936859236700815496) (lf 8412724198492798189612) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941709) (lf 7453178234893030866952) (lf 1941709) (lf 1941709))) (node (node (lf 10268893333) (lf 116557561364520) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 8043735262827291246616) (lf 1499191) (lf 1499191)) (node (lf 101553310987325458780586000) (lf 8412670160794827784246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105533) (lf 828743704692031500) (lf 2105533) (lf 2105533))) (node (node (lf 4228128799) (lf 864791188308672523) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608588390430) (lf 7822320292945868685340) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245066955) (lf 9371972915721065496640) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 6494001592850987663380) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 7010456384819777716246) (lf 286739)) (node (lf 35736342749209) (lf 918836583665713163) (lf 35736342749209) (lf 35736342749209)) (node (lf 9371810785588751483038) (lf 8412724189696705167388) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701855) (lf 9371954905720602493000) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 106507) (lf 3277151) (lf 7305766425083811184672) (lf 106507)) (node (lf 1035923583015338118) (lf 1035944471588290644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377182341) (lf 1117009263874179112) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 1103489671851704356) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7748434236364146507923) (lf 85771235524636) (lf 7674737355146901635140) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 1116976278524985368) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 1116998268757737524) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449747505) (lf 7010510420318724866056) (lf 7449747505) (lf 7449747505))) (node (node (lf 50031738724379) (lf 864785690750451723) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 981870486713860124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916741) (lf 8265042167208377647162) (lf 14295916741) (lf 14295916741)) (node (lf 1148553160883421374) (lf 6493974566855176880140) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1335443) (lf 3391797) (lf 7305766419586253045782) (lf 1335443)) (node (lf 123705863938201) (lf 1116994970222805003) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557171377) (lf 102258474123304) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612319) (lf 9150593979034708475980) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 112711552835717) (lf 3506553) (lf 7305703376888051138596) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 1117012563684425818) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893181639) (lf 954857684640104492) (lf 13893181639) (lf 13893181639)) (node (lf 843817) (lf 5903624711100845686792) (lf 843817) (lf 843817))) (node (node (lf 954848893111279762) (lf 981870490002604060) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3288719401) (lf 7379517368183718068248) (lf 3288719401) (lf 3288719401)) (node (lf 5436465227) (lf 1117012562409111604) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7453277314084833198088) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 1116987274916986924) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 6863008536317934354460) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14966907031) (lf 9150593969139103825978) (lf 14966907031) (lf 14966907031)) (node (lf 3318163) (lf 7305766414088694906892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3277119) (lf 828752501724708890) (lf 11074084997)) (node (lf 11476983971) (lf 918844284206678088) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1035927976698888232) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 9371972926716181774420) (lf 15101206689) (lf 15101206689))) (node (node (lf 1433739) (lf 702645106632753163) (lf 891813892429758502) (lf 1433739)) (node (lf 11068262641749675245580) (lf 1144039659006836836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 4899512329) (lf 9150485875051465343020) (lf 4899512329) (lf 4899512329)) (node (lf 16040960171) (lf 6493929528659879837704) (lf 16040960171) (lf 16040960171))) (node (node (lf 12282159251) (lf 9328558120) (lf 12282159251) (lf 12282159251)) (node (lf 3691421747) (lf 9150449835259330035736) (lf 3691421747) (lf 3691421747)) (node (lf 16040714443) (lf 8265006136212335362102) (lf 16040714443) (lf 16040714443)) (node (lf 17114783975) (lf 7674737322161552801800) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521223348365) (lf 125351036878859) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559213) (lf 8486340029205837201436) (lf 12953559213) (lf 12953559213)) (node (lf 15101239449) (lf 8412670166292385923136) (lf 15101239449) (lf 15101239449)) (node (lf 3260685) (lf 6051252713483388846100) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3260743) (lf 7453376403172240179226) (lf 1630343)) (node (lf 1026915284114751620) (lf 981896874993221643) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926090784102505085681668) (lf 1144019866924613672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603336999258325028) (lf 9372063005305799114848) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288604689) (lf 954846692946640920) (lf 7674737344151785357360) (lf 3288604689)) (node (lf 130304007577741) (lf 8043483061248158040088) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175256455500754599946) (lf 9150611975841031946284) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906480301) (lf 828750301493461000) (lf 15906480301) (lf 15906480301))) (node (node (lf 101715094462601) (lf 123151745089547) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091763) (lf 9371900836136794882072) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912791199944) (lf 8265123229802647207990) (lf 114912791199944) (lf 114912791199944)) (node (lf 140753864851644) (lf 7453151215494289850380) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 6375596059) (lf 954863182198259723) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405471) (lf 9371846795140289593372) (lf 106115691405471) (lf 106115691405471)) (node (lf 122060489244826) (lf 8043699260418551283784) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326231) (lf 8191102047635353419796) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 7305631311597431685142) (lf 1106053)) (node (lf 35736342700049) (lf 954865384912748602) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 8486529180390187106332) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 9372062992111659581512) (lf 15101321435) (lf 15101321435))) (node (node (lf 1155211) (lf 3514795) (lf 7674737335355692335136) (lf 1155211)) (node (lf 26940786663461) (lf 1117009265149542484) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 1035947767908483112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846534) (lf 5534653800828964536328) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46731190542357) (lf 837755301926486044) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 8412490000317058220056) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 1117002666804314164) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 7674593206973476683784) (lf 974899) (lf 974899))) (node (node (lf 102815008792731) (lf 954857688062918700) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184567) (lf 7822194192156302082076) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098995421161226388) (lf 8412634134196832010298) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018081) (lf 6272631652368769122316) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3522869) (lf 7674737329858134196246) (lf 1089541)) (node (lf 1008894837821505688) (lf 900825487650652224) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695665) (lf 123151745187880) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 9150621000632472748108) (lf 1843297) (lf 1843297))) (node (node (lf 918828891447050372) (lf 3416479) (lf 7674755351953225105444) (lf 918828891447050372)) (node (lf 102815948431523) (lf 1035951068658057312) (lf 102815948431523) (lf 102815948431523)) (node (lf 15503777987) (lf 1144008871808237612) (lf 15503777987) (lf 15503777987)) (node (lf 991333) (lf 828743704423596040) (lf 991333) (lf 991333))) (node (node (lf 1237015) (lf 1026906486276390940) (lf 1237015) (lf 1237015)) (node (lf 35737416605713) (lf 7379535382582227583000) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 1144037459110920244) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 891813890416492552) (lf 2007253) (lf 2007253))) (node (node (lf 15944730714125) (lf 105557411659787) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559963) (lf 8043600157037493141532) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843413) (lf 9371972912422530613306) (lf 1843413) (lf 1843413)) (node (lf 3514795) (lf 5903633724897170210836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 7010510430214329516058) (lf 13221601413)) (node (lf 15235113123) (lf 981894679258415176) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 918836583665713192) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 8486511200076538052698) (lf 1859683) (lf 1859683))) (node (node (lf 1695879) (lf 83572212170776) (lf 1071957877524906022) (lf 1695879)) (node (lf 1351106279510409228) (lf 1144040757645852683) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 110514274869385) (lf 8043735273822407524396) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040681643) (lf 7453160220494521352200) (lf 16040681643) (lf 16040681643))) (node (node (lf 18143619768341) (lf 102263909990440) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388643) (lf 8043681219631762702360) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 9150485880549023481910) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 8191264170624869285896) (lf 16577781943) (lf 16577781943))) (node (node (lf 720662262378037388) (lf 126453166161972) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 7822284264148849655836) (lf 1564735) (lf 1564735)) (node (lf 16711950537) (lf 8265123235300205346880) (lf 16711950537) (lf 16711950537)) (node (lf 3211535) (lf 828750302298767380) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79790579942186610048679940) (lf 3195211) (lf 6493992592248802672672) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 1026932874287022156) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 1026930672914726952) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260004) (lf 1103463281693196296) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1543675923) (lf 1008889885857349643) (lf 936853188446388286) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 9371648634557661675544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980291) (lf 1008906378532012084) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 8191075019440519381000) (lf 8523735119) (lf 8523735119))) (node (node (lf 101715631349909) (lf 126452897726504) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091735) (lf 9371954879332323426328) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728595) (lf 8412724203990356328502) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 6272568601973985820684) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805829787) (lf 1008906381418037302) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117047) (lf 8412634117704157593628) (lf 140200686117047) (lf 140200686117047)) (node (lf 794715) (lf 9371864833728054919240) (lf 794715) (lf 794715)) (node (lf 3244315) (lf 936849887495585812) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 7305793440084505690132) (lf 155653)) (node (lf 12819095707) (lf 1116992771199516683) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866551) (lf 8412670146501176623132) (lf 140200551866551) (lf 140200551866551)) (node (lf 794701) (lf 9150539933640156676168) (lf 794701) (lf 794701))) (node (node (lf 83572078723204) (lf 3211601) (lf 7305658338692754096160) (lf 83572078723204)) (node (lf 88858040197222780681601030) (lf 1117004867103031372) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 1026932871938015272) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 1103490769752735756) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013707411) (lf 85764591550475) (lf 1071964475802632260) (lf 12013707411)) (node (lf 1433647) (lf 864774695634141208) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 1008908577555300404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 7010501413119470108680) (lf 17114718415) (lf 17114718415))) (node (node (lf 101715631349897) (lf 136348770959400) (lf 101715631349897) (lf 101715631349897)) (node (lf 100617327796375) (lf 774704900767809564) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794259) (lf 9371972910223507357750) (lf 1794259) (lf 1794259)) (node (lf 140204310388959) (lf 828747003226963980) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1138823) (lf 3391789) (lf 7010510428015306260502) (lf 1138823)) (node (lf 88521357631641) (lf 1026922976333217803) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691421857) (lf 837764092583575592) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114603743) (lf 9150539935839179931724) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217707533) (lf 3457393) (lf 7305658340891777351716) (lf 42334217707533)) (node (lf 2751782921) (lf 1026940568519524363) (lf 2751782921) (lf 2751782921)) (node (lf 98531217785703672605851654) (lf 1117015860944044072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 6272523563778688778248) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 86321931657363) (lf 900805696709787676) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 981868287690702872) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 1008922871206674484) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 7010528434717234380808) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820755) (lf 1008900880973791243) (lf 120407194820755) (lf 120407194820755)) (node (lf 1116998273120780440) (lf 954848888547082268) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826967) (lf 8412670162993851039802) (lf 1826967) (lf 1826967)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 6493974574551758274586) (lf 1409392645)) (node (lf 2617548835) (lf 1008911876090232843) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595545760) (lf 837769590141796392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321425) (lf 9150566961834990714964) (lf 15101321425) (lf 15101321425))) (node (node (lf 647185) (lf 3539327) (lf 828759099599880230) (lf 647185)) (node (lf 12550758563) (lf 1144037459110920203) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 8264979109117012951084) (lf 4899528773) (lf 4899528773)) (node (lf 6778593321) (lf 7674512142180183867400) (lf 6778593321) (lf 6778593321))) (node (node (lf 10256632915856606773254) (lf 1116978478823964700) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751783085) (lf 8486340027006813945880) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449862223) (lf 1144050653250650164) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 7305766411889671651336) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214830093) (lf 116557292929076) (lf 2214830093) (lf 2214830093)) (node (lf 855787295844221082) (lf 7084387479601361141788) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2040033) (lf 9150485886046581620800) (lf 2040033) (lf 2040033)) (node (lf 3227913) (lf 5903651739295679725588) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73735) (lf 3547567) (lf 828755800259641370) (lf 73735)) (node (lf 55528357437477) (lf 1035937874786959432) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 1144016568389681192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 9150621008329054142554) (lf 1892579) (lf 1892579))) (node (node (lf 1140957193) (lf 819738704125280280) (lf 828759099868315690) (lf 1140957193)) (node (lf 95119232770189) (lf 702645107438092312) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 9371900847131911159852) (lf 114912455598217) (lf 114912455598217)) (node (lf 129757540335786) (lf 6272586614173472079880) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 88520954929301) (lf 112159514787880) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347856932) (lf 8265060162915189489688) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510223437) (lf 9150503894947532996662) (lf 6510223437) (lf 6510223437)) (node (lf 1153058410315284664) (lf 6124985642184786214924) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302559) (lf 139647305891892) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 9150449837458353291292) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 9150593972437638709312) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 6125057704176870785044) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3326241) (lf 7674755343157132083220) (lf 155659)) (node (lf 14966841503) (lf 864793392365174842) (lf 14966841503) (lf 14966841503)) (node (lf 7084410014100092207262) (lf 8265123215508996046876) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 630813) (lf 9150566955237920948296) (lf 630813) (lf 630813))) (node (node (lf 109961364447366) (lf 3391829) (lf 855785095008075808) (lf 109961364447366)) (node (lf 88859811120685952352403462) (lf 981901276328181844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 1008922871206674472) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 1103512760522489876) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 85765396856839) (lf 999913478834339920) (lf 14161207443)) (node (lf 7449485359) (lf 981868287690604568) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 981890277923356724) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712428351662) (lf 6272640657369000624136) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6789122479188201341064) (lf 819749693805658123) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 864776894657396764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569875) (lf 8265006138411358617658) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708850118846) (lf 6051252709085342334988) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1204363) (lf 3244337) (lf 828759098526138390) (lf 1204363)) (node (lf 123705863954585) (lf 1035930178205564986) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691323553) (lf 1116987273641295912) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114587355) (lf 9150566957436944203852) (lf 17114587355) (lf 17114587355))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 7010528450110397169700) (lf 81000834017446539126980612)) (node (lf 3288670217) (lf 1035947770391609434) (lf 3288670217) (lf 3288670217)) (node (lf 113812943986883) (lf 1144039658134208552) (lf 113812943986883) (lf 113812943986883)) (node (lf 6913040425) (lf 7305541231908302716936) (lf 6913040425) (lf 6913040425))) (node (node (lf 117108525670533) (lf 954848888546885643) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040583343) (lf 1143997876691959832) (lf 16040583343) (lf 16040583343)) (node (lf 1062962225558880396) (lf 1144030862041055284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 828759097586614280) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 1035922479140667403) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1035913683047710748) (lf 1531963) (lf 1531963)) (node (lf 14967005383) (lf 8412697184591615311930) (lf 14967005383) (lf 14967005383)) (node (lf 3252619) (lf 7305703363693911605260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 6125057707475405668378) (lf 4630814725)) (node (lf 11476967587) (lf 1035933476740448320) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 981884780365135912) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 9150593983432754987092) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647215) (lf 123154362793995) (lf 7674638259462424887334) (lf 647215)) (node (lf 26941055131661) (lf 1117018059967332363) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528713) (lf 8265006130714777223212) (lf 4899528713) (lf 4899528713)) (node (lf 8120770601) (lf 6051207670890045292552) (lf 8120770601) (lf 8120770601))) (node (node (lf 10671562903) (lf 94567328481320) (lf 10671562903) (lf 10671562903)) (node (lf 12886352046) (lf 7822284261949826400280) (lf 12886352046) (lf 12886352046)) (node (lf 16040730831) (lf 8412553067204515938358) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 7674728314962298044424) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397517) (lf 119856096297012) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559227) (lf 8043618171436002656284) (lf 12953559227) (lf 12953559227)) (node (lf 2039961) (lf 9150503900445091135552) (lf 2039961) (lf 2039961)) (node (lf 3178765) (lf 828747003763834900) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122439) (lf 3162439) (lf 7674701303260138422298) (lf 1122439)) (node (lf 125905692565637) (lf 954875280248963148) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 1026926274868150312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 9371972933313251541088) (lf 1859747) (lf 1859747))) (node (node (lf 2214731785) (lf 900803497418096664) (lf 936849889374634032) (lf 2214731785)) (node (lf 97318390243469) (lf 7084252369413516525592) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 8486511174787770613804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 6051252706886319079432) (lf 1941677) (lf 1941677))) (node (node (lf 88520954929289) (lf 119852807553035) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638307581975) (lf 8412670144302153367576) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085573325) (lf 8486457137089800208438) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007277) (lf 7010429357724455305228) (lf 2007277) (lf 2007277))) (node (node (lf 6375612447) (lf 900819990092513334) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 8043681221830785957916) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245001371) (lf 9150620994035402981440) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 828753600833699860) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 7305604289999667413014) (lf 548883)) (node (lf 35736342732825) (lf 918836587893719098) (lf 35736342732825) (lf 35736342732825)) (node (lf 9371810785588483047582) (lf 8486511165991677591580) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12913153249393756454942) (lf 8486529204579442917448) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 221195) (lf 3318163) (lf 7305793446681575456800) (lf 221195)) (node (lf 1035927981061849222) (lf 1035944469373550603) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 1144030862041055272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941351) (lf 134702523793446) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1220629) (lf 819740897712504843) (lf 8191246189211708604484) (lf 1220629)) (node (lf 4228243495) (lf 1143997876691861528) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 954873077803057204) (lf 114912724082885) (lf 114912724082885)) (node (lf 663601) (lf 7231871349203642138632) (lf 663601) (lf 663601))) (node (node (lf 85231410240267290920763402) (lf 900814492534374444) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 1008892084880736284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916693) (lf 9150485882748046737466) (lf 14295916693) (lf 14295916693)) (node (lf 17249067257) (lf 828750301761896460) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597587) (lf 3424565) (lf 8191210135125922136086) (lf 1597587)) (node (lf 123708011454621) (lf 1116994971498381370) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 109955995041832) (lf 106115557171361) (lf 106115557171361)) (node (lf 17114587343) (lf 9371954907919625748556) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552966797) (lf 3539321) (lf 7453277329477995986980) (lf 112711552966797)) (node (lf 10994466657705893576714) (lf 1144034161448697946) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127007486189767) (lf 1008900880973856812) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121016393) (lf 6051198663690790535176) (lf 8121016393) (lf 8121016393))) (node (node (lf 954846693886673028) (lf 1008892084880637963) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362477615) (lf 8412535036313332006936) (lf 4362477615) (lf 4362477615)) (node (lf 5436465223) (lf 1026943867054456884) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 7674638242969750470664) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236565) (lf 100059182432267) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 7084369465202851627036) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16577716375) (lf 9371954898024021098554) (lf 16577716375) (lf 16577716375)) (node (lf 3350935) (lf 7453340366678639755276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3309887) (lf 7305649328194964455450) (lf 13221568645)) (node (lf 12013854883) (lf 954873081225707592) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1116992771199516712) (lf 13356277955) (lf 13356277955)) (node (lf 17248821409) (lf 9150621005030519259220) (lf 17248821409) (lf 17248821409))) (node (node (lf 1695883) (lf 702645114081869848) (lf 909828290939273254) (lf 1695883)) (node (lf 1351106279510458404) (lf 1117019160485757030) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436416009) (lf 7822338316140471222316) (lf 5436416009) (lf 5436416009)) (node (lf 15906463915) (lf 828744803935240200) (lf 15906463915) (lf 15906463915))) (node (node (lf 12282224791) (lf 100059182333963) (lf 12282224791) (lf 12282224791)) (node (lf 3959857203) (lf 9371810764144247308312) (lf 3959857203) (lf 3959857203)) (node (lf 14966972615) (lf 8412580088802280210486) (lf 14966972615) (lf 14966972615)) (node (lf 2089207) (lf 8191246156226359771144) (lf 2089207) (lf 2089207))) (node (node (lf 103914654638229) (lf 125353654517812) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 9150422815860589019164) (lf 12953559197) (lf 12953559197)) (node (lf 16711852233) (lf 8486457142587358347328) (lf 16711852233) (lf 16711852233)) (node (lf 3293453) (lf 6125039689778361270292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3293511) (lf 7674737332057157451802) (lf 1122313)) (node (lf 125355399856260) (lf 981896878281670732) (lf 125355399856260) (lf 125355399856260)) (node (lf 97926681079912863791333380) (lf 918844280247222312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 9150621013826612281444) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436088337) (lf 954846693215076376) (lf 7674755358550294872112) (lf 5436088337)) (node (lf 103915460010125) (lf 8412417942723020161048) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 9150620983040286703660) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 7231844327605877866504) (lf 1957999) (lf 1957999))) (node (node (lf 10268893321) (lf 123154631229480) (lf 10268893321) (lf 10268893321)) (node (lf 101717107957927) (lf 9150566928849641881624) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159329751244) (lf 8412697182392592056374) (lf 123159329751244) (lf 123159329751244)) (node (lf 2089087) (lf 7674512144379207122956) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 954863185889493046) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117051) (lf 7822338307344378200092) (lf 140200686117051) (lf 140200686117051)) (node (lf 122060489179290) (lf 8265060189303468556360) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490073) (lf 7305703368091958116372) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 6272631657866327261206) (lf 1138821)) (node (lf 53330676293657) (lf 981886982408585274) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028272) (lf 9150611967044938924060) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 8043735291414593568844) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1269899) (lf 3457381) (lf 6272640672762163413028) (lf 1269899)) (node (lf 22542605918217) (lf 1144030862645379156) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 1117012562409111592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720846502) (lf 5682227753418909384712) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46732801155093) (lf 864776894657298443) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 9150359763266782461976) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871693) (lf 954875276826345524) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 8191102041038283653128) (lf 811059) (lf 811059))) (node (node (lf 120407194837147) (lf 954857684640038923) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297241) (lf 8264916049926136627228) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728711) (lf 9150503897146556252218) (lf 1728711) (lf 1728711)) (node (lf 17249018049) (lf 6493992581253686394892) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3359031) (lf 8191246163922941165590) (lf 872488965)) (node (lf 1008911880453079196) (lf 918839882200645643) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695649) (lf 125351036878888) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510338081) (lf 9372062994310682837068) (lf 6510338081) (lf 6510338081))) (node (node (lf 918828892453707914) (lf 3359103) (lf 828755801064947750) (lf 918828892453707914)) (node (lf 11611234467) (lf 1035951066443415563) (lf 11611234467) (lf 11611234467)) (node (lf 15503843527) (lf 7822239236948668891180) (lf 15503843527) (lf 15503843527)) (node (lf 827465) (lf 7010429355525432049672) (lf 827465) (lf 827465))) (node (node (lf 84022336846697872777953286) (lf 1035913683047514123) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362477613) (lf 7527109335172172431384) (lf 4362477613) (lf 4362477613)) (node (lf 6375989323) (lf 1035953265466703924) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 909828288926007304) (lf 2023543) (lf 2023543))) (node (node (lf 1946378261) (lf 105562444922932) (lf 1946378261) (lf 1946378261)) (node (lf 103916399648939) (lf 8264961085922410414108) (lf 103916399648939) (lf 103916399648939)) (node (lf 1745097) (lf 9150620990736868098106) (lf 1745097) (lf 1745097)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 7305658335394219212826) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 1008916276754251848) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 954865381221548072) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 9150593986731289870426) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433759) (lf 774702707851493400) (lf 8191210143922015158310) (lf 1433759)) (node (lf 97318390292645) (lf 1144040758518464614) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 8265096202707324796972) (lf 14027399367) (lf 14027399367)) (node (lf 15235375275) (lf 7674521149379438624776) (lf 15235375275) (lf 15235375275))) (node (node (lf 13745439023113) (lf 105562176487464) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388627) (lf 8265042148516679974936) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 7822338321638029361206) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023607) (lf 5534689831825006821388) (lf 2023607) (lf 2023607))) (node (node (lf 846764701413228692) (lf 136348502523956) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356244535) (lf 8043645193033766928412) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101141145) (lf 8412697187890150195264) (lf 15101141145) (lf 15101141145)) (node (lf 3244303) (lf 7010483405318030360596) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 7305649331493499338784) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 1026932871938015243) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289283) (lf 1035937872303685672) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099004218327990436) (lf 1103464381204840456) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1812111379) (lf 1035911486239457304) (lf 999903583229689918) (lf 1812111379)) (node (lf 8707655931444491223180) (lf 774702701744554008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698520779) (lf 1026920777309929524) (lf 14698520779) (lf 14698520779)) (node (lf 13503584176538181550126) (lf 6125057697579801018376) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805780629) (lf 126450682626059) (lf 10805780629) (lf 10805780629)) (node (lf 101717107859607) (lf 9150611964845915668504) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745107) (lf 8486511180285328752694) (lf 1745107) (lf 1745107)) (node (lf 1720444884563509310) (lf 6051225687487578062860) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829783) (lf 1026920777309929483) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117039) (lf 9150503880653881835548) (lf 140200686117039) (lf 140200686117039)) (node (lf 745557) (lf 8043735289215570313288) (lf 745557) (lf 745557)) (node (lf 3277083) (lf 999900282278887444) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 7453376399873705295892) (lf 286725)) (node (lf 14966579355) (lf 1116992772475125814) (lf 14966579355) (lf 14966579355)) (node (lf 140200551866543) (lf 8486457122796149047324) (lf 140200551866543) (lf 140200551866543)) (node (lf 794653) (lf 8265123239698251857992) (lf 794653) (lf 794653))) (node (node (lf 900803497552822404) (lf 3244369) (lf 7674593220167616217120) (lf 900803497552822404)) (node (lf 88859811084653856798556166) (lf 1144026463994478603) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 1117004865827602472) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1103472078591655956) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161191059) (lf 85771235426332) (lf 936857586492899398) (lf 14161191059)) (node (lf 3288719403) (lf 900803493189976088) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1026922976333217844) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 7305649318299359805448) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780617) (lf 139646432772107) (lf 10805780617) (lf 10805780617)) (node (lf 105015642742935) (lf 85765396955164) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728707) (lf 9150620988537844842550) (lf 1728707) (lf 1728707)) (node (lf 140204310388927) (lf 7010456379322219577356) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1204359) (lf 3440941) (lf 7453232285785140805654) (lf 1204359)) (node (lf 106113677910173) (lf 1026922978950807610) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389105) (lf 954857684640038952) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862863) (lf 9371900864724097204300) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 42334217805837) (lf 3482023) (lf 7674593222366639472676) (lf 42334217805837)) (node (lf 26940786647049) (lf 1026940571136852058) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736542807803314182) (lf 1144037459110920232) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843877) (lf 6493884492663606050824) (lf 843877) (lf 843877))) (node (node (lf 117108525670547) (lf 918820090991050763) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 1026904284635496472) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027697860) (lf 1026937269984591924) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007219) (lf 7305676339897124077576) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 1008900883859898412) (lf 120409073901723) (lf 120409073901723)) (node (lf 136351858475160) (lf 981870486713958428) (lf 136351858475160) (lf 136351858475160)) (node (lf 2023623) (lf 9150539925943575281722) (lf 2023623) (lf 2023623)) (node (lf 3195139) (lf 828755799320117260) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 828750302701420570) (lf 4630618117)) (node (lf 2885984291) (lf 1026926274868150283) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595480224) (lf 864791188308672552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17248821471) (lf 9371927890719907987540) (lf 17248821471) (lf 17248821471))) (node (node (lf 385031) (lf 9060024331) (lf 7010555472807673069606) (lf 385031)) (node (lf 6862972516324592599178) (lf 1035953267681312868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 40136939708425) (lf 8412553061706957799468) (lf 40136939708425) (lf 40136939708425)) (node (lf 991305) (lf 8191020976244990836744) (lf 991305) (lf 991305))) (node (node (lf 100615582834835) (lf 1144000075715018763) (lf 100615582834835) (lf 100615582834835)) (node (lf 105564995961004) (lf 9150422813661565763608) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027448523) (lf 7822257256844736544822) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 7674701293364533772296) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946329101) (lf 116553870114827) (lf 1946329101) (lf 1946329101)) (node (lf 855787295844155546) (lf 7379535384781250838556) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843353) (lf 7822338327135587500096) (lf 1843353) (lf 1843353)) (node (lf 3260681) (lf 6051225691885624573972) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3178821) (lf 7010528444612839030810) (lf 188423)) (node (lf 55528894308389) (lf 1117002667811340360) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 954868679756480552) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 9372063002007264231514) (lf 15504007363) (lf 15504007363))) (node (node (lf 2214731789) (lf 837753102634795032) (lf 7305703380186586021930) (lf 2214731789)) (node (lf 103915460059277) (lf 702645108243398680) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490495625) (lf 8265123224305089069100) (lf 13490495625) (lf 13490495625)) (node (lf 130857051963562) (lf 828747002958528520) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 84122774184073) (lf 116557292929064) (lf 84122774184073) (lf 84122774184073)) (node (lf 169328347856916) (lf 8412634115505134338072) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510223433) (lf 8043735279319965663286) (lf 6510223433) (lf 6510223433)) (node (lf 2105589) (lf 6272559594774731063308) (lf 2105589) (lf 2105589))) (node (node (lf 2214846491) (lf 837769590141796363) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 9371810766343270563868) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376087579) (lf 9371954901322555981888) (lf 6376087579) (lf 6376087579)) (node (lf 3277077) (lf 6493992585651732906004) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 6051225692985136201750) (lf 286731)) (node (lf 8191210140627843104918) (lf 900822189115768890) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588751548590) (lf 8412697168098940895260) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1826911) (lf 8412724213885960978504) (lf 1826911) (lf 1826911))) (node (node (lf 109961364447364) (lf 3211615) (lf 891813892027105312) (lf 109961364447364)) (node (lf 127005875298467) (lf 1008922874092453972) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289221) (lf 1026937269984591912) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 1103490770692259866) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013756563) (lf 85770967089180) (lf 1071971072872398928) (lf 12013756563)) (node (lf 3154468903) (lf 1008889885857480728) (lf 3154468903) (lf 3154468903)) (node (lf 5167996941) (lf 1008911876090232884) (lf 5167996941) (lf 5167996941)) (node (lf 909393) (lf 6494001586253917896712) (lf 909393) (lf 909393))) (node (node (lf 1269787) (lf 819749699509993516) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 918820090991149084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 8412580091001303466042) (lf 1744981) (lf 1744981)) (node (lf 1153061708849987774) (lf 6125039685380314759180) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1335435) (lf 3309873) (lf 855785094336987158) (lf 1335435)) (node (lf 123708011454623) (lf 1116994970222804999) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 1144008871808172072) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967070879) (lf 8412724216084984234060) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293049477) (lf 3424633) (lf 828759099465662500) (lf 95118293049477)) (node (lf 1400875) (lf 1117012563415990362) (lf 1400875) (lf 1400875)) (node (lf 13490512067) (lf 1117019159478976552) (lf 13490512067) (lf 13490512067)) (node (lf 991335) (lf 7674476113383164837896) (lf 991335) (lf 991335))) (node (node (lf 702645114753925252) (lf 954848892238331932) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1450033) (lf 6863008534118911098904) (lf 1450033) (lf 1450033)) (node (lf 1062963875027648652) (lf 1008926169741606964) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859795) (lf 7010555456314998652936) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539944263818) (lf 1035922481624170540) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 1116978477548339228) (lf 34638576050203) (lf 34638576050203)) (node (lf 14161600663) (lf 8412724206189379584058) (lf 14161600663) (lf 14161600663)) (node (lf 3260675) (lf 855785093665898508) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3211583) (lf 6272631660065350516762) (lf 9463472261)) (node (lf 12013838499) (lf 1116998268757737483) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1008906378532012072) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490593) (lf 9371954912317672259668) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 81605370723245044590002182) (lf 126452897726475) (lf 855785095410728998) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1117018061242564708) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 8412580083304722071596) (lf 5436416069) (lf 5436416069)) (node (lf 16040960227) (lf 6124994647185017716744) (lf 16040960227) (lf 16040960227))) (node (node (lf 12282175639) (lf 9060122664) (lf 12282175639) (lf 12282175639)) (node (lf 12886352044) (lf 8265006119719660945432) (lf 12886352044) (lf 12886352044)) (node (lf 13893198023) (lf 9150422830154240180278) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 8191237149027105013768) (lf 2040055) (lf 2040055))) (node (node (lf 86322065875085) (lf 123154631229492) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 8264979100320919928860) (lf 12685107373) (lf 12685107373)) (node (lf 15101239497) (lf 8043735284817523802176) (lf 15101239497) (lf 15101239497)) (node (lf 3195149) (lf 7010456383720266088468) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3211591) (lf 8191210137324945391642) (lf 1237127)) (node (lf 94569074278532) (lf 954875276826345483) (lf 94569074278532) (lf 94569074278532)) (node (lf 55531042054213) (lf 1035933474257109032) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 9150621011627589025888) (lf 1876069) (lf 1876069))) (node (node (lf 3288473609) (lf 900803497686532120) (lf 1071957878195994672) (lf 3288473609)) (node (lf 130304007577765) (lf 7379400274593406222360) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175202411205714526218) (lf 9150593961442522431532) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906676941) (lf 6125039683181291503624) (lf 15906676941) (lf 15906676941))) (node (node (lf 101715631349911) (lf 119856096297000) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503578662) (lf 8486457120597125791768) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556937) (lf 9150539923744552026166) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007229) (lf 7231790286609372577804) (lf 2007229) (lf 2007229))) (node (node (lf 2080595991) (lf 918834388870463542) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405495) (lf 8265042150715703230492) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410684874907) (lf 9372062987713613070400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 7010510426915794632724) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 8191048005539336503318) (lf 548899)) (node (lf 53328528777241) (lf 954865384644313146) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371806279240076607646) (lf 9150593952646429409308) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12913288357932668928030) (lf 9150611991234194735176) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 352267) (lf 3342687) (lf 7674728328156437577760) (lf 352267)) (node (lf 1035927981531652230) (lf 1117009264881107028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7822338331541218279556) (lf 1008926169741606952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 134702926594110) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801122323) (lf 819740903416971292) (lf 8191291226307494019142) (lf 46732801122323)) (node (lf 7449468967) (lf 774702702281457688) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 1008916274136809524) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522141232) (lf 7305658325498614562824) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 85232590831888008332066826) (lf 900814492802809900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 1116978477548240924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117112149942421) (lf 7822338323837052616762) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067233) (lf 7010483400919983849484) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597603) (lf 3473717) (lf 8781505945485701529622) (lf 1597603)) (node (lf 123708011454617) (lf 1144016568389681163) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557105825) (lf 116553870114856) (lf 106115557105825) (lf 106115557105825)) (node (lf 17114587295) (lf 9150611993433217990732) (lf 17114587295) (lf 17114587295))) (node (node (lf 774704907278172292) (lf 3187075) (lf 855785095276511268) (lf 774704907278172292)) (node (lf 10994520702000933650442) (lf 1026943867054456843) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503794375) (lf 1026915279751774252) (lf 15503794375) (lf 15503794375)) (node (lf 8121016361) (lf 6124985639985762959368) (lf 8121016361) (lf 8121016361))) (node (node (lf 954848892909928580) (lf 1008892087766876188) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737416605737) (lf 9371765728147973521432) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 1035951066443415604) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 855785093397463048) (lf 2040053) (lf 2040053))) (node (node (lf 18143888236557) (lf 102258474123275) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 7527091322972686172188) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16577519767) (lf 8486529196882861523002) (lf 16577519767) (lf 16577519767)) (node (lf 3449251) (lf 7305793435686459179020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 6272640667264605274138) (lf 10000375941)) (node (lf 15235080355) (lf 954873081494143048) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 1144014369366392872) (lf 13624713411) (lf 13624713411)) (node (lf 141302345375905) (lf 9372062998708729348180) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1302663) (lf 83571943735320) (lf 936849888703545382) (lf 1302663)) (node (lf 1351106279510458380) (lf 1117019159478976523) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912455614661) (lf 8265060173910305767468) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040878283) (lf 7231799291609604079624) (lf 16040878283) (lf 16040878283))) (node (node (lf 6715326495144419672198) (lf 100064886702120) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959873587) (lf 7527172385566955733016) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 9150449851752004452406) (lf 16040714439) (lf 16040714439)) (node (lf 17114783927) (lf 8781541966586139164680) (lf 17114783927) (lf 17114783927))) (node (node (lf 103914654638221) (lf 126452897726516) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 9371783744745506291740) (lf 12684992669) (lf 12684992669)) (node (lf 14295834777) (lf 9150539929242110165056) (lf 14295834777) (lf 14295834777)) (node (lf 3326221) (lf 6272613642368306118676) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 6125057710773940551712) (lf 22541666230281)) (node (lf 1026915284114751620) (lf 1008918473160097803) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943860034904068) (lf 954873077803057192) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307497435301) (lf 9372063007504822370404) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436219409) (lf 981868290710913048) (lf 882809992917844030) (lf 5436219409)) (node (lf 130303739076749) (lf 8486204919017992585240) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214411) (lf 9372062976718496792620) (lf 13893214411) (lf 13893214411)) (node (lf 8523735143) (lf 7305631303900850290696) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 125351036780555) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957911) (lf 8412724187497681911832) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329751240) (lf 8486484158687564480566) (lf 123159329751240) (lf 123159329751240)) (node (lf 69826438225983) (lf 8191020978444014092300) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 981884780365135883) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 8043699236229295472668) (lf 106115691372719) (lf 106115691372719)) (node (lf 120410617757850) (lf 8412634141893413404744) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 855785094202769428) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 6493992586751244533782) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 981886979388424203) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028256) (lf 9371972895929856196636) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862875) (lf 8265096220299510841420) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1400971) (lf 3244399) (lf 6494001601647080685604) (lf 1400971)) (node (lf 2751782949) (lf 1144030862041055243) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172896167501956) (lf 1144034160575987752) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1071983720075411622) (lf 5903588682303826657288) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 46732801187861) (lf 864776899690758172) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 900803493190074392) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323589) (lf 1008918473160097844) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 8781397851398063046664) (lf 679987) (lf 679987))) (node (node (lf 102814874558611) (lf 954857688331354156) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184537) (lf 837755296490618908) (lf 136902151184537) (lf 136902151184537)) (node (lf 1728663) (lf 9371864826031473524794) (lf 1728663) (lf 1728663)) (node (lf 17248821441) (lf 828752500785184780) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 6051252716781923729434) (lf 1409359877)) (node (lf 1008911880453079192) (lf 954868679756480523) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197630113) (lf 126450682724392) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 8265123246295321624660) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7010528451209908797478) (lf 7527046286980775231620)) (node (lf 12550774955) (lf 1117015861950873696) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 8264961094718503436332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 827433) (lf 7231790284410349322248) (lf 827433) (lf 827433))) (node (node (lf 10256524826167014998022) (lf 1035913685531148316) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4362477609) (lf 7822257240352062128152) (lf 4362477609) (lf 4362477609)) (node (lf 7449731147) (lf 1117018059967332404) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 936849886690279432) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946378253) (lf 109960223064116) (lf 1946378253) (lf 1946378253)) (node (lf 103916399583387) (lf 8412535038512355262492) (lf 103916399583387) (lf 103916399583387)) (node (lf 2040021) (lf 9371981919621785370682) (lf 2040021) (lf 2040021)) (node (lf 3383707) (lf 6493929535256949604372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 7453232287984164061210) (lf 13221666949)) (node (lf 1351717) (lf 1026930675263766600) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1008908577555300392) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 9371954915616207143002) (lf 1876195) (lf 1876195))) (node (node (lf 1695903) (lf 774702701744422923) (lf 7305793449980110340134) (lf 1695903)) (node (lf 97318390292621) (lf 1144050653854679160) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 8412670155297269645356) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857723248842) (lf 8191029983444245594120) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 18143619768329) (lf 105562444922920) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824099) (lf 8486403077401597247512) (lf 12550824099) (lf 12550824099)) (node (lf 5436465225) (lf 8043699250522946633782) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413228684) (lf 136347495333899) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356244527) (lf 8265006121918684200988) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711950489) (lf 9150566950839874437184) (lf 16711950489) (lf 16711950489)) (node (lf 3260687) (lf 7305631310497920057364) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605864921497911300) (lf 3260747) (lf 6272640670563140157472) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 1035940071326973963) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907840311491) (lf 1117002666804314152) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 134702523547656) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812127763) (lf 1116976279532273688) (lf 891820490707484740) (lf 1812127763)) (node (lf 8707709976289488486540) (lf 83566373699608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410416439491) (lf 1116992771199516724) (lf 120410416439491) (lf 120410416439491)) (node (lf 17114718439) (lf 6272631650169745866760) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715094446217) (lf 126453166161960) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 9371972893730832941080) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698586323) (lf 9150593966940080570422) (lf 14698586323) (lf 14698586323)) (node (lf 141304358887647) (lf 6125012663782550487052) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12819112095) (lf 1035927978913873974) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117023) (lf 9371864809538799108124) (lf 140200686117023) (lf 140200686117023)) (node (lf 745549) (lf 8265096218100487585864) (lf 745549) (lf 745549)) (node (lf 3293467) (lf 1071957876316946452) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 7674737328758622568468) (lf 548869)) (node (lf 12819095703) (lf 1144014369366392843) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866527) (lf 9150539909450900865052) (lf 140200551866527) (lf 140200551866527)) (node (lf 696397) (lf 8412697192288196706376) (lf 696397) (lf 696397))) (node (node (lf 109960357789828) (lf 3260753) (lf 7305676353091263610912) (lf 109960357789828)) (node (lf 88859811120682653817520134) (lf 981901276059746388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 1144026463994478632) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 1103486372243030036) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403111059) (lf 774704900767711243) (lf 999907981276201030) (lf 10403111059)) (node (lf 3288719399) (lf 918817891967893528) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 1116994970222805044) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452495) (lf 7453223270889304653832) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12416458905) (lf 139647305891880) (lf 12416458905) (lf 12416458905)) (node (lf 135802505322663) (lf 819740897712603164) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728659) (lf 9372062982216054931510) (lf 1728659) (lf 1728659)) (node (lf 140203773386943) (lf 7305604284502109274124) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335431) (lf 3457325) (lf 7674593214670058078230) (lf 1335431)) (node (lf 123705863954589) (lf 1035930177937129530) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389089) (lf 1008900880973791272) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862815) (lf 8265123241897275113548) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 6494019616045590200356) (lf 80999653353768227677749252)) (node (lf 3288670245) (lf 1035947770123173978) (lf 3288670245) (lf 3288670245)) (node (lf 12027736546106405347334) (lf 1035953265466703912) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121016421) (lf 828739306377019400) (lf 8121016421) (lf 8121016421))) (node (node (lf 86321931657349) (lf 918820095219302428) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226791) (lf 1035911484024455192) (lf 12819226791) (lf 12819226791)) (node (lf 936861435992506508) (lf 1035944469373550644) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 7453250292487068925960) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 1026915279751708683) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116998273120780440) (lf 1008892084880834588) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1630359) (lf 9371900854828492554298) (lf 1630359) (lf 1630359)) (node (lf 3219847) (lf 7010528436916257636364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 7010483408616565243930) (lf 2483200005)) (node (lf 2886000675) (lf 1026926277485690944) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933327044768) (lf 900819985864507432) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101321377) (lf 8412724220483030745172) (lf 15101321377) (lf 15101321377))) (node (node (lf 385055) (lf 100064618266635) (lf 7305703377987562766374) (lf 385055)) (node (lf 1417261) (lf 1035953265466703883) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 9150422824656682041388) (lf 5436416071) (lf 5436416071)) (node (lf 991273) (lf 5682272789415183171592) (lf 991273) (lf 991273))) (node (node (lf 10268893331) (lf 94560953106439) (lf 10268893331) (lf 10268893331)) (node (lf 11879694508) (lf 9371783742546483036184) (lf 11879694508) (lf 11879694508)) (node (lf 14027448519) (lf 8043618185729653817398) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 8191210127429340741640) (lf 7986798647) (lf 7986798647))) (node (node (lf 10477894764999764770828) (lf 116557561364532) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 846779546229620890) (lf 7527109337371195686940) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2040009) (lf 8265060184905422045248) (lf 2040009) (lf 2040009)) (node (lf 3293449) (lf 6125012668180596998164) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3195205) (lf 7305676349792728727578) (lf 319495)) (node (lf 55528894341157) (lf 1117002668079775816) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336097181763) (lf 981890277923356712) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007331) (lf 8486529217773582450784) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288473613) (lf 837753102903230488) (lf 7674737340853250474026) (lf 3288473613)) (node (lf 130303739125901) (lf 6715317487938654404632) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399305) (lf 9150566939844758159404) (lf 14027399305) (lf 14027399305)) (node (lf 1941733) (lf 7305604282303086018568) (lf 1941733) (lf 1941733))) (node (node (lf 101715094462613) (lf 116553870016523) (lf 101715094462613) (lf 101715094462613)) (node (lf 169328347742228) (lf 9150503878454858579992) (lf 169328347742228) (lf 169328347742228)) (node (lf 53331750363153) (lf 8265096208204882935862) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105581) (lf 6493920523659648335884) (lf 2105581) (lf 2105581))) (node (node (lf 2214846487) (lf 837769595577647158) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608856825886) (lf 7527172387765978988572) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 52232909840411) (lf 9150611986836148224064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 6272640663966070390804) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 6272586621870053474326) (lf 548875)) (node (lf 1318945) (lf 900822189384204346) (lf 1318945) (lf 1318945)) (node (lf 9371810785588751548574) (lf 9150566931048665137180) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 69825498701915) (lf 9150593976835685220424) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1138699) (lf 3244383) (lf 936849888300892192) (lf 1138699)) (node (lf 819750800901554310) (lf 1026937269984591883) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840311429) (lf 1035944469373550632) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 1103490771094913056) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161240211) (lf 85765396856843) (lf 7674737351848366751806) (lf 14161240211)) (node (lf 4228243499) (lf 1026904284635398168) (lf 4228243499) (lf 4228243499)) (node (lf 5436448837) (lf 1026926274868150324) (lf 5436448837) (lf 5436448837)) (node (lf 909361) (lf 828753600028393480) (lf 909361) (lf 909361))) (node (node (lf 32437673631771) (lf 837764092583575563) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 954848888546983964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531270608053633044) (lf 9150449853951027707962) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061708313116862) (lf 6272613637970259607564) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1597579) (lf 3375413) (lf 936849887629803542) (lf 1597579)) (node (lf 106113677893785) (lf 1116994971229945914) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744801) (lf 100059182432296) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202699612367) (lf 8486511192379956658252) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 112710479093893) (lf 3449251) (lf 7010555471708161441828) (lf 112710479093893)) (node (lf 32438747504683) (lf 1117012562409111563) (lf 32438747504683) (lf 32438747504683)) (node (lf 127007083520195) (lf 1144040757645852712) (lf 127007083520195) (lf 127007083520195)) (node (lf 843849) (lf 5682263782215928414216) (lf 843849) (lf 843849))) (node (node (lf 7822122132367603810436) (lf 981870486713761803) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 7084369463003828371480) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 1026940568519524404) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 7305703361494888349704) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 1116987273641295883) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 1144000075715215388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577716423) (lf 8486511182484352008250) (lf 16577716423) (lf 16577716423)) (node (lf 3285391) (lf 7231979437793722482700) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3244351) (lf 6493992588950267789338) (lf 10000343173)) (node (lf 15235063971) (lf 1116998270033264704) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 1026920777309929512) (lf 5033730115) (lf 5033730115)) (node (lf 17248821457) (lf 9150611997831264501844) (lf 17248821457) (lf 17248821457))) (node (node (lf 1302667) (lf 702645113813434392) (lf 882806693175001126) (lf 1302667)) (node (lf 26941055082509) (lf 1144039658134208523) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 9150449846254446313516) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960203) (lf 6272568599774962565128) (lf 16040960203) (lf 16040960203))) (node (node (lf 100615985488019) (lf 3489988619) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 8412580072309605793816) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 7822284278442500816950) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 7453376393276635529224) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386186381) (lf 125351036878855) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107357) (lf 8412553052910864777244) (lf 12685107357) (lf 12685107357)) (node (lf 16711950549) (lf 8265096213702441074752) (lf 16711950549) (lf 16711950549)) (node (lf 3244301) (lf 7305604288900155785236) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3227975) (lf 7305793443383040573466) (lf 1368199)) (node (lf 125355869642914) (lf 954875280517398604) (lf 125355869642914) (lf 125355869642914)) (node (lf 55531042086981) (lf 1116998268757737512) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 9371981940512506298464) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435957257) (lf 918817895927611416) (lf 7305766433879904206896) (lf 5435957257)) (node (lf 103915728511117) (lf 7822122132363240767512) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175256455500821782538) (lf 9371954890327439704108) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15906676909) (lf 6493974564656153624584) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780631) (lf 123154362794024) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503578646) (lf 9150539907251877609496) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008921229322191048) (lf 9371900852629469298742) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1941693) (lf 7305577262904345001996) (lf 1941693) (lf 1941693))) (node (node (lf 4228112411) (lf 954863185621057590) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405487) (lf 9150485866255372320796) (lf 106115691405487) (lf 106115691405487)) (node (lf 122060489244874) (lf 7822338331533634011208) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293463) (lf 7305658332095684329492) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 828750302432985110) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 954865381221548043) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 9371954881531346681884) (lf 1581121) (lf 1581121)) (node (lf 12913288357382577569822) (lf 9150620998433449492552) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 614411) (lf 3490145) (lf 7453376406470775062560) (lf 614411)) (node (lf 8486322024707295297670) (lf 1117009263874179083) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1026940568519524392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 5460866824533992112136) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 29139004497941) (lf 837755296490422283) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 7379472332187444281368) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871749) (lf 1035937872303685684) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 7453232278088559411208) (lf 974947) (lf 974947))) (node (node (lf 85232590957989897410068490) (lf 918828887084204043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288719513) (lf 1144000075715117084) (lf 106115288719513) (lf 106115288719513)) (node (lf 14295802005) (lf 8265060181606887161914) (lf 14295802005) (lf 14295802005)) (node (lf 17249067201) (lf 7305631306099873546252) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 7305793441184017317910) (lf 7158066364012550996100)) (node (lf 864779649745649816) (lf 1144016569262653498) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 119852807651368) (lf 106115288670369) (lf 106115288670369)) (node (lf 9371954918371161129118) (lf 9371972922318135263308) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 918820095354028164) (lf 3219847) (lf 7674737337554715590692) (lf 918820095354028164)) (node (lf 11745468587) (lf 1026943869671735392) (lf 11745468587) (lf 11745468587)) (node (lf 13893165251) (lf 1116987273641361452) (lf 13893165251) (lf 13893165251)) (node (lf 6912811049) (lf 6493920521460625080328) (lf 6912811049) (lf 6912811049))) (node (node (lf 954848893111279748) (lf 1026906483658555403) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3288703017) (lf 7084387477402337886232) (lf 3288703017) (lf 3288703017)) (node (lf 7449747535) (lf 1117015860944044084) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 882806691161735176) (lf 2007269) (lf 2007269))) (node (node (lf 2214830107) (lf 102263909990452) (lf 2214830107) (lf 2214830107)) (node (lf 11584834533905444192282) (lf 7822239228152575868956) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1108007568218308758) (lf 9150611983537613340730) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3482023) (lf 7674737324360576057356) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 828753601236353050) (lf 11074117765)) (node (lf 12013887651) (lf 981894678989979720) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 864793387331960872) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564843680) (lf 8412724223781565628506) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1433735) (lf 83565568262155) (lf 999900283486847014) (lf 1433735)) (node (lf 1351104630041640972) (lf 1117019160754192486) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13490512069) (lf 9150503889449974857772) (lf 13490512069) (lf 13490512069)) (node (lf 16040878251) (lf 7305586267904576503816) (lf 16040878251) (lf 16040878251))) (node (node (lf 1253401) (lf 102258474024971) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 7822320290746845429784) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 8486403093894271664182) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 7674755336560062316552) (lf 2023655) (lf 2023655))) (node (node (lf 103914386137229) (lf 126450682724363) (lf 103914386137229) (lf 103914386137229)) (node (lf 864795044787617948) (lf 7527136358968959959068) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16711852185) (lf 9371900858127027437632) (lf 16711852185) (lf 16711852185)) (node (lf 3162383) (lf 6493974571253223391252) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 6272631663363885400096) (lf 40134926082057)) (node (lf 125355869642884) (lf 1008918476045942860) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713432342723) (lf 981894675969933352) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099008066820260036) (lf 9372063008604333998182) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1204243) (lf 1008889888475185176) (lf 891817192172601406) (lf 1204243)) (node (lf 6936768500368374268044) (lf 9150287705672744402968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410282221763) (lf 954863182198259764) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449927727) (lf 7674566185375712411656) (lf 7449927727) (lf 7449927727))) (node (node (lf 88520954912905) (lf 125353654517800) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091751) (lf 9150593950447406153752) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734856) (lf 9150566945342316298294) (lf 123159329734856) (lf 123159329734856)) (node (lf 1720444884563640414) (lf 8781316788803793485836) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375858207) (lf 981884783653765174) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 8265060165114212745244) (lf 106115691372703) (lf 106115691372703)) (node (lf 999919527894007962) (lf 9150503904843137646664) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 909828289731313684) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 828752501456273430) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 981886982677020730) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926222913568) (lf 9150620974244193681436) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195679) (lf 8412670172889455689804) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1663115) (lf 3285391) (lf 828753601907441700) (lf 1663115)) (node (lf 26940786663433) (lf 1008926169741606923) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 1026943867054456872) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 6051162634893771505672) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 83417800140907063963435012) (lf 900805696441352220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 918817891967991832) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 1117004865827602484) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 6494019600652427411464) (lf 2023669) (lf 2023669))) (node (node (lf 120407060603027) (lf 981879282806915083) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565532897432) (lf 864776894657495068) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827015) (lf 8043735281518988918842) (lf 1827015) (lf 1827015)) (node (lf 1157564758855778496) (lf 7010501415318493364236) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 6125039693076896153626) (lf 2483101701)) (node (lf 1008911880453062808) (lf 981890277923356683) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7121298999747529801888) (lf 136347495333928) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6510223393) (lf 8412697198885266473044) (lf 6510223393) (lf 6510223393))) (node (node (lf 253969) (lf 3408255) (lf 7453250308979743342630) (lf 253969)) (node (lf 11745452195) (lf 1117015860944044043) (lf 11745452195) (lf 11745452195)) (node (lf 1646665) (lf 9150404810258172526636) (lf 1646665) (lf 1646665)) (node (lf 8121000009) (lf 7305577260705321746440) (lf 8121000009) (lf 8121000009))) (node (node (lf 10256632912558071889926) (lf 1116978478555529244) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362477585) (lf 8264979098121896673304) (lf 4362477585) (lf 4362477585)) (node (lf 6375989319) (lf 1144039658134208564) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 999900281473581064) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 112155286732811) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 9150404801462079504412) (lf 105015911211163) (lf 105015911211163)) (node (lf 1745049) (lf 9372062984415078187066) (lf 1745049) (lf 1745049)) (node (lf 3178761) (lf 828744804740546580) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 8191102050933888303130) (lf 13221798021)) (node (lf 29139809902627) (lf 1035937874518523976) (lf 29139809902627) (lf 29139809902627)) (node (lf 14161633475) (lf 1026922976333217832) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 8486529214475047567450) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695919) (lf 774702708119928856) (lf 7674737338654227218470) (lf 1695919)) (node (lf 130304007577771) (lf 1144050653250650123) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490512009) (lf 8486457131592242069548) (lf 13490512009) (lf 13490512009)) (node (lf 130857723248810) (lf 6051225685288554807304) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 18143619751945) (lf 109960223064104) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824083) (lf 9150485864056349065240) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 8265060179407863906358) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924214) (lf 5903624713299868942348) (lf 25233924214) (lf 25233924214))) (node (node (lf 846763051944411276) (lf 136348770959412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823350956091) (lf 8412580074508629049372) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711753881) (lf 8412724209487914467392) (lf 16711753881) (lf 16711753881)) (node (lf 3293455) (lf 7453205263087864905748) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605869319544422404) (lf 3342667) (lf 6494001599448057430048) (lf 79791760605869319544422404)) (node (lf 56628540153895) (lf 1035940073810214988) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377182403) (lf 954875276826345512) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820014244) (lf 1103490769484300296) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10134659219) (lf 1116976279800709144) (lf 936856486981271620) (lf 10134659219)) (node (lf 8707709974640019669132) (lf 819738698689347608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698537163) (lf 954865381221548084) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 6493992579054663139336) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876937) (lf 136348502523944) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841255) (lf 9150620972045170425880) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916739) (lf 9371954895824997842998) (lf 14295916739) (lf 14295916739)) (node (lf 141304358887615) (lf 6272586616372495335436) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966595743) (lf 1035927976698888203) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309487) (lf 8043735265026314502172) (lf 105015911309487) (lf 105015911309487)) (node (lf 745501) (lf 8412670170690432434248) (lf 745501) (lf 745501)) (node (lf 3326235) (lf 7305766418486741418004) (lf 3326235) (lf 3326235)))))))
set_option maxRecDepth 524288 in
private def p36763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3e4368879916e21e2946c09d063203823ebc063019a1f5c45a87bf00fa001413b486f819a1f5c3ed88b5114e1efc437807b000e1282945c06f06360382944c4cf0ad14a160f7809325094a1e06f8346902b0dac40a528581fa4a0e1b591d2a50300ec055527f8f862072933c0ed0a72499a93dc53100c6114493d527d80c649ee26484a2a4f303b429f868724cd49de06687db0f8601f292fc0dd24bd49d632885748fc31f8406652738eea185a938c77507d549be1638346827b018c0ae813ca4db036c1a3526b86d20a3a934c7c31109499e15584cb0f57018c3d552658f62129a915c15d2455498e3eb80cc84ef09dc142526187be310a92fc65109b615d292ec063053600fc03c525b8f8620aa92cc15d01d60a7c1838814a4af018c02084d100f549560f180db0eea0fa48dcc4170695205603191e1112620541418011000a46e28f0c0630f8e1fbc8f051d7a3ae0a22929c06302ba0502928c77507d1214644f8850a49f036c1a5524d858e0d12925d1db0ff1207e449881ea48707bc0499242a49309cc923c24b05f921d642a8874a48b10941a5524387ca064c42988930ff947468e880cca483015c171923f849609b291ec7d901991ebe1d680cd0f5e064a91dd223083d48e62128394a39709248e5523780c6038c053807b246b1f0c3e742b1875a0ac2451c06f114548ce04a82b0906322e44185231866a107a917c3df083548b645f884591722112915c06301d6079c10e813b2453476c4035227911221543ea47d3903e224c3e9522586360d2a909c35307be484a8fbc09905d647da911c8ad10b548861758346a43f0c6c14748a38636228a900c35304c2480290ec33d083522b645788ac8fbf1f7c066521b86ca486641c886311661d7a90bc83d117221141d8488b9172222a90ac35306c945b61a983b0903320648b68340a4270ec48ccc41b10874664421521186a60d8a907c203082922f61aa83e3076122ee45e88bb234548360b58082a417152c07052098aae18da40dc35324011e9e06687a71035481e45a8818a40b229c40847c3914e1f0a8fcc067053e47e2901c0650279474e03291d2a4030d8c8ffd18d076147f645e8842a3f7194411e51f9807a01e2418c83106c51f3645b87cca3ef015c05a51e7812a019c12391e7056647d640791f3916e206a8ebd1d7102147c603391e6a3a31f5c45a87ca901b026402680b48f67013402781de8f6321d406687b30fc11e8e40688150f461ec43df887323a147be3ed80cc8f5703343eb87db0f461eac3df886f23a3474403e51ed819a128c3ed91eb914e21ba8f4c815112621ca8f3c247050947960e88236a3c7114425451e180f2000c09d51df813e47762a280e0a3b3476406651d5a3aa03328edc8a70fd547663f591d7914e1f6a8eac7dd22be04ea8e9c0cd0fb61eac3f58142905b1ec441651d1800e128a8d4c09903a246a23f3c8b50fcd46f603291bca39f055c04151cd80ca00fc075815d235701e406691ab0f7d472e193806f06ee0a3a3fdc89f0ff546d68da880ca39307b409d51c7916a20323fbc8b70fed21ae45a886aa38b03343ed87ab10de128243ec0cd0f5f1fdc3d3c8b70fb100260ca87f70ff61e9c3d787d910fa033400484eaa38710ac20851c18ff6227c43e51bf9006087a0d6c09b035946f607e91bb819a1f6c3d587eb02791fb63f6889f102546e609d8079236f1f9c8dac8b50f7d46ce40287e3916e1f8a8d8c1b5121146be3d8881484ef205406687b10fbd09be137801f04ed06be04d81aea35b091c14141af820e06ba414c341019a20a48d5c8b50fad46a602a80b491470924147408980d602223dbc7b711452106010803504d9138e02984e2881f026c0d7440d881e036c20647bb8f7621028c6d18d1085469e12982550e6546968ca87bd8f7a22ea8d1c73d0ef5468645c8830a33f216c20d47bd8f7a22a43af519d8e7a1d7a8cdd15b006d46663de8856a32f180466e51958e8a1dea8c9c21b0839464620e836f1077215c419c8bd10751ed6419841d0f6a216a8c7c8bb231b22f4417518b8972118a8c4c35106c91fce3a4878a8f731ee43f9518780b609c28c2c7b5107e0dba8c1c8af10654606390912ea2ff0c8c162517d8dd213ec292517b8f261d8a8bcc74507c20db28bbc01d006612528bac24d04960f1a8b9c5b10b5604428b8c06b010545be081812ca283116c8a0416382c603fc096516d916a20a28b5c3cd078d45a63cb916787a21dc28b2c0dd0471458e038875709794586438915f913e1fb28aec0d301b200da8adc24d049e1cca8acc1790259455e035818509ce02128aac55701c1454e0fd816b0471060e035818301054546035818509ca02120bdc17b0bc1453e0b180ff025d4536325914b8a9215d28a4c06b010d451e21b834aa28b15a443588b51101450e18f870aa283027c2a685028cab19543b846498c921dc289fc79d0ee144de04f8455226d44f62a3807109aa114c25e44e380d6138c043513b80d6151c26e84bca27301ac2718084a26f144c2a28502a26b1bc4391913387aa1dc2898c723225f0f4c3b8512d84a20b12895c7310e520804101838ea25301740f051278d2a446a892c7791152448e45e88baa243043c0d5511f8e821d7a2c0c57f0b0200da88ec35507b60eba88dc25106420a5a88cc33b05a5445e2b085651c61) (ReplayFast.packedGroup 6 0x4dc39c8654a6f3194c3b8537789ce022a9bac0b303b94b1e33592c6a6e71a2c3488732a6e346a40e8805505e204dc39c9366a6df1d543c4536d90ea12823d7c095061e1eba3d3c095061e0eb43d351b5a36a0a129b5c6510aed4da618e9244a6cb4d949b3c43d086a1dc29b2c1d50caa0d2c1a680df016615ca9b1c54709794bf617892fca6c3090c92e91b5050547a68f48286a6bf137c044535d80da081c070535b88621dc29acc7530f2a188c3c653578076133c288807b246b48d405453558dd21b8a41dc83b08354d4e3818788a37f1f9c8df53518cba19da0bec04f02f94d1e2088413079e4d1a9a7c17125654d3618f83448fbb01b43ee534b88560c741a553498f2e1e2a9a3c357078d4d161f880e0a6870c74105926aa667082c99953418e164cfe33186e2a67b1134250533b8dd60bfa40cc20700da206299cc21f01524cde3e68804a66b4b7424c532d8aae4cb2999c32b22a94cc632e86e2a3d347a4253532f8cc61a7a996c78726214cae1a983aea6531444054532789ca0222992c36323424c8e42c841aa643456c139531f85ea0bcc3b8531d88521dc2972d2e50f7d4c6e2298494a63309d401a8496a62f21dc3f087bf10ea01f400384a0a5e31ba49785315902e21d4252531390ee46fa988c32b0e154c3e321857482fb05f48b8530da406492c0ca530b804e09b2984c3ab08154c1e3e1807ca60b155422984bca6071034205875306561e22980c68725ff113425152fd8a4202e297dc7530f114be637582f8a5ef081c97ac0ff02a94bce0f680fd24050bee2aa80e085ef0bec3b782f6a5e309b412786e2a5df457c90152ed8dd21dc2975c7870656104a974c03104e94b9e31c85e0a5cb1f9c09e52e38a3e02e2970c6eb05f90ace04a82c9048a0aca96fc7cf23b6480a96ec45908ae1cca96dc05705ea148c05c52d980f246dc8e452d786561dfc20952d58f2a1d4c3118788a57f1efc958c7e724054aae419882e82ef05dc950c04f22e14a564099289a2be050a942c15d23914a0602a81d1257d49f63ad8394909b47cc42652798eb60e321c9d1db02850e2e1c5872b072549ce14491e90945499e07e81428fb701bc3ed4009812e0022159c30505650596048816484ef019c13b51d780ce475a931c09724cd496618392788f4701a43d151cd83ce4732223c067088d0ac604a82b0a46f03bc94451e7812e4a528f1c54324e522e61899284916f14ec8f148b5812248da457c1e72561229e03892a0827b079c09e48a583ce4962450c53324f9227e048928091370c348f3489980b609b203ec06300f901e6031807880ff018c03f407b80c601ea040c0630101064e04981928507019c14140ab812202aa0cac0930329065e0498196894b01a425244a380d2128a053c091014d13b604b84ec894301a425044a980d212a2253c069094d0a1e03382868517019c145428580ce0a12144c0670511050e0328142827f019409f414180ca050209dc065027513ae04b84ea89df025c27740a9812202a215ac095056913c604b84f0810701b4041489782da4aaa41fc8af107d208e45c88228f53229c3d44877916a498a3d0c8b50f41218e45a887690c3218c430484b90c6212a41cc8631071225644c8896900322644004893914a226a42ac8551129222642a888890d32154434489191262282433c89f1121202644f88088f4b22dc3d247ad916e219a00bc7ad002d1ea63d480168f4b1e9400b47a18f42005a969c3ad03de0c3c1f2529180ce4a428e4c0fd00ca47228acc05b22b14b260f292c8a5a301348b8521f80de487a8bfc09d22fd45ee39a917aa2df016c8b74503813e140a05ec099017902e604c80b88cf31cdc33c512780de449a147c06f051d0a5e0378296852701bc149429180de0a4214ac06f05290b1604e82c4a25b027489644bd80e212f20aac06d02a9022e035808a816f026405b40b5813202d205dc099017519de39b86768cff1cdc33f467b8e6e19ea33ec7370cf9166639c85988ec71cd43b15121813644820d5c09b035506a604d81a8a2a3014c8a8511b80de446a967c7950ee12066195920a8567206415952cd8dda1dc2906c06d009a4832965c06d03f605b40aa52c9812603ec0d98192a58f19a401b52c58a3e15c2961c79f0ee14b0641a8827914a209a8fcc0ed23f14afe04c80b7016a08dc95f86f107a20be295fc099016e02d411c82370de20bcc89f52bd80da07ec0b58154a5770c24078841906814ae63788524a56f01348e7c06b239d4ad60ff8647047146b631b88538b0617d2427d1e11023224c4294447862607bc1d691ad07d62044453884e887f111c3b4843e90ff215443f52b380a245c2041c04f01051fd645a87f4a56303e40ac813aa55f0e5c1a552ad8136081493552ab80de07ec1bd8154a5530c6c1a347dd83f60382066c0cd0fba227c44886128f4f1e9c15a513980a644e2043c06b00a2021a953c5530d4502160358084a54b01348ab52a38fba0332042c5c50b820212950c54701c149ae2a480e082cb4744055408382ca020a046c17301191fae18f834a8fcb227c3f247db80c6033403187db114e1fac935813aa53f106410e4caf8eea32ba94ec45123894a6e04a91d2a53321ac3df52978fee21b23ecc0cd10f21f62914d22904414a5622884f0a527155c2db51d7a3ae0332948c30d2359)) (q (ReplayFast.packedGroup 6 0x2e41ea80b6a88b14e422884a9251e13c23d0c06704861e82a21c4370689510629e84510d1212a2a1fc689094d50f604b853b10ed50ee18981f723dd3a7607380f11d3950e602a82dd017150de10183bf035150d63a18778a86707f407054318be244daa17c1ff01c150b62a38570a8570c6416d942984960b12a13c051011122ee45d88a8a84b503c070809b078d29e6a128a5108da29e2a12c46f08d62972a11c5090a0e3db2a10c3a703fa50729c8d3910941507e37286e90a0550762e1823ca83714cc26493a7a74e129aa0cc42706d2505e0c3839ea82b00ec28480a8a827179c27547d385961f4aa08c05b02651f4e05387d32465503e04e832301c150368a0940b8dd21b7aa04d1371ee1501e07c80fd1eb95016086840ea8031e943e051bb80ca46ea93fd27f24654fee16593f5848e48ca9f0c05f006d4f7612282cd24654f163ca8788a77f188c20653b9830a02229dac5410d06128a24ec54d093947660f391d90281469610183bf0646102a8bfc3bf22fd2b562dc85c109292aee17880b89553460c42d4a9387da0d5c1e04a7d87c64692524c0b303c128a65148c3f0d7a34f2514c6c70d7230ea4d5c79b0ee125ee08081a8826304dc00e8130919b0c8c20945798af22b544668abb0c0216f454948cd8af22b542e788cd1525127622d84bc8927124c010849c9277016428c8455092923363048607127629f4374857915aa1e6439a8091012a1dc41ea8a2907a626ac4248a49104e0b5419a897a8af34f742bc93e11156208c42293fb1576500453e86e70e6e23343b88a29127617fc3048aa927ea2a4a56cc57d0b3128a69dc93be919b4ed456c8093012a1e7452494031356233451493bb87be0eca466c8cd011e024c048809527760af449d93310bfe4f12a01c091012a4f3aa00d3e111561b9c9fd8abb108a1cdc2bc85fd0c162aa449d93b914520f3c0d087710ca6076a9fdc57927f6180454949ff8e7a197427d85ef13fe1b729fdc5f90c062aa453e93f58afa45d62458598958f1d6c2db4a618eb60e3a4ffc6f30c1a1dda4ebc35107c20dba2bcd3f51552275c54986070c1229f449d89ff0af21cb42c5858914c22b1c376917511564f828bac113119a023c422888b2772163c5148465079e068433e805b22ea00da530c9ff0af2275c549860714fa180455d93f51552044c9f088ab1116163c232846d14c215b48be49ffa7ba275c54986091276181c53e860115764fd455493b515b21bb49f088ab1152211489193b9145206844ff85f10c1a468a4ebc9d727f624ea9ffc48b0cf94fee3058a7d0c0a2aec9fa8aa927e713ec9c149d7a7ea2aa42be811313ae4fec53e860315764fcc51481a127fb18642f853fb93ae4fd4554857d02264f8445591a1242a28a49fcc1a127ef13ec2fa53f58bf217ec55d85b915254fce9dc93f1908e460c90a53ef8eb605341c753ed857a45aa9f5c65d0db927fe1ec93b515b20f3c0d083c30e4a0d5c3b889ff0f3a0f8452453b9812602549dc53e98466110a9f3c4fb0bdd4f960d085f0a7c7198401b53e1a76a467456c53df8e6e4b329ddc65d01661da43b382bd0dc60bfc7bf84f904d609a40ce8036a76b4ed43c98ad50f2a2aec301860114fa2a4c9dd848b27bb1ae456353bba76a1e5455d85f915521804549857d2776211c45691830f262b542cc811313ae4f669ec8364a7b704ac2cc53d78cc2197c01b53bba7764f5c3158aa8a7774eec9eb8aa8a7b31c643af53d7a76a1e542fc8abaa7ab15f42f753bba76a1e5455d8093012a1814300893b152615f42f881a127754f4e0d093d18b0617c29e6c7290bdd4f2e1e68770a793488c20e53c1844e03829dad3b51576188c466808f012602549e08aa9279629f4303860b152624ec2be85f1034228a49e6808f119a4ed455d862327822aa49e58a7d0c0e2a4c39c857d0bde182c49d8849104e4f449e487710d9e1e229e4c74927922b529e8c091012a0f4c1ea8a4913564f3e19d82d4a79713ec2f993cb0bdd4f060498091012a17fc2fe85fb127629f454986e927814f361d983b507b20d543c6875513fd4f2e394878d04061e24195870301c14f2636285cd14c14f1e15e86dea78b13ec55453b5a76a024c04880950c0a180449d8a9327831ce43b883d5079e275c4d58a2906a60ed49e08848a78706040ed53c1904e0b5c130897aa77f0f3c51453bd857a0f029ddca292773275c9dbc35307694ed630186e914f94ece456875e876f0d541f183b6a41f0c8c1df920ea7631d4c3c853af80ce21cc8f591af23de0034142506d81320382819c01d04d9405602c80b687d70eb41f55011a02207b48195011a02a40440fa906ca02b07cc0f781f7202940ce0f881ef20654eb63e6886ca757114426593a989464e9e94c807ca74b07fc93553a380ca22dc8b08142a7431f9c3e5539f837e029a9cec30908320f929cdc73704e54e6602080ed0556134403e53978cc61b729cac30908321f7c40883e4a727010426284a327234a6403d538f809a02da95ec107257918a6314938d8b0617ba9c5c201020e06a29c4c6f10a554e1e18e8346a66f029c99b821ea70b07cc1b5813aa707160c30c85eea70304040fc81c9035102ae07480450a2202aa998c6e726614dfe0d481ad021e17ba8f2d37123c94df60fd842b04794dee9b891a903a2015417882ef047e) (q (ReplayFast.packedGroup 6 0x51b44c68a8d0bf62a824c6c5bd151524e604f809b0be524c61868876925b0344493c02d051d09c6138817d125a270448a8191124e2632496c09f138d249e04f80990036027404d90631f06029416689ed25e2414211ac235139a24b449385ff046a24b4a3e85b91541249ea3e893120ee51f4498809f013217f4493852b09161ae449c492d846a273449689f90c122a324fcc235139a24b44fc89f30c1629ba4fcc235139a182449649f3813e02749988099005e006c4f9492d813e0264017801b013a24d44968607124e4cc44f9c6e913e527364e089f90e8227041e980990136077c08989cd1397486490a439d8f2e4b3211ac605046a2a2ca3e839d0bf224c21ced47d0132026c1e981df022617e44e5839d223d2a2e30085f928da2a2a4d2c70b0dc92686379877892133f647e581b51ed10e7645591a1242905f61ce817d1211267608d921a92133de44d289090c1226844ce4f9587b24d624f9c52b0a5215b424c49a587a626924d0d47d0bfe26824d2c9c113e62694300899c9ef33de437583d10132006c04e802d04e60bfa7bccf7908723e061e88f7f8e6e3dee37787709ef30f44552c099013a0bf417b86ef1f2929de1a8811706c929ce04c809b03bd05f61ce900d02fa516a4f9c0990136077c09483a493830f4c04c809b14ed09c64fc82358c0251fc4f941839fa206d47b0417d94b20e74163809f00360274016817d086e109c0c1823513823e047bd933104e12706068802d051e027404d900f20aa41848328ee306d629ca11ad201138208d41d24a73853e25524e0c4330876109c21b80d1005a0a3c163809f0132006c04e826d214229cc4e083ad2662274c7cf4a738c0a27e24e0c2c7003600b41368099013a406c4e987370ee21bb44e080a51f423de41b58fa682fb29641ce920102fa3dfc16380d128d60d1ca36809f013a4cc406980d1154a29cc374946128f529ce493819114e52a962fe90ab15493e6645591a124213dfe163801b005a3dfc7e68f8104da3dea7bfc0d1058e026404e809b1efe51ac82682cf068e41820bec099013a026c2188f9902fa51e47c0c09901360b341648f8082fb108421890a1032205f4a388f8e9f33108421890a1058e006c016826d1ef606447cc817d28e30eb47c250a1858e006c016826d01a20a3c04c809d122a241448882611ef6406c1d68f9f9f3e0b2c857417d858e006c016826d08621084068828f28e205f4a3e89f712da42844e549d393a60984133897693a7254413189d29383258c13089c0a0ef1ba42fe89269f93027c04d861d0be53e3e04e8fc91f1e06d40dc8fd49f1f3f2404c809d1eca06cc7c74f99813202747cc81b520ed51ee04f809d0ee21c8437150ab813217f4498896d014a0cdc1318f9a94ef08cc0ee439da8f60e741e9946704661e6c39a948128fa1dc453b9482a14302741308f7b20360eb48508f03053e42ba80dd0ab20360dac84d4a778bfa17e43748a76a9072a8430186e914e5520604c802b0036026c09981dea8ff51f42fc89f6a8f716f4a3d547d813e026ca3a547b873a23cca3d89150c1227ca4e3d38313ed23cea3e89c711c2047447949c78232045c4e3547d91a6244408d892ca8f7027ca3d86090bf618044989383126951ee015839d003604b4068802d051e2964067892d28f6170c11c547b92d20e74479801b22e2410410a85c3151941067e98eb11f720dac14f8fdb084a3f5a806ca3314b24034900894303224102a3ccf7f059e41827bdc099013a026c7bd904d0596413aa3ac57d0be948061e9809901360774825c22f07494036806904b130648044ef500da0962814068802d013651d41478983201a09844ef5475858e51ae00d802d04d9412e50280d1003600b44d883d128d60f8c570828f1306277c82582730dde51a2825c099013a026c17f86ef159a0994806d04b06d64032a39c6bd130551ae1e88099013a260c4ef881b04ba099417f86ef159951963cb878ca7570d2c17b5041a8da2ac281fc099013640fc7e381bf1ef92966067802b02aa2964a36904128ca17fc9d5546987a2026400d809d005a45a4a2ed39b05fd4eae2e58942a083172c5584fc98132027404d8f7f208206fc7e4521785fa03441a551858a724eaa835c65b0e653e5600d802d04e53e1604c809b15673e547c24a59a8ba033c015815514b205d40b781690b7e5194a3a918494b300ac06781550b5205bc2e481690b8a168ca36946528ba04e406980d10132026c4fb8931242e2a8452c8ab30f2e51ac20a85751f2a15948354ab386aa51641ec83e30f1a2acaa2cc74128e53e56a2c8fdb03723e5290bd45d28ca24c44fb874106aa04e406880cf0132102c52083db28d20dbca2c9216a30b17ec4965047a30a23027c2cf85208d51de9b382ed068d51d60c88099013641147c181bf1f9551ce1b7875f0f7622caa38c02b003604d2a37c5750a5151ae1ed946aa8db027c04d8852a8d729041f187971565519601580cf28ca0552a34c74106aa0f6c8c854678132026c0ee54658132026c0b4816f03b1518e08e89b6a8c31e5ca2fd3410dc15176067802b02aa172c519945b8d8e25627e6c2c701a20d1a7c2cfcd037e3e12a2cc1b3036a3daaa2bc32104a20a42a2ad25728a746dc09d545186365122a27c0590171513612b82590e65512e04a83050fbd51261248290a88f) (ReplayFast.packedGroup 6 0x294c4de94a312bd4ea600a80052751528e08d94a2a72701c4036806b098e3b5a94ac07100d6131c77a510b8ec2442c94a517b8e9245ea94ac5cb25294c961e794b6a52b171c47550a38bbe04ca4a6c5cb129a1d842e390a311d5442e2e590a29f7f01b40358fbea197132426790fca18f1efc43584a0a14b4eb4054494d84e2171c4a64fbb8dde45a2138c74f073209c24a6c7611f76131c26986c900d601c40ab8025003225342de813312ca046c75f50418e9a1d8a7ddcfbb13d53dee7bd82729f7741040ab806f00da009400c874d0b7a294c4de8133023642947dd504182ae01bc036806b004a00643a685bd04e2294c4af89bd0266046c8528eb5055605747f48437208142964de895f00d60064013827f14be525c52e827304ca0a8c75950a38aca23da84ac3512649423e19e841ea10b11349c9502980e201bc0358f15204f428c15290c6a02f17e45434a798c022a424fec60113dd1d86036806b297e055c2e389fd0b7a1d847f08a791df23efe7a38fbf1d7201b4035900182b23b4a7dfc06d1e8e01ac7784f479e8e05740af8fbe9e8f3f640ad901694f352fc2e380d913fa16842de876102ae3f8477c857514f13c2694a828a94f301b40358f0914f23bdc76d81591d853be60128019026529e60389029213242947a347618b7a168439a90011df21d84a488f0925da055c038806f0052006424a90272052426484a908529661a1c5298a5f292e29e2814c15700e201b40ae94b114b5409e038806b1dee3d447a584c314b5400606a85bd0b42055c0128019047a5244784900102663fe2800c06d00d63cf47f8c15b205d3c260ab83991e12409c865895e93fb16f44fe4fe181aa08f41e9823893fb171c4fe949122153be606c8575211d27f62e394bf0e9a01c403685b70e5a01bc34f89fd1df23fc27a3c4cb12bd3be60ab8025003204cc77c94c102b605747f04ef980da01ac76e90291df127f67f8815701aa01c40358025003208f42138399026640047a98f4713f9400603894c102b64004804836b13fb1a1c4fe54c180e201b481d84cb0546257a814c1591d893d1e036806b1dba0dac7a34ff182ae01bc036806b004a006478d902902b604cc7f854bf8b9623dc2de9498a97b0f848ca94bb883652e643088c294930f5452454b78342076a52dca5b11d6086c51c54b581f246eaa59c4d1212952c62659038a197253446a8071004a00644b281330236132c803502792be01c4037806b005200647a88f1909861a1c7a585bd12f2525c24c4f0980e201bc0358019004e3c241399497204e3d4478c86870d92297a813c06f00da01dc4f58a5f04fe409c155815d219610dc85254af80e201bc26582a321bd52b61508efea9573bb41508eeea953035c1a554a785460aac83f54a587961112a51c06f00d63f4c1518eb0a94301bc0368403293f0d5c1ca50a580de01ac77b82a321093c26037806b293e42941518f08a93f01bc035829d05523c62a4ec29f053642b2a4dc0150951423e036806b205e3cf40ae908ea9331804478549780e201bca4ac65b0d3d524e00c802704e5524606c8574a8bb1db4a2e548f8f8a21c426484a1000e01eaa46c6d90db61a629cec1e92739522e18382768f471e8c142519183da07bc8c8425b8e5a1cc412d5489821a040c0ed5487862a0a12983c569260e2212a42c04d01114c9e0299326a907457425e54818aaa12f2a3fc6630dc951ee37f94798cc61a62a38c51928cb1154281546181f606e40ca545b8eaa1e2a99fd1a7051d1f4e1d682cb267e064c00180110fa54cfe3fe87fb103e1f441588005014d4c361e78770a5e3179c0cb527183ee0c5c93847d3860a1f4a933c1ed24cd11862c284610e654b36186828aa40307344bd51b583e6050a8b3c4f30c5142ae0f680fd0366056498650a18922016c33e4a9387962a4a5d4cba921422bcc08d8c02a143045c08e8b6a97532c945d481191a492436850890d023624a2850c119022e270a83bc06f052200b4070506587961dc2831c7510f1141862bd90518eb61cca826c79d22cd406e0278088a01f05343ad85c91f9940363aa83f928c93f362c185ef093a16da7d7c1fd281d3e9e0ee81db00aa02e27d2c4fb0a553e7e32d86769ef31d9c27a852895430f5437880b305f911e623c8489006d2a66131833505b12a361f0841c9517016405e4a83813e027499f4a6f9e1e433c26290d093db05f44f68a6f04e22a0c56b86b1130529be4f68a6f15071b1c356897c94df27b4537874d130529be36486b115ae171c53149ed813e02744f6874b14de260c35e9331159929be04f809d0d721b1c998897693f3196c25a869e93db08d44f686b90d8e1b144bb89610dde196c33b8487090625a4303896293db05f4138823513061af43648acd14ce1bbc32d8677090e120c54c8607150511be3a582718f361d8a11ac23508de28844e089190bfe182413849cda36a01f24c6d02b21860dac874446f8c0217e4138ca1928fa287a11ac98d0b8626344e08271046a05f44d8894308de2734558947d13e527364e085ff128511be04f8099013a026c54180a5266211bc4fc8ab088df2b3454180d1019e0264017801b28fa3f2454c849b082a2b8423783e31f5d263611a898d13da27324fcc1911f0527b6560947d0bf22ac24e6c235131a2b043008a98938f0b3c7d2498d8b7a)))) (q (q (ReplayFast.packedGroup 6 0x1ac038806d1dae079c07c806f1e2a035c06a80611cf2087c403880523b61fdc457938506d23d0c210840b07560ee49648ee69cf301c403581bf1d560354038806b004a00640d881b329ea02d213dc72d0b31059625f80d902ca15d413d48d58bc21a862bd859884f709ec46a817980e201ac8898f49099a3d420b2c8d504f61a8406b80d500e201b4035806121fa39f475e8e791e423d2477a8ed71d7e061c328817903ea3d4477285351d5601140748511228e3cbc18381650e220b2c7aa86d11e493c8603584c31de619448894ee5a3ca46a417392809d7b39f446a827b00e201ac79c8f371de213043288f3c9cfb43f431c88d504f61a8425f807100d607ac75e8e7d1d723ce479b853f0982113479e8ec31dca3a9c81b81d721b93b963ea80d900d60184012809101ca01143f08313061a15c479a8f210a0a02a40d881b5286e3b92761c06b00e23ce429f80d901ae21d442a84a90c2a1a0434487730e163d0275ec8d504f601c40358e791d7a3d247618ebea06f193c9bc87709d8701ac03884cd1ea2193c0c084bf1d8640dc3b84ec381b23b0a75ec5b91d794de606c85210ae13af613d88d500d653b42618ebca6b701c403793398eae1a7a889c4c729b139e6035802500321ce4a778e78a22301b403584c31da940de86e90371df143f646a806f00d63c3c8898eb491ab134446a50dd804a006409a85d1025940de2e794d6a00f0dac452417982f24de2801c7570b6d3b0e374857091ab132c13d807111aa134c88848d5897e03642ba807104f6132c87e9003030201bc86e806d206e1944849815d05462352477c61310aa1fc213dc27b11de132c03584bf0052006424a859701b252c47618fcb95aa15ba477cfcb004a0064a7888ee9d8301b403581eb03ea3b22477c6a104f623bc26585050a7e01bc03580611d863ad428986871d8222dc228900590da3fde43c84ec9fe752a47e0c43926b523be263827b80e209ec80394f31f95236e038806d0e5a1c9c2db48cf8dea0f84a1a427b9f961a8425f94cf29e601c40358ec50a3a193c3b8865101aa01b4014802500323afc7e08fdd02ba09eca2384951ede17442e794c311de535c46781a9014a0f3446d4fef879e06aa13dc06b00e23afc0368fc102ba03ac0fa806f1fde18e430680d500c21414289851f200a3dbc04b853b007609ec7e78ff326fe06c499c4ff380d601c475f80eb00da3f040378fef01ae01841d583cb079a0ee41a48fff1fe60dac9ca427b82ba03ac13d4fcb9f96541425f95072922171477c4fcbaa0a12fc01480192a0e1254289806b0d4203640368ff70aea19440c58fbf2706538c47a85e71f95541ea8284bf2a0d54263289490aa0f03642dc8574aa0b01aca82950709963cf2a83c4c72a0b01c4882806b00e253aaa81c7310e5616da13dc0fd04f554061238276a7bb0c349ee51f1861a47c228ec0d90a394d8614d9360a9ff07cc40a417982f2009400c81d3025953d677394d3879a06a2883c40b1e853d3614c948a9e971bf43c54ec58052006439c87370931147628e85708d431a84762807100d6441c7a586431e7e3d4c0c084c329ea3d327a5cec5220e3d2ca6954fb81ae0d1aa7cc1a106ae0f0a7a5c06b098e130c7a594f31e7952863aa94a0a9a7441c3508ec500d601c479c9113830253e2883c6a11d8a444c2dc84c5099e119403894d30c8653b488354d380e2009400c94ef29a5444e3508ec500e2444c32194fb0302134ca7ec4cb220953ee76286a129f316e477c54f78052006424c86ed092953d62cb8ef8a9e7165ca76511380e2009400c84cb2226441ca78c59729df060409954ed83023be2a4fc75b293d1a8635087610d8a2af2a75c4d31e7153a645591a1231140261b5910ea00f401c038806b09a63afa762cec500e201ac75f900909a6401aa73c5fb11e940260388ec52012539632194cea98701c47e78fdd03b2530c7b74ec589963b12a71c0d901aa009420781ab079e4b140f0427b836a09eaa61c1b5119d3b160358ec500d6538c32194c2a9c701aca6794c3a9623b0a350c06b0c72159435094c3299e3b0aa70c87123d6457c8f7800b2405530e31c86a10aca12fc06c807100d6530c2ba8f50a9bf2b4c3658978a9bb235436588fca9871a8425f80d90aea530aa6dc65b0cf12b1635986bf1589530e03585651e7a12fc3b094c329b3130c7a554d787a60ea2824c31310291a8635090490aca12fc26584d10ec2036403894c30aea4442350c4cb0d4153568d08366a51f4a3c25446a18aca12fc06c807129a91a7635087270d3953562ba9006a9830354a6054d3a20a534626290fea093159425f84cb2091533e25f9490a09303640388575220909ee048803b01521f3c3e587c323b621dc03c827b02753e1e7c3904903723e5a7c3c1bf03663e1aa66c07100da40640ad8fdca2eb15ec8ba54cb8eae525aa64c4fb0db90bbe1778344a98f0dac18991d8a98b1bc4059852ca98706042cb85e0a983061c11e528fa51e13aa8d1c3df234546f60f691bc906320c445554bf8b7e0ea2a5bc2652421528e06a8157047a3efa885d0cb1e7125363da92148ec325343b0910b0b8e16f4a5154b380e201ac2638f38a96301c403594b0a94703540ab823d00e201ac01280190266528c269929527260564a58c4c71d7d528e0128157003204cc06a823d14b6) (ReplayFast.packedGroup 6 0x3fcc7478519097e17443d0806100d639e404884c71d5939e674784bf0ba21e84233818700d639e494a8ef69cf33a3c28c8505097e17443d0815702ca03e4030806f00d639e47568ea11d4a14cc73e4e9b8bd606aa73cc1e702ae059407c8e788ba3144c2e84e79837e4b7c73c4e7d83ce39f21dec0930122025406b80d500d600940138ea71d363a8c1de82c507aa06a2753c093012e01ac00c88cb288e14547744e8f8f423a0c0bc4e8d89863bca2e8c0d9005200642b785d109293a0e25f85c5292139f618380f123752326398839488cf059408984671f7e01ac03084bf00da232476984c92a123fc2464c06b08ce05940ad81131f7e12fca8488c888cf01ac3d08467119352cc79e481d8a0a1252233c06b00da1e84769806f1e1e018440e8f37089a23243f884671de2079ca6786390c863b0c79f48c9897e542403587a102ca01b476980f91de2079c901481d897e03642ba881d0a0a059403587a1097e2054753804300da3b4c07c86511de2079c96f88c6903b12fc06c802900323f2a40ac0d925891e86265806088d7079c1f2c0f924050bbe0fa920280c30bbc03883e500c212fc06c84d324ea44121f2c4bf02ca0bbc030950907ca01c4037846b02b603e43d084272982191c26990df21e244548fc81f5257d1e86235807100de134ca5790df21e2443c18380ed29fd11ae038806d1d7911a619d841e88cf12fca8443e5886e52a21dcc1d50ee10186177816500e20ee4846846921120184a7d82f100e23a3c7f9406180e201b480c80f900de420c08994cd007a12fc030802900323e5c04880e307ca11ac3e780a701520b1c282855d20f6497412187c10f4a1f8c23381212126163424a446b80e23e5c071806f2106044ca66803d08d50f960388f9701c601b480c80f900de420c08994cd007a035c06a802503623e1c0d483ab103a42440f9831306d64e1440a87ef0536204483d83e5082e0d1416382db0f42421a40ec02501aa06a41d580d700e21094a1b9087249a1e8603780712106091c18680e324662074235c7c3054601e2234c16500e201b41dc901901f201bc841811305de533406a802523f20c1c3df92070fce4e148488469036211ac7cb8f87286e06a484383ab27f511ae0b282ef077201c423481b1003202dc26984d12132147c849446980e201b480c80f902265334037908323f21efc3e087e30f9a03b401e84bf00c204842c684d321323a0c849846b08d202a473e8f97210e490483d87a1012e232428a90969d0701c40148019092a141428f80a91f2d0ee61dc8e831d193af626990389d1b0bbc0b2815f00e201bc0368ebd21be40e487880f91d193a0e75e8e8307720bbc0b2807100de01b488290df207203e4a548417084a40249154e8387720bbc0b2815f01d60354038806f00da009400c81b1037e06cc75e90df20723edc83981e7016a06a416383ab1d0647dc16e90b721ce4974121830d24fd3a0e01280d503520eac0368071207201bc86f90f11d0647e414f88150f7e443c903943727ea439a75ec4d305dd3a3697291f89d0701c4012830706260c34877943721c9232e06a80250032073ca6980b487730ee40f3806d00e207aca72903a877312fc06c83b90ae922be14d90b087730bbc0b2815f01d600f41dc88070f861b2403c455d80324c2a219cfc106890ee631c82ef02ca057c07580d701aa01c4012821f044206c40df841708663e1c0d4855d079a0ee47d88419068a3eaa2aec07102ca0bbc21981bf097e157428e84d11f6915760388e830ab7193c3b84433836606c406a8025003202dc28f85150866156c9c181aa8ab701c425f8e8d206d10ce0d88019016a06cc0af80eb007a0354038806f00da018401282e505e60f340d4907120a6419c837905b2026113c92e80f91cfa1f02177c07100d6059425f80d700da39fc79c8ed701f210cc77a815903ce480c8ed88070ab615747a888af01ca03c47558f2f206e4de47e082ee915f18e4035807100da3b5c0f381591cfe087c45781bf206e3aaa2aec63900d601c40368ed703ce03e40ac920323b6201c3f888551cfe0354012801901e6087c45781b1037e06cc7558ee7016e02d40d586f10bc61dc43228f530a6a184a2adc06b00e201b476b81651e7210cc77a81e701f2056490191db100e12fca488f5101e6159410f81b1037e3aac079806b00e201b476b81e701f20564901915f00de3c540308019016a0b1c2ad8f2505ba15942ae8f2f11960c1c951455b81e601ac038806d1dae079c07c81592406476c40387e923e601bc78a80d5004a02541868247237648cc2ad83ab043e06a40d98ee6918f06fc4634e7d812a091c3d24e798086231e07280a8886701c4035806d1dae03e425f8433118e52447a848c7a98201ac038806d1dae109c7a181f300de3c5421b8f2f060e0dac46380f50aba474c45c80911dce072c755443380e201ac0c3865100da3b5c3238f5303ea10cc07c88c704660ea2463c18700de01c40358f1500da3b5c06a8025256a08dc11c8f53086e109c32881f51e5e3d0c7a8830701ea0dac29a88b923a63b9c463949f035124c602181b9024110ce03580711ea2191c7a985350ca601bc78a8e7f097e035c06a80610052006401385cf02f253dc24a87710a0a10cc11b81b103aa0f3c1ea8eab058a024402180e901523c9449887ca915f)) (q (ReplayFast.packedGroup 6 0xd4441854a98cb6527e3ab8732a92315142ba548fa5e21d7aa43c0dd082551763a98732a87f12349ed543b908e4ece39e93b2a8630f444d5510f8f26443aa10c06114c928e60308a38a83f0f847fe541b8646080c20853fb831a4eda9fac033004204ca9f5c5f91b9d4f2608d8364a7471cd43cc8770a73f161401b523ba4761d7a9cac74507c21de2111c22301c14e4e3cb8788a6f31d5c351518da31a4caa9b7c7510d454d6e22a867684b309641258678a6af463c3bc534989063e7a99bc201020e06aa994c7b523114c2e32d874b0d314c1e08e811b15f14bc6a6a88aaa57f047495f52eb806e0d7c972c5870e654b7e39685b6a59b161c08852c580be09ca95fc21723124a56554841ea513008413952818e3e1dc293fc1f9088926ae39a89aaa49b4edc8c69210917722ec3af524b87be36da920c05f0a5948aea74911e9ffb4f2488f4ffb891e3a2e135867c9d133fd47fe87751ff53a1e7448e870eea3a2a8fcc6f5286947960fc80e0a3c7123c29651d980ca47628e0c061137944b63a68732a22b0c641a5511389ca062a48fc061123d294e0308a52a223136c34e510f8e921e3287ec65b1f9943c61f188bd21df48b43bc50e781de4c1a3e9c3090fa529f63a28a7ca1cb039499b49ff8dd227fa3d7c1ef0f5d1e9e0f787a6a1bf1daca2e50dd81de523a85bc06728754266077941aa12f07d49d143eb861e0faa2aec6eb0ab924c607d8930a127132c889509183e24bc2830c73920c142362a0943ea11303a49945087863a50ca841c0e926ad0ac618782b0a0f714e48f3507383ee478a45bc069116d22d601d88b4921b14c4486464f840a193a74dc2051d35231e02188c6a0e30c7c8a34e9d81da3a72837c3e12329419e10592ea913f038c44f4f518f2e3d42829c6e727d540ee02691488fe71e4c3f95039864244b281bc60b14e9409e34487a2a03306842f95013834240262f88731078d3fc60498095276d3f862ab8f31864a0382783cf311e0e0a7c8594f3185320a6c7984fcb8e560f027e0c26705ad3ede37586e7134d3ed608983669f63068473d4fab8b3e1a627cbc249051d3d5e1ab838c9eab0fcc3c54f5187f2516a7a6c031003a09ca437c86f0002003c9c84f498ea64d227a2c24905250a1e9d482869e831cbc34f4f3f8cba1b9c33c4f21a83e1b7a78cc15d20913bde07687a29deb1cc41c84ef3a36e01ea774c42728413b9622684a49daf0b2495d47a3a7521e8a769c55704161e1c31b4ecb848e4b32764c62b27a13b163ca878c9d87016c09a4ec18bf63b026dac6b90d5a36d2760c6090c0e2fd2753c6bb1d4d3afe35d86af0d8a39ca75ec7590cb61a6263dc6ad0d8e31ea63ccea71c2a1b1c63c4ea78d921b146544e8f8d4a1aec35c8e169c2738543568e129d1b1fb40a04e8382e639f627394849cf715f42f84ac5840a25ea4eac667006d2436227850709d5232e20a8413115f0f2c1e34815821e17b420747a1a04e0a7c457477788224dbc205464f8a9e17ac31b45d18dd219a427c86dc8b231d5c34c455d857a0be228ec31b0521145e925819688cf016405a4433889a14cc05587cf23d612820bcc239209a08da0b2c689290d018603084cb00d605e40368165299e145a1dec7cb10c613b20b2c06109961744321865100da01ac0bc806102ca12fc73d8ec91dba3b0428e855b08ce0ef42198e9888cf14fc036806b00322054a2388cb1daa141428a8ec7089a3b6407d81b30bce13ac8e08194886701b403581790ba239ec030851d0ab619443218edd1d823b2431c816501aa009402180e5037e130c76a8433058e0f541e6939f266e24340d487cb0b223b1c3fa943128c2179c76c443380d605e4036806f1d9a0184343853f1cf6119c06b855d1d96090c2198ed08a3b12fc28e91108ba305e43d0806d00d6145e9c98eda82f31e8428b85d102ca0184035864f02b21ddc0bc86511d1905e628b817891ef072c05b4777822612fc46a84bf00d616f43b091130c1a156446d935b13a9193e28b80610c9e12fc03594912225193e2e886c50b8623f228bce83097e1744233806102ca0364037806b0eee23dc0ad8e8f0b7a145c3278eed1dee1a1c5698ac5091616e42b7464f897e01bc03595091e321a1ca6f451782b612fc74780f900d61a043278ebd0a3a145c77b8f570a7211442dc806f00d63c64a60842709523d1443881f306d64a22327c0d900d6193c73e8ea69d7b12fc762815b1d1e1dc406c806b0b723f84753c5751ded3a3e01480190932532c4ea464f8c9e194c77b49d580de01ac4ea86871e32542477649d59522046c4ea48f79d1e16f474785d111e2170c30088f69d1f1744a6e47778ba205940ac94dd0eee18e431d87608eef05940ac85d111ee170c0b281590ba223dc25f81e701f20184014801911fa16e424c88f124061fc442a8e8f0eee14fc2fd86129d1f1cec39f949711f51dde25f85d102ca056447e85b911e200a400c849900c201c4037875f1152448c74789010eee1bcc34e868311f53a3e03687530c46525c7e694e68f7b1ef43bb424384863d32741c4c700c139f621d94c08a2f00a400c85170dce125a2e8c06102ca119c3d085d1098e3a0c0c3815701f201bc0358f571e323bdc29c845103ce480c3f888750d0e12a22e8ce8f097e00a400c85d11cf316fc24a45d1897e3a3c76284670a2e) (q (ReplayFast.packedGroup 6 0xdc0cf874d0e66040c2e59562a913197439b874b0e02525c39980370206522408681df0be207fc83655fb867a52f29adc4550aa257ec28147a7848e1e9a804c3df23f11fae32e86eb0dc6154404f87eb04d209acafd935b0cee115428190090eb21c04a4b9604a01319dc22a85510a064ff4804560581c2066c30f80372c07162c2f847eb87aa1fac17c535b80521bac1ea865d0dc6154404f826904d619dc22a850327fa4d6ab00c3db21294ff62a8809f0e52162c01b80d7292e1c2a9add35b0e021d5c9fe55fd85420aac78753fd8e6e1ccca4b8361278252229adc5512013027c38580d7006e067c9fe402987aa197437582bd0dbe00a49ad81a120120f14195878704164d1a9adc65d0dd60af436f86e30aa257f49ad55ff8b725782afec0290cba1bac15e86df2bf71fac55047858f0a1cca014c65d0dd60af436f86e30aa2027c1ea80290e5657ec0d09009078a4ccca4b932cabf757ec15e865d0dd61b8c36f855126b74d6c28155fb8e6e0af432e86eb0dc61b7c2a880290e56027c7fd8aa109f245a4ab3949722854d161f79344abf31bac8264029813e0f548b583c1033206841f780e10052140caa7842d154157de3ab869aabeb01844c955f3834217d2af8ccf304ce3502af7c31d082557b61f0841aabd7098c88c55e98c324f4aaf3d4b90ef1579643c8882abc357842fd95e38bfa388aaf0ce430c0e38aaaefc3cf080e06641e155dd8bba0e7aaafc4052abe0f022b5c56b01c1576e3018e34a31711ec8c5524381f6490aaecc7570e66275633289d4abaf11ec2cc531980be4c6245dc73d117557563008c88aba71af464d55d190462162ae7ce692b9b18047275227a44e15a2ae5c72f0b21572643187caab8f18cc3c455c5855a0b4aae1c5fb1cad339667285fb19b553b6a768e4cab8302bc0f053c986a24f22a73c26729cd54261339508ab7f06340ed54e7a9ce32e2ac7c33b2b1d33663008cd8ab7b41bc8c7d18f29a956ee30085f91c7d56e630085f91bf52bf61318afcab6f2aa41b242fb80e20beaa3ac1a128e956d60ed81dd2b67015409955b186524cfaad7c67700be09b2892d1250ebd56b606e856e9f57196c7d555ab8ea21e2aad4c58528b912b62c284ad08c5569e2c287329a5b34b430085f91a4156963068760ab47177c1cf55a1a4fa567e02c81deab3b11e433b55978bf2180472248cd878e23341e153c3830e4f0a719ce4d0c0e38ca68dc6010c06346a68ecd230c0e3472acad5972b29566e456911eab2f1804acb55998b061ccaacbc6031c45565672586071c61564e194828eab23196c33d53ef872e4fbaac7c21b083d56363a9955a9a5b34b4691527d8172077a0a6c14d24f9555e1f69556a9df007c01a84949c3b53bc70e86030bf2386a835c73720d5562e6f786031bf9380670086b30d6a31d2ac4c62b27a5561e63e826119a156162fd86011ae1380670086cb191d478e37680af23c555fe3a28778aaeb55fcaba5505866e5412ac1c33705a556061a8874106d934b62fd8d2caaff18042fd8e5aaaeb55d4725557d866a106aabdc6010bf63762a37c099013e034ca3748eb80c223aaabcc09b004655baabbd567078155d62fc8e42aae70f3cab183c32ae307f40ed4d158d8a3452ab7c3c3078a0274ab3556d813602741e2556b8af65172ab4c0cf047a519aab3c35d06be00daab2c3f30885558e11e81daaac30cec20d555f864a1e2aaaec463006d46ce09091b3043d556e3cb83f30f19556639e921aaaaf1d6c7ab5555869e0d8aaa9d4bb0ef155461308362a6931bb49a4554f8e6e1bb49864e3da72a0f84a5d4e1d9c7a17f470e554d8226486aaa5d15b04d955261ab84030785551e1ab84030781551613094d4a9bb1e4ca6e55438676099c84a4e298c0617e4714554184ce0994613553f822e084c994553daa7a17f42fc8e30aa7b396c3018e2aaa7739842fc8e68aa73099c1328c2aaa6f54dc72d85ff182954de2fc8605181d54d66bc85f91ae554ce71685fd1cad54c62fc8b90aa5f2f6c2fc8bdcaa5b1cbc1e0552b86ae4182a94cde32a4f18145f152f18ebe0974978552584362bdaa91c261193d548669b951f8c0a2eb2a8ed51d17f6180c60a551d8c161814718551b87c2447ca0f88a90c76448c8ca5515aa2a180c3028bf8aa33180c3028bd6aa2f182c5c955159c5a182c6085513aa2638cc3058c16aa27180c3028bfc9c6f39ac3018e3697432e8468e860b174d2e863018605174154462be950f80be543602d8598aa171cd41ab874f0e6554268c194d4aa0f35942fc8d6699b333642fc8cdaaa0b09841694c01aa0a17e42ff8c00aa0b38f43028bfea9ff0d5c1e454fb84ce53de1f09094a9bf0cb4a6f54f38c1253caa7ac5fb0c0e38a2a79c5fb0c02302aa78c28f0d3d53be2fd86070c02389aa76c5fb1cbb180472e4b2b82322caaa74c2611919539e1328c2ca9cb18045dd53e38cfe19e424793e2a9c70d5c3ac83908bdb17b4399506b8eb641aa418c831223d537e107841ea9bb1d243c454d98de64e52a6bc26729ab0d441b15013879e404aa69c3cb1355533e3918770a99b0f2c1ab83ed07852fcea6694cf17e6180c60054cf8c0a182c70e54cd8c0e18043048bf6a997301c3058e22a987160c563532987c24ca2a59c3d9083552c612e83629f973f2c3c654afa2d60f0410181aa9063) (ReplayFast.packedGroup 6 0x558c0fd81daad8f4ebc25196c5801e005413b54bba3f20cf4a5d56c3ad8637945a9821517c95b0eb618c1704262de2b61c21b042e2be2b48c6e72d215b061948294ad7f017c13a56bd851a09b2b5dc54f0a055ae630981950fee2232b5bc6e913555ad628085eead6747f41d856b180be58eab57c5150ae55ab6315938ca5571d149554ef7860e3bda823c745208e4652b55c3cf07861c94b54c6e9261947760fc809b23b95a9e9b38236809707e40d44017889e012c00b51c383fa470ab52c1cd035549de0319276ad47027404c82f71295597601e80fb036603ac0ca965d00f55a860fa83e4ad3f027419080e0ad3b14e422884a0ad3703ec0f28194ad33041c74d5697885e108c3b8569583ea050ab15c4e70c8658aab49c5450a2a02dc01085029f7b057c0ae8fbcad23197436f4fff9ffe2162b47c0ed00f90f761ee841aaa9b1f1403d54358cc64f1a851c0250032174c851503586a65562818c3db22d9408e1e783c29fff21148b64fb9831a22f2569c07100de01b481a90230d1240c2556c845075d24fe49f8aad0e9a16eca104aad927e1d5c0308aad0b76297a556c75b127e2ab4030873b0b7627ac1a88ad32a9a1a82569c0610b7625bc569860314a12b4e030848b0d4e2972556c5bb238124a630289289523180454a493f8ea61d5c3ad874d0b422a4456989db140225bc56e8a9501aa01c4037806d004a0064a1085c911fa04cc08d8fff0bf62ab49e9893f0472462410a882f1f723f747e991230d120daca1a4fff94022b7406b80d500e201bc5178415242a0f8c4178fed1ffe448c344943495232a444b7860113852a464b7875b13fa1cec3ab86ad0ebe22ac8d080611522297c2e493c911f55a36300896ead171d4c038806d0b0618ac2db540180de01b4397872707212ae6a00807c92df2ae44b7568986aa0f6c1b653bd80e201bc03687592cae1cbc1ca4abd879a4ef255ccab90d8e2af255ccab900e201bc3b0874b0c1a236c34f56098cb601c4037960895731ac455c56878dd645a2b42d3c7057a54b29e3c6eb278d559634a9626a1bb14cc86e43eb83de0faa235c15908d553ce3cb9564a71302cc9c44c01a9e630027fdc6f11ff54ffe37693fe8abb0f342ae4fa58dd23e92b29c6ef2ca5495618b9254a98f019ca6351d580ca47528c8c1e52321538603294e09f571d2c7d55683899e010403d568190261f1403c800505094e460ae90dd0992457c09e801300064e428dec09323794a5694a9214acff0d0c07056758f2a59d2384c7510e121e2ab3ec11d242959ee08b921aacf30c7ca17567787fa0fec07056758c3a195aab2c3cb2ac956deadb9624ace7014c04456718dbe40e4351566f87be554ab36c099013e14aab35c09b013e17d2b34c49d26c61492b33c15107215996b169630aaf31ca43958110a68f0f3c04d809d019e03449a39578acc7197c23f8676acc319fc33c865f09293b460af81591da1597e3978727071d59763fb87c0acb71a4c399565987a608cc0f04b2d87be2cb2ac5c5ef0bea18a410280e09be7562c30086071be5595e3ac869eaae7559cab9565594e604a4ab455738b0255cc01b56538cc209a433c565183f2103aa08c1e103ba0404a0855a786b6103a6c3cd871bd94d5e01b819d2add40063ad95a69e8f0f7c9ab92109de318649e84eb99e8e3bc48008eb8ac9f0d4c665561784c2585ab10c47f0afe1662972c57b287d440e3ab92e4a203026c04e83c6a1eb0f7cb0b50a98ed207824e3d0e3138e42a24cad0f522021dd488148df91be252c03b89949c675884719563b813e58eab26c20b0785332e1ef83b098b331643038c5a999333243008cca9b8b180c6e2438d81a20d120a6c38d029a0ea2b25d62d20a1580e0cf9602a0a3160c8285649a35a17cab23c319063e1b7ab22c319058958be32e86792c5e590e02f8676a113011484455af8e5e0934ad75641a99a0e92b1fc201020e0552b1ec203081d40ce0189032ac77115401b5639801621da22fc45f0a051fae32e87ea8f6b1ed41b15243861e490ab1bc3270521490e1d6924293af1d144eb4d879b7e0f6c6c3562587be1072b0bd57d15524842955d4d52556275ab08c19b0be155ce09283cf033a04440ed816f2ae54986030949d12bd31c63ac962d0e65318eb08962498af00f403d4c5598aa318c1ed8c70988b315c9308c44a93b585c780949d213d58d619a82d0ab2f098490854edab2e53b2b19c39102161ccaa75c4c729d558c63ad92e4ac5f1974371923f0cf158b61ac962ca5c70164971437586ea1ccab0fc5a90b3a1ccab0bd61f2c2d1fae3f586deac5b0d6c01b562b8a9215ba62bc3e107c6315ab14c06112bd589e1948290a24b1cf489247bd8e7a1ef2b03d6072ac558966c783e31aa9588e0cf85f4ac4318043018e24ac3f0a9414c8f0eac3b1d6c2c3835b0e65586e0a5820ca1df02cc29443b387be43bc1d9561987be0eba5a3c3db168d585e861949d1e5558561b092dc90df01a4437561380ba04cab08c3e107be3532b07c19b0be958360a98ac6ac17040c0828732ab47568c3b156098e961a7aafed5fd21860a8c795560783fe076ab02c58508c5522690883df23194ff61a983511a91463e8c79394a6b709fc8bc47eb8dd6197433c82690cee017c37184550fd6154404f83d50e6e4d6c9fe87710f3e522438580d701b6))))) (q (q (q (ReplayFast.packedGroup 6 0x27c04e93410ece1d8c4a149e393c651b4510c38d0692034c067802f003618dc49685b90b82190c24c909314cd283e0da821e93c722bc1c6809f013a026c4f18ee31e4e3b3c79485e71441278e4f1838d115e2884067809f0056283c7ac8e9902aa172c570860f0b8a2b0274cc09f06f23cea507c38d115e0d245078a2181a2033c04f802b013a026c51088cb02aa172c39885f7156128863ac8385265d283e22885390d020344067809d005a026c3ab84a910e646bc50788cb0e5e53c2507c369070a3b2c77085e71e35278e3408349013e026c7638edd1db2179c29f8451251e3b7404f8ed901363b1c2f380991d32142476d89e312722ac24f1c09f1db2026474c80d3005e006c282850b1daa125c2ec8572915f0e344578942925b034c06785c30c6d22be457874b125a4cba457c74b115e026c04e94ff04e2033c00d802d073609cc75189e31d3a28944ac88e7136e282c3618265141e1764510823d04363baa74ec01b005a09cc04e809b07be291c4dd8e9d12b9278e00d802d04e6027404d8ad1146e261c4f18e9d84ca3a72751c01b005a09cc04e80991d523c8c78182cd1d463c0c06882a706963cb2751c0d106965a8a74ecedf075a3bf273fc09d013628ca527c09d01360f341e24a3387960f123e9c1b50fa522de45b92972121039e067809901ce3a9474e80f523f63ab2073c0e701d2039479991fb1ddd250ea398acc859f3a8c77e82cf1e3d0e363a886632e250d26bad838d1e72026c773809d1e4a39fc0688f4f12861d44a3c877d0f0e3d0c78a83ad0ede28cc83293cb149e0d244d8833b1e5d250e7a78eab2cd62ac404d8ee7013a3c94bae8757220e28cc4a183ad1e85441e068802d220e1cbc1ab94f0a20f39fc33187329d570344067809d01361ca4396873128f21a7c7558787220d3aae04d8ee7013a3c947a183c91d5547d606880cf013a026c883c3771195250e06880cf146610440c889c112853c5604d8ee7013a3c94011802f00363d0cab78eab875a28ca1c6c74b071a22be3b1876715050e3604c80d10036027401688af04e209cc78293ab01323aac04e8f25059a0e344a582a71e5d22be3a5868101a20274016809b051e1a7c3978f15115e05f278ac0d1005a0a3c78a801b2eb20274792829d220e47d48f85107813a3c94123809b1dce026475580d1019e0b349ee82b10756441abadd75b0d4a1ac44bb575f959a1aac4c1575d81a6033c04f809b235a3d3e04d8ee7013e17cc7a78ab0aeb725f4068801b005a0a4478a829d2eb309cc78253e38dda4f8ababc03500660d82baac6ed0ced1a8e32d86a284f7122c13d93feaea75d4c5e6860117915d4e30286091b415d4601985892daf17d4b6b85eeae9f373c3028bd8ae9b0f3416e831d078e080c070574b980e180460a57498c0a1804601552faa5e17fc2fd8bc8aa5f2f2c3048d9e9bb354bc30285ff1bb15d1e117812914910ae61e69747057255daba3c037034e55baba2c6030c162f32ba1c65d00660af41af93c7266245ac2a881a70a055d0604e809f26613a2e37784911d155cfe15e83cd016e0bfab9ec66104d24ffa97dc62b25f5579e1ef95e72c495cee1ef8fff2c495ce619586dea623154498857378c1a4f9a69dc6b90d5a34eab9ac1b12e515506b6595f6a1bf1c943b6802d013a006c04c910121be08d209fc0f9027d30e661c8d3304c632caa91d5412a4633a2b99c1a129994a6694c969cae6314542a28570ae5f0af4549572d8f7e01e28a2c533228a5a72b95c51f20295ca6074969d0a124292b93c1f307c95a0e0779682ae4b305408e8e4aae47301c08d8bacae432dfc08d8d40ae3f16dc2dd9480ae3b1bacb8dc6630dbd5c6633186fd0dbd5c5e39c91328d475b2c3515715864e4cfab89c6fd0d310dfe1bf828eae2312d434c4f518dfa3d42a6ec6ef0cf13eae7d594dcaccb599401b56798aae59e280cc4fb20315936102964cae1f1d4437e869aae1b160c22f570b80c603b418292a2ae13167499f5707adbe0a941a057058e721dc28d9c0f903ce46cab81c05701715bfe1f18355075d17b62f683c6a08b1bac15e83c507821cbc0868e9b0dc53e0eb7f90451f055c06376867eadff06fc7c156fd837e06cc7be50f7a1ee1a1c86656fb86260a22939c687062649ca813c541204d5be6071807cadef1d1c13f9688adeb44741ed9198a8c71e5cb3b878ca89752e45464fc79f8e3dba7c9cf931ec52866a318a18a5233d9c7b18f5d1ebe3dbc7b88067252207940788539235e512a7e7c02122913f1e7ee81b51f9d3e4e7e381b51fa53e0e7c981b31f0541160dc9044ade3329cb788ca90d4a32b261fcca9187e099c61556f384c2098c69e4ca78d8e1ae43568ca6ade31af43588e72924f249c07056df807e5b7ab77c03f00f55bb614f9680add70a54148837d234d5ba6b05812cadcf03f40ca56e58e020afc36f56e387a60772b70d44d0589496e2a785eb28c93d4e10183bf26fd3d3e7a985e71e9d0d0692d8340adbf0a9403c56dd807601eab6dc0dd0ae1585600e961487630d541d856d9a51a2a4c1d256d7840a06a2768cfbd1da23adab6ac6732d7d0ace7b38f6105663d92b0ac033092d48a601a80332c2904ee0f396d3245204eab69c1591ed120a604a8305059220a2b68c8690fa95b3e028827304da5b363778676ad970944190828ead93) (ReplayFast.packedGroup 6 0x3f420c7c0d1005a24b45418290830f06041b488af01a2033c04f80990056006c04d895d030e0f9c1cd837706e2254446c888d031e25641e7888f120a04b411b83450426045c7c79291037a3f0a0c7c8af0302061c1f3839b06ee0dc444688d912a225741b480d1019e027c04c808f0056006c04d83ab08220fac1ea8905025a08dc10981170d6e3e3c7e18f5f1fbe3f4c29c818f01c61a1c18691d687d71dbc067809f0132006c016826d07ae0fac44c823d23f6173c2ec85292cc1223606880cf22021044ba083eb92ee0e34352897c87cf1d3c06880cf22f61d8c20887691279061e45781810e9e061c4e98762830f026c04e94ff12b200ac00d839b12a2061c099947d0b9e25b42fc8972830f23644ae80cf0132026c0c38905283a07620c3c0cf013a026c0d88213022e08dc7e18fd5075a3f6a0c0c8af01a2033c4ec83e712ba25541f58905073e06040c38413130e0f844464187915e27641f38181073e0fac482809901361d243c995a3030e258426586b6911b026404d818715650fae1f5818183020e7a1f5c0990136505c0ec43e793b222bc15182ab05520f9c1f546ab82b63fb21f5c0d1019e102c01180d3124e026404d839f0bae06040c381d907d6247448c89152c0224421f5c099013607644d28f85207e3e4c1d68a1887cf0f9c3c987490546276401180cf01a6034449388af0132027404d839f2b4606040c381d9125a45ac1f5888d0d5524b6068801b005a24b21f3c023019e034c0688927115e006c016841307ce293c496c34504da26a21f3c3e7125a027c04d85f50b0624b21f3c09f013617cc4578023019e034c06889270546278c209809f013a026c1f39055217e42f42f38a1f14820f6c4fb43e7915e008c06780d301a2249c15189e314b2026c209901100c6027c04c808f07ce417482d8f7d20b214ec26580e3061e4a721f3c8af01a2033c20982ab0546008c069892707ce0d2c86249e381a2033c209809d0136430486d83e720bd276682089d3a2f6034c068809f013a1d9ca2f48af84e227b401180cf01a603441388927013a026c73f83f311961cbc1f588ae93530a8c15582a921391aa604c801b013a00b417b86a904e5260e4d48982935b1cdc377904c93535d0435e8acc934b0264015809d013641547d0909b036a06e483e91591fcd22768f5969c91330264015801b005a026c0ec889d113204cc2cb867e92971bb4a378943890659b249ec357220122761ea9466911f027404d835722d5223681f8f93036606e47c6484d85fa09b235bcf871f8d1aa604c809d0dde1aa2167c099013a0b3c35b8e9f05923a9235bc2cb059a3bfa051d74101451aae482893d0d6e248a354c3cd05f90fae3958f4086ff026404e8f651ec20b247b343499ec219bc7b640a38146250c00d91490bbe45c2051c09d0136028c3548349080653fa1a4c6a901460dfc1a486ab2ebe1a0c343877306d2034404c801b013a00b404d917b052209cc77d8f0b1dc23a8478e8245059a223478883eb109a0ac2446c77306f21e1c766888d1e351aae068801b013a00b404d8ac915ae28ac1388a4b052225f413989d904ca484476f8efd1df646841d682a126451aa6051837f01a2033c35486ab15ae2b6c51582710822292c1ef80d1003600b4148897d04e63c4414e8f028d571aa4051837f06921a1c44786ab13060344067802d04e21044148898712b23a74788488f81a2033c0168acd15a228941388411148e0f7c1488f108d53028c1bf834901a2006c04e802d01360d5c8b582750d521a1c44789a913a60a4477d488f86921a1c00d802d04ea0dfc35580d1005a0a444a8894b04ce3bea354c01b005a027404d835722d609d454980d1159227644d68267052225f41a28167a95a3bea051c37f0692059c35480d101a61c2c05143e7875a282c4f383e1146d028e068802d052e027c78b853901323a8404d8ee1013a3c2c03480cf1e3a1a0c37086e50dd61ba439789ad14fe232c1f380a501461ebc788416781a200b414b809f013a1dcc0b386a91e163c5c78e853908a21a0c18886fb159222748f586bb0945059e0b386a98d0e2b2456b85c7111d059e068802d052e059c3548ad6911f298c361897c8d5300bc00d85c70b7a298c24c84c31e250f9e04d8ee1019e00ac07d80fd1d6a3b340b4815482cf0344016829701363b84067802b07ce3b340aa86a901f63ad40b38f0e8d530344016829707ce3b3452c83ab01363b8404f8f170d521e1c78d85e703e2223a354c0d1005a0a5c1f38ecd14b2026c04f809d078a0f243b7872f0dc50f9e068802d052e1dcc4468f1b0f0e0274785809b1dc23c441d6830f03da03f404f8f170a720264750877300d2033c047888f0d5212fcb4e886d10e247ac3fb915f10a247bc0c9920307ce03940d88157082e08dc77646a9805e006c4d286a909862b3478985bd0931269653385bd0bf62952447c09f1e2e114429c809b1dc200bc00d81970ff21ffc8f5887f1349223604d8ee103da027c78b84510a7200bc00d85e70c2e223c44691eb10f2269625084eb097e130c28284971e2522be06980d1013e02744d2437f81a2033c04e809b071a22bc1bf872b0eb2232a1bfce991442278c09c837f25be1a621bfc38d265e22bc068802d06fe2b8274cc38d115e027c04d85f50e521cb439886990d3e2b868fa80d301a2)) (q (ReplayFast.packedGroup 6 0x502767d1711d9b0c6c9574ac98eb23d6c5238f5f03d20c6c01c805100a60d247b483771ed61adc9578f6d1ee613345238f5f01e6019404584df1ede14cc2268ac910da47ac3d68af508e63d94a4689349d8f28dc1548f611ed20dec4514ebb8a62113c2764eb189ba3f3c89d4eaf8e1a3dca756c70f1ecd3aae40b88751dc93aa626e8f729d4b1c4c7b94a47830a4ddc5238f729d4712fc26884bd08a63db2145c1f300ca0dac00691ef23a64814008828a801b002c0068f089d431a0425f84b51ede01a49324e9f86060c6c18e8f631ed6091c1b5828b0fda499a74ecf7701be14dc2a085431ee63dbc7ba84b9096a198c79086190ae93a666a9822083d3079c0f48df99eb60e147b54d87a36e494a6a9c15702ba05547ad4bab864e3a04018810d17561cccb188757052d2eae01883270d1a279c14b4b538996129a5a3c4db1ee52cd6009801524061fb41424b2f90e221cc8af91af240600441424b2d80d60382595c4c90c863dca57ac095061e47ba570c16d1ed12b6e183830d1ece4a347b24ad1a5ba4f82566cf6906f63d6a564c4a3276a1a043438f771ec6589c00f917088df11bc7b44ab3a372088253fc4c11eda014c25f8a6393b20222515c7111ecd2476128824905ee3dcc2998069058e28ac7af80f314c60f4417f876703c22474510c4251ed124761288f65012a094c12080311ed60f042218a21061e06a491e891d1eb9298e1288249244a0bda52cce8104aa094c4b04a55886e3da2525c01d2771291e5158a418e263d9a51bc0ef00f928ae7b49071144b1c347bb4a2183d207cc0f78f5f1eb63d741bd92bc943f0dec7b44a1980fe0a8c1548f631f2e3d82505c173227127deb6589e786ee3da226cc4d907d5278e04a950093b306247b449d381ea0c5414f84c9204d26ee2898f6c922b1a144dd8914939b3d6c2d88f749377000400689cc936f261c7b449a986561e1c4474987930e3d7c965816d020e3d740f78ee91ed526963888f76930f07947ae81752c7d0a7614e8f61269e3da20b8c1711ed1260e344844d0a8212a24bec2eb25c525deabe8aa92aa125ce2bd971e92133e0c484496da496379a4b4cd831bd20f6c6dc496392c6354c1f18d8c92c70f841ef8d4a92c316942cd87328b5f16ac2d791a692bb237c5a38b5291bf237c59a495998c6361a4aad11f1b0525462e483a891cf0f3447348af915e2dc24a1c5b50e6524d649a900b0a163dca49ac5110a0e3dc2496c3ad0569249e22693b492471f3c8ed846a923b47cc158413580ba04d248cc7751bf1245618a82a30fad24468dd94e1120b004c25048f391e60a8c14e8f0091e7427c1548f0e91d357743b148e7a2d6080c1e048e195ea301408d8baa91bf2cb459748d3a94e52aa457d30716562eba44cd5af04dd223e39786d7119522361ef83e11a9121363008605171d1f4e31b80a301c11ade0c493768d5304340d441678d5226a40b346a9854e0aa414e8f0c88df062404543eb80a645221bfc57b293d0dc626a8676859f3ffc20d423b86765bd20bec6ed02f9061eba0897682fb122cb36402382fa008c35c86c70d8a25dc4b086ed128505f6a36802302fa1b1c4b6417d804617f4363896281cf512c83740238046260a051c0d3019e027c04d96488047028c017802b003600b401185c72905008e1f580e70036033c01185cb047a026404d81d9005616f409940e78b9616f400d802b025e008c06783eb047622343a580d10132027401688f3030e039c3b187670ed20d2c426817c81cf008c068834b00460e7c1f5801b005604bc4798187111a0224067823b0146027c04c802d013605f413988530b4e166c2cf906b06e20dcc4479011059e3abc7588eb701ce3aec3e98e96859f0a8c1558fe882fb006c0448099013a0bdc0be88df0d6e0dfa0c3c0cf047602747c78fd511a6247410d893482fb027404c82f701363abc75882cf23623a5a011c02f014622340688023013e00ac00d802d013609c42e5846f030e4524147817d2ade166c2cf85bd084e10942fb813328ce1aa4479826d111e26a475982a71d6d223e4b485fb12d9223625a80a28d6f0b341658fe487d7170c4c143e787964402174c3f926b106f63789132831f027c04e947e830f0f441e582348307056c7fa418186a656da051c0a301a2260c457818303020d2c5524181830e060445780d1068a0aa41558063013e0264047801b013a00b404d826d125a42b4859904f21623e6c853829106f60ddc29c84510996038c340901d215e128c0f6830f0f61060e0c382a9055606043a788af01a2006c04e802d01361da43b1839b031e060c1a2826d125a413c8538377075a42ba0c1c74f0ed21d8c1cd82ab0546033c04c802b0036026c1ea812d046e060c17481bd07ce238448882131fae3e440dc904287cf0aac1f5801b005604b404c809b0d6e132c1f38213022e3f5a0dec0cf046e006c015812d0132026c4dd891d11d2045c7c98fd706f63ef20c1c0cf046e006c015812d0552026404d81bd13762474474811703063f120dec01b005604b41548099013606f4470891104263e2c81e81b91fa106f615481bd07d7234c03b85c7124506f600d802b025a026404d86b7099606f41f3c5c711d906f610981171fa1063e3b782a90556033c015801b031e223c1ea8a0b136e239c09682371232084c08b8fd705d2) (q (ReplayFast.packedGroup 6 0x3d7c7ad940702790a9e29d8f7109b61272129c0f101da09467af8a471d2d088e0f18207040621bc7ad420d81da5b7a0a7c1fd040e080c7af83e91eb505260a4814f1d2e287c1bb414f8292036c740814f04aa3ddc7b4837b052a1a4cb84414f829e05240fd8f5f01d608047ae82071ed60a9c06d80790f7e1f1c903882d041a0a3cb65824104923d947b08ed7056249bc7b3420d943e05220a7c14901b603540678e81007e01047b08f6d04920a4414787590706053c5684149841a0ddc0a48f6f0446094c128414986ee05247bb8a59086109461bb8369148e3d7c0a48f771eb6088c0f48f6701e21064115c9e71ed5088e0a48f77003e45242738eae841b05247bb8f5b1d2e0954106822282933d6c15380db04a20a3c0a4836904a63a5c0ae8f5f1ed207e40ff81fd1eba501c7ba8f6b04565a52129cf5b148e07a47af8f672da61adc7524251803e09444ec917084a309441068f5a84a309241288f6504a60a9c7af81f903fa3d741e48f6b1ed20eb483882f68fb7134c077853524ed0bde7b28f611ece0bdc1648c2284571fa43f891f310ea08ac120824904a23d847b282b1058e0b24a218f6684570a44ab286811ede14fc5a942239ebe07f47b581ff1eea07e47ae82a701b6088c147814906d23ddc8e48543062e1fbc3ed881101da24b2111cf5f03fa3dac0fc8f5d054e037406d80d5019e094c1288f6507920eb4580822b044631743028b88841b3a5c15380eb02ba213c7bb814904923d8401f80790f7e1f9c10681e31dc521bea039202909f3a5c0ae80eb03c63b84427886f0002000c01f91d51ec20c2c188820d1ece3b647b2486f82ba0a9c42780eb03c621bc03c800b28a521be12a8063054e078c075884f25b246ac7ae831704063daa218c1e91d590dde06d828f003e45c42e49148854f036c1538f5b08620ddc437828f003e05c60b8917090df0a9c5664431854e3d6c06d815708623a5c8b8801f143e0a3a218c2a71eb6036c7b48d8706f63e5a153c0db054e0da47668e9706ee09540ae80771eee3d7c6c381f903fe0924a2494071eea55943408f6f2d2a14fc43742a781b60a3c1248f61054e3da42188f669dc7480c10194068863036c14796cb04920d2c954843126753b36766828d027207a47b382a71ec20144139865b2d9e138c7524ecd81b6512414882951ec2007c8b882a71ed23b347b34ed5868e3d9a1bbce9701b60aa41558f611ed23d9c7cb837b06ee3d6c1068349a28e3d7a0a4c0db052255947b7828f06d21a040f1814906923a5c2658ee31eea14fc50f8f5b1daa129a771c209041607fc7ad820d1ebd0d268b8932700a256441a48b0e8293036c14781491eb60da4148868103c605043f8915f10ea1f144ec8e97099601fc00384a49b0f0aa47b0486f8fe221d4253459190ce21c212acf691dc21bcc06d8d871ec621bc7ad837b051e0a5412a85a70b213b862a085431ede3b7e2cf8f749b0f1a14151831503c6361c7ad81fb1ebe03ac48a84cb1dbb169c7b74d87862a078c0ae8f5f03f207fc0fe8f5d1eea3dac049836b0512475c40980ed10a224b692a8f6690df05747af8f6901b61c3c8a38f66909f0da406d828f04aa0a543798a590b2110660f183170a8253848ec80950567003c7b284a90d02515a106ce9701d63dac0f180db01aa033c740820d1eee0acc20c82a91ec23da41248f9728a23b741be837306d21a043468f6f0e66132c4378f75040a3d74a03928528aa1fc48af8f6d10ea1f14568807b0b16001c45084a31ee614e4a044419856608347bb8e9701d63dac0f180db00c610641b488a31ec200fcb60828f2d9601e434a82411eca1efc3e18f6f061e2bd4903853f1eea08144968f5c88333a5c07581e308323d8401f8d8700f110661068f771d2e03ac7b58edd1ede132c43780811eea1efc10287e707d34a147ae42b3841a3ddc74b80eb1ed6078c06e80db1ece0c2420c82ab109e0da41f491e10ee62044416939d25760eac16390390e163d9434a83ad1ede0acc7ae886f040a3dd2427ce9705563dac20c830901d63e5c7b0803f2e0e0b247b2912722363dbc34086d9230a3dc2106cead1d2e03ac1068f5d040a3dd42a18edf1ed6078c06d80d5019e018c740884f05523d847b482491f2e21bca28836906fa0dcc7b7868f0e66043c5688f6d24ae5154b1c87be909f3dd42a1884f06d2228c7b091cd2d9602547b2484f9ed63dd407581e323c2204492a43e981d61064155884f07d13b7606d8695289121be07581e301b6132c29f886f06120c3c7b38f650b5f0b6c1a3420d9dbe078c74b8093041a3dbc341854109961eac3ed82a904923d82106c20f027206341068e810b5e03f476f80db1d2e1f6c29b853d1ee63dc476e845b03c6036c06a80231d2e3a047cb836928aa3db402f913d2c7658b434796308fb703f404981e301b61f6a76fc0dd01b6035474b80c106220c5c1858f651ed63d9c1288faf040e080c7af8f5b1eba057476c8edd9ec200fc15492d91db70da41474ed991461004a154ecf80c60c54342827710ee0014b964ac981de49da4fbc02315923dac76789f71ec92b26184831715913b3e182831115933d9c7bb854b25150a1e26582a30d0e0a1a0f4cf5b148e3d7c0f4831b06d20a443408ac922e245240ab84bf1d9e444c27384df1eda3dcc7b7844d0a66128c76ac87122be) (ReplayFast.packedGroup 6 0x1f847b78f751ee221fc2dac5e723cd16ce0a381071eba1a5c7b1810b021200ac74085b30d021e9c56d85b51ec92b6e09d8247075a47c453fc80f13cf47cc15a47a780160a8c5968e968b6b1b5ca4f45b3828e16d42c881071eba1a5c7b181090216279c0338e810b661ccc36b87a68b6b051c2c881071eba024c09d81ef0d2e3d8c03381090216279c3f0887f14fe1fec07b8e811eea2b6c7b885e721220eb47b286d70e6613c422885b51edd2b6e7ae80670db21e9e3d38f6493cf3a044f38f750a7e14ec7b78f7112871b544a149e79d0216c47b789e70a723dc253fc147020e3d740f7809302761a5c7b180670b224a8c015802514b3002c50fc52f01c1279e38586d513b31e0c3994591804a00ac005814f01c2152c7b94147820e3d7434b8f63004a00ac0058f77028e053c0708f730a8e15242a28f6f1eea3dc42f394410b2241ca0a3cf77020e3d740f786971ec6019c049813b117247bc8f581470b4e3dbc4c1908d1eda12fcb3984cb1d2d22e608481070a8615047ba91731edd1a5e50f88b88d1f1a3c34b8732925b3a041868f770a821a0404984cb136e1eaa48ac031052104ee09d891504560d6c7408317061e3ddc7b286d72c61245609d8303117300c41474897a1223dc2346c4c914fe3a5a1c4d0971eb50c36346965a8277002c015830302760094070413b804a3d8c44b8f73061a3d941838f6706263dac18a8f7701820c0c07b800b1d02155c7ba88b9122a10548e1841106d20d6c7af8417084a1b5c31e9633071204ec7ad4915862a3ddc2a88f710aaa3dbc22885571eea0c347b283131ed6032c07b83ab077e3d742f390910ffe21fc27848b9862a1c0c7bb4897862a3ddc005854b15b5213e0fb898706f23daa29ec5370a8214f47b98f6f1ee2027c45347d78a6e0c5c8f746b7853e5a3a2fbc55500160c7c0118b2c88df0cac92242a7863e482a140c16f23f509f644b8f6884ef1a0425342559ece09463878f7684475384250414b86d63a34b7d4039a35e3b2a005c0391d2e002c25f846e8073002c01c84d31ee5002e01c8f73001614d47ba86b70293167c7b7400b80163a5c4ec800b1d2e1adc7b784df0115002e1288f5f00723dcc0a781491ec6052c049800100163d7410082031eb63dac0ae8ef32709052e01c8f73029e052c0a48f6303c60a8c11187d684a300e47b9814f029605247b181e3148e07ec0fc81fd1d2e3d6c7ae94071ed6024c189836b0fae475414f8f6904aa3d9c8388f76829f03bc079825082971a0435b8f6f029e3a5c26f8a471ebe1adc7b780391ee605247b180dd097a1274010845308ba3dc42938089012e508c0ab814b1eb6531c7b5820304163d742fb8f750bce37c20a7c6810d6e3dbc0a48f6303c603740a7884f097a12742298f711eda025c02082a324ed053e0a48f6306260a0413e8f6b04ee0a9c0a7484f8d6e3dbc0a48f6303c6135c7b682a3083201047bb9277105b025404b82f71ec91ade0a48f630d6e3d6c1038f6b0626078c1008f5d012600e47b981fb1ebe03cc1048f7500ce213c74b84c90a664a8c43391ef23d618f406e80db105a1852427c6b71eb6213c0b9808a90df130499e484f80723dcc29986b71eb608047ae809303c605247b1806703f63d7c07982071ed60c4c8f791eb0f8d20b6253908d0ee61a043858f768f8f12fc27293011ed91ade01c8f730d6e3d7c079853302923d8c03381e327223a5c3e38f6b04063d74049882d109e46f48f791eb094e12fc218484f905a00e47b986b71ebe1f1c7b5820b1eea18f429980f327223a5c0a48f63062a0c347bb8f65109e12fc27284a71eda47ac44285690db224d2427c0391ee61adc7af853301e64e442378e96905b05243fac6871ec51f1e01c8f730d6e3d7c29980f302923d8c189868705151ade01c8f730a6605247b18a4703f207f474b8f5d1ed603bc45c403980720fa474b443182ae022a1f4c6b71ed10a2693a8f5e807305247b18289007203ac7af81fb1eb607f47b583e924be3dba1f4c36b05461a1c2659273002a47a201cc28902923d8c15181e300723dbc34384cb2d8e088e1898f6b04ee088c153d1b7010100e60a48f6305460a9c7ba828903c60fa47b88097007209dc7b590b7240a10c42d38f5a88630c4c1b582830022474a13bc1fd040e3d7c0ae8f5a8073136c1f48f71012e05247b182a3054e3dd414481e301aa033c7408ecf1eee10c492b925d00f23db47b08039000a114c89e87570b361a04345873304ee522cab3830d1ece50ac7b24431812e05247b1806703c603743df87c50f861f9c3fa943d101242dc18683071ed607f41038203029e3d7c7ad8f5d0aea501c2f38639032e5bd411043e989b60fa220cc2a3062a24521f4c45b02923d8c15180dd093a458c34083e91eda0104268807d0f7e471c8f88f650cc61b6434d43e981ba0dda144c1491ec60a8c06e80c3054e3dd429d8f71051212fc2688f6d06ef144c2b842899dc23ddc06182a71eea14fc7b782890f7e14ec7b8845b00fa00e402084db1eda144c56a95ac854f05247b181e30412082c0ff8f5b06ee3daa144d1c70fce032c0a48f63054e1a048f8828505123d9400883e91eb60dac7b581fd027a3d7a1f4c2091eea14ec17bc6d91ee10a9e3f380c302923d8c0f182f71ed60a9c7ba820903fe3d6c1bbcf191ebd0bde0fe82070406)))) (q (q (ReplayFast.packedGroup 6 0x3dbc03a8f630d1200547ad83191d3e3d920a3c0011ede01d47b18689002a3d6c07b80250056002c0b68147029e094c0a880e11ee63d9c1b585490a8a3dac7b48f751ee2109498488b6828f00047b7854100ea3d8c34480151eb607b4049806502761f7c3f091af10ea051c7b382a109e1051e00a8f5b00ea3d8c12a8f6906d63dac0008f6f0a8207b409d809300ca1f7c448816d0d12002c21281470825095600082551edd05b60008f6f0a8201d47b18689002a3d6c0f68093027603dc1b491d302a300047b780151eb603dc012802b0016053c0708f730a9215147ba90971ee101d6018816d00ea094c28e8f6680eb06340b6807500620544128407580023dbc00a80310a823ddc1948075052d09562a08251802a3d6c04981ed01ee04ec8e9416d831a000400a80250056002c1288329143e0054000818d04a20ca42c88f5b03da024c032813b2546457c0b6926684a355e4ae586990e5a0442006c5471ee5000600a8f5b0a7a09547b185871d2e0a8c019802b004a007400a8f5b001a0dac7b5813b00021a0420c85871d2e16cc1b4800b1ed209447b384250816559c4538f73029e278c7b291a52599094600a8f5b001a3da41b58f6b0b0e3a5c0008681027603dc129829f04a2109c7af815d25de5a02128c00104a21a2c348813b08321a042c38e97002a3d6c006836b1ed616cc1b48033003a0094015803100163a041c945b3863a0c8c7b38f6504a60a7c4f14255800200341b480310d2a487c12a4587800212d400e8a628833161c20c8f6a8b0f00040068369002a3d6c018836b1ec61a54b658e9d051d10662978001004a00ac00580e1281e0cac74e4393a5d6102a0b8c0151eb60094015800b072500060198171097a00045a34393a6863dac945836b1ec5000676f814f006605c425e80151eb607d429a800109be3a5a000c03302e212f425f80151eb604ec07b8393240646ec8af80012a990e4e0068369002a3d6c0ae8f691ebe0e4c7b1836b28323daa1c9c031052505c60068369002a3d6c09d80f7003a00c406f852f0aa615342a38555052e3dd47b88f731eee3d8c0fa8097029e0dac7b58f692376055c0b880891dd23a5c14ec15d1ebd05c625f84df08323a5a006c0151eb604ec07b800d0a5e154c2a685471eea3dc47b981f5012e053c8e9400d803a05c400691491d2d003614e8f67001a3dcc01981710b0e12f400a8f5b01ee167c7ba81f50286457c1c9815d05110e4e1298681002a3d6c09d8e812dda3d8c3478695021a3ddc7ae854323790a760068f73006605c425e80250056002c14e88a7054e4a3474e400d9dbe053c0198171097a1a042c380151eb604ec07b8e8103ea14d48e98093001a3d747b1810d0d1d05c61c9915f0f8a137c74b85b31ec605c47b384d727323db20b8c03100160a7418d81708b67137c74b839322be1f143f791af097e04ec2d986971ece030c14e4697897e04ec1518005800a01f22d9c29f0d6e00160028282872700547ad83930a7b07d476f4393802a3d6c07b8142853b00547ad8065027603dc019829d06360c7418c8f631ed63d940f98095072647bc0a78f7309b612f434091b509df1fb4765429d804a00ac00580e082e314f47bb8695052105b60188eda82cb04ec07b803123a605461b4829280eb0d6c96640678ffa204440f87f9240a091c1b582b105060cd49694015827603dc74081070212042c7ae8093002a13bc03a8f77063e0cac19283291ece3dac7b28f6304a60eb403381511ede16c47ba89431ee2424429d887c82a3005403a8f7706523d8c0a883251eca091c09d801d063e3d9c0b286870509059614f81711d2d054600a80751eee0ca47b181071eba0cac7b583251eca0eb4123813b14fd01d600a81511ece0c6418d8f651ec616cc40780750d0247c414e82a31d2d01d62d9880f002a05447b3831b1ec6019c0838f5d063a3dac18c8f65075a091c08483c909de024c09d88b9247a1a5c7b7868902ca0a747b48e9701d601d47af816d16851a5e00a81511ece0c6c7b181071eba0c747b583191eca0eb408483c90de645cc9d88f750eea1a146de45b3820e3d7400a81511ece0c747b583191eca0eb418d8f63048e04ec4f34151821604240188e810b663d8c34b8f6f0d1e054414946978b663d8c12986971d2e0aac7b481071eba0424085813b00620dec49682928d2f00740b845b38542094c2d18f750a8613bc03381071eba024c09d91ef23d61f7c8d785a71ede1a24278d49b02c913be08383e99eba07c4278401580560094005801501c1051e3b986fa802b00540a38f6b0016053c7b983e91d2e03b40758f671ebe10ac14043e9829e0de61f48f72811b4da47b44015828e3dac00a8f6906f2261a00ac52f028e3dac34b8f6300ce041c7ae8093027600743ef91ef0fc246bc8f5887f0b663ddc277854d0a8a3dbc7b98689011a00540b282a11ece16d6510834a811b14bc25188a1097e023474b44ef820e3d74049813b0a5e1a5c7b180670fc221fc2d984ee89e3168c7ba44ef9ee23ddc29780930276019c3f0887f23de47ac82984ef0bce3dd42a985491ede3dcc34484510946158427644ef8a5e00cc00e84f109de114422785051ede3db426b84968b6714bc2aa85570aa23dbc7ba85b51ee1051e34b8f6300ce041c7ae8093027607bc0a385910b6614bc2aa85570aa2) (ReplayFast.packedGroup 6 0x3d7a0a5c0eb1ebe094c7b3814f1ee6002c0ab8a5523f5023674b82531ece0c7c18d83191eee3d8c7b28685054647c440b8875011a3dbc265908c811b3a5c1298f6706363d8c151831f1eee1a1418c8f6523e2204c4338851063a3dac0758f5f02962b84000800b02aa16c41b48f750eea49c483984470756178c046414b81d63d7c1298f67029e3dcc0058f5b1ed210dc0a5815723f5052e1298f6706363d8c18e8f6b05460c7c7bb8685017e052a0a1c00b029e3dcc01182531ece0a9c7bb88a701c23dbc2a2807508a23dc209dc6eb0601032e435969c811b103c7ae407589964ed2033c1eb287900e67af8e9702ba019c01c8f67011a030c065806f1ec63da406b8e8106d64d847b0834705da3fca033c023001601d418f926a807300540ae80c301920004005806f00e23d8c7b788a5200e0a7c29c806106d23dac7b8808120ce1e1c3e284170072105440494071eba0eac74c863900cd01d67af8e971ece005452c406781923b4c2f18517027900e632796591d350056194832b1ec6401c7b540019d0200047b780671eba043408780150a8214fc29c85331eee3dd47b88f730daa1ccc3c186430c9d0056012802b001605447ba8039002a45547bb4015807205447ba80751ece00547ad81651ec6094409d80011ede1a2412a407580023dbc0b28f630d1205447ba803904a200547ad813b004a00ac150807503ce3d7c52393a51d2e274c7b9403982ca3d8c0008f6f002a3d6c09d816d007207a47bb868905163dac18e83231ece3d94150871123e23dcc40b88752882260c7b891371ed900e606f81651ec605447ba80011ede00547ad80f7017e053c1298f731ece05c418f831902863ddc7b287ef0d1200e20f4c1651ec600547ad813b01ee0cac1928f6b1eca07cc1b5929a82db05947b181511eea019c7ae80151eb604ec07b85eb1ee2025c0b681e91eee0cac7b581f3250507a60338f5d02a23dd42f58f710bc605947b180011ede1a24a22416d81be05447ba80151eb603dc05f814f04a63dcc7b3817102861fa443c81e882cb08ac7af8a471d2e059434080151eb601940b6831b1ece094c09d83211eca02541938f6b03e647bc8f5800116a63dba115c16d02ca0c847b2809502760c6c7b38253002a3d6c03283271ed607cc8f791db01ee00748dd813d02ae3a5c750808883d3019c7ae80011ede178c2f5907b1ee105960b6831b1ece094c00a8f5b064e3dac0f983211eca02540b2416d82a23dd40338f5d021e043400a8f5b027603dc0188e8104a205b47bb830d105a0a5c1b491d303e62eac7b5416d82da00047b780151eb603dc01881e91d2e132448a8681094e21c48af828f06d246d411541e9802a00c414781e914550ace31c856882db05447ba80250056002c0b64251804a00ac005814f02db03842a48f7282a300c40b68f6304a20c9c76d816d1ec6094419380151eb607d40008f6f00ce3d74087810d027603dc0188e812d2a1fc443a815123a6025404b800f1eca3dc42548681052e1b6c1c3873282a300c40a8425182da3d8c01882510566094c7b3831b02a30544340829085673dac15980011ede03dc00a8f5b04a25a543f8887523b605b47b181f500ce3d740868065027600c48e98af5001e3d9425483210d02298414b42b380023dbc07b80151eb60944b4a87f110ea476c0b68f6303ea019409d82b523a62bd415942b580ce3d740878e8104a63d9c18d96eb0d020542128c16d1ec60da400a80010c1a019c7ae810f0062400c149416d82da3d9c0008f6f04a23ddc34482b5002a3d6c07b8319063a3d947b5836b09de5a5215ac0151eb60ad40a8836b011b02347b542b580023dbc1288f770d1205b47b380151eb604ec12ac28b0b6a3daa128c16d1ece00547ad81f500ce3d7409d80f700160c7c2c8882d2376474c128815706d20dac7af8f6b0856102c0ce823684a305b47b3831f0b2200547ad81f5027603dc8dd91d32da60dac2378f6a82db00547ad81f500023dbc032813b01ee0074129816d1d2e09447bb882d23761f840ab88750f8e0222128c253002a3d6c0fa80011ede04ec0cbc689054201d20b6c253002a3d6c0fa80011ede04ec14f81478d0e01d69d796c50951019e03381471eee0094015800b063e164407081471eee00547ad81ed012600047b78065027614bc2a8854b0fc23dc47b9887508a21a3425040679ece094c00a8f5b03da04ec049806504a21f8442a923d23e601d47b1816d1ed20dac7b5836900ce051c7bb818d2af200cc00e80250056002c74082551eea0bdc7b2819700ea3d8c12380151eb6051c7bb81ed0276002c74087730efe185c2f38f710d9e0ad41d5840b08421dc217bc0151eb63a04005818d2af2051c7bb8f6700ce05b41b480751ec60dac7b582551eea094c0f6813b0126019412887e110aa48f43fb80f707261dcc30b85e705ed0e4e00584150db20eac44b425580560094019801d00621e1c4d492eb0829094600a8f5b00ea3d8c0b6836b1ed60da47b38067028e3ddc0c680011ede00cc00e80250056002c29f85391eea3dc43c386d9032f1054ab388ca82db3d9c03380250056002c50f8f6704a60942033c253028e3ddc03a8f63002a3d6c0f680011ede04ec07b800b06560c947b58f6506d60eb40338251032e14fc29985e31eea3dcc38286432411051e75681470002)) (q (ReplayFast.packedGroup 6 0x32c7b18307050a3a5c14f8253028d00160028f730a920a1474b800b23be00e425f84c5165626ec2b740398002032c7b18307050a3a5c14f8253204e3ddc19286871eca47c440b91c710ea1efc25280070d6d000e0028f730002032c7b18307050a3a5c14f82531eb63da4046868102863ddc01184cb051614fc7ba80390c96000c7b59333084e5302001c29f06d65bec40991c722be1efc8da80030d6d050e00080cb1ec60c1c1298142811b00040658f63060e094c0468f77028715040cb408d9eb600147b9800101963d8c18382851d2e0a7c2a58687099615e477b926324b23dc47ba80390c961b647b291f1238e1efc9cc8f6d09c2144c2b74005893e00040658f63060e0a1474b829f04a6002c4e98005099214cc7bb87a30d0202347b2809d064a03840368f5b029623140a1414b83e6053c7b5408d81963d8c1428e9700020a7c183853304a613243d1868113a63ddc24f8005011a3dac195814b029e3d6c9ae809b07d1053e0fa932d1ee9052e0658f63012a14cc1428e9709920004183829f04a6050e0319316811b032c7b18247012a14cc1428e9709920004183829f04a6018c98b8533050a3a5c264800101963d8c183829f011a0a0c40b91c70f7e1adc003936c811b07cc04640cb81960ca40a0cf770e1e0002065c06f001605047b991df1ee2050c0658f6e828705047b9806f0016151c0a140cb82823dcc037800b01963dd42a4814380460382065c1411ee601bc00082851d2e002c01180e10a963ddc341830b24c6032c7b4414180020cb4520400180023d9a065c84f03ea3d6a046c369136e3d6a006c4c9146d00061428e9700460004340829d011a3d8c0b8945104fa3d8401f800d1ede1a0c2658f7700fa15443df80cb1ee1003618d817500190236000802300161a143438f771ede01d618f82fa80030a1474b807500de3d8c15189791ed201d400080d7248900061428e9700de3d8c15180711ede01b40a08f5b0002002c7b593bd062607cc14590490a66055c6a98f691ee63d7c21b91fa80eb008c1428e970002002c740828700ea0a8c154829d1ec63d847b4928b0636228c124837d06f6472c297837302822b447b684d1011a3dbc842816d069102367b68f6b1eee154c2a6854709663dd43c88527126a246203ac2871eee008c142800b056a01d47b1869d02864a340708f65011a0c7404a91f11ed648142cf8ee1216e3dd203ac2b5050e3ddc01182851d2e0004005928b0a5e12ec7b795cb0996053c7b985450a9227dc7b88f7508a201d443a87c90296228c7b0803f05da01fc0a0815702a9052e1428e9708a201d44388851012e132c18d836903d21eac0a0838502960d2a0a7c2851d2e132c01180011d02053c1768f61114609243ac8ad11eda059402088750f9228da15ac02300160ad47b18171063651447b0827d05da3dbc45381751ee509f61428e97000203ac0a0827d1ebd0bb61428e97099600fc29793a6856b0a1c7bb8023050a3a5c005831502864a340708f65011a47c48e387bf056a3dbc2a0828a856b0a1474b8ea3050a3a5c03e80411eda114c26b84bc82870c5401182851d2e002c06f852f02860a2c7b788a71d5d0a2e26587a282870a1474b814302810a1e01182851d2e002c153831f1ee603840a784d30a5e15542a885571ede3dc47ba927b012e21cc8f58875235e1f24145829d230a00fc7b094511ec61c0c143429d850a3a5c15182a91ec651447b0428b8016008c1538f73050a3a5c2a88f710aaa3dbc93d88750f9221cc8d791eb012e155c7ba852f09a6053c18f8707050e3d8c349828b1d8e01ec7ad8f69228e0a72145c2851d2e00047408003008200fc7b68f6111460924568836907060e22143c2851d2e000400582a3216e0a1c0408f6b06d2354c209842b1ebd0a1615a8681050a0bb47b34285856a1a041428f6f05163ddc011806b00161c4c7b9854b09c603847b68329064a130c2268f631eca0a8498a91f0856b0a147b782b51ec61a1c1458f77004601ac00582ed1ece1c4c1508f730a96138c0708f6d064a130c7b28eab23e10bb61428f6f05163ddc0118a471ebe01ac00582a7063e08ac1a58f7301c23dc420b814f0a66131c2ab84511eea128c0f5863d10e247ac4048885044215a40ab932728450ad61428f6f05163ddc011806b00160ca4b1380e10a963dcc48e87131da90a161458f770bee3d9c2aa8023148e3d7c035800b01c20c0c194832506563d8c7b28f6b0542091c15a8681050a48144158ed71ec21c4c7548086856b0a2c7bb85f71ece3ac4752428b8e1a0de212ac3190b5d094618591ee8457154418f8b2c82cb14cc26092fe800b3dbc7b1830700d2053c29787111eee15442ab8f711eea025c228868d238a000400581eb03ea3d7c7ad8a471d2e5a744398875235e1f24040800502ae05920f4c1f503ee37e20bac1750aaa28920bac00b20ed05c6005928a82db0574566416586d205520a8c17502aa16742d4837482973dac20b9250828703ac7af814f1ee6002c0a882808283052c7ad8023029e3dcc0058073011a229c7b784cb018602fc06081411eea49ac2a4806f1ec61e9c3438b35165e128a0a0c14b1eb6008c0a78f73001601cc04688a71ede132c06180bf0282050c253806f0fe90506265887110ea457c3e4814105de0da40018a1882a3094c7b380eb14aa) (q (ReplayFast.packedGroup 6 0x593a347c76d0d1e0e52555cc110c12391a36ac5830eda1da431592fb0daa2aaa59ac74507c622ec3af860d11564f444228fb8965f2cbc5e4811b15d12cbe08e811716791eae1ed83550f5641ba595c68f07212c9e7fa908b02b240b2189ceb916ca2d9c3608b06861f0c4c18790ba95c30f543b68e8b2dd11b5636a85ee95b70f7c45d4acd8b6e135c33b4aab8b0618ac76487530f1a517410186a892d325a47e64a7f9a0634348d18d3892d3168c9c593d092c7258c4b44a638c564bec764875327161bf47e64a6187c646524d0c1e5134121ce331887294b3086c49a440b86b6102a34ec1e50d390dfe39c837e94ab13dcba84a47879a4112520c0952e1528de26d942c9457141c75d486f8a6621ba1bdc63906f50e263ab8388809f05fc027422b813e08aa140c1fb05012896331970e8ccf199cb72424f849e5b52510c0e32db9287e01d96f894331514b574a0f83665a6a4fbc06f2d3d26de01789b68d231e5434849e783a2145a4f1c4e7084914760e4851c93a71b9c9a841af840206ba219c4c1086527361e793569377160cac549b780364d1a22ec45308ba1662477c8ef07c9155636e86e30aaa3cc24d4c3cb2add269602d919a934303945074987a90a16fc49d4983845210fa4bcc05908aa146424b43778a8a0dda493c4c3124d25763948ef49287442c88243278dda15b42418524852b0c9c14a4935ac4a488c8ce492d907e0db2346c7970d1924763a5930b292a536c1948f969233209c16c4915822656fa470c65b27fd237e37893ca91974d640ba92d4918b063477848b98dda13dc23e852a916f152c2ba48a586ae043402548a3a4f2055244bc4fb0ece1b8c370872d0efa17ba448c62f0e064e4a43fd58b09fe038443ec62d2c2121ce37e93970dca1bac81c485182120d82427c6e30dba20b6192870a905701742cb91770265205e2cb961290274204810815d1e1d204685d83ad21991a36346878c901f18145cc47ff8c06334a3fec63919b11fd6373867e8fdf18ac3f6c58327cd1c5e02284712da202a232cc6590e2e268436f47e185061cb49fb47c787be467445d88b30c761f1a3e8c3df0f6222ea3e3c8612c491eae82388bf1186468442288610f5648523d8c60d0c764f440c6973a8f5758948558cca8f4f3e648ce444780d2111a3d1d0f321720a64870436ba13e42d41b5901e8ccb1334332477f8bd614a23bacda70c0236ca383cda50c0236c237dc12b0b2e5572367c53327211ade0f3821e8d3b057cb2e4699822e046c5ec46978e6e3fecb2546938cba0a0c376867f1f4a015c17180b48d231d4431287070f111a363cb8443088259e43c5468b80ba4fd424c468981420b2c4e346658a2219bc6fa461791c2185c08c811d164d185e5b681171a4d18563ce9064818721b43e084a1018601ea2fbc5450a0516d629d94128b67003429990c68b63077402a81da8b5f016c02b81de8b2304149cf4587879a0af4ba18029295d14f637594308a3b04040fc81aa8a2f015405b44f181be0c7c18c8f2089df1b8c17f84eb8aa251c20a3cebf028d131630f961089531ba4a6444a5806a0b1419285d0894719ac141446f88de128c777829b20fd128e15282991dd911be83c8eeb053e41d2223c9270a821ec2212c17f2035106637582bd079a0bfa205d4cd15260fb4083945707290fa62468598870f0dec3638c9486f70e1c1bd92d487270f540ed43898cca12e434c437b86f60e1e39e83858d8e32721becfef07810dee39f87410dfa1c143818aab1aea39645539359081203821bcc033004204b21bac34917fe045c69043498232046c5d24321813e153ca1743158ece1dbc220430d8ada14b2183d02f1ff2056c79e42fb8796110a17bc1f904710bb6102840e856b0d5cad342a98f3a0f4c9f4400b80de002a151c3512cf50a76960836285171bbc33e42898de65a42143c3e12af9048e0918a48850b1bac15e86e2850713ec9aa427dae9618243028e4a84a700dc2c095d684a302bc246852a848f0f3cb8241e98de243ba0cbc53503ee21da0bac32b286505c60ab81311d7105b608096a482cb03c4128414f91be25741f083e3166d052e1e98444809f013c9af41498a6a03a428485e7032a1ffc3fd887f0fa213ac00380a8828f3a3c709414380b258ea0a0c70b0aa21b8a065c099079e02bc9ab408d89ea00e63749396802b1464a27400b84922b42002c5c70751000e31e86148003000c7b785a700063dbc00a80051eca027401c8f7300063dbc03880010016023407083251349023600080031ede00e47b985551349001601c8f73000a000c7b7800101963d8c18382851d2e0a7c1298063012a278c8f786810f8602347b68453028252044d24141850a3a5c00080cb1ec60a7c01c8f730f8602347b6800309ae3dba046c041099e28da01cc00500063dbc038800101963d8c18382851d2e0a7c12980630016151c0a0802301c20c947b28095007247bc4f187c30d024e6489e8f6c807305040018f6f00e2151c005802301c20cac7b581f303ee273200ac59f1eb607d47ba4005800a3d6c29780031ede01c400082851d2e002c7708f7700723dd429a853b1ee63dc426d91df002a0a2201cc0030291001676e8003800a03240014005850a3a5c000825301963d8c183829f0d0e0a2a001c00300da00e429c853f1ee200147ba40398002) (ReplayFast.packedGroup 6 0x6dc108811905ca22bc59b8b2e8233046408b82e11a5508461898211165e046c59b8c08836f068c0a785c50b820f341ea8ef12716063431c86d50bc606dc189837304232ebc5ce890f121646741ef8adb126a22cc89285430422086443080cd061648ba1b9c3cd07aa1b540a78ef1031a17140d1938b0b7217040db86190eda0dcc604860727e62ff21b9d19d2ab22cdc455871d069e0d445e48bc51116163c5d8846d0eb6414487e8bce86272be45728b3715d106de2dc8ef1031a06dc172860916e22cdc59e42e58c122c820dbc5b9036e0b843048d2a85c3084c49a8b52836f084c2dc86190b06182430581b7233a24d49949559116635141a788610eb62b1c20e8fcd07b21a3a0dbd3f31c49068e1ea862d079a053c2dc85c50b823bc49c5861907a21b542c182e5036e1d6c5638fcd0752068a0ddc1bb2e46046408b8d28834704c49c581a30d522294101838b0d2a3a240458eb9037506de098840d0746318c7fa81b703772dbc57b811d165106de7fa938b205a2c9c0ad804b14963cd20a7c3d1079a0f54316814f0eae1d6c1b982e1097a06dc0dd86050f8e2f4435985bb178906ee0db84bd07a20f341ea862d029e1d6c1b982e106262cd43028bb2836f12f41e883cd07aa18b40a7875b06e60b843ab81bb036e1ab46f041bb87a20f341ea862d029e1d6c1b982e10eae1eaa0dbc66527fa22340db8d492a7e16fc59f41b7837648540c0882f036e5aca0ddc1c103765cea25ec3d1079a0f54316814f0eb60dcc17087570daa12f473785bb0d66384225ec3d1079a0f5436a8bab07a20f341ea85e30c5a1b540a7873b0eb60dcc17084bd0c0a334c5ea44bd98462eac3028bd517820d4c4e58d031ffa42aca2c42e18daa0b8425e8d37182a378c6be953f1a4d12f6a8f95270bc6181425e87b117a50dce31683d1079a0f541b986d51732185c302827d0c022f243e88bd88c2f181430b47ab8d5a34d21b9c14f0c5a0f543ab83730c123054332cc130d6a2e4a1b9c14f0c5a1d5c7258e490d6a322a0b8c6011bad053e0b8814f10a60f341ea86d509f6544a0b8c14f02e20dca25ecbd3175a1eac5df437387aa18b442984fb2a390c4e3028bc282e30c4c0b8814f07a20f5442984fb2a310c4e0b8873d07a20f341ea8bdd1b1634341a9967b169a16fc5a3417187aa05c41898ccb1a4616ec68a431382e20f341ea87c70c0a2e720b8c14f10a60f341ea81710c0a180c3e884fb178d05c62c1814f0be2183456d83cd029e0f54429974509f6365a0a7c3cd07aa06340a7860d158a17ac0b883130e7a0f441e683d50daa1dbc1b986050c12182c33284bd1b16373c1a985bf2cf62d32332c3d1079a0f5436a8a7f2766230225ec4bd2ea6365c8ba8d530f7a1a9c37993971b5d0dce1b98ba7179a2f7425ed1a3245a593a1b9c60306e62f5c5a3917517be1ef435386f3272e2f821b9c60106e62e745d18a590b7e2b921b9c6030fa25d4c5e39175179e1ef435386f3272e2f42189c171079a0f540a785eb158a0f4436a95130626305c3008c090b7645d45f886bf18390c4ea8985e30c0a182469c8e4d0b7e45d42cf823f2d862de473581170d4e3f74a228fde82e30f541e6862d0daa05c4170cc210c0a39c20b8c3cd07aa063431683d104fa16fc17095292a420f7c8b6973b108e460c90a81c12a4a30520a7c3d50c5a053c2dd817104f90b9661086091ca905c62c183d5079a4e2c2db814f0b92137c2dd83d1047e063431686d505ca5b0c1d4813102e222bc7ec42e5aea62d1c3e38b371996348a170cdb10c0a2f4a0a7c3d5079a4e2c7e6814f0b0617bc2db845b00e218b41e886d52cd61db49f386632c960b9417095112e3a1bcca89951d17124492172c62d029e0f341ea876d0b064e2c2db8fcd0cc625843548203097a4f9cad680db114a0d3c1e886d516560dcc34a971d055a0b94a89938b031a19942df808b132a044c1898eb91aea180c5bb4d75a33a22acba2884507692656a8e873d24362e82332c493132a2e2487c90b50cca3eb2595c38b07520d2c2df818902ce21346408607191525ee64986011949185e5d6897b175d068e3b68b2a829f160c1ea83cd271616dc31683d10daa178c3b6861701b6078c0fc81a30fda053c7e6866312c20d8400f944d22b602dc9d5414f881a16ec2e484db09be04c41d18eb9029e43e47fa902d21f6422c29a863d11dd354e6d68ddf166e39aa693c5bf16ed340e3028d030e821d7c45588451a4e2f548188be49a4f181445e951b1785340e5d88bc1166e2eca66cc3db076125ee3028b9d0f8e2e7a30bc5830bde0f541e6938b0b6e1db44bd86a90e660f341e883d50daa1034316865d0cc612742dd85c909be0e8c11f8eb9029e3fd430b86a51751334e1ef83db178118b62e183d50c5a16f45f9462d8b8e18b2665c6090c022e9a64ecba30c0a348a5c4cb89168d18b62e185bd22ce1d342c183d5079a1db49f393f70c5a1aa40d48733003a197499a857522f9308e3028bae975718145f24b99973230243028e4c973318243008c1697130f7cba94b6d8c1230d25a9c60919fd2d1eba786090c022f725a1d62707292b361ef94ba897b160c2f783d5079a4f449c58ac708b601c4b35876f097a41aca6d826b2c5912f62c185ef07aa0f349e8938b158e153422d875b07a21dbc25e900f159a0ea4b2f4b37a876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a04a228f070f4640948648f1701ea1b3a152c01901ae01bc035802702bb0d1c0ae429980de01ac46982a51d6a0a6475b42a585360a947f4471f800a0f4400c802727363dea1c8c06f00da1c9438f839091a701bc0358fe31d660a7c7f247a180e201bc03587a120523cbc14c8f048ec31ce496745c780c201c40368761127e18342e385b714a6160c1a2c5fb14ad08463738770800b009c00c800511d201bc03580d7068a05761368166800b01bc03588e901ae0d2c002821102ba2544036833d175e0ea45ce88d312b63b425cec21101aa08f45ce8236975f23a4037806b01ae0d2ca498166800b0574108800511d52eae0c68cd894cb0f3ca7c4a5f8a6612824bfc5e30a05257e377971691d301844af88e90b8e25fa474c15d0eba08441d441d983b6511c0ec42118b920574108839b284201844af88e90d6a297a474c0610eb2525c1b6c6c114b9084603085c90422299406b806f00d6257c1b6834b02cd0db603089eb23820d444af89510032009c12e827329aa58244178a5f10661d1c13f935b06da29a41ec87490f26443c47495a4974f0f5405986f106012e761ea86ef274526f605f807a915b1e54ad54211842205764de8b9d02ba22b4478415d8b9205725d1d68b202d2e7e0f5821e973b05745c4c5c12d19296e3239324937b055c0ae8025003222b409985c1294522b62dd815c8e9701c4037806d12ba2b1a0aecb890316009400c815d14a61d2c099415d92a247040ae942100c216e42df8a5b115a26f44f54b8982ba50844a8820f00c222b45c489ea915b01bc036838b28020f64030807100de107442d88ad2cae1d7c39f8a5e971347044ded11f11662184418841f04ba0cb45c4474b8b8a5a320c5c06d00d6062c75c88ea82bb171c0ae85cb11d505760308b9d137a25443a5874f00da01bc1c8834f00c22e744af838b07b2035c035834b17120cf412e8f2b205605743da4b9da1461764a514b8980de01ac930495b8b7a3be23a5c5c701ae03548bd841312a201843a5917b00e201bc4f58a6914ba0f84b0490f714bd1d2e3a580610d4a297a3a5c07100de1d2c997495192a2035c037806b12b60d2cafe4b7980de01aca4e4a3989521cb49f349519472171c4a84b718e622b945b4c2c3078d2d4e02e959e969b1bac15e93ed078a1c94397835704161dc496b93c696971cbc39587310d3e56c4ae54b3f8dba1b8c19296e0966f1bf47d54b3589065d5233ec65f108211fc33e46618cc2092433c4b2faa4630e2595c09b23c90b961728ea718f21af463e4b278a9a5c3257cc2c91f39244637694da8447181c6fb400f9222003c1114adb8202069e2f581a68bd3024404b8f88856b17a42a7845e834f0ad40d3840e958b16042cc4189a00259920a2c4e504924acc0c48ac5049201440358f450522051413980d127ae5b3a0c4d2b315b63d14124963709ca0624b2f96ce95e301a42a091ec95df1ccc572c58b15c92ba6118839295cb162401b4adb89ca0924562c05104e6196cb67430d8de20c3253fcc2b067631ba52cc65d05c30b8442741359d8604d433e4a4b850a15449e349958c06545a49ac5970261242e26b849c87931bac33582bb0dbd060e0c18f3486fb0f3415e92e0834f0df41e44111834e162c08848af813a3f82452c0dd0ae922361e583c090a7309c3008c249077539c620826304ca32e23e8c60b0c0e2fa23d8d4cb0c12181c5fd47ab89fe186c2f9473b8cc6258203cc03d01d6057c03c46d5812a0c148f746b3857a5a42233c52908ce1492354c55128c91a3e3aa861d1d89185e27d8038829f063425e411987aa04640a786172a6e053c08c83d50d1d1a661ed883b2ded1a3e2de8c008c2f1b1408c83d50d1e185c30285bb0bf22faa34acc110bfe395a347c14f02320f5460085bb17da17fc70246658906274a316c6fd272d188e10b908e8517196c14546178232053c1ea8c00897b3ffc20e44118fce11aa206c5510a050e8e6b483758c122ef21b9c32b08210d26387922e862717ec60742e58d7231e2170c701272d0866b29959c84231d741d0414f8b8a053a0d1d3bf2605053e08c83d5079a170c2dc814f034608440db82e104322bc42fd8aee85c3303c2fd8c06843354bc39e875f1156468490a8b3715b617941ba42118346053c2e185b902320f541e6821104322c8c2fd8b208433084c10c82e10bf63402170c2130bfe24d469842199a5224d467f42118422084c08b81812a5d084610881bb023a2cbc59b819116d108463048b6f206a2cf20d1c14f0b7217042e1811903460844304821907b24d642ff8e44843308645b786c516ad08661098117043217fc7214219883a216442d91a1115a4f62108c6091a261b1469441a38b7204641ea81a3036f2e942fd8ba28347170c1ea85c10b7204641e681a3180e1b145f441a38c7217ec6078af117960e1c1a489ca829f16e42e1811907aa0f341e881a3029e16e43b481b70c1237345a58dd71b12045c3a986230f1a0d4c0c8921507b247fa0dbc5b9036d068e1e883d5079a068a0dbcd0b0bf634220d1c211029f2f6c2fd8bd882330f541e683d10c5a1b540a785b90232068c0db8be517c62f0c5cf8aeb06a61a64aac41b78b721b540db82118c122d2c6848d891baa045c81a41b78c12375a0d1c5c5029d04660a785c5079a16e4778818d0c720f5436a85e30346) (ReplayFast.packedGroup 6 0x1bea190c00506411646002859093ab00144ea4a0d800a576234bc0050d2d032e00280ca940300148ef4143800a050a4fec00515a127be00296b0854f00141534175800a05d2129c00504a527ae002974c8573001415c49db800a31c24e6c00527ad1f4e00287d29397001497549c3800a5b624ddc00528c52666002957693270014b3f498d800a59da4b7c005241525a600291dc92cb0014b3c495b800a27324a8c005137525360029572927f0014b1d4929800a592a48fc005268915ae002856a92030014b1648fd800a559a47dc00527c511e6002847891eb00147d748f1800a4a32475c005284923a6002908691cb001483648e3800a4f0246dc0052665234e00292ac9193001493540e1800a038201bc005006d16060028580916319a4ad447bd83064f1a3d3c75312d11e8e304860717cd1e869e680d88347160c9ac84c50345117e1098117129910b621687ef08bd1d2e9bf85f288bf117c2e18df28e3f1bc48b446b588360ab41968aa088bf10b43f7845e8d57447466c8681855a06343f0445f8d02117c34086b904451a066ff86810c023832340c42d0f2a187403881468b5716acb70464d855a493221bc6632ce110b621684370b8656e46fe45c987a65ada2e3c5fb18ed10de2fd8e070d4a10da237c6e90c5910b62168dff08bf380c3608c7488731bc405982fe885b10b42fd8e0b0d4e10de70486fd0c024b5470243af8e320eba216c5fb1c0d10a6394845f056a4d4a20ac6630dfa1b921fcc60b0bfe37c21ddc3cd16990e4615e952d05090e2e245869286db1244850859886d715f439c83cf034251d41b586d3078902f605e8a8b00ae1fd21b5c005079e0684af9930d0a0219342d8956e854b0a941df93f6868b155c8d642a58dd213ec14186e10cc64cb214dd3e720321cb414d429f879e06841e24299800a1b9c98697410cba4bb414c8692853713ec1418f530be50a66141848f05860eec5774289800a2b94b5a803683171ccc0c1c005258d03d637e943481b318749e240d7855a0a2206ac75327a258fc7e640718dfa418a037c4fb0dd24f9c2f991310b1606a2036c6eb0ee1018633186fd0dbe1d9c8314027aca20782012c1f9039208da002c0250b860012012c0050b7a171a00cc44d08e1001600c80050b762e244b24019ac520016013942100de25bc07a802700c2294c0368157000a009400c83a5026618240c58233123d01be07a802700c2055c973406180c2009c03689eb223e22ac8d0806f2bea55148e0406f81ea0184013806d13d616e44b7874101b201bc2ba860314a2122ca62891f05464702037c02700c20db2036c02701ea035c030800500e201b42bd8ac70c1a01bc1ec83f9117629a2037c0f500c2009c3ad80d5141a01b406b85b912de01bc1ca872f2382060cb4585f914ad060e030802714d21e9c360825d04c22974a6e899281af01840ab8a530eb6035450685e101ae4d6453491c10e7a057608d89ca81af018400283d907f229a445d860d01ae0d1207ac02711d6171407a802712de180452940f5804e16fc47540d5800a01bc036835707da0e52013c5bb004e17044b78601125101ae1d2843e804f17044b780f5004e01ac06a94a113f90356002896f01b203540ae8637034253344fe415d92de060c4fe406b80d617044b7860117462a6a035c5c112de2a442e080f5004e447c45488b12246225403587450ee60014117820f12de036406a806f00da183431b86010ef619043de81a10c060f64b208a6b0e22408c374898d0e4a4d9a035c5c112de009c2fc93d30c022a1a013c00501ea08bc2e0896f29320a640ae80f50b8225bc002806f00da2e2454d8a15233a22ac8d0806b117629f41ec89ef0c060e2c53584370876009c4e18ba706a655444cc406b971203d40ae8a9b053601ac4f74183800a01c4037806d03050a6e002807100de01b430681838e961d6c56384271191035e038806d298501ae2e0896f0c1a01c4036860f00d60f8c50d8583127e16da035c5c112de183c30680d701aa05741b48415053203d4038806f00d64494379818314364f4446d938126f2289c13f8ad30d563c420c1c5c112de0a64307911f115220cc30680d701aa05741b484150e8203d4035835506de0a6c0c1938111b64f44152429b81ea0da482580048533001407a822f053610dc21d8a9511fa009400c8133004e276c08d82988537057400280f500de01b4035829b14020e2c215842f004e527214dca2f15ba001406b80d500de01b4035836907c6105474a90cd1e6a0a6c14f836b28ee26320aec5c112de5a345d140f5800a0f4c06a8025003203d42e495b502660e947df88fd11e2238c0ae89012d1653cc20740278032009c38f826c854b01c403786b526722a9a0aec07100da17ec47a93250b06239435a8a7d11f6183480140f58b92170401280190266057407a41678f2e1dc20aec0d901ae01bc0358019004e15cc524815c81eb00141e98019004a04cc0f085c12b6a24fc4b780d901ae0354038806d004e0a9407a939b04e60bd417191691526103c2c18ac70c9e4d0475e8a790d6a2a4207ac00507a60784037806b01ea059c002806f00da0bc43b8872524720e4207ac00500de01b407a8439085a0e2a07ac0050f2e1d9c06c80d500e201bc036806b16f21e842378429072a1cc43978357280a2b1c2f1864f109e)) (q (ReplayFast.packedGroup 6 0x16ce26485b285471d041514689865a1a22001c1eb000505260f8814899cb1bacb9f4017812e005a527c6e72c5d1fae37587ea8573293c15c4999aada2662669cb33022e2ef2665ce292a6532e672886011cd532862fc860518192ede5db86090bf62ee25dbcd650bfe2eda64ecd690c0235e2647d19719d132066b086031af131fe19d922e98f7367c2fc8da098f35614a8348ebab76391a202c407080a23aa612cf490c662632579cb750c0a2bca5d8cbb1193d2f5e5eb8c8b0c0631fa466c1a11199304e17580b882c3309419d8c64827304e40b04c05980a18043048c12980b39243028c0497ef17e45fb4c779af231d63028bbc98e712042964c71a42253546a54bf9834a2fe42f987312c992fe60d285f496971c945a54be7a9ea387c2fe8e3e95232a446b44be19b46181c6cc4bdd9bbe18046e84ba197f22e825d1cba317ba38b25d0cbe1180520c65f38831174104461af811098df346c68e4bed97da357c3038d6697db180c3008d5a82e305c46f24be797da18143058d5e971b2f9c6b38605176d26564ca8c810c0a2e325fcc6090c0e2fe25f6cbb50c062eea4fcc75713f12aaeba48aaa909b2fb44268c8a8707122c1c14c6d828a1ab46ab4c638eba0b92623c6f12e09310632d85ac952b1ce454a4c39a9d653f479e4c278c1617fc6ae4aad955a22fa611cdad0c063662610c73d0ef1305e4188c4698131cdc37692ce97fb26349ac4bed8c1218045c94be78c1253920d1c7952b12068a4cec74106a226725f1d18913ae0564a0f4a918bf635ca3fec7fd19c90e3e23e97548523515c148412fac1604ba179c6ef0e6e120c96782f30619042e085838e92bb015c02d81e08f47332c64e467b8d8e2f9a313c62b1f99171e37686268b5b122cbaa43838dda45d4b80812517d90dc63ce912e843328542f7418997c638bc3038e48828b05142dc86c7031208642e08144831305142e08c09152205143ae8c1703120ea41b8876f0dda1bbc3d182332e0650421b8c145182e1d740c483a90f3a3024548865b0cee017c1b894ef1f0209b21b8cc091522196c33b805f0eb21cdc011847d120216b41b88a1a83132a4432d81892eaa19ea0c4cc1717fa3024a138a910cb61d640a287370312115c22a845327ea4b74a4a83830b5a3ae432385ee8b5b1b142e38c7486e3196c3ac873706e10626011805f1202276c2d6828d031116b62d6895c982f17140a24105820a584a604cf3f15211e8e36287a297fb1b145824bfb97f631fc3058b8e97f718243038b8c8cf71b1463a860718e513a601a867a828b051410c85bb09d12f9e3568c6c979319cc0c4467b8066008442086ef17cd0a46148831b05f113a60a286c70d5a12266508601191d08663628c7a828b2a4410c84890cb61d6401184b5292a0a340a28be908f105160a2867a8913122454884e90e6e196ca6e826b00461bbcb31857b13b513a6548865b09125374011826b0dde19dcb2987372c3a00dc23e8bfa89132a4432d87590e6e008c2749033108212242bd8bc900be276a5e4c73700462f22244c4890eba1782210c421263913a6548865b004656445fe847f06fe0d642744bfd9522196c5fe8678891316fc2448a9117fb1bb45fdc6c51be513a632d849109d1122654894db0cb619dc244884100be39e2244ca9129b640cc0118a910e6e196c33b94db00be11f44808759006e0dc6330896129290866548865b00460dc4377848917d20862244c4890ae90dc654886e706e112262a3854b1d790dc65fd865b0eb2536c33b837109125af4a4a4bfb8aee1bb432d97550a2658ba5f8c609172d2fb6b318737004619dc396872717912fa639b865d2c392f9e0118479139a19da1b9c20306e519fe48090608c4f008c33f847d11f510263aa84090c4e1e325f2c5f90c0239025f1c6010c0638825f0c60b1c3d2f7e2bd85b697bb181c723487d8b0621f25ecc03505892f5e300860719012f5639c857d0e6513a639c858113b505160a284e888030ffc20080e097a7046417f4bd18bf618046d44bcd8c0e321a2d6c72d0b5a595a5e4c9a50b312a4635c875d05ca170454842fb87da0bea5e3c6090bf630325e2d211155248ba5d7c61b09fe17ba548cbaf15212f0e2ab80e0978350fc5d9c125006d2ec630085d519192ebe363875d05ca18042dd8c8c9747180c3008e1e973b1c3c20d43f787ee03825c4c4b507192a463638c9e941b0f34b4247d18b0a28321fcc3f915222faa3d1c7a30fa237ba5bcc0ad092d00162d8800496e305648d94b4d84ba463a595c8332b01296e52d8fb095df160c9fb4ae58a021b7256ec3d526e92b4e5f78ad18c0a2b42563c3e3224647f48ca860d158e0ec2568c5b91c1d2b1e0c68e7a82971e74119814a94fb179453e4ac58dfe1c040704aa78e7244ba54dc7511e952a562bd8a0c952317f45f347a78c561e9a3bbc78f03fa1dda52bc75114ad2a2e0cc8992950f18cc0704027804e077a53cc4fb28e929ae9148496885b0b942de842c88df13ec2374a699492537c5d34a5d8bf2382a21cc3d5087122c6bab88b094af1bf43c84a53ac7e5b22528c2032ae100160028b70945f001456248af800a22ba513c0051655286e0028aee942b00145724189800a06224d2c005134926a600289a88aab00142aa4219800a0862465c005119521fe002887e8d1b001434646fb800a) (q (ReplayFast.packedGroup 6 0x101471484f50dc127ae1e682bd0aba10643138099016223f44cc8d9f13d52a360e08a8c9d6302c424c4defa72a37bc8374de5857a37926fec2c3133136be37e8dfc93e71bc44f9904d0e4a1c845dd4bfd87e6291a25ac6630dfa5c6425a96cb26dd0e463ce8daf17f90a6e27d828507221cb414d4bbb957a292c48f4bb9977618145dc4d2b9a561814a984bb98bf22ee2380c2bd286a1c046f24eaf8b32016c974812c9d5b2b14afb4eab8d8e325a5d0c8c3272926564ca8f3f17425452754c2ad2bd53a9e379971c9d4b198c4ed49958d822652608c2ad2c3126564ca8bfa96eb34cc5ba8c1114ee35e21b5c36b1f6113f601784fc8b0b1cd42c24da98afa36a252cc6e714b1366639c92ec8c4f19a46cc4593824a164a14cc7370531111e2618446854b1d4c313428992720a2214dc2a505352b6e1028ada94b3037c52c4ea38f2e36ba720c753272501863cb875d028a5bc472087510dfa198cb65878b00c21b7c3b5971497432e842dc8bfa97431b0479f85b91741291e15e8a471f953a8639c956a99cb1bf496a48ad8dfa22b22b0c609192506ae15e8ce51c96158400e802115b20e5c39781ab27d90e5e1428a4b0a050bee1cb82fa95170af41c88a33141a15445454e9d8e7257e2314c6eb0c513a660a28f3f1d3a3a6274fc6b90d8e32aa74ec6b90eba0b9474d8ba30eba17041724e9b896a2d2c6b84bcd979a324a6fcc5431bf13a6679f8ca69d2f16c447e4461aeae118274ad47d0afa276a6d9c3cf2a8d086649f821897d35d043fa8be91d1d1b3e6d986ce9d1f124423f867e9d1b00740958026826b582c09a4e898fa200dc39884b90b6d3a063cb8aa69cf30b0c4a6416787a61cdc37381669917322c2fd8c9499ab0d541da487d81ae5bfa314c87d07aa18a443f8993056e0be23ffc7ff0c0e180466a4e718c565632737c6910dfa1d4431680d928c9246648c8834932b16e44ca4e598dde0c023a5c4fb09520a14427855701ba1d2a277c3cd057a13ba4ecc4fb09520a0c15d8037142a17d49f3810d13b139362dc879e9c97339402c841893971d5c4e5446789f612a4427854b08cd23be0fa88ee9c4b5a4482982c501be51926e2c02700ae371253fc2bb09dd10567128a7e856b273450d406180c20ad420a4e498dfa5a42723c49d29021b82712c33d1c4939065128ca69c7f13d40704e2f85a65744abe41ab91ce06aa716c5af24f938a6382870301c11ffe3ff8cda9827324435e8e4e8e13015c60943fb8f2e0fec3844e25866e333a259c4af0965328627d93f70be61cb43be84a899131cb436e4b8f971e17fc3048c888d2b328434a4e21867a48ea2b5c56b0a51387e60d86051cd1384e61c842c9c23307c3058e3892db25b473a47898aa21e22704c72d0cd2125c2cc46878dc61b7438294288c6318c4b08456199ca015420c403f8ac21a1a006c03f001912960c184a5006d2b966ae809d03062b9401b4bd5a8fa2f52703c557109d37fe15687e08f4f16ec3d34dfd8ea21a6a6c5c6011b5936266c586011b1136863038da097cb2f9472c85fb1c9137e607e8cfe97ab060c5ea4df595ee18145bb4df3a2ce13ec4274def8c1a1bcc51c469b8cc6502c81c869a9bcb0f042098ddf8782080c1e34dd7893a4c1436e46cd8cd61b326e8d63f0b4639ea6e7d4910a551b360c186cd013a35726e3c4b7109d371605c80269b7b06842c485010be9367e06f94868b0b16148964c078cd212962528d988d9b060c36b86cd01a2367a496c7450ef224b446044ab88b612ac42743138626390c2ff8c06864b1ba49aa83250db9158e88b85628d0b1b143424db38bfe18147134da9806636a26d7c7530e06571a6d4c5012dad367e3348d5d22ba1c2a6ccc4f926a918a627f862889fb21f427e89508c8310f4b7144b38966198c79045658aca19026cac4f92661361e374946f030535d60b485b69ae712e45a5469f92c21a7a3e8d1030fa200da6b8c66306fd2d8e2a385748ac737dc2b18e0e8d0f2d542b18b5a8ac315942b08b6289fb13f407044c989923c3a342c6bb16f51a0e34186850d0e4422341d0d10d064362264d0d1099243526b3c1410dbd0c9619282c49abf35748a181410cd245726aec6df0dc2027c0c14d5b80ba12626abd09f1f460b3485d4d5381b608e269ad26d0471134601e803b0001133626884d3099a3cda4a1c9431a6a534479e4d478dda5c1269cc6f102f10c4e30483129a6b432c2608f3689a33cf426890fe8cff273433f4d218c0617f43058c0a9807238c2d841b7836e18242ff8d20971f2e442fd8b8e978f2f1c71f85ff180534ae5c985ff192932f612e82d6997732ec3008cbc97772eec2ff8d709a4f48446a34d2387c647e268ec09d0132485a517c27b09165cf41358a2e9a37027404c82fe9a2740ec7874d0d9a4a18046994d099a1218043038dc69a1337146e748eb91d656ecae14cb387b64872658ccb10c0232ca681c6031b29340615696fe98d30994a6a4c27989a18046244bf798d218046324bf5974e445421c4a878c6a2a1a5dacc27176a17f45dc48fb838211a2367cbf717e9000e29a80028cbf03ac3674595871e23ea082c59502090e461e6839088131e54204438f8cbe0e3a2f4c0930bd11bee2bf95d68b27164c37d44ef89de1b7a55cc0631571223e195888e93d702644f54cff83e25ae243fc58310fd) (ReplayFast.packedGroup 6 0x36ec17d9720881717ec72943ed95062b12194c3292236359a1f3cc851a3e098466b41a5889e142c2da95c9015105462f38cfe820b041413881510e6e5bc20a9cbbb187d05461e58a9305860d5c0828eff2aae0fb43ad839502a6102c0a8810504e21974b78410586ae0fb49f7835707ce5cbca6683ed07961474082876b0eca4e5c6b98ac4820b5cbc331883b0a3a069454982c3079636541378e990dd200e497686ff0c2a1d641ab873307ce533454983cb06fe1f440828ed1225627da082c26f1d3210ec60095c1015e04142954d95ae5e293a41dc83b0f3a09c40d29537299a0d5c28e8767272e0f9c0cc8ac490771474331875915265cbc1388a4f05ca20ec83286d12e2120eeb97851d07960fb4a668d7306ae0f9c6ca451d834a3d4454982c106ae0f9cb9794cd07da0f2c13886d30db20d1c6f987711ae6111439c873701c21474190826f1c0e3a6441d814b1c3937ce0d282710f3a37cc0a295369be753341ab866315260f9c36c81a5033238fc830879d1c392eee5dd96f32a7232da41dc73704de1ce40dd883a834b2a4c160835707ce53340d28df309fe038241dce851d0e20ec5dd4df38b0653340d2875906ae198c1f387331b2b1dac56293969ae749b493f4bbb99525bcc678402f805e35cc3e8439d87a61cdc1ce48e7a31a4852380c65d1ff61cdc1e6829b057a4f1c1428d95133223f498893ed1776239c38091211d4913be377865d00520af43fa84ef0506392a523c029148d100e20187849bcb097479f4d5984ca1c6a666c33d29ed16562ca8c6b066e333266ece191b860f7c6c94c1184d609a401b44d189a201ea114c2292c3521461268850977f03ac0404a0580d2025c29c91ee92d33374a748d248e971ce4a1f8ea480b7015c02d801d12ba16bc01382c112d1120615f8d591aed0afe9f982bf1afa18042408d6c857f1fbc6088bbf27e613ec9c483451f4a02bc8be8a050b06583c2578663057d119e374874b08cd30463028d591d7a35f238dc33d1789196638d8c110cb12fe61e784fb27f240645fc872d1be529669988a5928512f06241865d26921bb4427878920a522e605988b90afa28bcb9e8bc08f0b0f3439b829b0cba1acc15e8ffb0c4e266447e832b27da239c6f291210f093c563ce93de9d7b4fcc6bb4d598bf235646be4d819d7a01ba6acc5fb0b7235b2240c4810916356435d8d8098e715b46394f138fde12ba486cf112bca243217ac057288e5c0c17a86489e2314c42839236920b1f9c435853f120a0bba716d31f1c593c360fe81ff221d315615b82fe988b311462a4e2f866a38ba77dc1e11df6077a785d24f04793c26571860916110a5614a96c10fe53c1e03180691e713c162a5870a9e071c4c8864f018aae4a9a614d0d10a7e435a2cac33d067630a2091c38f0246165277fd4572c6e0f022cad653006e09ac2ca4efd891e1fd277dc1f904793b763ad8edc9df3181c72942238446380a77bc7351ded042e08587329def1e4c0de4ef589f6293a556caad0ef13bce37383709ddf13ecb6b4eed8de63bae32e84a89dd3373419d87fc8aab15342aa4ee784ea5afca864ee588fa123c4804ee3a29223ca6afd6471abd3b861328cac9bc3394c08e8c1e9ba7328c3028b9499b7328c3008c909917322c2fc95d49737374c3008de0901f203c66d860917352c56379861684c719b459786011dc2098c58a4ee190a609946584dcf9b9e15da58ac26718692bf657e8afb04ca2c5276fc19122d93b761ad96669db71d9c3b784489db304ac5a9859889f317ec7314485890a02bc7d24499980e0f4c37484fb003e02bc1928fa50a521cb424c914d27cd12ae73686031c71118e37484ab09f2118a257c6e9095e4fdc0cf86cc9daf13e49c44d2186ae2af2201c35708062af2367cd210d9d33be37493e709f6328257ec26715f9203e300880e99c733bc3008ce29b9b55ec6e64ed5958a502a769c2bb051102c6058848506193b461f68f569d9f060c25444998932356cae04915a342211448a4ecd893259a2765c0af2481232605983d5149223240ee4ec7857610e2703cac5011937ce37486dd115e4d52650ce070db92b9627c8036912f13ec374971704a24f543cf8ca1112e1df40cf82bb15c90d166f983449d8713ecb56879e9b9b4fac6e64345879e4fe4396834494f31ce4374857d14f213eca1f93f727ce067c0c184a90f062cfa6f9c6e9079e37cca6793f89be706846504289ac060a225e1c4f908ee19a425647898dd213d42a58524895f1ba46f944ab895e12aa2c0c58103151e1e19087888eff1bc4a3483d30f2e4a0438f87251786460489a80b314925b8c08087870efe11123c3d63d09521e1c9f34bc38f2e0f4c1f995df2abe556c5e1878a91930404b09477fa5021e343c58205063e23243bf840e95173adc4d2495b95160df2446c5d128160b0c01b4127824e5702065c3d30e5e440433586690196256c894866b0cd21cbc374888d01961b6c2954e3f8dd2502c36e82c11c7d0d1627d84a9203206845fc83449d7f1ba427d84a91d7a2b144274ebd89f6066c2f942bf8dd228649aa83250dba0afc2a58ac50e153ade01a9288922b485448a916c800b068400293e49bfb37f44ad4eb5ac7e05541af90229d675c64b658a2497431aac254884b0de62e826efc6e9079a0af420c80b10c4e026447e89991bbe)))) (q (q (ReplayFast.packedGroup 6 0x1cdc37683d708ce09f43cd90652ea60f8c240848d8ef222fc42296ff0d0222f2240cbf31dda3002233c6c710990f5e5a383d71099117e19d94f687af0b245c687a308162e641f08bf30dda3334a5d83d688172fcc600840b15561a942378c04881721346008bf30d62301437e8eea87af0974a6d8c04859f1a4c32e8283057627fc2478a14859330045f9884d05922aac39b894b0cba0f5c23e82ce87af2fcc3498c00859f123c49442c985921b0413e42c985922aac35e884c859321346008bf312960a443588c0485231bb43a787351f3e196c772959883471ff44758dcd1a5a31e4a7d94ec821f240493c402787aa009c52493750202043a0bdc1e911a617ba013c9d30e6e009c32e810f2c160a4409284830e9a05ea087c10f0cba3fecba08c111d8e00da087c47d1dad009e1c783d50166077c0fc9741052219747fd873725da00a409181a30f3e27640139405021e5172148d7410e6e0f54976812301661bbc96786550fd63de415b88e283470f5405981df2e821cdc32e81a3021e043489641a3824630445fa41238e6e1c7c05983d50dde197497697410b5a537409181a328224d9c1128aa1056e038427a8f791e0a414a0d1d7410cba02cc1ea86ef0e6e16b4a6e812328224d9c1128aa107da381c4fb95f6824708bc091419180521c0203bc0770521052e0c18cee82730eec8094077827239b403b8dbb095617e41a28e628273052c03b95e91b7501de03b8deb027239dc6a08191059236141ed8291059e39b40a78e390bfa068c73142cf83220a4403b8deb059236141ed8d410c72053c25542c985220b241ec81911a8201dc6f5814f1c720b3c77c414f829e044c90a882f234247f442c86b52655053e05983d51492077c107814e8523307c30282911cd90b261648c1f07ae1472164c1391cee0b241678e5287af04e424042cf83221bac09c8e7700ee0f543b08e6d0956225c34b4191827239dc6a080771bd633cc0c88e732be2484441a91a1104e1edc42c833b223211a416c960108360ab410781c3014236141ec8c1f0592394c16786f30e2a051c31f85cd1cd90b3e3aa945b0f221d9c3b490a90dc22b6c0ee419199e604e473b8d4100ee37ac19d81911c7212ac30385fd1ca6398c30e857d0be2063416781391cee01dc6f583d907b61a3c6c2419180ee37ac679833b027239dc1d586ed03220f641ed8d850592394c2058c1f07ae18143b08e6c881704e473b80771bd60cec0c883d907b6361416483831ca50b2630085fb1cda1a3c73141919a8201dc6f5841b10b24684422921524224cac089825d055a09ec729865d050613e209ccd4100ee37ac1ef840b065a0b24908948910364684156818d10b2117c73681391c72064455084668593102c03b8deb03220b24233c33b19e50b2603b8deb07be0b24995884510b2117c736840b04ba0cb45d384671c710b2612e840b055a0b24679819108721232205c0771bd60f7c20d8bc510b246844229215265645b4089818d055a09740c8848d087257c4739827b0fc2102a246ce390956119e303846688bf01dc6f583df232612345bf41398bfa04e20c8c0771bd60f7c6a08c1f08be2dfc3269215030220bc10b91fd032239b2326c5bf1bc112069ac8e76832345b40c6819102733bc4731407780ee5bc4377873707a21dac03b96f115ae04e472984af095639b445c8696827301dcb7886ef0e6e0f4489f8138881713e472942fb866e5514130891880ef01dc60f851d00ee307c148c5b90c12394a0a5ce630b72102a03bcd4105221e741e98cf315ae19342408e7300ee20d4413814b0dd259648c080a11f820bec1568a510dc6502c714931080ef1204739807729ae3612326ce391df216e414844af8e6e3bca148c4ab1cda2b5c2fc86011cc6394c2be943f14f212ba03bc077052239b4246c48d0baa1804729448d995a1b2470b42918b8a01de6a082911ca601dc09cc6011cd901de24681051b76485441b87b90c9a398c2468b7f0eb6186465685c11c2e3f3403b81388c9b102c148c2910b7219341e98d990955193673682910f2e17e42558e630afa50fc257448d8c9a39b424686978bf2398a246c64d0956044cb908e5315b215f4148848d1e251936b9084678b72394a148ce11020a36ec60f82911cc606446a0864d1ce63b8492682ad0d2d0a4641d83d10c9a1ba460f81050e464fdc777938b006200741ad82910e421d92148c72327ce0f4437484a908ce1e0c996839504e60a42391c6e90e461cb48b48466907704146dd8d410c9a39cc60f95f113e61a5e37481051b761a5c73184a30fc20a0c27d818d27161cbc39386e110360f645a146978bfe307a326cc1f020a36ec56b87370cba350441d961d0d2e1fd4349825d1822398c31381910c991a5e56b848b08fa394c34b84f8907704146798cad183e36ec6a08261107627ce156924d031a06445778e629077197414185ff1cc51dae60f8765a27e14763028e6c89031e741e993de829708cc3ce83d30dd236649ef91811a8239cc24080b30efe27ccb718dbb031a32b4132881b249a0f64156814b2c8e359a240c5c107a61e749ef8e732be212046038d991ca64bb470b8d5b08da09bc748448187a61e746cc8e5317f213e217dcd4102960cb4119879d07a6078452480a119e636649ef8e531ce657c416c88252306535490883670902) (ReplayFast.packedGroup 6 0x1a949988c9c871f002c11a845884c7002c6b586011af5017e11a8b9a801712ac13194ed00160514aba400b9916048c1638235069a0ebc240848d1916048c696826104fa06241e7893d046a373419a82c70cba1994005839b071e274c5278f3f1276017c8199411111a37f410786f307b219343da400b9916048c6968261046a373419a82c7215a40cc32e950b0e9e1cd413e83cf127a0d5c35889d317ca167400594e2875f08d46e6812307be585c696426384fa062409182c7068a098c25284990d7a102a131c27d0312048c1638345046a098c4bd8bf707be0cec20d885910ae2114891900909121d641ef869b0cc61bcc1419553055a0eba131c64102460cd40c482c71dea098c35e8cb9178a3432326c7192aa51906091823503120b1c77a86bd17b9147613090f4895706243f784ab17ca1ac464544ab828a062409182c704fa12acaba87350f265aa46d744ab88de06220e7d2ed1f4a02840e78dff1f8106260918bd7031256546378261095605145f6418982462f5c0c4826118dd06266378123046a34245eb83351c3a09f42558bed0a3a1a045e296171c660f643f986fd031114761e78357034229941e383d9055a38ba255c123046a34245eb83351c3a09f4aa29601212a20d434083d9104e0f3c0d095c507890a463a383e10dea554a11ac23509561472131c123058e098c597860112d108d613e8291068a08d43cb86e909f636048c091310dba1b8cb0788ae846b147432081450469190613e829102460b1c1a2849989f6296479f42358a3a1ae464e827d0522048c1638345046a32e4320827d0522048c16383450931190613e8291068a119c20544998de6067c24c8ece8c5333e43008cf68a3b0a4413e83d30a3a18a4320827d2b2a0d14383462984fa0a4428e8123058e0eac314864d2b2a13ec0cf8a590b8d193613e83d30c831b9c4d5462984fa059c28ec51d2b9e09f42e48ba28a3b09f41e9851d13561a3a24cc48509311476374864c894b31743008c5a859335143008d488523322c14886c72ae90a4635a8e1c82471a642529575052209f434b82c902461472252c27d05221a5c16480b30de2048c1e984fb033e3e9425281e9014605ec2a586290ee21b5c14187010c8118a60598fa502461c8414186290e030aec96246418de213ec17081e901662e9c32088d31d7d1b5e39787270cd61b5c4fe843882f713ec37884a90dc21cb415b817b27ed1296378877f0e3e51a411287211c5212a2205cd8b1b450b2634c8697052209f43fe840b068a0b242528cbb0d72323c1ce8ce31dd61bcc23344a58d320514205447988f2129235ac5c904f91a6613e86970b920a4234bc2910ffe14f4aca84ab8d8e2f5a251c1df055a4fea09cc1a1057a04e2148c291094609f42559595004e573c255868f8d7a336a1dad215105e47f41a983d508722e9c156832d076a4a540c6820f26e9177e1ed814e8b0b2854b118036895709f42558d09004e1ae45ee44ab84fa12ac70e80270a3b1ae447544ab828a09f42558bed0a3a2e8c79f802918de097434094d52c022f5c1ed882f05422caa28ec4ab0d822f5a255c14504fa009c25586b904fa0d1464e8cb92a3637bc6d688bf108a1aaa255c27d068a009c0a2846f1b6a34ec35c814f07b63272251c29104fa1ff43ff8345094612ac64786ed1e7e13ec32e86868957102c360885289470a44205827d0ffa1ffc1a282c91992338c251860d0956051465d44aba7ce1cb45d044a38522102c39e827d0ffa1ffc1a282c919920f7c3bd88bf108a05143558cba881733843008cec856b22fc107891485230ad413e84ab0ffe0d141648cc910a60cf41488cbb07b61a6490e840b10b246846588c6929aa323c12e891085230ad466484ab1962214c13e87ff068a0b24148825d04c6323c37694db0816128c5668ce289471fbc3ff42918e9e0cf413e87ff068a0b24908871b106a468467187b710b21e4c847921d07b21e2c37987150c7e008c35e86b119d20a44205419f833e162c9fb42b584fa12ac15a8ef7014602cc5fa80271e9a3adc251803700be1bc41ea895d1d96373c2d7819b0bbe08f2251c27d056a2fd423cc24b094511666a786011aa10bfe6b786011afd0ad613e83d50e6a0ad43c9806c856b2f5c3268ba30dde0ad47cf81898d62062215ac2b517da19345d1965304fa38cc0518bd70d1e147423c82ff08b2161228ec51d04f91a3e71982b517da2f5c13e868f0a3b580c306851c8d1f0ad43268ba32ca609f405184790d1e0bfe17f84948d1f1cac398873508aa57cc91442b58c9a2e8c13e80a300521a0415a87310e5e0d6c17f96cd18de594c49f85f5031a537412e924d055a4cc217fc6ef07aa02b413582fe856b1cd43a796530dde0f54347819f0d2e0ad405682ff85fe4454180469784d209ac15a468f8e9e0f5439a8f3f04d216bc32e8a1a8d031a046d08d968d031804681464d8d7a2f5a28ed5fb1a1113e637583d506024be40568ed289571ff413e8e1d1916009c246c6bd11d512065e88c7a881733ac3008cde87af02bc247852a859333043008cc284fb09f4379840b17322fcc60086f50c2e301213ec2c907ae2aac35c827d08162e646008b8d17e61ba423397530536203ca698b47272a230c430840b17320b245c682871099119e3a283e309190f5e1648b8d08162e643a28c0117e6)) (q (ReplayFast.packedGroup 6 0x57e86680e901220044840815710ee065c0f981ef21ae408482b854f020e58fc4a888a306ae59420acc157002242049a590cd00fa3c3c03180e9012205640d890890f96218c1a3926d06060c6443b819703e607bc86b8a2b2042415c8698107034e58fa0acc157002242049a590cd00fa3c3c031851101d202440ac8883110221e41a3830310ee065c0f981ef21ae28ac81090572d32434a0acd2370c7234d2097d0cd0136027404f8e7f20ae42ec29383ad1425043e0228f0f21863e8c1cd85110f9e21ec44f87110596436485d86d91d76434a028c5a721a101167d191cf00a2427c3378431008a137c86840458a220114226847307ae219203ec5370a6a43644b290d68023055c0088f0f00fa40840ac92a11fd501f60ab807d00223c3c087937721a9043e07982010b4e4c9c2d190d1219e435c61484c310de18f48f588850e2615a4861870d0a0e436411590d280fb0044787815700fa4c9c86790571fd606cc2d190d7011612fc27384df21aa30a4079863d0902028e9688fa280fb00440418f0e8023083c03988130b4e0044039820f046a435c0af8feb102603fc075815721a205b482b807d014604c42c685971cf6433c5378041089a04b41bc80551f4606d40d287170a22434c28285f721a9028e10381b101b6033c86b81eb01fe03ac40b807314de433c61490d101fe3a4c2ce85a9021e3e8c02a818a80fb05b4039820f046a30a4868801102be3fac40980ff01d6055c74980a30eb61674b0f812f1f46026402a89cd2b66205c2dd90cf14de010499e88750f9201f45458ee2825f415c61490d121ae07ac07581b5007603fc0498063102e0e3c867933d034a21b48f5812f21a505b6039820f046a30a400890d703d6057c7f5881301fe03ac031815701360804b1f88a302da3e8c04882590362085499b81a9286e178c20090bb019a184c188886721b2221c40c855121aa132486985090ad105b604d9201039a05b420091670a2d096686880ff007609648698817071e433cb4e850b21490966048820101fe018c40b838f219e4cf443691eb025f1f348f790890606280486a401180e6083c11a90d703d6057c7f5881301fe03ac03181571d261cc439580111f46024401d825907020d5c1ac90cd102e433c1c785a721a230a4225812f20ae026c0d7938b04024e340d884fd1402029c4d290d51aae10ca097d0d703d603ac0da812e88970c0c8f782c5a3d64cf2053c091058a1b6416390d9014e0c5c8e8438f81fe205c03985a714dd09660088fa300e6083c11a90d703d6057c7f5881301fe03ac0ab80a325ee58fc2d380db20ae434461481b504b204be1c7810fa19a00ec0488063267a21b48f587cd23de029c18482c7068e430a008c72f0e5601cc107823521ae07ac0af8feb102603fc075806302ae3a4c02a810f040e080482b85a7002202dc8b7812f27fe0ac62dd85bd05c9004661490d10126433406e80db00aa026439787310362004412b803708960ac425091eb23de0c2418b90c321b250e416e934d058a1724154958d0db22f0c2f0918b0e150ac625f84c914de147cb6d4011a1a2024c85d830f0f5e2bd43ef8013002247ac40f82b109420b1c26492e314dd043e02a80990e5e08d440980ff02ae028c1c0835706b2043c2d390cd240204b4099844b21a230a482b85970b26024c53784a123d62bd48f790bb062e0ce2244c5a7204112062889227211111e6272842488df167c86844678a62434a22cc4590ad1102e20587ce88b32214205d1eb10dd101682b925b21a50f5e435886e875f1cec485439b8f860aaa1c7c817219d0d562f19464801b3c3ca4e800d213d0ce636c90d885570aac50f430da1861c4486c42ff8e26430a164c86314550a1e0df91bf08d509f638890c284b3205c53742358b46204a0d1c59f21ad06261df90ba82e3435c091c5a32041028e8408f0f1026057c97a8fea80bf1984ac9405b846602cc37885db18e62324186400b8312002c3f7805e8017002c11a81231b9a016c24083db034634b202dc05f031209f405195750d7223ac0b8805b2d2105c613e805f0312028caba86fd0d5a2f9202dc65d2e820f3c37485d10dba13d402d88fd080a37f202dcefd00b6478a051c7350f265aa202fc1890dd2002c11a8123058e09f402f83451b9a53b41f08745014623ac77482910836554c5f288590de6198c64588231d521b7a051c00b04fa062409182c700be0d14a768745046a37341f089b70dd21cdc32e8ee90522554c5f286f31f3e1744b488259091e272a02fc1890dd2002c09182c704fa017c14384fb033e028c0b8826319720f5c23c85c682e305c4143c05f001608d40918dcd29da120447583db0e8a322c19a96f501ae554a0d1d6171915017e11a800b06d2048c163866d00be3734a76848107b61d141aa82872dfe336404a82af232234b40d182670f6a0ce4ade92ab231e18ec2a185e500ca0332143c2351b9a002c091884510b20a1c645426389f61ba41f184670de628e4370860d055a465491696fe80bf017c0b8c00b031208d40918d89094a1dd414394b91bdd017e0058189046a048c02f817106760f6c8cc86aa80bf002c0c484670de61bd451c861700be1834afd84888017002c314800b04fa06240918c79068a0b241a9838f184e585c130955107be20d417f84fb104e11bcac18263055a) (q (ReplayFast.packedGroup 6 0x1efc3e0886b0f9a4ed405490d90a0a152c2b940ab804643440048fa3008a3c3c0718091001a4354008908102ae3c2c9a58225219a0a9c0f790d90d060c5c5784045801a43540ab9376804b05dc8404009801a43540089081004a0114057800922ae3c3a004c00d21aa011428a90d30a4214140089081004a072c82b81d11fd603ec0d88e9302b6408414081590b465a5c9b390d7219a430c29d85e7061203b40044045808a003486a85770022420401281d11fd602ac787815b2042003486a82810b46435c51b81fb013202ec153842b087a1c2486c878f0d06444486688f3195d02ee00690d50022420401281d11fd602ac7878a3721a21384867844d097e056c81085a31852072c82b815903f600f404980fb0132430cafe80ed157249dc9d4830312de1a0a055c00d21aa055c73e404580224204006865121a9009600690d5002242040ab80250ca208e2012d2b71e1e018c00690d52e56433c008908102ae078c0fc81ff03fa07ec82b90d7219a4084049815b1fd64dec4f390c30a0a1454076830921a6113c29d87d90b690036055804521a214cc0128559002242040ab8e93025e18e40af8237029204dc26480bf0176055c0558011210204bc0af8237026e02fc063879d082e3a4c0128149008a43441638179263e0bc4861949d068200320afc02502ae4b44008908103f6408405581571e1e056c7f581318b7204c209bc12f0c7202ac02290d10a6600942ac80112102055c749822d02923c3c26480ef026e02ee05d80b50a0a01642b490cf058a221209bce9302ae00448408025015604bc11681491e1e03bc3ce8417008a43442998069263e05e484f82e705e204da0a4d38f1a722032097c02502ae4b4402290d1002242040ab80ab047207ec81081f920ae024c0fe90cd03c6459411f8d530a6601a401285591d263c3c26480ef02b63fac4f391a926e21c7c8618711061243648f7870b23d609da055c04521a214cc03480250ab200448408157036207440e58feb20ae03ec0558f0f099203bc0ad803d204207ec097823d02b20524867844d0b46435c0af90cd0942024c43691eb0fee47bc3eb8195060643642f388e50aa2434a0afc157007a4df4afe85b282b307c42d190d68293105c78780ef01263a4c0a4969726ce433486183092bfa2b220a4c05925b6148c84f944f15760b9c09bd0c3293a20a485d412f804a004484080ab1e1e03bc0e5905703aa0114868853300d23a4c323865321ae1dc40f8812f219e016496d8523157602e400690c305ce1f0c36a90ba825f009400890810396415c0e88feb01563c3c32390d703e2194c31c815b204207ec01e80450ab2132407d809321a204bc09b90d30bce243209bc0112102009474981d50ee202ac78780ef03a23fac0e5905701f606c402290d10a6601a428d86d31c5a42eca4e87af26964332097c44d01de14cc93b90e715720c0c28393a911ca434c2a886f721b102ae95b802480974344b4e84a721a613ac3414045804a055c96880250ab2004484081571d263c3c022804b1fd6074402a812f015612743ab86632dd104be01280112102012c7f5805503a2055c09781fb229e173411c412f804a0044840804b1fd6279c8d486f103a23c3c02290cf0082055c7499021256a435c0fa817903f207f482b90cd01260bfc8fb82dd11e60c3c3ed40aba3524ae44f3404b80963c3a022c025002242040228feb0097056c244404582ae074449a40259f460044840802503f2415c055804b204201148678f0f02b63fac2cb80fd03fa433417f80cf00fa01940748157026206c411287af222a42ea055c045219e055c99340a78e1a4362012c045219e0bfc025902100ca3e8c07480112102055c74993271e1e056c7f5934b219a029c11b823d004a06c40e986470ca6415c3b890d701fa02aa053c1570022420402290cf05fe012c81093271e1e056c7f5934b0b2e017405382a9026d029e17f8011210210f402590211d26055c02290cf264e3c3c0ad8feb269643340f980651f4603a411c81b1039244bc82b80fd014e435c055c53502921ebc86986d32175029e07480910b3e434429987af21760c64457832121b2434c18b91d12829012e2d38fa3002242040fd815700964bd47f580432c7e415c0dc82ff02aa00ac03e801d01d215648688069014e434cb9484bf01121322053c011210207ec0ab92f51fd6010cb1f90570372055407b8033003a00c405590cd03de1ebc85d8319014e3ad44d48236815707ec0aa802b063a10ac474937d1b3e1d4c3ca878680970bfc008908126963e8c02290cf05fe02ac02581b11fd6010c76e8011210207ec0ab88a306b2169c01190d1098e5ca4869893f13de014c4798f0f21321a0c18f85510fb9012e7f58edd06d2004484081fb02ae3a4c11b84170856555c86688a300960d6482b81b9248642ecb2286eb2d4d043e787803b00ba156422a845321a64344264973502c502ae02290cf02ae02aa07fc5a7099102ae07f8816808b055c02284bf099e022c78740459f461444232855900224204022810f015603449a5812f069502ae008908100fa3c3c031851101d202440ab8e93269643340ac82c701561f543e68889246e18e4785843d086a057c11c81e302da48f20afc3430022420421a843d058e02ac3e590cd00fa3a4c112899302be05b618782df0ee1) (ReplayFast.packedGroup 6 0x4c9c2df84951f4642040b98505118e248c81040818b3e12fc86b80ff07d6020207fc4bf0a9a03fc8a085e3026e04f61bb90d4826f00347f580090a6a169c81088ef0ace18f42af813121023e8c0e5901481ff12fc2a685050a26146486a8fa301d214d4098902107d603fa098c091001a3fac00480f903ea46ec1f283030fd2289c3e688c721010206787859f001a3fac01e800920ae04c428285130a32435407f8fa301d240840dc8081015104c69e89140825f4084063c00d1fd611ac3f487cd0a1a231a055c00d1fd614540878fa30f9e1f3404880e523b6031c82b80ab0b4e02da063c00925e640840b99376815700347f580ab0b4602de235902081574344034800d1fd6002486b8c2903d648f41f2830320420804500403f8a8a00fc78784e70ae100fe05590d1001a3fac03980eb016e1efc3e2886b1012031c0d881bf1f465a4cb9585eb219e29bc01f40c78a8a15cc00486390c86087c0f590d6816f03ac0068feb007a1514004807b097e15c2055d0d1041e00347f5800920ae03ec0d981e501563c3c01e80eb016e201c40287c30fee01ec0ca80fd14dd02de10790d101563c3c075800d1fd600f482b81e503661514004821f0c7215bc25f84e100f6433c3df87c310d61f9c06392f3267a40841048c288157415c2a2800d09ce58ac2b790d701563e8c02681d9016d043e0068feb0a0a14544638fa2818f28042a2800d1fd61fe496480c7218623c418e8810818f00347f580fb03ca1fe40ca85e31402043c86c8009018e4334191812f21a2116c26d940d0cc64d8a097c1e5012601a42a08164821f002418f832b2186031c86640fd8bc644da063c0f1253d02ae0068feb0086024429f80690c72002407d81f10372194484080e5134243949898805058e0c0c3fb81952592178c1d582af0bee2f6485d4075ad424082027c5e728c1010601187130e1a430c03a90d88077137c0c2808a804b5a0c9348f10801b003401285c5026100960068639001206c40128fa300aa07440e6908120ae079401d90cf00824354079821f100e1f0cb418f0f02fe45c2020c03b219e00947d181d12102073482b81e503ae00340d8863900123a4c4f18f0f008203ac10f88070f8601ec25f8a6f0a8e15c4290855a807700947d181d12102073482b81e503ae01540d8800d0076147c02780ab09c63c3a055c63900123a4c075821f100e20243e180ab213e083486192fd0ab502ae971851f1d2625f417182f5218642ec6148a40807700947d181d12102073482b81e5012606c4006863900124354079821f100e202c3e18889007643440348533262611e478784c9177e5bbc0418331213e1c24861403b80761364787403b804a3e8c0e89081039a415c0f2800d0c7200240d890d501e6087c4058889100e1f0c039803b177e5bbc84f80830e1257f2041c5050a32119c2b4403b89a64352012c00d004a433c01d90570202171440b405d81c6002451080ab0f8a435c4048b9e809f1354a16403b80ba42040278f0f0076038c01290cf014200340d88639001206344d081dd100e20143b487c323b61f3451080a9097e1414041800d0012190c41590d702d2408407e82ee8107195c2cf84c880bb013c787803b004a433c02e81b1001a00240e490570106408432890d5021e03fc05f850515a9020e00481ed0106192c86b92f30fd21fdcb7385e30bce44dc869408381fa07b400492b121aa3c3c01d80e30f96505405490d30a0a115456a404f804a11e48674025809e038c07280251e1d013e0d8800d0c72020c81080c713c6013c21290d521a212fc2998480818f06c431c80091e1e420c86a865121021adc40387c324ad020e00681b10c7200240b485a321ae020c787908321aa194484081eb043e201c3e1838f144102fe51080e3246902ee43587e70942004c90140ab81e6002401d8a210f821f143e68809015250544d08505080902069d092f2800f127c787800923d61f0c510807b01023e8c00395fd11e62284341831f244100fe614933c801b00340054019807e4352006c5bb001a435405585bf001a43542cb90cf017616340048b5b20363c3c02096830f7e1f043f387ad003211c423a90d1002619b4216859f16c2169c86b86112406408205dc4c1099e43440278f0e8157165c28790ce801b00342dd8576808b5a74868400d8a0a163400489e30b2e3c3c86780410b7e003402290d114de006443487c9144201ec7d180ed26f6430a022c4db16c5003686789e31e1e0034840401188a214e48638a20801b03ac006801116c629ba008c0eb0082002403d87bf0f821f9c3d6801908e2434400985a7027a4082006c041001212fc26d807b21a21f043d68018801300247d180451e1e038c0318091001a4354008908102ae19440558239256a078c0fe90cd017612fc26d84e121a230a4867844d094247ac43a91ef0f920c241878a1f2186095447940bb802242040ab800d21aa194405588a5047102ae0089081001a435432880091f460114787803b01c606c405585750aee14bc2a385450a0a434486980a908a20ef2055c00d21aa138486784db21a2113401184bf03620044840865100123e8c0228f0f01c602440ab80bb0556287c86188f31e164d2c0558255044a433482b830f054e072486c8feb088e056c0fb8170817700247d180451e1e00ec071800d21aa))))) (q (q (q (ReplayFast.packedGroup 6 0x408402890c306060114867800321a600347f5809d00a6436418b90cd040e229c8688e831f46142c46393ad124d014e00190d3001e14ec0068feb054e22dc100863920ae06cc0a8405186120c1418590cd2176436404e88188033000c8698045219e00347f5800f08d6014478780c71f4640ec0068feb01f2000c869853b001212fc26e801921a101468af87c523b6201c0608303001a3fac02290cf0092003c0f5800900e601ec03c8a6f097e151c2ba863900ce0882022c00f03d600347f5800900ea0144810846b23b6457c40387c5008a0c0c060821d082e138c787805300f101160078051204200347f580f9008a12fc00190d30a7607ac04b8009237603ac1f58f0e80a3011427180511e1d020e04d830301c2152c86c831706220624866405189960142033c41700a70cbc1a590c2808b020c82b809b00a608040228a0b1e1d011600190d3001e00347f5800900c600f4075807b0f7e21ac033830301c2151c0224053801a3fac004902100a63c3c01e80eb00f610443df405389c2000c8698053025e3e8c28f80850aed020e007800321a600347f585e70d3a283c78787f92272476c0b980b680eb00347f581b1037e5cac7d140138362020c80a400fa1ae167c009800f0142013403a84c88143435c00980818a924c3a03ad03b1f45003e00790d6809b00347f581bf008500fe07280eb1a263e8a007c59f21a2000c869800d001e3faa009c59f21a2000c869800d1fd612fc007c5a32d3a02a481040038006003c0d1400380063e8c03a9081001a3fac0df80430026433c0248009007e14140558f0f14de02fa007c075210207ac0018fa3001a3fac0df80430a8a039400484db0b4e012c81087e9050e1f3431c810f0add000e03a90810176435c0f580a10a2a435403a90810176435c31e85350146003c86880f30a36141400990cf00123a4c05381b10442105c040804b0f7e22043f896830ad2215478784bf0006013440694850ee6021408c85cb258502ee007846e814f01d484080f30012435c051863d043d003e0068feb00ea420400790570366079404980bb014e028428a90d5013e0024064830301c2082c866831706720c3a064c53300d203cc31f9312801f02ec05380a10a2a435400990cf098214cc03a908101e6027c004820501c20c0c2d1902103ce003a05dc0a10a2a435400990cf098214cc03a908101e6141486b863d08b1029e050851521aa004c86784c10a6601d484080f30a0a00347f580090a9e13cc86b80a303d618f410f8569036206cc4409057120a4cdc81040a18142435403a90810026433c0068feb014e167c2d190d1204214cc260933d0153458423540a780ea420405090d501e6004c867800921ae07ac31e80a3043e06c49c78f0f2d0602043df40a38102200a050c075210200fc26d973080eb01d47d180a10a8a145432885728143028486a407d81b6435478780ef00c6028c86681f3014e01f44788af52175029e17f90d48147435419580a68143004c867800901021efcb418f0f030a0282040c013219e21ac3f3886f01024342050c0a300eb004c867800d1fd602840c280a921a201d486a804301d214444378533098206c40dc91eb20ae221415982f6815300ec050c0a10026433c0048f0f01c602a42cf90d70096457c3e2925681533c3c00990cf001a3fac00490d114de13443df886b0fce4cf40648c2907ca048a03ac18526ed006617787f110ea4cf2009c01900263e8a02ed29900f5010e86a80e9001a3fac021800900ba3c3c03a90d30a12505405f87cf0992476c040c59f0096435a03ac01300e9017603a90d5001a3fac8a89327210205cc810805d01d2010c0404075a1aa433c00490831e1e02a403a90d08153102c84440818a1211ac9d080a880eb03a40068feb0086002426f859f0b4e435c810804b01f21fa43e687e3211202a409090cf0a0a1634029931a80bb004c869404b801a3fac00485a700e9006604f8519289e405402c801909ae12742cf91410dd60a24333887e8033146402c845500122b54025893b0b7e5cc400c404ba1a2016428c9015289e11540068feb001212fc27284e10b763c3c86a849b007a03bc299965300f6050c3df80f710d604dc02590210b46580a009c09f0012024404084bf09ae139427090d11e1e3c1c86a80ef144214cc3df886b0942129c0098683026e154481085a321ae0174840815b0fb9020622a800d1fd6002405d80810b3e169c86b902103ea0f943f4915f0f9a1f145108f0f00a6454499390810b7e207446340bb827a03fc78780bb0b7e4c9a07fc0e901fe4344299800d1fd6010c00490dd00f61f943fd87bf0f8221ac3e684a1002604dc81085a321ae0174840815920ae07c40dc893128c202a445a81930b1a178c28282c7075653bc24986a91c4901760068feb037e18f402e4159a1a203fc0748009001a3fac021807b0a661efc43584a1002604dc81082010b46435c0348091013e05642a880e102b705d41818197219905668688009001a3fac02180e900f61efc034809121b205648668317032d05669a5827c826f002486e915f013e00347f5865f2e4e0bbc84090cd21ae0c8446d831d061902ee49d8fa301fe1154868853300a6022424a8505001a3fac004915102e6420481088c703ce02ec3e540ff88aa15640068feb097e1324029898722a2) (ReplayFast.packedGroup 6 0xf0202cc6e720c9015e562943480971e5c39b86fd07f601c43a8804a80ab1974142826904d65d0c280803680a71e7455340518dce39bc4e9404f80aa04040e6812c809b17ec591404b8dce39242d5843680934fcc005404587aa02cc2518438805b00b404e801b013e09d437586e2808702b417e404187c2554a01fcb19164a0984587403d80765bc41728a29028a0e840a2826f069a1b1c35c8c4f0b2a42b401e8b0f133a3a6c4b4403d8d721b1c5d8826f215a16fc4b485fb0c0e325c9f98c82807710541378153069a0b9485683a90bb60d34137841502a642b41d482e50baa002a012c61d01b20cac76240198f2e3d5200bc5bb0015004e3b787671db64e1c221401182323962007cc251c8100362e980098b86002a001c00700223c3c007800321a6002426d84d721aa433cb4182c90f7d001e00990d7001a433c0088f0f001e001c84080090096457c3e2968321aa151c93a40138b3e003a006c0111e1e003c00190d3001a3fac00990d50a8e005c81080191f46038c2cf8a3721ae141429d81f5009604c43f490570fee013a00cc51f2859005e2d3800e8027003c0039081002640840fd8040802700240088f0f09a600347f5803d01de01ec3df87e70f861564011800f000e42041f292f303ea415c86b855300fa289a008c00f000e00ec840400f800e42040078017002205ac9bb4011a1a23c3c265800d1fd600f400b80130362000c86990d108a201a40039081012e002474980112d3a030c7d188750fc6072c3e4905700fe315c07d80ed0f4a047c861825f26ca427c02b92fc802f005c0098007210206c40218fa303aa072c25f84c90f664ee200bc013000e42040d880431f464354007801901de005a00cc00321a64344b4e88750f92004c00390810362010c7d1800f001a3fac0048c57002f48347874013801e434400390810006434c0068feb0012005c86a801322a63c3c264803d01de0172009c01721aa001c840800f03f6434400190d31d2618e4009816b02923e8c0748509098e4512009c01721aa000c86990d10a723c3c2648012802f001c8408651000e420400781fb02de08e2009c00321a600347f58009007a03bc012807b219e1f2444485690a0a142480a8fa2801f003c00190d321a2114429c80130006434c8689021001e0064b4e84bf08a214e400b800d1fd603e403480072102025c0048e9307ca04fc17792f32e4e078c1b490d720ae4334043909f008e13b443d87a90482091485d91a511ea483c1df917f0856108c217862f035a04ec17383b88033000c86984510a72401200bd02121a2000c869800d1fd60024787803d002e0064b4e4017801a3fac007902101f2000c86990d108a214e400484bf0992020486b82ef00273fdc3f4400f801a3fac810800321a6434429c8009001e435400990cf0a163e8c00b8f0f14de012499e801990e221d48af87c9137a0f9200bc007254a4202009d021001e43542828007210213849b5400f8a0a000c8698007210214242838fa3219e016480a944f11ee06c482b800f01de4544787400f83da00347f580f921a2001c840800321a6003c3f491db0fee28140ca83030bce435c0ff88e50aae4364185831121860b7485d400f83da00347f5800907c9001e00b804d1f46001c00780631a25003e007801721aa18f4079800321a614ec0f58097001a3fac004801923de48f498991f3036206cc82b8013008a0142009c0170026433c86a80f30006434c007853b03d6025c0068feb0012114c01f8051a96a408201fc017009a3e8c00990cf00b202d41638099020e4cdc9c5803705720eac1df8241246642ea00cc019204200fc2d38045800e005c0268fa321a2011426481732909011600190d308a247ac00b8a5f21a900fe00b804d1f46004c86780590132003c86a863d01e607ac3068003001a3fac0048807043e08840d881b3066602d482b90c305ba0bac08393370432096c2f740198606005c00790d50c7a03cc0f580090032430c01f91db100e2aca01fc00d08d63faa00cc00d1fd603e4007801721aa18f407981eb00120ccc110880723b60bba009c007002e01347d1800f21aa18f400190d3001200946894007801e005c86a863d0006434c004800721a2004c867802509be3c3a009c00709ae4342003c4bf0026001c86740138006434c228800f002e435431e80f30a76141c2b4888523d6297a003c4bf002e01347d1800f21aa18f407981eb001213940038807110a004c10f4017801e07ac00190d3001a3fac0048045219e012400b8019097e139c26d8f0f21a203ac03d87c31409006602290cf001e000c869800d1fd600647d1850b118e1f3c3e691db00a6012c8684019802e011400781eb0006434c0068feb0032434401f8a0500ce476c0288a6e8033005c00190d3001e14ec0f580970b4e012c810915f00ca00649514067802e003c0f5800321a600fc44e8a0480a7005c00190d3001e14ec0f5809700d200fc91e40519d0602da00cc0eb1a25005e060800d1fd6011486780490006434c00480192042005c78785a721a229bc02e401789ce0064810800f0c1a000c0068feb002e03ec82b820101064e340d7401780324084043909f018a030402290cf001e07ac00190d3001a3fac004805121760c3c1888245219a436400b8819116e202404d80990c725bf410f40518032)) (q (ReplayFast.packedGroup 6 0x63c6b8866307920ab416e803702760434b0585bf074e08fc0448eb91212030457596f515cd05ae2dd81630e7205ac00f87530af616fcb74859882d719743318146803f05940b185bb005a15ec39c801f003a0d84a2e8d71029105a639c968682cb1bac08c81650f2e3a045fe4165857a03d40b186eb0b721d4c2dd802d023215ec39c81651b323b0c6ef862722b6543c4cc8e4728de16fc4a6878102d22f7a0b2c1650b76058c07a8029028d059607a81630b7600b40d585bf02ca05ac2c3814682d71ce43a9857b22b61cbc1af916f050a27bc2cc4169857a4cdc9f683c506be101c0aa41658b7e3744152416382321e4c39c806c82bf491c1804035806a0566375866b057605420a6cb790b3100b60a6872f06b20d6c016815902be058c04f80370b7214042de81452a79058e01685970b7e05640a6835906b61bac39786e3013a00dcb0284b7097212b42dc86dd005a057c39c85bd0aee20b48b48163085a02241d484cc82c71cbcb66415f8dd6056c371809d006e16fc1bc847b2711056e04f8ae482b300b40a686eb0e5e4284158402d829a1cbc0168e8b0561054e2dd82e482a31b7c20686e28037006c08c80ad1d1a544407c887e805b16e40a6835b06b21cbc37581190af600b45f48d1b006e16ec350893f08a61b7437185bf056e16f40a8895102a60e4c0ac822507da051a0acd6072c1a558a0a9c35b06ae0bb4b06840e82a305341ac835b02321bac0168d1b006e0d5c6d486fb0b721b3a016c14d0e5e0544ba0802c82a315ec2cc814d06b20d6c7478272829b41846b885bb0b7a052632e8146825b00dcab4812c82871a14003413f8e6e3b945e4400f9d461d4c4dd800f0e0a2a1a09ec91f078504ee0849102826f12bc00541318c063582097c47708c5048e2be8ad912f217d2090c76d0ede0f541b8803c823f034c4ea8f00818300fc060810f8b86020a083c3d500d9030601f863900f901fe01382ce807f00fc59d8603010616e43038b3c807f01fc5a08b450cba2cd400386cb007d01fe03f8b44816f460c05acde529a902a60c880b7016901fe360803e800f00fc00386c716bd001e003807f04e22cc203fc369009a1cd401f807f162e1ac41309545066e2d7441a882705a60ab435e80bb0dce536c7cf80a9266101fe29e80079692013403f8351000e2d841f0803f067a25dc58b86eb07c21d14148804108362d7437988590cc650d436f88451a022ce2003c07f085a2cdc5ae8369000e00fa03fc07f085a2cdc08f803e80ff041c3b4807f16621d3c02680c116720f3c01f8aed0d7a182c05d8b55053217fc5ac410780fe2cc43a7804d020e030459c8357007e1af405d810f023f1ac45ae410f8dce197439a94db00d2293c91f85ed16b24e8c2fc8b5a818303045b041078e6a10b43c9821080ff2cc4083842d0f263dfc1ea8aed0f2610b432e874f11da18143048b5b16ae009403f83f8820f2cc401f8b610dd601345a4810f0176356408383cd1671043e5b088ed021e097438d8b3903220322087c6eb29b613bc5ae8acd1671041e5a4804d1ab22ce49d18b5b0c0617e43028b5516b20d1457640ff87c655fa07dc639001500fe080803f162603fc07d81010b8600fc58980ff0202236458686050bf22b8c5858ef714f103ee58386030b9e2c3201fc03f0b7a040201fc0fb0202002c3cc8f091612181c58387350bf62c2c0de803f15f6013458796a916020d4c1b18835105e224c413912323fa1ba42e481cf160611941ef86590ce1040608381011611041e07d8b0f162216ec35f80d481ff2c2407f800a8203163430385fb00162c1c9f98b0a81f703ec2dc8b090202181c58340ff804a03fa080c0fb16124fcc07fc5fb161503ee00585bd161a3cfc12e80fb0c062c1a07dcb110016013407f88ab234203ea07fc75f0e82051457f40fb9f6a122c2dd88d4816f1e5c05b4085ae820212021c3d5008503e63758c5481ef13a475b40f382fa28ba046c6ff011903be3ab8e8881db027473c40eb8dd629fa074c65d1c11039639c8e9481c7198c366402f8cb61cdc377965300d2272c3e88357005d03662df800a81ab035403e80c681ab170c063cc7d018e097479f8c62818f031c61940c986ae01542c340c798fa051460b40c581ea48fc72440c39bca53da060cb171692147458240bf9b860cec66840bb817e383463180ba817f18e40058c630b7a385205dc5c31c2902de1e883f3148d01fe2eb807e816b009c201404b809601f469b40ab8de60102054c91d11320eba025c0a90d7234ca00cc6fd0ea2006402540a98016020468a40a794aa2762051c0a304ce0cec16c80a7038a0d9a053d1a110b2070c23440a384ce2094413918310ba23ec1b340a18e6e3eea043c7530e7222c44b9408580aa13ba041c00b0b76002c2de8db11b221b2c62e40258c3a1e5403885c5010e020cb3a84091f921d54012808501c1021e30e85c101a9021630e85450a961e82041d38325aa15447e488ca8103121c4e9407f9a8e2b8451740738b7a0022003c39f052a09fc003404d809a01cc594404d8b7a0132039c073009b2c840268607163d0136026800a80fb16f4005407b988e002a03ccfa50afa2b6402793f680eb591c1a540738d8a16ec58e404d96424fcc0264069ac8619e2033c3f1294901963ad814c80c71cdca54403f95fa00fa02ec7710e4a) (q (ReplayFast.packedGroup 6 0x29ea0a0c10f012e050414d811e8283025c08789170282040c422885907be464c0aac5cb11a1043e081809701d6043c48d8a430c12173c51e410f8dd6040c04b810f079a0a6c9d18a750c1624ca087c103021e024c04a93bb108a21641ef81030b8648744b8414d84ba49320a0c09701d6024c04a89172776246a09dc6051235040e04b89410c0a182409d8abe812f01cc0a0814d104e217441091fd01d601cc5268097135e040c0498095004a2b7c9dd8a3106762fe45408607152e52cc1b5414d80e6025c4d780eb2806293204bc0eb012e04e4039814182822aba04bc073020603ac5268097012228c40a08aaf004a2b7c1ef814d150202cc27d817b1f660dcc2f4414d80e6040c2dc8607152d050608180730bf604ee2dc8a96820701cc55f813b01d601cc0a089af020604e451841298252002a081c0eb00e629344ee8141135e2afc04980951fe204b492688450226097442c8a69020505060398abf027601cc049809513ba0504518924d04c226020a0c073157e0d1408140e3812a208c9e7405794123fc44dc4035815a02cc09c8199033a0af42ae8057006a038c6af410999b226ca075c0eb0b8627740a0894102aa26bc048809502b205341e58a311fe221244138fc10c122b2c54b8109197a1fd20acc6e90c162a020a6c14d227e03aa0a6c739029905560758e9d029b2a5c0a08609128105060a0898082933f04a848824828303ac25786bd15950436afc8725157903ae075810d00fa04ee2fc8aae825b4fc47f8410d80fa043208fc6050c062492086c10d12822afc08f8bf90205047e08f8acb13ba04344a08091012a28c47f88849104e3f044d781238022002a08fc10d12822afc08f80270205047e086894113ba26bc4c080930122025413082fb14065ccc9268a30821b181455f4109812202547e08acb0c16122c54041038c062a02075c07d157d03a688e96891966226a060c3d509f2257414440af896a1bac01e409b8b76318a044c6e90a4a14b4057815a810f1d7401e406b8cda00f2027c3f507ed00ae302890e8043027404f80d101a6517a00dc60316cd00462dd802d023215ec2df8011004216e42cc81df0166006c3ab802b14a6581c2db808708a60532015c01b0022046401081df016600b401596210cb60dfc32d86ef1e7e0b8c5a5859f27a20542015c011023200840ed82250b76006c3ab81df016616fc2bd85990b72007c016814d2c2a048c22e815517be48241c4401b823216e42de801f0e7201b43cf85bb0b7a006c2dd80210b72004408c81df016615dc0ed873900da10ec37593670af6166476c80e91bae16fc044801f005a0b8c36f8329005500860088597023216ec2bd8ed9024a16f400f86eb01c619dc17240118b7a16fc01685b9074a0044092809b0256060c39c811900da1bac0e685bf005a58fc00f857b0f3e008497086e317a635741a1864f02821d5c8ad80ee8043007c39c811900da1e7c00881c90b7600b4907843f05b6006e79f82e4802315ec2cc801108a611fc37d8021006616ec2dc85bf005a58fc00f873900361d5c5ef820514d6068431b80df267e047a00dc5bb002215ec2cc847f0b7a051a008c5bb009e15ec2cc85bd0b7216fc016809b003e1ce406080eb0036125c2bb801104d23044339810d01160e941bf8961052600ae61c95fd01a90046377811900220be40e5920f00d5006e015801a81d716f42dd81190e720b94377936703c20bac79f40c1809e1ce43788a4926ce15eca1f80b3004e1bc408c9249174d00ae027809b023215ec39c819d00561bc4a1f80b31492094c9b3815e805700a401540878b7a16e400f879f12bd013e2de85b9003e046439c879f00d900ae2bd85990b76125c0a6801b2a1e106200fc5bb005a046439c85b90dd60594458801f0b7e3a0401580872c7e013c77d801b01660b740749719054a0542027c0870232007c2df85b90dd63a04ab48739005a059445887530af604ac092804f025a269415d8bd2810f046400f85bf0b721bac74095690e7200b40b288b10ea615ec76c8ec9010e049409689a51d8e0562043c5bf0b721d4c043402b8232007c2df85b90dd63a04ab48739005a059445887530af600ac0608ed91d9200d401b8125010f294cab1960714a2295c043879081831bac00f8e810b7e1ce40168165116216e408c857b01d603042cc40eb82560494027815f025903060158119003e16fc2dc86eb1d0255a439c802d02ca22c43a985bb003603a45358ea1021a0d8460882bb25f100ae00f87390ea615ec5d38027287e4c8200fc739005a05944588119003e00ac55280c10dfa35c41e4803702061a840608d71003e00b42dd81630e7205944588169023200ac55286630dfa0f2401b813b021a3b241c686eb272e040c2df91410b7208fc1d3848b0a320c04a138eb9028503062df81650f4e04640158aa5003e00b439c81691162058c37587530b760e9c0a48ea12dd2030401b810901121a846eb87712a0618cc3be86dd226e140c2458e1281831ce43a981190af603ac350402b805a059439c816902c61bac3a985bb023215ec0b580c10f4e03ac2df83a70ee20524750836100561bac2dc85bb1d42591c6eb81092a0618d4319877d22962cb436f8e1305b63cfa075d15b0cd603aa060c32d003e05a439c802d02ca22c40b186eb0b721d4c2dd86fd2e32) (ReplayFast.packedGroup 6 0x26d4a6a89e48137025c02bc6b9021d00ae064809b00ae16e402580110055032604d882300aa024404a93cf1311026e04d88451fe2015c8d080c9131e038ca6a802d13c9038e4228ff10136097479f810d04ca255a064c8451046024404a8fc102aa3794086409b80ae46844118091012a026c08180c901c609741b3811315b20b5c0b240e38192040c04d809700ae208c04880951e7e265407280e31f8205964cb85fd133d03961e7808f15b206846de812b024a23f45b480368193040c04d8055012e015c4118417011e024404a81651e7e26541e780c91f82265c35385fd0af2267c3018663034236f47d889a316a623f4072964d004a23320b2d1a11046097412794d52a5605544c541038136015c0818165091609ba0b2c05723420154081825d06ce044c04d88230122025456c816502da267cb1a896a82db208c04880950bfe0b5c483416b93ea17fc4894165870609ba0adc6e909ea1e2436e410382060d4479f812d012e053635c89fa8207026c02a809700ae468420b875d06ca044c13d803c81e71cc41a7836502261bec1f488fc8137468402b809700fe026a071ca7b0bfa2a8a03fc4ef04ba0d9c1b18113069e03cc042858680af2114047805701c601fc536814d142e040c0548a8e80ff22a4891805701c6025c2fd807f02b6058c35c8aa282c70a6c42280970d7204320adc5fb108a015420b8a71137e3fc43048a11027224920acca710272047e5088ff1137d029e02a84170536029c5fa811e814f211402a8093012a26d49dd814113c101fe2fd80e3108a025c04787370cba05640138ffb016a13bc02e811f014e01fc4f041598cda26fc5388ff102b102d6013826904d6197439b808f0152017405a8a5513b228543498ee520d633ba071c1631e7e09740b280e302b505a6a01805482cb208c02a8091012a266c168833512cd058e4118055012203240b1899b1532259a0b1c0c910460154048809502b63f0454c894e82b7265c4c485fb133e21147f88609131e2fe448340e38122038c02a40c99046015404880950191015e081805681934f3c4d340578c0e141442291a11046023c5478f3f04ba05544cd89c529aa3fc44f880c9142d015604b86b90d8e25d404b86c70d8a1ab42bc894f00aa024c04a86e71e7e0974926866300d23cfc06a80f712ae4d240a88397247d015602b8097025a01543a0873d0e7e281c2bc862b0f2e01c202ac09700aa1d7a0a6cff11389047e4228ff102b5043e4fd94d513a104364e88ff114450176422813b021a3fc402e410d908a285c7f8813a80bb17ec50e40559156211402b8097025a1ae40a680550142017205ac8450126025405a89b319aa26d202ec797058e3edc1e889d11fe2288c1f982bd00b90156455814d012e1ae44549123108a023c02a89fb159e1d040b18a23057a047c08783d912b604340598ab50c0629ea087c77923f2043a0b1c093012a0eda08fc9371156468404b89d10c125354547825d1d3a265455a829b0bf22a8a087c6f32e3a15e202ac14d1152448c047810f0de601544d989e101fe26d401480a9023d01560a688ab016a468404780a909de015412e95550b0d02d64228ff1234202d44f2410f8cba025c35c814d058e22ac7db884502c626b40874163812602544d989e10d660edc4da410f915621147f88163021e18140b2410fa78e043a0b2c6b3122d058e359808282b7182448b41558122025416b414d812e1ae40a689a713163cfc45591a104ba53544c4414d812e1ae445588230122025416a82d7066e097479f897482931b1c04b413b938a17ec4e4412d828a025a08fc9bf0c16243a087c737004e0dc450880eb8c06020a02bc097028a26e44f48091012a015c4c880eb148a02dc4128de505ad015e4f4808f0206291408780b7108e015c3c28a3b010a17f451f410f812602540148a09029a3cfa081c6b9012d03ae04880950291025e08780eb023e28f408180970b9e290a04bc605012d047e3048096821f043c08f8989012e043c08f812d0c0a268a096c11f012e043c0498091025a23741098117038e200442f908f129104b62ee8102823f025c0818091012a0cec9e7882710ba181420f821302760554096811e82ab040c130811e827725c42ee88d6825b0cec0488095279e209c42e841f104a460c0e08366823f012c2ee804c812f043c081809701220254483811f1256243c096890304c20b44412918306ce046c46885dd001504b604b80eb1236043c48383351205047e08185cf0206025c499811f0ba6248435d86af126e31042bc410f8276043c0aa812d0bfe2a7a096c1550bfe040c3758799021e056c544810f02061cd49e58a1d13920474096415b8b9e040a0aac103021e025c49785fb0b7a24aa09dc10f012e18142fc892e821f05543028103021e1e4c01281550276020c1e6800b188e40da087c155021e040c3028ac30f3204ec0878a3502aa040c39a88df0c162a120aac13b021e040c04b8945122e00943c983cd1266002c623811e8277040c04b813b121e04b40ad892b023605520adc097021e04ec4a2890f025a044c7f8884723060094499811f01e624dca5b89028277043c08186050276056c2e78ac282b70094025812d004a012c08b85d711f104ee09d8141804a002a09dc10f0c122a72087c09701d6043c09d810f0c0a05020acca11010a)))) (q (q (ReplayFast.packedGroup 6 0x1e5c03092ed21be003a086cdab0bf6368a081c6b900b2043408185cd178d0436086875d028d043637e92d50207016435c869480df352c53b8bce80b318ac02c806f12721e5c4c689bb0f1e1ca43188e2880df13fc9e6889080b31ae402c87971ce200943a9878d07fa01bca8a405982823cfc39b879700b21e5c0848ad90cea2a9c08141098b2e274a081c48714c5029e0fa80a681634e54837854307c20d4443088390f76106c20e94d522f203c40f580b081ef55145549230801b0f3c6fe4009801a370400486c51ba9003607b800d1ba903de3638c6481c7046c01540cd8016339403b86b11921032639b8134805700ac98940bb80560332058c02b0485029e01591ba814703541308d1880f70c54936928a80b7106c6e14051a0d2438c1d690e8803f5c6c03b4019a4da260a00bc09b0032016c03d8051003e005c051401f803e0f3437780b11a3a02a200fc051014e009c00b8beb0c12007c6fd40a7814e01440518f3f04ba02ec0a2921929aa349a028c07301923cfc17986c70d5a014464c407b8136006421685c100f502c6050842d0d721ab45c48e5e81270284216407b803e002a02dc0190136024c0398e0b00f616ecaf0805b062501ee1e8879700f601cca9e4093813601cc705801901c61bac55880931e9a3adc00f800b0626578409080b1016609cc0c1815f09e20d2a071c5bb06262fd4af04045808a210c53440938dde1cdc04983d5259e009ca9e409386261734a9b401980e600640498e0b01c619744e98b35090e5782072c29d2231038e039803c81270064039809301931b1c0634093869a00f40a28f3f13a603dc52783a1090617dc354809281770dec00b4019813601cc00c842d01762fac3048dfb07f2031624589d28177059c21640af8e6e1e5c02c40198136006405740b58c12390a00cc0b50d8e1ab400c8c98816b01c400c8076815f026c0578c9b0d7a3982057c6b90d5a397c3a887970dfa28941c6878b09660fcc81c40a780e634c43638c36814737c43018e0481370e1473285bd0b8639747224097938e1a2416690ac812b169c882409381263c0c87640938e1a1c3c87540918d622e52038c6b11935019e1e983f10332019c0ed81dd2d5650e451940538e8a43c200dce75004a39a2003c09100a62dec0038b5100362d9c1ce80928037014c5bd86e70035014e02980770d622c42029c095000e2d440298b810f2e23fc33186fd00e21d443c5898d1e02153c439409580a62e040038b510f2e0fcc3528a9b00ed014e0298af70cda18245b785bb0285014e0298b670ee6024a03cc6e900f1024e374800716a223fc049873906e22ddc2fc8b7300f313ec2dd8079033e15f4128847b1b0e33bc54a858504ae0a0a049c00716a21ba447f8b6f001617ec3ce8b732262460427d8baf098a0b8407040538c062ddc35d860716be17345b7401b800e2d4430586030c0e2bdc5bb805316dd001e0038b73003617ec5b7401b800e2dcc2fc85b916ed001e0038b81004a2ddc00d80930afa4f9c003862b1701024e0038141170101360898044800f026c57b8093012a1dcc003803f009a025c5bd809b15ee028c58d83cd082e39346234095812a026e003803f2bd22ddc003803f068a006a04bc007007e1dcc20b87370122025c3cf86e72619025e04880072bd200fa04acaf70c162d9a049c60916dd024657b8df50c1216e45b74007800e2c42047c2b52bcd001e1ef804d06a625dc58d800716ce053c57b871b297648746ac825d00ee21645bd91a111c259f45b74007809a0f7c1a9897716361c6ca5d8d5904ba01dc5bd860705162dbc24386c9000d015e331828280ab347c5d680a5196d00ae04b8145012e015c35c86ad0af2198c0488fb701263cfc03480c5005605244c2402b80aa023c01580930122052402b88bf272a1bcc35989488127024404b8055011e00ac35685790d72015c45f89a701ea50d4a6c8ace8123025c02a808f00561ab42bc86c50d72216420b875d067657b40488acf015e02ea048c055011e024404a93cf104a052405b894e811f05244a94057805622ac04b8057011e00ac41e809700aa025404987412d125bd413c82a1130a28943568578812726cc04a8093249a097404b8f3f0299015e02b8093012a015404b873d076600ac02ec8590691015e015805513ca22fc9ca88590e1e57b2015c097028a015c12e80e301360174015809700aa105c0538995027203943af40a780aa105c6ef89ea8137211402a8093025a026c08489b4813704b40158845012e3fc4047d11f13c9015e04b80b5014e038c8d0812d011e015c4d9807f0135015e8d080a7025a023c02b80e30dd6025ca6a86b913a219740429663072d023e4e294d513e1015e08180c9025a038c8d08055082e025c047878500ad040e064812d01c64684014809a81cb038c04b874102d600444f840c9812e02d60a288452342015404980c919b23fc44d940a780ba038c02a8417014e02d407281390c0e182449240e580ba02d44228607023d02d62c680e3016a058a053c5fb0b1a468404b813b29aa05144fa405d8b1a038c02a8417012e040c05380e500ba05144f541038bf6038c4228055082e025c4ca860702b103962c680e31bbe029c02e40e381c6208c04b81690d72269a071c82300aa024404a8f3f04ba4f3c8d08097131253540a2898a8193) (q (ReplayFast.packedGroup 6 0xf4cad081a11c6e1ae46118ac7190100fe063857d022637442dc80590d7201bc45591a128fa1bec1f4803f068a044447e8b75152a18143568c1880df46744aa403f81761ae406385b900b251f48d0807902de00fc454919c807f1d7401f8cd3158e05ba01fc06f007d058e2be899526323aba063c5bf018d03de0b480f702c61ae4a8a416381ee016435c81690176058c0b7919d02da22ac8d08b7482df360c60e82a316f905b635c800b233a22ac45491a10bf2005c63b8af3158e0a6c037416b8bf2005a07bc16901ee058e2df816a826b17ec00b40f78eba00442f040bb8d7230ec365803a815f34948c48d68810b0a6c042409b93f2017e373805f026901fe357803a802f01cc00b405b8a8602ea00bc01700b603dc04d807f1896319c61b80b7118202bc08bc0c30e1e4e5204dc05b0d72026a07bc14500b5005e02d86b90136005c257805b016b0204005409b992e01fe363805a80fb1d141f18a61117a1de46fc836e80b7016caff953c80b7574c730865d166a016a038c3cf06ae10041e0902305820664070405b80761b2464d401f8de61bd400f4045808a0ed200bc05b0b8a005a02dc05b00e201cc003407180fa1b1c5c7405b802e01fc01d85cd00b6026c08b80b5002e18e41c3807102c63032038c07100b7016c00b8639016a0e1c5d2821301ed045e35c80b480b702d402d81171bb61b04633411780b62f6c6858117016a005c31c838702c74bc479f40b580fe00ec00b85d9181e01fc01d85bb016901fe03e807e81ef388461b407f836e01fc038c071054618240a28d6480e301c4189407f80e2005c31c8ba5181e0e1c3af88ab111601f404d8bff291e486c12e81630e3a163c232846d2e02303203ec5b9002d01c62e1801780b63764038860500fa01fc038860517961f1c0388605002e1b245c8407181ee395c03980711cb503de605860b00160314713407f80e605b45dc81710d8e05c402d816f1bba34c472d8217067a188c07b92bf10b2339c72191a10d7a01fc730417182de181464a416f80e6303c3638b9080fb01f4607416d828a01f4a9b416b801605a605f95f880e31b04695405b80b601cc0a280708137045c08d8bfe80e30c4c2dc953680b7016c01d85bb0135016e02d807300e239843618c9a8137016c039831280e301cc02d8d311aee303c04d8ce7193601c417d8077014a38ac0b3d34902cb1b2401d409b80e6016c4d6953680b702fc0b280590136059c00581b7176e058c37680b70c2a211c460805b2a5d059e0b280818d8a02020b2c6b91d550206040803a82c73b0470d860b17fd057e35c81490d8e31aa0acd71b0cc655020aac5bb029b1b1401d414982923a7c653810f144a053437486eb132a09242bd8ee6829b0da47598ca6829305241f0870f22490526af6959b10b5050e1b28141905e46848918859173a1de209dcbc50e1e3d1a064c6c70d5a032444d9581125a20fc387919e81934cacb7a884b0e1e230c61040018192000209ad6cb2e35035635c8e66818f171400540bf8e72002c2e087350e6e0b92058c6f1016613dc23b852a808b044c022408f8dea1d0c04740ad867659ba047c3df011e402201dc03b00fa170c01d40a3815a34841ab840127da292c0ce81828127233c058403b818e1b1c01d405b90fa03fa01dcd190076016c0a18bef0022088a02dc03b1bee050c5f780931b86334402d8113017e083c23488592342180c2fe82231c1e382c52d8d930146484205fc05b0226024c05f8cd101aa00ec6fb814317de024c6e186030bfa383c7059325004a364c5e28e1880b7024c05f8cd1007637dc0a18bef2b0e0d9c30185fd106a46847078e0b104e216401282d300b6337415683d9053d035613080c68077050c5f781351b26024c01d81390076050c5f78e0b0bf60044701403b81aa024c01d40d582862fbc09a8d9301aa024caa7879f2bd2024c0a18bef026a364c06a954f0f3e382c2fd813a81ab0f3c2168c0901a904d60a18bef026a386421683830016380c2fd8140826b050c5f780931b860f7c0a7813519a1050e3048ad11c0505060128e0a8127024c5f7814101262b4a0a0c6091c05024e0a08e0f029a024c6c9814101ab383c5fc8a5c8127035468c81410286024c0a4414d8c0637da0a4c1411c1e299c2fc86030016382c6fb974700f1050e7078a6719a2565c41a85f90c06002c4138e0b1bee15f4a82819f14f250fc15680570295050625782e4827716e47014135ac2e031a04ec09d013e4d52096c35d16d104866de88fd1435047e662833b1b19043e0058ce50b8a1b1435685c118da2d7468b899d1c01040e67285c1028d02be3628016814334942fd8d2e80c30d44072400fa9e6018437e818f001d025e4e3809715f23ea2030c0a100c25bc2050c7970e923c3405083f31cfe38a43c540a18e921e5c05083990ec502860508f0d13da38a2050c7490f2e1fcc213876280c35d04007405980c2028402c80610cba16b403097410722002a02cc75300c21cdc02c87971e7e02bc08186e70cba1a1c214846122821cccb5d88512a05040e17480590d9e01640308f3f015e0f4ca3588412066040c80682ed001616bc33f41038206016405780611e7e40cc1e981291b89040e02c80611e7e02bc819946b07a61d4c39b875d074a1a34b1e800b0b5e15ecaa540af815e01860a2810307a6) (ReplayFast.packedGroup 6 0xac011cc4f0b9a176c646899d0201001635c84af1875000e03a809b000a01d4373800307aa009c0148f3f04ba02c401880bb0fd631141568bcd004630bca448c4280471ab40128c31007e008c07f40258e7a0504a6a400380ea000c5c28b93170e02dc01888c1021e045c5cb4003800a01d43ae83a1016200c4087800301021582001c73d000630bc0128c431bca04ea012c6b9030e02a40428bb480070b1c35c818707c21ab40128c3d00be000c44d803f272a008c0178c30807f1bcc020803e804b0f841a880b7004a216c54640b1816a01d2002c0b1000a01d40618c4d170e18240188c488187030c5c2808116d9030e040810f018e05840618c92818f0d440638c2d17060f8408e8024818f0cec0618bf08163001403a8b8b01021824004400580ea001404dc14d013619ea002c075000a1ab4628805f13f20532018c5cd006100160588081000a30d2058c1b10102043c0588005192502c605b88c110b60d4404083e1018641bc9ca80252ac2107419f81610666150c0f5894701c501d635c875d1876327c627803d06a21ae463581490e820b1c1ea80f70f2a32ac1f08ca702820324331836318be097415e8074800b001409a40758dd601d417c40ab8de214a4758852480df121405882bb033e00da02ec3d3018d012619983dc800b002c0248005118a0172020c70f2de9008e3a088bf1182230c422883f10c255840744005821e002c02480050e8202ac02086b9067a008c362803b18b2067c27d84850ada0c9c0c181e900dd02ae379870f297a183451c86c718b101be5f0811f015612a202ec053117a211402e400586d20f3c4db81a11b7a0014306861f01ce23341078e96800b06843d583cf2026001416088e28093002caf4804906d201bc005812b118a3362095c10f108a2164095406f821e369c3038d9d0d7213ec6dc802717822964037412b8256181c6438cb31b3904ae6498cb31b4d009639e8142803704ac00d80251c3d04ae00b953b0bf604c2090c417007900962dc801b0242306a00dc13902a2379c2f181470ee6009400d800b002216fc67880070256563a0a3cd3d02a2379c73a81471b6e25b40a78156828f57a40a3415799e205446f38d3d07be0d4c4bb8ca882a305441e9879d018e04e20a8ce6902a6573209cd5db027239a20a3ce692bb62fe4a9d41399c6a181c098c5b91c9d04ae19d8e69002e21743db812b04362dec00586030c7e175471a8715162a051a095c85f112a39a400586030afa38d42dd803b2e6e1592090c6091c9d04461ea9410809b484490a825d009904360128016817f02fc34f410b817e1182083c0bf0b0103de05f810681e702fc085406d817e01b2078c0bf031503be05f842081ab02fc1b840c7817e4bb2062c0bf167d030605f89da817702fc96740af817e582a050c0bf22b5024e05f8648810f02fc32a407d817e1dc203cc0bf0e6500fe3598c30806316e401f803100de0974418403f818a00fa018c5bf017e00fc03c806f0eba00ec0088031095e15dc043807d04960934a1383a5149e5a4461c849d164e4dca043c0bf00f200fc01884af0aee0164373865d2e8201bc3ae803b0d420e9409581252036250c2d3859b0b3e25842d2824d06c204844d280ef2282371a018c011007e01e4037875d0b72274c2bb83a70dce197401d847f092201f4018824b049a509c527969102a22f5461c855122c501f6248826c80f30e0c01f406f9e7e00fe35c802b805600fc043402b807e00ac037815f177a16e43028d7880df0044015c03f00f200ac0af83a28057043c01580091bd201f44b188bb224a1834037407d8c0e37245fc813480df1bcc2fd80171472181c6e4402b8362055c087806f139e33ec69f83e1223e3ff445d9125115622cc30681eb0a86211443095ed01e20c2c015860f002e4f4c9e88bab1a0901be043810f0dd60f5403e896300de22ac45488b323422114891886118e2106c12e832d05f20ab49958d4b012636e203ec10f00de22a4459912300fa35a40498e5080fb04e409a4079821e00fc03c8d3f007e01e467d803f00f2043c03788b310c201f405095ed067632d2050c03f00f2343a03ec03f00f2343c01f815f00f2043c03788b310c222a489195ed272a507c837832d0de6083c30683c90182028203cc10f00de22a441988ab234201e403e873d017602bc6b48be3001102ee03788b31152448c5998093169d02be087806f115646840ae93c91a96181c0578a9080fb043c06a403f8176031c01f86b900b201f406acd8316fa2674728407d817e1ae402c806f1156468403c83d300fa2dac3038b6500161e74976407d8d72016403788ab234201e403e80170bf635a49158113001602fc35c8d6907a6016403788ab108a1e7411981db031a22f408690650dd22f9a03ec6b900b201bc45591a100f206c44548833224621142f1800b0c7208cc06a8d6906a248ac03e8113264a368a06ac73d00b21ae403788ab234205749e486071a9602be5fc8d6080f32ea4057918906e900fe2dc86b9007e54d435c803f002e016403788ab00f217e44228e6b010629f445e40798d7202ec01f801700b201bc45591a10bf22adc66580f31ae21ab406a403f8d7202ec02c85b900de22ac8d0803f242a48ac6bc8d4b18ea1ae46bc8345026100fe02c86b9018e16e403788a901ee044c56c803f02c6))) (q (ReplayFast.packedGroup 6 0x5c03b87430dea002c06a80092aa60a441ec811f00330d5c1e0945700c9005e0348165002a05f49a48174802b05b400b400d806253340148061079e04b4010807d001a005400c81db0b623e9c046829700460f0c0778129011a00cc393815b0b2e17845e096f080671644046807701ba013c03c8033024a1974447868309623b32027c183006e03c422b815a8047023401880210e621cac39788fd0046056c650805708fa11ec6ba868a80330f3c03e801501ba5334217822f07863ad4398872b0e5e008c94986dc802b0374a668029079e13d42a6854f1f4e10bc11783c31d6a540a006c031005201841e7802100be07742d8800d14320f3c09680150172028c1af8088801b0f3c01480310042018402f85b103b6077400b804f03360fc4b2680b9019600341af884f025e04cc9e18018809f00c403083cf0042017c0ed85b103ba00a4018802100c2038405c80a3123e1cbc1af88fd109e04bc1148132802f00c400b809f019e034406989b7009e03543e94017879e01f402c8087025a00d400b873102ae0f0c1e380370646300a00bc645002d021e0bc817080b30f3c03e803100c201640c7804f0326155c6444061879e0b041e383c50e5e5ce202cc035079e04b403081db0b6223f401b83c700b2055c0c986db0b4202ba030c79f00bf0894070403582d606240c94031806200d2021c029007900c602183cf01763a04043805f2e321d44331862d0dfa00c4351802308b603b4972897e8063021c018801b055a021c07982670bf2053403080e281e700a404380998bf2043a043c3cf2caa05b40208193025a3b640c4894c80bf01dc2dd807e80870f3c05d8db3127a00d41619549033a1d541ab810702da15eca1f81a4806b0f3c05d800a805300d401480f52de100d60918169010e06640ce803500be03dc02183ff01320d2c1be40438dd626dcaf792d7008500d609185b9157a048c043835702da05a401a88c1141a1bcc2fd80c700124e5408f4035a306048c008834f010e05a4a5886eb136e00d420c4087824616e40918169136e0f3c07986f101662b7404381df04624fd42968b5311fa4fb2079c1630bfa03ca0b1c16302e304f400b4163824605a41dd404380861ef2079c5fb0295013e0b68194804703740698554803b007401185dd02b9008e2dc801d0b86058a00ec113009e05a43ce823307a6076c07996590cae17042e185c52e6205c408280d50a4202e400e802282e30f4c119879d074a069a027c1132cb205c42e189c107a608cc3ce81a70b8a0e94310804e82e3170c0b482330f3a0f4c22283470226076c102928706360aa42e289c30b4608141d285a102e20e541ad8196835304c408b826100d1008e0cb8022834f112403e82f1002506962fc85fd0281068e05486f30dea01dc0d0c1910071067e0c881948217042c4bf403b899600ea0cdc5e30c6d065e2f1840e802f17c400b41958be6005a0c9c5f5002d064627d8016831f13fc00b418b8336005a0c4c501002d05e630d801682e3186400b416d8342005a0b5c589002d055e2c58016827b160c00b40a3879604f204cc0990145019e1128066825f15fc8c540f3840635ca037c35b01e5015e334812e8023057402b81450c0e004202bc15d02d6055c0b6801b0d4a01dc02b806f031105ae0b5804b0b72005c2fd813082db05b40a2817102ef181c09841718b72012c0b68603028905b6013815c807f1ba409c804b02ae057400585f91d02005c054803f02d90046008813082bf098408e415d82be05720b6c26302f105760b6815d27e605c20afc5b902bb05dc0af815d0716002a0bbc01b001605dc2dd86c30075062635d803a830f0d4c1a880b6830b0514133814682ff035c30380c6809b4684422804c8007000cb92417d8006578a00dc0030035007e001801e819b000c066405580060152048c0030121001e001800680ef000c03b417b80060f9a0bcc003057d05de0018dd282eb000c60941738006158a0b8c003062505be001841482db000c3d84163800606ea0b0c00312b1057e001953682bb000ca8e41578006277a0aac003158105460018d8e829b000c6f1414b8006388a0a4c0031ac5051e0018cd6828b000c68f41438006372a0a0c0031c6104fe0018c148277000c68841398006341a09ac00319f904c60018d288257000c6aa411f800635b208ec0031945045e0018ce0821f000c67641018006333a07fc00319e9039e00189b081c7000c6be40db800637b206bc0031c7503260018dbe818f000c72a40c38006366a05fc003198d02de0018d4c816b000c6d240b1800628b2054c0031a8502760018cbe8137000c630408580063212041c003196d02060018c2a80eb000c62940698006324202fc3bf28350166b018016808315f400b403f8afa301c0cf943f0e96052a018c5f9009500be331809d01b60b0476a402b8cc6027406d82b71da9000e3638002804b1d6437397410cc63cfc4e98069027e3b9414680be80474e3400b4003800618e40aa800a800b1fb400b4003828a1ae400180590056008c002804b193e31340418ca507c602dc42388c12dfe035c6104023804a008c0a686650061008e35c875d004500ae00186b90eba00bc012803f004700ac0118c3a807f0f2c78a803181022fea012c6b9004900be00186b9000a009605a8c9e800b1ae43ae8005095e) (q (ReplayFast.packedGroup 6 0x64001800b0006000407b879f00220f5400380090c0e023c03b83df0022003c42c800c801f1bac1ea8845122a4cac11382ad07da5c72006c3df243a01a2003c009000a0064001800102960514061814707be0f5407b879f000e083c48a8859243a0212003c3df097a06040c6811302362ba40034005800a00260048003006100160018005001e002c1ef96170039002e05a86070185001601d8003801a000c00a86e90016004c0988025000a006a009c01700161ba400a8003001a007c90891a110b2004c002c5fb0009007e00b865d0dd2097433c4017801600f2009c00b002a000c063800918fe045a005c0030dd2008400a800d001600441ea8027016603dc00d879f0026097490886a5105e01dc8fe8663011a00ac4718add0222049c0c693b7055a189c3718aa10182493c40a40138166009c1ea86e9008a03e400485fb032207a42b5856d0316004a00ac015002e01dc352801b0cba2cd403f4017801a026c0b3803c802b009c00d800d0d7a026a006c6e90019002e00780150362061c01c80170052031c004811f001618e401783d5004600d4196833f006e0ab400f4037ac3252244238845008e20fc42c89d716e2589200fc6eb25f2007c5a64035adea0a4471e82ad1d4e01da017c1170352117a014c015030e00e400b8161007e0104014809d12ee01d2014c18702c2010401480370e8a181c0a3802f047602b400d82ad0dce007a014c18702c2010401480ff0476550c2fd82ad0036064499840298e8a17ec0149625009200d403b40498bf6348c37a88bf1182014c8d0883f231242ac4eb40418256036c3a2860702861ba42fd8035032201dc37a86a500a6006c0c6865d1942067a01fc01702c200e400a8187007e04ac06d80310e8a013445f8d2300ee17ec01a403f802e058401c8015007e181c0a78148807f0f542ef800b0c0e035c011811302360454003823115d224540c6883d10b222fc909805313ae0124837833f0df2029a011c745058e485441791a1224620cc8fe8859201203a200bc001007200540118009023e0f6c2ef81170676550c00b801a8073005405a80390047008c005403982a202dc058818702c203242fd86010c0e030c01c80bf007e0cb4199833f174e09743da95bd2556463c0f3805a807f0a4471e80770de6068201cc9770135005600a8139001a1ba401d40358dd2064433180390dc61bcc1568aac8053216442b884522460ec4530818d0c1a067a00ec0690c0e021200ac13b026204d42fd800b0c0e04340a280110152068c04187450159004e0c8819f006a024c05540058cba06440029331064a328412b803e8007002c01180cc800300b407d8001005a002a000c795000204640364001802a00a400e80010026006a000c015005200743cb86e7008200b40878141027e0294001800080830f4c03e401d809e007490a882f008201dcb7884af23fa3e54086804f1dbe0242020c01d021a0eac3a886fd0d2222b43318f5107b2239c156810b0dc900a60258103003a12bc02a802d0001005602783ab002a012c09d802900ae006a00ac051029a00f4087833b00b206943fa86e70cba043c02783ab002a05ac0c487530189005619d815f02aa013cb00800b01c61244020801480b31b9c32e81550282013c1d5825d0d0e58042fe800b01c601040c4836d0029015e373865d021a1e5479f89d30d0e0d5407e80df0c4a1c0c3bb865680a3043402885fd0285014601e80570cba0d3419d810d009e0d4c1d585fd0bf605ec042814b2c020394b0b94bf02920ab41ec875508120144037819680af04342fe814680031d4c32e86e7017a0002027c00f0186015c07540438f3a002a01fc13d00c5003e007815c807705dc0a240378c0e035a018c607028500b62de81530b7e16f401683a50b7a001c2dd81090b7245d40b9857700620c1c79e803b012900c62dd808a805b16f401882b10eb600b42bd8be9014209b2018c2b10af612449ed815c805319b4090402580d60eac374815d01aa00fa011c5fb0219003e00786e70019005e6f29094802b1d544808078801b003400b85fb002900360078383001e00a401280d50062003400a865d033a00842bd836d0cfa008a012c24700623932007c00f0085004e35e811c801f009406c8105074a5bc4012800f020a004c006802103322b140ac40138052198c1e7876700ce004c73f8441250e01ec75640138eae04141e783ef002610ac01b8a7300be12eca3d40378052198c00c83cf039246a4096828f230e57dc3688096802700a40094025805200940218233020a17141d28012805f050c0a2818508be0522012c0d50085008e01b82c31aba1b8c2a8897e803300a4027803d005201640a383cf0046302407380830032009404680710052013c08083cf00b2051c0b783d9083621648d0809d005e46240898a50805f00bc2094025805201640a383cf0046013c01e8c0901fe0d340b78101004a02741d083e121d100960148059028e013c01e8025003300a402c8147079e008c027803d181203fc080816f010201dca5d829107b2006404e40598052013c01e86e70bfa005202bc5fd0219013e014802301aa1ba40a385b90067181c08b4023801600a40738033002a1ba4011403380520262011c3cf02da010476c83cf02da00d40968bb324f9005e0348031018e00a408b83cf066e) (ReplayFast.packedGroup 1 0x73005a0574000800300860172001c001026e006c35e801c80030574001800102fe00140038033000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36763 : (runProg 6 (evenMask 217) (s36763,get4 s36763 0) p36763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h72 h84 h90 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36763 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7142,(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z4362,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1591,Z5014,Z1591,Z1591⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5667,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨Z166,Z3689,(R Z7413 u28 28),Z166⟩,⟨Z935,Z4547,Z935,Z935⟩,⟨Z1749,(R Z5141 u84 84),Z1749,Z1749⟩,⟨Z2613,Z6030,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z418 65),Z4046,(R Z7745 u28 28),(R u65 Z418 65)⟩,⟨Z1128,(R Z4754 u84 84),Z1128,Z1128⟩,⟨(R u117 Z1914 117),(R Z5332 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2864 117),(R Z6796 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4183 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1379,Z4903,Z1379,Z1379⟩,⟨(R u121 Z2119 121),Z5497,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3247,Z6921,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3527,(R Z7217 u28 28),(R u65 Z23 65)⟩,⟨Z783,Z4396,Z783,Z783⟩,⟨Z1633,Z5056,Z1633,Z1633⟩,⟨(R u107 Z2432 107),Z5712,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z247,Z3824,Z7492,Z247⟩,⟨(R u52 Z977 52),Z4624,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1787 u43 43),(R Z5173 u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2664 u116 116),Z6718,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z462,Z4075,Z462,Z462⟩,⟨(R u71 Z1167 71),(R Z4789 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1966,(R Z5374 u90 90),Z1966,Z1966⟩,⟨(R u121 Z2951 121),(R Z6819 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z635,Z4224,Z635,Z635⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4941 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5544,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3317,Z6959,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,Z7295,(R u1 Z39 1)⟩,⟨Z811,Z4440,Z811,Z811⟩,⟨Z1654,(R (R Z5087 u84 84) u90 90),Z1654,Z1654⟩,⟨(R (R Z2479 u44 44) u64 64),Z5763,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3883,Z7575,(R u7 Z305 7)⟩,⟨(R u117 Z1064 117),Z4668,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1819,Z5225,Z1819,Z1819⟩,⟨(R u52 Z2681 52),Z6742,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z518 u43 43),Z4115,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1203,Z4820,Z1203,Z1203⟩,⟨(R u7 Z1996 7),(R Z5410 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R Z6847 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4272 u90 90),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1495 u125 125),Z4965,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5588,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3352,Z7046,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7332,Z88⟩,⟨Z875,Z4495,Z875,Z875⟩,⟨(R u65 Z1704 65),(R Z5113 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z5826,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z3988 u90 90),Z7618,(R (R u71 Z333 71) u72 72)⟩,⟨Z1107,Z4732,Z1107,Z1107⟩,⟨(R u108 Z1855 108),Z5275,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6766,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4144 u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1282 u90 90),Z4848,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u56 Z2042 56),Z5458,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u108 Z3116 108),Z6887,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4311 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1560,Z4986,Z1560,Z1560⟩,⟨(R u108 Z2294 108),Z5633,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3390,Z7079,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,Z7155,(R u1 Z11 1)⟩,⟨(R u71 Z749 71),Z4371,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1598,Z5020,Z1598,Z1598⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5682,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨(R Z191 u84 84),Z3696,Z7437,(R Z191 u84 84)⟩,⟨Z942,Z4559,Z942,Z942⟩,⟨Z1754,(R Z5149 u84 84),Z1754,Z1754⟩,⟨Z2632,Z6158,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z427 65),Z4056,(R Z7753 u28 28),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),(R Z4758 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,(R Z5342 u90 90),Z1928,Z1928⟩,⟨Z2869,Z6801,Z2869,Z2869⟩⟩,⟨⟨(R u108 Z592 108),(R Z4191 u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1386,(R Z4907 u84 84),Z1386,Z1386⟩,⟨(R u121 Z2126 121),Z5511,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3258 u125 125),Z6926,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,Z7224,(R u65 Z27 65)⟩,⟨Z790,Z4403,Z790,Z790⟩,⟨Z1639,(R Z5067 u84 84),Z1639,Z1639⟩,⟨(R u107 Z2438 107),Z5726,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z269,Z3858,(R Z7502 u28 28),Z269⟩,⟨(R u52 Z986 52),Z4631,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1791 u43 43),(R Z5181 u84 84),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2669 52),Z6722,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z479,Z4082,Z479,Z479⟩,⟨(R u71 Z1174 71),(R Z4797 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1974 u110 110),(R Z5380 u90 90),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2956 121),Z6826,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z646,Z4232,Z646,Z646⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z4946 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5559,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3321,(R Z6982 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z7300,(R u1 Z44 1)⟩,⟨(R u65 Z840 65),Z4451,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,(R Z5092 u84 84),Z1658,Z1658⟩,⟨Z2488,Z5769,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z315 7),Z3931,Z7582,(R u7 Z315 7)⟩,⟨Z1077,Z4676,Z1077,Z1077⟩,⟨Z1825,Z5237,Z1825,Z1825⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6749,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨Z525,(R Z4123 u84 84),Z525,Z525⟩,⟨(R (R Z1232 u72 72) u120 120),Z4826,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u71 Z2012 71),Z5424,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3045 121),Z6856,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z679,(R Z4283 u90 90),Z679,Z679⟩,⟨(R Z1499 u125 125),Z4969,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5602,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3359,Z7056,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3641,(R Z7343 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z4510,Z897,Z897⟩,⟨Z1714,(R Z5120 u84 84),Z1714,Z1714⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5841,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4000,(R Z7688 u28 28),(R u7 Z338 7)⟩,⟨Z1113,Z4737,Z1113,Z1113⟩,⟨(R Z1867 u116 116),Z5292,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6773,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4152 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1341,Z4860,Z1341,Z1341⟩,⟨Z2052,Z5467,Z2052,Z2052⟩,⟨(R u126 Z3203 126),(R Z6891 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4319,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1578,Z4992,Z1578,Z1578⟩,⟨Z2332,Z5642,Z2332,Z2332⟩,⟨Z3424,Z7096,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,Z7179,(R u1 Z15 1)⟩,⟨Z764,Z4379,Z764,Z764⟩,⟨Z1603,Z5036,Z1603,Z1603⟩,⟨Z2411,Z5692,Z2411,Z2411⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,Z7454,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z966 u84 84),Z4570,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1758,(R Z5155 u84 84),Z1758,Z1758⟩,⟨Z2656,Z6370,Z2656,Z2656⟩⟩,⟨⟨Z436,(R Z4060 u90 90),Z7798,Z436⟩,⟨(R u7 Z1145 7),(R Z4766 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,(R Z5350 u90 90),Z1937,Z1937⟩,⟨(R u56 Z2888 56),Z6809,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z609,Z4203,Z609,Z609⟩,⟨Z1391,(R Z4913 u84 84),Z1391,Z1391⟩,⟨(R u108 Z2164 108),Z5525,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3263 u125 125),Z6935,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z7258,(R u65 Z31 65)⟩,⟨Z797,Z4415,Z797,Z797⟩,⟨Z1643,(R (R Z5074 u84 84) u90 90),Z1643,Z1643⟩,⟨Z2443,Z5736,Z2443,Z2443⟩⟩,⟨⟨Z292,Z3863,Z7515,Z292⟩,⟨Z1044,Z4644,Z1044,Z1044⟩,⟨(R u107 Z1796 107),(R Z5198 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6733,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R Z489 u90 90),Z4092,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u56 Z1189 56),Z4801,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u7 Z1981 7),(R Z5395 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6833,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,Z4248,Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),Z4952,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2233 107),Z5570,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3326,Z7002,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3610,(R Z7310 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4470,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z5097 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2498 108),Z5778,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z325 71),Z3975,(R Z7590 u28 28),(R u71 Z325 71)⟩,⟨(R Z1097 u30 30),Z4692,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u52 Z1834 52),Z5256,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u117 Z2749 117),Z6753,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4128 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u57 Z1239 57),Z4836,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2019 71),Z5436,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3055 121),Z6864,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z689,(R Z4291 u90 90),Z689,Z689⟩,⟨(R u126 Z1541 126),Z4974,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2281 108),Z5611,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3376,Z7068,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3647,Z7377,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z913 u84 84),Z4523,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1734,(R Z5126 u84 84),Z1734,Z1734⟩,⟨(R (R Z2585 u54 54) u58 58),Z5852,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z4010,Z7713,(R u7 Z342 7)⟩,⟨Z1118,Z4743,Z1118,Z1118⟩,⟨(R Z1897 u53 53),Z5301,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z2818 126),(R Z6783 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z580,(R Z4163 u84 84),Z580,Z580⟩,⟨Z1368,Z4867,Z1368,Z1368⟩,⟨(R (R Z2079 u72 72) u120 120),Z5481,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6895,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4331,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1582,Z5001,Z1582,Z1582⟩,⟨(R (R Z2344 u110 110) u125 125),Z5655,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3430,Z7104,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z7195,(R u65 Z19 65)⟩,⟨Z775,Z4384,Z775,Z775⟩,⟨Z1614,Z5042,Z1614,Z1614⟩,⟨(R u107 Z2428 107),Z5707,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,Z7469,(R u71 (R u65 Z221 65) 71)⟩,⟨Z971,Z4584,Z971,Z971⟩,⟨Z1762,(R Z5167 u84 84),Z1762,Z1762⟩,⟨(R Z2660 u116 116),Z6714,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z453,Z4068,Z453,Z453⟩,⟨(R u71 Z1158 71),Z4778,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,(R Z5361 u90 90),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6813,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z628,Z4214,Z628,Z628⟩,⟨Z1427,Z4927,Z1427,Z1427⟩,⟨(R Z2187 u110 110),Z5536,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3302 126),Z6947,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z35,Z3570,Z7273,Z35⟩,⟨(R Z806 u72 72),Z4422,(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1650,(R (R Z5081 u84 84) u90 90),Z1650,Z1650⟩,⟨Z2454,Z5745,Z2454,Z2454⟩⟩,⟨⟨(R Z296 u72 72),Z3875,Z7552,(R Z296 u72 72)⟩,⟨Z1054,Z4654,Z1054,Z1054⟩,⟨(R u107 Z1805 107),(R Z5207 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6738 u28 28),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨Z493,Z4100,Z493,Z493⟩,⟨Z1196,Z4814,Z1196,Z1196⟩,⟨(R u7 Z1990 7),(R Z5402 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z657,(R Z4263 u90 90),Z657,Z657⟩,⟨Z1476,Z4958,Z1476,Z1476⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5576,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3337,Z7038,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,Z7323,(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4484,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5104 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z5818,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z329 71),(R Z3980 u84 84),(R Z7596 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4707,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1848,Z5269,Z1848,Z1848⟩,⟨(R u117 Z2761 117),Z6758,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z547,(R Z4136 u84 84),Z547,Z547⟩,⟨(R u121 Z1276 121),Z4841,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z5452,Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z6871,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4296 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1553,Z4981,Z1553,Z1553⟩,⟨(R u108 Z2285 108),Z5625,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3384,(R Z7072 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z162,Z3663,Z7400,Z162⟩,⟨Z917,Z4530,Z917,Z917⟩,⟨Z1741,(R Z5132 u84 84),Z1741,Z1741⟩,⟨(R Z2608 u116 116),Z5958,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4023,(R Z7736 u28 28),(R u1 Z389 1)⟩,⟨Z1124,Z4750,Z1124,Z1124⟩,⟨(R u117 Z1903 117),(R Z5320 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2833 56),Z6790,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z584,(R Z4170 u84 84),Z584,Z584⟩,⟨Z1373,Z4888,Z1373,Z1373⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),Z6905,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4344,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1586,Z5006,Z1586,Z1586⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5662,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3445,(R Z7132 u28 28),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,Z7145,(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z4363,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1592,Z5015,Z1592,Z1592⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5670,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3690,Z7416,(R (R Z188 u72 72) u84 84)⟩,⟨Z938,Z4548,Z938,Z938⟩,⟨Z1750,(R Z5142 u84 84),Z1750,Z1750⟩,⟨(R u52 Z2619 52),Z6074,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4051 u84 84),(R Z7747 u28 28),(R u65 Z421 65)⟩,⟨Z1129,(R Z4755 u84 84),Z1129,Z1129⟩,⟨Z1919,(R Z5333 u90 90),Z1919,Z1919⟩,⟨(R u117 Z2865 117),Z6797,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z589,(R Z4184 u84 84),Z589,Z589⟩,⟨Z1381,(R Z4904 u84 84),Z1381,Z1381⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5498,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3254,(R Z6922 u28 28),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3528,Z7218,(R u65 Z24 65)⟩,⟨Z785,Z4399,Z785,Z785⟩,⟨Z1635,(R Z5059 u84 84),Z1635,Z1635⟩,⟨(R u107 Z2433 107),Z5715,(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨Z263,Z3829,Z7494,Z263⟩,⟨(R u52 Z980 52),Z4627,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1788,(R Z5176 u84 84),Z1788,Z1788⟩,⟨Z2665,Z6719,Z2665,Z2665⟩⟩,⟨⟨Z467,Z4076,Z467,Z467⟩,⟨(R u71 Z1169 71),(R Z4791 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1969,(R Z5375 u90 90),Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z6820,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z638,Z4227,Z638,Z638⟩,⟨(R Z1443 u90 90),(R Z4942 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5545,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3318,(R Z6961 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7296,(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z4443,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1655,(R Z5088 u84 84),Z1655,Z1655⟩,⟨(R u108 Z2485 108),Z5766,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 Z306 7),Z3886,(R Z7578 u28 28),(R u7 Z306 7)⟩,⟨(R u117 Z1067 117),Z4671,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u52 Z1821 52),Z5228,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2682 52),Z6743,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R Z519 u43 43),Z4116,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1210,Z4821,Z1210,Z1210⟩,⟨(R u7 Z1997 7),(R Z5417 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z6849,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4274 u90 90),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1496 u125 125),Z4966,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5596,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3353,Z7053,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3620,(R Z7333 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,Z4496,Z877,Z877⟩,⟨Z1706,(R Z5114 u84 84),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5830,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3990,(R Z7633 u28 28),(R u7 Z335 7)⟩,⟨Z1108,(R Z4733 u84 84),Z1108,Z1108⟩,⟨Z1857,Z5276,Z1857,Z1857⟩,⟨(R (R u117 Z2770 117) u125 125),Z6767,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z573,(R Z4148 u84 84),Z573,Z573⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4852,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2044 56),Z5462,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3119 u116 116),Z6888,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z705,(R Z4312 u90 90),Z705,Z705⟩,⟨Z1566,Z4989,Z1566,Z1566⟩,⟨Z2295,Z5636,Z2295,Z2295⟩,⟨Z3413,Z7082,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,Z7158,(R u1 Z12 1)⟩,⟨(R u71 Z751 71),Z4372,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1600,Z5029,Z1600,Z1600⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5685,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3708,(R Z7444 u28 28),(R (R Z192 u72 72) u84 84)⟩,⟨Z943,Z4560,Z943,Z943⟩,⟨Z1755,(R Z5150 u84 84),Z1755,Z1755⟩,⟨Z2651,Z6166,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z428 65),(R Z4057 u90 90),(R Z7760 u28 28),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),(R Z4760 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,(R Z5344 u90 90),Z1931,Z1931⟩,⟨(R Z2876 u120 120),Z6806,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z593,Z4195,Z593,Z593⟩,⟨Z1388,(R Z4908 u84 84),Z1388,Z1388⟩,⟨(R u121 Z2128 121),Z5514,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3259 u125 125),Z6932,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R Z7238 u28 28),(R u65 Z28 65)⟩,⟨Z791,Z4404,Z791,Z791⟩,⟨Z1640,(R Z5071 u84 84),Z1640,Z1640⟩,⟨(R u107 Z2439 107),Z5730,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨Z270,Z3859,Z7503,Z270⟩,⟨(R u52 Z989 52),Z4632,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1792,(R Z5182 u84 84),Z1792,Z1792⟩,⟨(R u52 Z2670 52),Z6724,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z484,Z4083,Z484,Z484⟩,⟨(R u71 Z1175 71),(R Z4798 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1975 u110 110),(R Z5381 u90 90),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2957 121),(R Z6829 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z647,Z4235,Z647,Z647⟩,⟨Z1447,(R Z4947 u90 90),Z1447,Z1447⟩,⟨(R u107 Z2226 107),Z5560,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3322,Z6985,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7307,(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z4452,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z5094 u84 84),Z1659,Z1659⟩,⟨Z2489,Z5772,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z316 7),Z3947,Z7583,(R u7 Z316 7)⟩,⟨Z1079,Z4687,Z1079,Z1079⟩,⟨(R u52 Z1828 52),Z5240,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2686 52),Z6750,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4124 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),Z4828,(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2013 71),Z5425,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z6858,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z680,(R Z4284 u90 90),Z680,Z680⟩,⟨(R u126 Z1530 126),Z4971,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5606,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3372,(R Z7058 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3642,Z7365,(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4514,Z909,Z909⟩,⟨Z1723,(R Z5121 u84 84),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5842,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4002,(R Z7692 u28 28),(R u7 Z339 7)⟩,⟨Z1114,Z4738,Z1114,Z1114⟩,⟨Z1893,Z5293,Z1893,Z1893⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6779,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z577,(R Z4159 u84 84),Z577,Z577⟩,⟨Z1358,Z4862,Z1358,Z1358⟩,⟨Z2058,Z5468,Z2058,Z2058⟩,⟨(R u126 Z3204 126),Z6892,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4322,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,Z4994,Z1579,Z1579⟩,⟨Z2336,Z5645,Z2336,Z2336⟩,⟨Z3425,(R Z7097 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,Z7181,(R u1 Z16 1)⟩,⟨Z770,Z4380,Z770,Z770⟩,⟨Z1604,Z5037,Z1604,Z1604⟩,⟨(R Z2423 u43 43),Z5693,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,Z7461,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z967 u84 84),Z4571,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1759,(R Z5156 u84 84),Z1759,Z1759⟩,⟨Z2657,(R Z6410 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z440,Z4063,Z7800,Z440⟩,⟨(R u7 Z1146 7),(R Z4767 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,(R Z5353 u90 90),Z1951,Z1951⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6810,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨Z620,Z4206,Z620,Z620⟩,⟨Z1392,(R Z4914 u84 84),Z1392,Z1392⟩,⟨(R u108 Z2166 108),Z5530,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3291 126),(R Z6936 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7262,(R u65 Z32 65)⟩,⟨Z800,Z4416,Z800,Z800⟩,⟨Z1644,(R (R Z5076 u84 84) u90 90),Z1644,Z1644⟩,⟨(R u107 Z2444 107),Z5737,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z293,Z3864,Z7516,Z293⟩,⟨(R Z1046 u53 53),Z4648,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1797,(R Z5201 u90 90),Z1797,Z1797⟩,⟨(R u52 Z2674 52),Z6734,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R Z490 u90 90),Z4095,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u56 Z1191 56),Z4807,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1984 7),(R Z5397 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6834,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z653,(R Z4255 u90 90),Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),Z4953,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2234 107),Z5571,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3328,Z7003,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3611,Z7313,(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4474,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z5100 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2499 108),Z5781,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u71 Z326 71),Z3976,(R Z7591 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4702,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u52 Z1837 52),Z5258,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u117 Z2755 117),(R Z6754 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4131 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u57 Z1242 57),Z4837,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2021 71),Z5437,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6866,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z690,(R Z4292 u90 90),Z690,Z690⟩,⟨(R u126 Z1542 126),Z4977,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2282 108),Z5612,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3378,Z7069,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z7378,Z141⟩,⟨(R (R Z914 u84 84) u90 90),Z4524,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1735,(R Z5127 u84 84),Z1735,Z1735⟩,⟨Z2596,Z5855,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z343 7),Z4012,Z7718,(R u7 Z343 7)⟩,⟨Z1119,Z4745,Z1119,Z1119⟩,⟨Z1899,Z5305,Z1899,Z1899⟩,⟨Z2825,Z6785,Z2825,Z2825⟩⟩,⟨⟨(R u108 Z581 108),(R Z4164 u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1369,Z4881,Z1369,Z1369⟩,⟨(R (R Z2080 u72 72) u120 120),Z5482,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3211,Z6896,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),Z4332,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1583,Z5002,Z1583,Z1583⟩,⟨(R (R Z2345 u110 110) u125 125),Z5656,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3437,Z7121,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7203,(R u65 Z20 65)⟩,⟨Z777,Z4390,Z777,Z777⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5045,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z5709,Z2429,Z2429⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3780,Z7489,(R u71 (R u65 Z231 65) 71)⟩,⟨Z973,Z4586,Z973,Z973⟩,⟨Z1763,(R Z5170 u84 84),Z1763,Z1763⟩,⟨(R Z2661 u116 116),Z6715,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z456,Z4071,Z456,Z456⟩,⟨(R u71 Z1161 71),Z4782,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1960,(R Z5363 u90 90),Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6815,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z629,Z4215,Z629,Z629⟩,⟨Z1430,Z4930,Z1430,Z1430⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5540,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3303 126),Z6948,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z7275,(R u1 Z36 1)⟩,⟨(R Z808 u72 72),Z4427,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1651,(R (R Z5082 u84 84) u90 90),Z1651,Z1651⟩,⟨(R u46 Z2458 46),Z5752,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R Z297 u72 72),Z3880,(R Z7568 u28 28),(R Z297 u72 72)⟩,⟨(R u117 Z1056 117),Z4655,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u107 Z1808 107),Z5212,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6739,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨Z514,Z4103,Z514,Z514⟩,⟨(R u56 Z1197 56),Z4815,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1992 7),(R Z5403 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R Z6842 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u46 Z659 46),(R Z4264 u90 90),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1478,Z4959,Z1478,Z1478⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5579,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3339,Z7040,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,Z7325,(R u65 Z69 65)⟩,⟨Z859,Z4486,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5105 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z5821,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3982,Z7602,(R u71 Z330 71)⟩,⟨Z1103,Z4708,Z1103,Z1103⟩,⟨(R u108 Z1849 108),Z5270,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u117 Z2764 117),Z6759,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z548,(R Z4138 u84 84),Z548,Z548⟩,⟨(R u121 Z1277 121),Z4842,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2035,Z5454,Z2035,Z2035⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6884,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4306 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1554,Z4983,Z1554,Z1554⟩,⟨(R u108 Z2286 108),Z5626,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3385,Z7073,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z163,Z3665,Z7404,Z163⟩,⟨Z922,Z4531,Z922,Z922⟩,⟨Z1743,(R Z5133 u84 84),Z1743,Z1743⟩,⟨(R Z2610 u116 116),Z5962,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4030,(R Z7738 u28 28),(R u1 Z392 1)⟩,⟨Z1125,(R Z4751 u84 84),Z1125,Z1125⟩,⟨(R u117 Z1905 117),(R Z5321 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2851 u53 53),Z6793,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4171 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1375,Z4892,Z1375,Z1375⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5489,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6918,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4347,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1588,Z5010,Z1588,Z1588⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5664,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3446,(R Z7134 u28 28),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,Z7152,(R u1 Z6 1)⟩,⟨(R u71 Z746 71),Z4364,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1594,Z5016,Z1594,Z1594⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5680,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R Z189 u72 72),Z3691,Z7418,(R Z189 u72 72)⟩,⟨Z940,Z4551,Z940,Z940⟩,⟨Z1751,(R Z5146 u84 84),Z1751,Z1751⟩,⟨(R u52 Z2620 52),Z6114,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4052 u84 84),(R Z7749 u28 28),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R Z4756 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,(R Z5334 u90 90),Z1924,Z1924⟩,⟨(R u117 Z2866 117),Z6799,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4187 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1384,(R (R Z4905 u84 84) u90 90),Z1384,Z1384⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5501,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3255,Z6923,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3530,Z7221,(R u65 Z25 65)⟩,⟨Z787,Z4400,Z787,Z787⟩,⟨Z1637,(R Z5063 u84 84),Z1637,Z1637⟩,⟨Z2435,Z5716,Z2435,Z2435⟩⟩,⟨⟨Z267,Z3830,Z7496,Z267⟩,⟨Z982,Z4628,Z982,Z982⟩,⟨(R Z1789 u43 43),(R Z5177 u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6720,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨Z473,Z4079,Z473,Z473⟩,⟨(R u71 Z1171 71),(R Z4793 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1971 u110 110),(R Z5376 u90 90),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2953 121),Z6822,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z641,Z4228,Z641,Z641⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z4944 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5549,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3319,(R Z6972 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7297 u28 28),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z4447,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1656,(R Z5089 u84 84),Z1656,Z1656⟩,⟨(R u108 Z2486 108),Z5767,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3903 u84 84),Z7579,(R u7 Z312 7)⟩,⟨Z1070,Z4674,Z1070,Z1070⟩,⟨Z1822,Z5229,Z1822,Z1822⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6745,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,⟨(R (R Z1229 u72 72) u84 84),Z4824,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u71 Z2007 71),Z5421,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),Z6851,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4275 u90 90),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1497 u125 125),Z4967,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5598,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3355,Z7054,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3632,Z7334,(R u7 (R u1 Z99 1) 7)⟩,⟨Z879,Z4506,Z879,Z879⟩,⟨Z1712,(R Z5117 u84 84),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z5837,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3994,Z7636,(R u7 Z336 7)⟩,⟨Z1110,(R Z4735 u90 90),Z1110,Z1110⟩,⟨(R u108 Z1859 108),Z5285,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6769 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z574,(R Z4150 u84 84),Z574,Z574⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4853,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u56 Z2047 56),Z5465,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3200 126),Z6889,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4315,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,Z4990,Z1574,Z1574⟩,⟨(R u46 Z2299 46),Z5637,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3417,Z7084,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,Z7174,(R u1 Z13 1)⟩,⟨Z754,Z4374,Z754,Z754⟩,⟨Z1601,Z5030,Z1601,Z1601⟩,⟨Z2401,Z5687,Z2401,Z2401⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3752,(R Z7446 u28 28),(R (R Z193 u72 72) u84 84)⟩,⟨Z958,Z4564,Z958,Z958⟩,⟨Z1756,(R Z5151 u84 84),Z1756,Z1756⟩,⟨Z2652,Z6266,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z430 65),(R Z4058 u90 90),(R Z7762 u28 28),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),(R Z4761 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1933 46),(R Z5345 u90 90),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6807,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z599,Z4196,Z599,Z599⟩,⟨Z1389,(R Z4910 u84 84),Z1389,Z1389⟩,⟨Z2136,Z5515,Z2136,Z2136⟩,⟨(R Z3260 u125 125),Z6933,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R Z7248 u28 28),(R u65 Z29 65)⟩,⟨Z794,Z4413,Z794,Z794⟩,⟨Z1641,(R Z5072 u84 84),Z1641,Z1641⟩,⟨(R u107 Z2440 107),Z5732,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z290,Z3860,(R Z7512 u28 28),Z290⟩,⟨Z1023,Z4642,Z1023,Z1023⟩,⟨(R u107 Z1793 107),(R Z5185 u84 84),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6726,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R Z487 u90 90),Z4084,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1182,Z4799,Z1182,Z1182⟩,⟨(R Z1976 u110 110),(R Z5390 u90 90),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2961 121),Z6830,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z649,Z4236,Z649,Z649⟩,⟨Z1461,(R Z4950 u90 90),Z1461,Z1461⟩,⟨(R u107 Z2230 107),Z5566,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3323,(R Z6992 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3608,Z7308,(R u65 Z62 65)⟩,⟨(R u65 Z845 65),Z4463,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5095 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2490,Z5773,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z317 7),Z3955,(R Z7588 u28 28),(R u7 Z317 7)⟩,⟨Z1082,Z4688,Z1082,Z1082⟩,⟨(R u52 Z1830 52),Z5241,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u117 Z2746 117),Z6751,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4126 u84 84) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z4831,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2016 71),Z5429,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6860,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z683,(R Z4288 u90 90),Z683,Z683⟩,⟨(R u126 Z1535 126),Z4972,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2279 108),Z5609,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3373,Z7059,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3644,Z7367,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z4515,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1726,(R Z5122 u84 84),Z1726,Z1726⟩,⟨Z2560,Z5845,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z340 7),Z4004,(R Z7696 u28 28),(R u7 Z340 7)⟩,⟨Z1115,Z4739,Z1115,Z1115⟩,⟨(R Z1894 u53 53),Z5296,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 Z2815 126),Z6780,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z578,(R Z4160 u84 84),Z578,Z578⟩,⟨(R Z1363 u28 28),Z4863,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2067,Z5471,Z2067,Z2067⟩,⟨(R u126 Z3206 126),Z6893,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4328,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1580,Z4995,Z1580,Z1580⟩,⟨Z2339,Z5652,Z2339,Z2339⟩,⟨Z3427,Z7098,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,Z7185,(R u1 Z17 1)⟩,⟨Z771,Z4382,Z771,Z771⟩,⟨Z1605,Z5040,Z1605,Z1605⟩,⟨(R Z2426 u43 43),Z5696,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3757,Z7463,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z968 u84 84),Z4582,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1760,(R Z5165 u84 84),Z1760,Z1760⟩,⟨Z2658,(R Z6534 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z450,Z4064,Z7824,Z450⟩,⟨(R u7 Z1148 7),(R Z4768 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1954,(R Z5356 u90 90),Z1954,Z1954⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6811,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z621,Z4208,Z621,Z621⟩,⟨Z1393,(R Z4919 u84 84),Z1393,Z1393⟩,⟨Z2171,Z5532,Z2171,Z2171⟩,⟨(R u126 Z3293 126),Z6937,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,Z7264,(R u65 Z33 65)⟩,⟨Z803,Z4419,Z803,Z803⟩,⟨Z1646,(R (R Z5078 u84 84) u90 90),Z1646,Z1646⟩,⟨(R u107 Z2446 107),Z5741,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R Z294 u72 72),Z3866,(R Z7522 u28 28),(R Z294 u72 72)⟩,⟨(R Z1049 u53 53),Z4651,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u107 Z1799 107),(R Z5202 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u52 Z2675 52),Z6735,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R Z491 u90 90),Z4096,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1193,Z4812,Z1193,Z1193⟩,⟨(R u7 Z1986 7),(R Z5398 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z654,(R Z4259 u90 90),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),Z4955,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2235 107),Z5572,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3333,Z7009,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,Z7320,(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4476,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z5101 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2500,Z5788,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z327 71),(R Z3978 u84 84),(R Z7592 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4703,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1845,Z5261,Z1845,Z1845⟩,⟨(R u117 Z2757 117),Z6756,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z540,(R Z4132 u84 84),Z540,Z540⟩,⟨(R u57 Z1248 57),Z4838,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2022 71),Z5441,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3057 121),Z6868,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z692,(R Z4294 u90 90),Z692,Z692⟩,⟨(R u126 Z1546 126),Z4978,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u108 Z2283 108),Z5615,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3380,Z7070,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z158,Z3651,Z7398,Z158⟩,⟨(R Z915 u90 90),Z4527,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1738,(R Z5128 u84 84),Z1738,Z1738⟩,⟨Z2605,Z5862,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z344 7),Z4018,(R Z7733 u28 28),(R u7 Z344 7)⟩,⟨Z1121,Z4746,Z1121,Z1121⟩,⟨(R u117 Z1900 117),Z5312,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2830 56),Z6786,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4167 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1370,Z4883,Z1370,Z1370⟩,⟨(R (R Z2081 u72 72) u120 120),Z5483,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3231,Z6898,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),Z4339,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5004,Z1584,Z1584⟩,⟨(R (R Z2346 u110 110) u125 125),Z5657,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,(R Z7128 u28 28),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7204,(R u65 Z21 65)⟩,⟨Z779,Z4391,Z779,Z779⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5046,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2430,Z5710,Z2430,Z2430⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3821,Z7490,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z974 52),Z4587,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1764,(R Z5171 u84 84),Z1764,Z1764⟩,⟨(R Z2662 u116 116),Z6716,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,⟨(R u71 Z1163 71),(R Z4787 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1962,(R Z5366 u90 90),Z1962,Z1962⟩,⟨(R u57 Z2947 57),Z6817,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z631,Z4216,Z631,Z631⟩,⟨Z1439,(R Z4938 u90 90),Z1439,Z1439⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5541,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3306 126),(R Z6949 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,Z7293,(R u1 Z37 1)⟩,⟨(R Z809 u72 72),Z4431,(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1652,(R (R Z5083 u84 84) u90 90),Z1652,Z1652⟩,⟨Z2463,Z5761,Z2463,Z2463⟩⟩,⟨⟨Z298,Z3881,Z7569,Z298⟩,⟨(R u117 Z1058 117),Z4666,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1814,Z5215,Z1814,Z1814⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6740,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨(R Z515 u43 43),Z4104,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u56 Z1200 56),Z4816,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u7 Z1993 7),(R Z5406 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R Z6843 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4266 u90 90),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1481,Z4960,Z1481,Z1481⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5580,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3341,Z7042,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,Z7326,(R u65 Z70 65)⟩,⟨Z864,Z4490,Z864,Z864⟩,⟨(R u65 Z1700 65),(R Z5108 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5822,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3983,Z7605,(R u71 Z331 71)⟩,⟨Z1105,Z4730,Z1105,Z1105⟩,⟨Z1851,Z5271,Z1851,Z1851⟩,⟨(R (R u117 Z2766 117) u125 125),Z6761,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z551,(R Z4140 u84 84),Z551,Z551⟩,⟨(R u121 Z1279 121),Z4844,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2036 56),Z5456,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3071,Z6885,Z3071,Z3071⟩⟩,⟨⟨(R Z702 u110 110),(R Z4307 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1555,Z4984,Z1555,Z1555⟩,⟨(R u108 Z2287 108),Z5630,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3386,Z7075,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z164,Z3666,Z7411,Z164⟩,⟨Z924,Z4535,Z924,Z924⟩,⟨Z1744,(R Z5136 u84 84),Z1744,Z1744⟩,⟨Z2611,(R Z5990 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z398 1),Z4042,(R Z7741 u28 28),(R u1 Z398 1)⟩,⟨Z1126,(R (R Z4752 u84 84) u90 90),Z1126,Z1126⟩,⟨Z1908,(R Z5325 u90 90),Z1908,Z1908⟩,⟨(R u117 Z2862 117),Z6794,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z586,(R Z4172 u84 84),Z586,Z586⟩,⟨Z1376,Z4893,Z1376,Z1376⟩,⟨(R u121 Z2115 121),Z5492,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3245,Z6919,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z739 71),Z4350,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1589,Z5011,Z1589,Z1589⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5665,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3447,(R Z7136 u28 28),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,Z7153,(R u1 Z7 1)⟩,⟨(R u71 Z748 71),Z4367,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1595,Z5019,Z1595,Z1595⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5681,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3692,Z7427,(R (R Z190 u72 72) u84 84)⟩,⟨Z941,Z4558,Z941,Z941⟩,⟨Z1752,(R Z5147 u84 84),Z1752,Z1752⟩,⟨(R u52 Z2623 52),Z6134,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4055,(R Z7751 u28 28),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R Z4757 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R Z5338 u90 90),Z1925,Z1925⟩,⟨Z2868,Z6800,Z2868,Z2868⟩⟩,⟨⟨(R u108 Z591 108),(R Z4188 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1385,(R Z4906 u84 84),Z1385,Z1385⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5508,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3257,Z6925,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,Z7222,(R u65 Z26 65)⟩,⟨Z788,Z4402,Z788,Z788⟩,⟨Z1638,(R Z5066 u84 84),Z1638,Z1638⟩,⟨Z2437,Z5725,Z2437,Z2437⟩⟩,⟨⟨Z268,Z3854,Z7501,Z268⟩,⟨(R u52 Z983 52),Z4630,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1790 u43 43),(R Z5178 u84 84),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2668 52),(R Z6721 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z477,Z4080,Z477,Z477⟩,⟨(R u71 Z1172 71),(R Z4794 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1972 u110 110),(R Z5377 u90 90),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2955 121),Z6823,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,Z4231,Z644,Z644⟩,⟨(R Z1445 u84 84),(R Z4945 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5550,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3320,Z6973,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,Z7298,(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4448,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1657,(R Z5090 u84 84),Z1657,Z1657⟩,⟨(R u108 Z2487 108),Z5768,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 Z314 7),Z3915,Z7581,(R u7 Z314 7)⟩,⟨Z1076,Z4675,Z1076,Z1076⟩,⟨(R u52 Z1824 52),Z5233,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6748,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4121 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z4825,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2010 71),Z5423,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z6853,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4276 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1498 u125 125),Z4968,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5601,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3357,Z7055,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3633,Z7336,(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z4508,Z882,Z882⟩,⟨Z1713,(R Z5119 u84 84),Z1713,Z1713⟩,⟨(R u121 Z2548 121),Z5838,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3996,Z7668,(R u7 Z337 7)⟩,⟨Z1112,Z4736,Z1112,Z1112⟩,⟨(R u108 Z1862 108),Z5290,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6772,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z575,(R Z4151 u84 84),Z575,Z575⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4857,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2048,Z5466,Z2048,Z2048⟩,⟨(R u126 Z3201 126),Z6890,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4316,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1577,Z4991,Z1577,Z1577⟩,⟨Z2310,Z5641,Z2310,Z2310⟩,⟨Z3422,Z7095,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,Z7176,(R u1 Z14 1)⟩,⟨Z758,Z4376,Z758,Z758⟩,⟨Z1602,Z5034,Z1602,Z1602⟩,⟨Z2404,Z5691,Z2404,Z2404⟩⟩,⟨⟨Z194,Z3753,(R Z7448 u28 28),Z194⟩,⟨(R Z964 u84 84),Z4567,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1757,(R Z5152 u84 84),Z1757,Z1757⟩,⟨Z2655,Z6322,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z431 65),(R Z4059 u90 90),Z7777,(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),(R Z4762 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z1935 46),(R Z5346 u90 90),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z6808 u28 28),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z602,Z4199,Z602,Z602⟩,⟨Z1390,(R Z4911 u84 84),Z1390,Z1390⟩,⟨(R (R Z2160 u44 44) u58 58),Z5519,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3261 u125 125),Z6934,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R Z7252 u28 28),(R u65 Z30 65)⟩,⟨Z796,Z4414,Z796,Z796⟩,⟨Z1642,(R (R Z5073 u84 84) u90 90),Z1642,Z1642⟩,⟨Z2441,Z5733,Z2441,Z2441⟩⟩,⟨⟨Z291,Z3861,Z7513,Z291⟩,⟨Z1025,Z4643,Z1025,Z1025⟩,⟨Z1794,(R Z5186 u84 84),Z1794,Z1794⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6732,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨Z488,Z4091,Z488,Z488⟩,⟨Z1187,Z4800,Z1187,Z1187⟩,⟨Z1977,(R Z5391 u90 90),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6832,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z651,Z4247,Z651,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4951 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2232 107),Z5567,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3324,Z7001,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3609,Z7309,(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4464,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z5096 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2497 108),Z5777,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z324 71),Z3974,(R Z7589 u28 28),(R u71 Z324 71)⟩,⟨Z1088,Z4691,Z1088,Z1088⟩,⟨Z1831,Z5245,Z1831,Z1831⟩,⟨(R u117 Z2748 117),Z6752,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z531,(R (R Z4127 u84 84) u90 90),Z531,Z531⟩,⟨Z1235,Z4832,Z1235,Z1235⟩,⟨(R u71 Z2018 71),Z5433,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z6863,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z686,(R Z4289 u90 90),Z686,Z686⟩,⟨(R u126 Z1536 126),Z4973,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 Z2280 108),Z5610,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3375,Z7061,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3645,Z7370,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),Z4516,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1729,(R Z5125 u84 84),Z1729,Z1729⟩,⟨(R u52 Z2576 52),Z5846,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4006,Z7698,(R u7 Z341 7)⟩,⟨Z1116,Z4741,Z1116,Z1116⟩,⟨(R Z1895 u53 53),Z5297,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u126 Z2816 126),Z6782,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4162 u84 84),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1364 u28 28),Z4866,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2078 u72 72),Z5472,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u126 Z3208 126),Z6894,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4330,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1581,Z5000,Z1581,Z1581⟩,⟨(R (R Z2342 u110 110) u125 125),Z5653,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3428,Z7100,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z7192 u28 28),(R u1 Z18 1)⟩,⟨Z774,Z4383,Z774,Z774⟩,⟨Z1606,Z5041,Z1606,Z1606⟩,⟨(R Z2427 u43 43),Z5700,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3762,Z7468,(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z4583,Z969,Z969⟩,⟨Z1761,(R Z5166 u84 84),Z1761,Z1761⟩,⟨Z2659,Z6713,Z2659,Z2659⟩⟩,⟨⟨Z452,Z4067,Z452,Z452⟩,⟨(R u7 Z1149 7),Z4772,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1956,(R Z5358 u90 90),Z1956,Z1956⟩,⟨(R u57 Z2939 57),Z6812,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z625,Z4211,Z625,Z625⟩,⟨Z1426,(R Z4920 u84 84),Z1426,Z1426⟩,⟨(R u108 Z2177 108),Z5535,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3294 126),Z6939,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3569,Z7265,(R u65 Z34 65)⟩,⟨(R Z805 u72 72),Z4420,(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1649,(R (R Z5080 u84 84) u90 90),Z1649,Z1649⟩,⟨Z2451,Z5742,Z2451,Z2451⟩⟩,⟨⟨(R Z295 u72 72),Z3868,Z7547,(R Z295 u72 72)⟩,⟨(R u117 Z1053 117),Z4652,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z1802 107),(R Z5206 u90 90),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u52 Z2676 52),Z6737,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R Z492 u90 90),Z4099,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u56 Z1195 56),Z4813,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1987 7),(R Z5401 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4260 u90 90),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1473 u61 61),Z4956,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2241 107),Z5575,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3335,Z7017,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R Z7322 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4482,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5102 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u110 110),Z5817,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3979 u84 84),(R Z7594 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4704,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z1846 108),Z5266,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u117 Z2758 117),Z6757,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z546,(R Z4135 u84 84),Z546,Z546⟩,⟨(R u121 Z1274 121),Z4839,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),Z5449,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6869,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z695,(R Z4295 u90 90),Z695,Z695⟩,⟨(R Z1547 u90 90),Z4980,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u108 Z2284 108),Z5616,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3382,Z7071,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,Z3661,Z7399,Z161⟩,⟨(R (R Z916 u84 84) u90 90),Z4528,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1739,(R Z5130 u84 84),Z1739,Z1739⟩,⟨(R Z2607 u116 116),Z5868,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z387,Z4022,(R Z7734 u28 28),Z387⟩,⟨Z1123,Z4749,Z1123,Z1123⟩,⟨Z1902,(R Z5317 u90 90),Z1902,Z1902⟩,⟨(R u56 Z2832 56),Z6788,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z583,(R Z4168 u84 84),Z583,Z583⟩,⟨Z1372,Z4887,Z1372,Z1372⟩,⟨(R (R Z2082 u72 72) u120 120),Z5486,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6900,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4340,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,Z5005,Z1585,Z1585⟩,⟨(R Z2347 u125 125),Z5661,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,(R Z7131 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R Z7205 u28 28),(R u65 Z22 65)⟩,⟨Z780,Z4392,Z780,Z780⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5049,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z5711,Z2431,Z2431⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,(R Z7491 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,Z4623,Z976,Z976⟩,⟨Z1765,(R Z5172 u84 84),Z1765,Z1765⟩,⟨(R Z2663 u116 116),Z6717,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z461,Z4074,Z461,Z461⟩,⟨(R u71 Z1165 71),(R Z4788 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,(R Z5371 u90 90),Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z6818,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z632,Z4223,Z632,Z632⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z4939 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5543,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R Z3315 u120 120),Z6950,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,Z7294,(R u1 Z38 1)⟩,⟨(R Z810 u72 72),Z4439,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1653,(R (R Z5086 u84 84) u90 90),Z1653,Z1653⟩,⟨(R u46 Z2469 46),Z5762,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 Z304 7),Z3882,Z7572,(R u7 Z304 7)⟩,⟨(R u117 Z1062 117),Z4667,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1818,Z5220,Z1818,Z1818⟩,⟨(R u52 Z2680 52),Z6741,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z517 u43 43),Z4114,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u56 Z1202 56),Z4819,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u7 Z1995 7),(R Z5407 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z6845 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z663,(R Z4271 u90 90),Z663,Z663⟩,⟨Z1487,Z4964,Z1487,Z1487⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5586,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3351,(R Z7043 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,Z7329,(R u65 Z71 65)⟩,⟨Z866,Z4494,Z866,Z866⟩,⟨(R u65 Z1703 65),(R Z5109 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z5823,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3984,Z7613,(R u71 Z332 71)⟩,⟨Z1106,Z4731,Z1106,Z1106⟩,⟨(R u108 Z1853 108),Z5272,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6765,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z557,(R Z4142 u84 84),Z557,Z557⟩,⟨(R u121 Z1280 121),Z4847,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2041,Z5457,Z2041,Z2041⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6886,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4308 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1557,Z4985,Z1557,Z1557⟩,⟨(R u108 Z2288 108),Z5632,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3388,Z7076,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z165,Z3670,Z7412,Z165⟩,⟨Z926,Z4536,Z926,Z926⟩,⟨Z1746,(R Z5138 u84 84),Z1746,Z1746⟩,⟨(R Z2612 u116 116),Z6002,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4044,(R Z7743 u28 28),(R u65 Z415 65)⟩,⟨Z1127,(R Z4753 u84 84),Z1127,Z1127⟩,⟨(R u117 Z1911 117),(R Z5330 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2863 117),Z6795,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4182 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1378,Z4896,Z1378,Z1378⟩,⟨(R u121 Z2117 121),Z5493,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3246,Z6920,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z740 71),Z4351,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1590,Z5013,Z1590,Z1590⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5666,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3449,Z7138,Z3449,Z3449⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36763 ok36763)
