import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s38606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 882795692287361060) (lf 57349)) (node (lf 14966841503) (lf 954865381221548043) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695665) (lf 1144034160575987764) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820749) (lf 1103473178908606496) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731907717) (lf 3424567) (lf 999917876880851032) (lf 9731907717)) (node (lf 819750800901554310) (lf 100067101294636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503794375) (lf 7527172404258653405242) (lf 15503794375) (lf 15503794375)) (node (lf 1859747) (lf 630578721601978376) (lf 1859747) (lf 1859747))) (node (node (lf 9731940489) (lf 3424613) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 123158993305676) (lf 35737416622125) (lf 35737416622125)) (node (lf 990904631520952460) (lf 8043699260418551283784) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 6272559594774731063308) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139157) (lf 15436144742) (lf 14564139157) (lf 14564139157)) (node (lf 11585104751532957909018) (lf 8043699245025388494892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577716441) (lf 1103466580228128776) (lf 16577716441) (lf 16577716441)) (node (lf 9445854497302812229816) (lf 7231916392896497319958) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597573) (lf 3211543) (lf 1071957877524906022) (lf 1597573)) (node (lf 1843361) (lf 1008911878976176192) (lf 1843361) (lf 1843361)) (node (lf 13624729795) (lf 9150422830154240180278) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393756454942) (lf 134701180911652) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 8781623064364780814404) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 13690830900) (lf 12550758563) (lf 12550758563)) (node (lf 57729796874309) (lf 9371900854828492554298) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099004218327990436) (lf 6125039683181291503624) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 125359358771296) (lf 3557187619) (lf 3557187619)) (node (lf 14966972615) (lf 9371981927318366765128) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 7969732107153134878732) (lf 974931) (lf 974931))) (node (node (lf 10671579283) (lf 918828891312324652) (lf 10671579283) (lf 10671579283)) (node (lf 1581245) (lf 9371954890327439704108) (lf 1581245) (lf 1581245)) (node (lf 1108007568218308758) (lf 666609718919331852) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1810621) (lf 101165405372442) (lf 1810621) (lf 1810621)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 8191237167718802685994) (lf 4630585349)) (node (lf 12013838499) (lf 1008918473160097799) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 9371846809433940754486) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690051161) (lf 1103489672657010736) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 385035) (lf 3490125) (lf 385035) (lf 385035)) (node (lf 103915460059301) (lf 126456051843126) (lf 103915460059301) (lf 103915460059301)) (node (lf 118760746303624) (lf 8265042170506912530496) (lf 118760746303624) (lf 118760746303624)) (node (lf 1108016365720846534) (lf 891813890416492552) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14295408773) (lf 3359103) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 1144008871808237612) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 9371981929517390020684) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 909804097522712588) (lf 1859795) (lf 1859795))) (node (node (lf 12684845197) (lf 109960223064116) (lf 12684845197) (lf 12684845197)) (node (lf 140200686117051) (lf 981886979388424244) (lf 140200686117051) (lf 140200686117051)) (node (lf 1777865) (lf 1103464382010146836) (lf 1777865) (lf 1777865)) (node (lf 1153061708850118878) (lf 7969786161343779700768) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 13221798021) (lf 3440941) (lf 972874282441506864) (lf 13221798021)) (node (lf 94569074278532) (lf 1144030862041055243) (lf 94569074278532) (lf 94569074278532)) (node (lf 125908377182341) (lf 8412724203990356328502) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942040) (lf 134703328395332) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1695879) (lf 3359067) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 119859653066816) (lf 7449468971) (lf 7449468971)) (node (lf 59928820162635) (lf 9150539929242110165056) (lf 59928820162635) (lf 59928820162635)) (node (lf 130857051963562) (lf 8191246156226359771144) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12282224791) (lf 12483387450) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 9150422824656682041388) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972254741) (lf 9371954915616207143002) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 7305793440084505690132) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375612447) (lf 918834384642424839) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588483047582) (lf 1117002666804314164) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 121510733373595) (lf 134702523662358) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 7969741127546529169444) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548869) (lf 3162383) (lf 8191327236412815376420) (lf 548869)) (node (lf 1297071879269629968) (lf 1008908580441292858) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 9445602264933595545760) (lf 1144037459110920244) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1810651) (lf 1103489671583268896) (lf 1810651) (lf 1810651))) (node (node (lf 1138699) (lf 3440955) (lf 891817185193279550) (lf 1138699)) (node (lf 8486322024707295297670) (lf 112161729380396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 9150485882748046737466) (lf 1646665) (lf 1646665)) (node (lf 59930430971973) (lf 666607517010395144) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 11879456905) (lf 3342701) (lf 11879456905) (lf 11879456905)) (node (lf 1369129474381430800) (lf 139651667968076) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5436465223) (lf 8043735289215570313288) (lf 5436465223) (lf 5436465223)) (node (lf 17114718439) (lf 7231790286609372577804) (lf 17114718439) (lf 17114718439))) (node (node (lf 14564139145) (lf 16643981323) (lf 14564139145) (lf 14564139145)) (node (lf 105015911276715) (lf 8043735273822407524396) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967005383) (lf 1103475376321282056) (lf 14967005383) (lf 14967005383)) (node (lf 1007707) (lf 972878684648833046) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597575) (lf 3326231) (lf 828759099868315690) (lf 1597575)) (node (lf 12953329809) (lf 954873081494143048) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 8043645207327418089526) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 1103512761596231716) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 13758505101) (lf 3211591) (lf 972886378143219782) (lf 13758505101)) (node (lf 26941055131661) (lf 15301640244) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 8412724206189379584058) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616135) (lf 720650714149552136) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 126459138850916) (lf 3959840787) (lf 3959840787)) (node (lf 53331750412361) (lf 8412670172889455689804) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007667) (lf 7969759128750899150860) (lf 1007667) (lf 1007667))) (node (node (lf 14698111123) (lf 981879282806915079) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956091) (lf 837769590141796404) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426865737) (lf 1103472078054785036) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 6125057710773940551712) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 972870984980430890) (lf 2483200005)) (node (lf 15235080355) (lf 1026932874555457612) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 8412634131997808754742) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332689952801) (lf 134703329247300) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 647215) (lf 3260753) (lf 647215) (lf 647215)) (node (lf 846773498580123812) (lf 109963645616186) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12175202411205714526218) (lf 9371846814931498893376) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500755045) (lf 999900281473581064) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1252017190627065862) (lf 3506559) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11437512780695877238806) (lf 7527091331768779194412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 675621314945531924) (lf 991349) (lf 991349))) (node (node (lf 14832377997) (lf 116553870114823) (lf 14832377997) (lf 14832377997)) (node (lf 140200686117039) (lf 1116994970222805044) (lf 140200686117039) (lf 140200686117039)) (node (lf 14564368585) (lf 1103473178103300116) (lf 14564368585) (lf 14564368585)) (node (lf 2105599) (lf 7969849211738563002400) (lf 2105599) (lf 2105599)))) (node (node (node (lf 319495) (lf 3244337) (lf 891817192172601406) (lf 319495)) (node (lf 125355869642884) (lf 1026940571136852058) (lf 125355869642884) (lf 125355869642884)) (node (lf 8412670170696942895236) (lf 9371972910223507357750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564909216) (lf 1103512763743715396) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 7600842271574581133446) (lf 3539291) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 136352327729216) (lf 11879702699) (lf 11879702699)) (node (lf 59928820162629) (lf 8486484164185122619456) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639370194458083372) (lf 909801898499457032) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 14563860629) (lf 13422911560) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651925142) (lf 7822284272944942678060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 9372063002007264231514) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 909808493958610964) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112407) (lf 954863185889493046) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 1008918473160097844) (lf 175926223028272) (lf 175926223028272)) (node (lf 120410684874907) (lf 1103500666028621846) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 7969759141945038684196) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3293455) (lf 855785095410728998) (lf 286739)) (node (lf 10625756967207516225552) (lf 1144016568389681163) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1597507) (lf 1144050653250650164) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 134700912672800) (lf 14832804045) (lf 14832804045))) (node (node (lf 614411) (lf 3277119) (lf 104460584615998) (lf 614411)) (node (lf 10994520702001000833034) (lf 125355869110316) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 40136939708425) (lf 8265060181606887161914) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304280644) (lf 828744803935240200) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1543675923) (lf 3309935) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 126458065109076) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 9371900862525073948744) (lf 6375989323) (lf 6375989323)) (node (lf 17248936113) (lf 7969660049559096819724) (lf 17248936113) (lf 17248936113))) (node (node (lf 972878684649324680) (lf 94561490010123) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 855787295844221098) (lf 9150539918246993887276) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14966907031) (lf 1103490769484300296) (lf 14966907031) (lf 14966907031)) (node (lf 958573) (lf 909809595080851478) (lf 958573) (lf 958573)))) (node (node (node (lf 1335443) (lf 3277083) (lf 101166478917674) (lf 1335443)) (node (lf 2617548835) (lf 1117002667811340360) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 9150449851752004452406) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070927) (lf 134701315129382) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552835717) (lf 3342663) (lf 972888577166475338) (lf 112711552835717)) (node (lf 26941055082509) (lf 102266795671606) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 9150611983537613340730) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214755541699262988326) (lf 747672311913824264) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 139653412798566) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 8265123241897275113548) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 855785093665898508) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073868947) (lf 1008900883859898412) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216672815) (lf 981884780365135924) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272277) (lf 1103486371706159116) (lf 15101272277) (lf 15101272277)) (node (lf 141304358953199) (lf 828753601639006240) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 999900284157935664) (lf 10000343173)) (node (lf 1351717) (lf 981901273039798283) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 8043735279319965663286) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 134704671424600) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1302673) (lf 3391829) (lf 1302673) (lf 1302673)) (node (lf 846773498580074636) (lf 123157785346106) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13758980291) (lf 8412634137495366893632) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 855758702970912776) (lf 16040878283) (lf 16040878283))) (node (node (lf 10671546515) (lf 11543085067) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091751) (lf 9150404810258172526636) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 9371954912317672259668) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 7010501419716539875348) (lf 2040053) (lf 2040053))) (node (node (lf 990895282853200020) (lf 119856096297012) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200551866551) (lf 954868679756480564) (lf 140200551866551) (lf 140200551866551)) (node (lf 51133398278171) (lf 134700107169812) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018081) (lf 7969876233336327274528) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1368199) (lf 3375413) (lf 104465953521726) (lf 1368199)) (node (lf 10846928735012479320070) (lf 1035951068658057312) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027628456416746422278) (lf 7379562422871689527354) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504023779) (lf 134705073340496) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288473613) (lf 3277151) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947140) (lf 8486511185782886891584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648378493358686254) (lf 972852293282758664) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12416376969) (lf 14228217940) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 9150449846254446313516) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 9150621011627589025888) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 7305604289999667413014) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805829783) (lf 1026920777309929483) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 1008922871206674484) (lf 106115691421857) (lf 106115691421857)) (node (lf 990912328639266970) (lf 1103472078994309146) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 7969786163542802956324) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 101166210482214) (lf 1106053)) (node (lf 15100813471) (lf 918839886428602432) (lf 15100813471) (lf 15100813471)) (node (lf 13356277955) (lf 8043618185729653817398) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701915) (lf 1103486373316771876) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1663115) (lf 3408193) (lf 891820485338775620) (lf 1663115)) (node (lf 11611234467) (lf 12214255668) (lf 11611234467) (lf 11611234467)) (node (lf 57730333745223) (lf 8265096210403906191418) (lf 57730333745223) (lf 57730333745223)) (node (lf 107598678076773038304034852) (lf 675614717875765256) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 3422773267) (lf 3391859) (lf 3422773267) (lf 3422773267)) (node (lf 864788446912544912) (lf 125358956118106) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449862223) (lf 8486511190180933402696) (lf 7449862223) (lf 7449862223)) (node (lf 17181819056) (lf 7305586270103599759372) (lf 17181819056) (lf 17181819056))) (node (node (lf 10404224882845061103626) (lf 837764092583575563) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559227) (lf 9150566939844758159404) (lf 12953559227) (lf 12953559227)) (node (lf 999917878626533526) (lf 134699302060040) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2105565) (lf 828752501724708890) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1089541) (lf 3211553) (lf 855777393057972266) (lf 1089541)) (node (lf 6644097059) (lf 954875280517398604) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 8043681236124437119030) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587343) (lf 1103489672254357546) (lf 17114587343) (lf 17114587343))) (node (node (lf 253969) (lf 3244363) (lf 253969) (lf 253969)) (node (lf 11068532857727317475340) (lf 116560447045686) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502125705) (lf 9372062984415078187066) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805726941383) (lf 828759097586614280) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14295408787) (lf 3441021) (lf 14295408787) (lf 14295408787)) (node (lf 1387172460461703188) (lf 918828887084269612) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12396644407632368042000) (lf 9150593979034708475980) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007219) (lf 101164465848332) (lf 2007219) (lf 2007219))) (node (node (lf 12684894363) (lf 1144008872681259052) (lf 12684894363) (lf 12684894363)) (node (lf 96114251522628260181950494) (lf 1144014369366392884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272265) (lf 134699570298892) (lf 15101272265) (lf 15101272265)) (node (lf 141304358756543) (lf 7231889376796291186720) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11074117765) (lf 3260715) (lf 7969876242132420296752) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 1035944471588290644) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907571875973) (lf 9150539923744552026166) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025212121) (lf 134706147819630) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1433739) (lf 3539285) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (node (lf 14698504387) (lf 8043735284817523802176) (lf 14698504387) (lf 14698504387)) (node (lf 15973761226) (lf 882780300735184904) (lf 15973761226) (lf 15973761226))) (node (node (lf 1302679) (lf 12214919222) (lf 1302679) (lf 1302679)) (node (lf 105015642841255) (lf 7527109346167288709164) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972369429) (lf 9371981933915436531796) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 765693307493105684) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 136348770959412) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 1035933474257109044) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 104576584825608357357895706) (lf 1103469879702585366) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248821441) (lf 87967910199328) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9740205138888510980100) (lf 3506485) (lf 972888582535184458) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 1144039658134208519) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106338197510) (lf 8265006138411358617658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892579) (lf 5460866824533992112136) (lf 1892579) (lf 1892579))) (node (node (lf 5435957257) (lf 3440993) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 9371972915721065496640) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089199) (lf 5682263784414951669772) (lf 2089199) (lf 2089199))) (node (node (lf 12416458901) (lf 15033524320) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 8265042159511796252716) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 134700510175258) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583272) (lf 828753600967917590) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12819095707) (lf 900822189115768890) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 1144030862041055284) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241869909) (lf 1103486372645683226) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 999900283352629284) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 8191237164420267802660) (lf 90117)) (node (lf 8191210140627843104918) (lf 954865384912748602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 1026943867054456884) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305051) (lf 1103475377931894816) (lf 15101305051) (lf 15101305051))) (node (node (lf 13490004101) (lf 3522871) (lf 118759604682840) (lf 13490004101)) (node (lf 1035923583015338118) (lf 102266124582956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503777987) (lf 7822320309438543102010) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069))) (node (node (lf 10805715085) (lf 3457381) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 125358016593996) (lf 35737416605713) (lf 35737416605713)) (node (lf 120960037978252) (lf 8265060189303468556360) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040911023) (lf 6493920523659648335884) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458889) (lf 15435874315) (lf 12416458889) (lf 12416458889)) (node (lf 11585104751532957843482) (lf 8265060173910305767468) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967054487) (lf 1103469878763061256) (lf 14967054487) (lf 14967054487)) (node (lf 1121531563521802424) (lf 792716004769005590) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1138823) (lf 3227927) (lf 882796793409601574) (lf 1138823)) (node (lf 12953329809) (lf 1026926274868150279) (lf 12953329809) (lf 12953329809)) (node (lf 14161600707) (lf 7379562420672666271798) (lf 14161600707) (lf 14161600707)) (node (lf 12913288357932668928030) (lf 1103500666968145956) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 9887797121270329483274) (lf 3227973) (lf 909835983359918150) (lf 9887797121270329483274)) (node (lf 6862972516324592599178) (lf 14227767348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 8412697184591615311930) (lf 44535120437257) (lf 44535120437257)) (node (lf 134155788124324) (lf 828750301493461000) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 126458870415456) (lf 3557187603) (lf 3557187603)) (node (lf 16040714439) (lf 9372062992111659581512) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899))) (node (node (lf 12550660251) (lf 954857684640038919) (lf 12550660251) (lf 12550660251)) (node (lf 1548461) (lf 9150611975841031946284) (lf 1548461) (lf 1548461)) (node (lf 1777753) (lf 1103464381473275916) (lf 1777753) (lf 1777753)) (node (lf 140753864720572) (lf 891797393983979546) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 891806190077001770) (lf 1409392645)) (node (lf 15235063971) (lf 1008918473160097803) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 7822338321638029361206) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690051105) (lf 1103500667773452336) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 647179) (lf 3178833) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 136351656640566) (lf 95119232770189) (lf 95119232770189)) (node (lf 118760746287240) (lf 8412616123096857378880) (lf 118760746287240) (lf 118760746287240)) (node (lf 1108016365720846502) (lf 909828288926007304) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14295408773) (lf 3383707) (lf 14295408773) (lf 14295408773)) (node (lf 11437260579116744491030) (lf 6863008545114027376684) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107586627) (lf 9372062994310682837068) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 972854491232206860) (lf 1859763) (lf 1859763))) (node (node (lf 10805747853) (lf 112155286732807) (lf 10805747853) (lf 10805747853)) (node (lf 106115691372719) (lf 1008908577555300404) (lf 106115691372719) (lf 106115691372719)) (node (lf 2040025) (lf 1103466581033435156) (lf 2040025) (lf 2040025)) (node (lf 1153061708850118846) (lf 972878685319921696) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1105927) (lf 3457325) (lf 96764003221552) (lf 1105927)) (node (lf 125355869642914) (lf 1008926172627337306) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412670172896167502018) (lf 8486511180285328752694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764448) (lf 1103500669115629636) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1433759) (lf 3391835) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921869) (lf 9371900858127027437632) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 891787499989942280) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805764245) (lf 12886007872) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 9371783753541599313964) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400632900) (lf 8486529214475047567450) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 891794095449096212) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080595991) (lf 918834384642424843) (lf 2080595991) (lf 2080595991)) (node (lf 9371806279240076607646) (lf 1144024264971190324) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066955) (lf 1103486372377247766) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 6494019616045590200356) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 8781623046772594769956) (lf 155659)) (node (lf 1297089471455674384) (lf 1026922976333217799) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 9445602264933595480224) (lf 1117018059967332404) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101305045) (lf 134700912476192) (lf 15101305045) (lf 15101305045))) (node (node (lf 106507) (lf 3506491) (lf 891817186803892286) (lf 106507)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 9371846811632964010042) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930430971941) (lf 7969660047360073564168) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11879587985) (lf 3162479) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 119860995244116) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 8412670170690432434248) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 7305577262904345001996) (lf 16040911055) (lf 16040911055))) (node (node (lf 828750302433935496) (lf 16644137080) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276699) (lf 8265096202707324796972) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967005335) (lf 134702523547656) (lf 14967005335) (lf 14967005335)) (node (lf 1007675) (lf 101165136936982) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1204363) (lf 3162395) (lf 7010555475006696325162) (lf 1204363)) (node (lf 15100813457) (lf 981894678989979720) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 8265006136212335362102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114603743) (lf 101166210785318) (lf 17114603743) (lf 17114603743))) (node (node (lf 112711552868493) (lf 3227975) (lf 999907975907491910) (lf 112711552868493)) (node (lf 59926672416811) (lf 15435874356) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333810761) (lf 8486511182484352008250) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616103) (lf 828753600028393480) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 136354743648356) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 8486457149184428113996) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 765688909446594572) (lf 811091) (lf 811091))) (node (node (lf 14698373275) (lf 981879282806915083) (lf 14698373275) (lf 14698373275)) (node (lf 69823350956087) (lf 900819985864507444) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526963769417) (lf 1103473177566429196) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529086) (lf 828752502127362080) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 855785096081817648) (lf 4630683653)) (node (lf 12013887651) (lf 1117004866834595916) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 8486421108292781178934) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332555800657) (lf 134703463465030) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 81605370723245044590002182) (lf 3293521) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 112162668904506) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12175256455500754599946) (lf 7822338327135587500096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731273498697) (lf 101164197412872) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1252030384766599174) (lf 3539327) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 11437512784544503480342) (lf 7822239236948668891180) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295916691) (lf 9371927890719907987540) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 693635713455046676) (lf 958565) (lf 958565))) (node (node (lf 12684796045) (lf 116553870114827) (lf 12684796045) (lf 12684796045)) (node (lf 140200686117023) (lf 1144016568389681204) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101272265) (lf 1103475377126588436) (lf 15101272265) (lf 15101272265)) (node (lf 17249067233) (lf 8191210140623480274976) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 581639) (lf 3260721) (lf 909831590682116158) (lf 581639)) (node (lf 1368103) (lf 1117012563684425818) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9150620988537844842550) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214430691488) (lf 134703462613062) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 1187857) (lf 3162463) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 139650862661696) (lf 11879702695) (lf 11879702695)) (node (lf 44535388872717) (lf 9150566950839874437184) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 972852292208951304) (lf 1957999) (lf 1957999))) (node (node (lf 10805764233) (lf 13690830859) (lf 10805764233) (lf 10805764233)) (node (lf 9076626847213796245654) (lf 8043645201829859950636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400518164) (lf 8486529217773582450784) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089207) (lf 999880487445594132) (lf 2089207) (lf 2089207))) (node (node (lf 6375596055) (lf 981884780365135883) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 1117004865827602484) (lf 175926223028256) (lf 175926223028256)) (node (lf 999920078253867210) (lf 1103503964563554326) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 828759099465662500) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 3326223) (lf 882806693175001126) (lf 548883)) (node (lf 1297089473536073744) (lf 1144016569262653498) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 4765294659) (lf 7379535399074901999670) (lf 4765294659) (lf 4765294659)) (node (lf 1810645) (lf 1103473179177041956) (lf 1810645) (lf 1810645))) (node (node (lf 1155211) (lf 3309887) (lf 8191327250706466537534) (lf 1155211)) (node (lf 10994520702000933650442) (lf 126455380754476) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933703852103) (lf 9150503897146556252218) (lf 48933703852103) (lf 48933703852103)) (node (lf 107598678076773038304280612) (lf 7305586267904576503816) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812111379) (lf 3342703) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 136353669906516) (lf 12953460909) (lf 12953460909)) (node (lf 7449731147) (lf 8265123239698251857992) (lf 7449731147) (lf 7449731147)) (node (lf 2097390) (lf 8191020978444014092300) (lf 2097390) (lf 2097390))) (node (node (lf 972878685320429704) (lf 94567328546860) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 855787295844221082) (lf 9371900847131911159852) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16577716375) (lf 134699301863432) (lf 16577716375) (lf 16577716375)) (node (lf 893021) (lf 82470352060438) (lf 893021) (lf 893021)))) (node (node (node (lf 1597587) (lf 3293467) (lf 972878685991010346) (lf 1597587)) (node (lf 2885984291) (lf 1117002668079775816) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 9371810780636921724982) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 1103500667102363686) (lf 17114587355) (lf 17114587355))) (node (node (lf 13758734477) (lf 3457353) (lf 118754235842640) (lf 13758734477)) (node (lf 59926672416805) (lf 105565330604086) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527523827993837576) (lf 9371972912422530613306) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407143526599) (lf 828755799051681800) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801122309) (lf 3375485) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 139654620758136) (lf 12550824083) (lf 12550824083)) (node (lf 12396576851988690042896) (lf 8412697194487219961932) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023669) (lf 909828289194442764) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539877081226) (lf 1026915279751708683) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216672799) (lf 1008906378532012084) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368585) (lf 1103489670241091596) (lf 14564368585) (lf 14564368585)) (node (lf 141304358953183) (lf 747685504442744864) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 11074084997) (lf 3162411) (lf 101166881767472) (lf 11074084997)) (node (lf 29140078338083) (lf 1026937269984591879) (lf 29140078338083) (lf 29140078338083)) (node (lf 112713432342661) (lf 8265096208204882935862) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517664) (lf 118759604838488) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1433745) (lf 3424597) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 14698520779) (lf 8486421113790339317824) (lf 14698520779) (lf 14698520779)) (node (lf 16040878251) (lf 7305793433487435923464) (lf 16040878251) (lf 16040878251))) (node (node (lf 12282159251) (lf 1105972) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 9371765739143089799212) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569923) (lf 8486529211176512684116) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 7231862348601457147924) (lf 2007269) (lf 2007269))) (node (node (lf 990895282853200012) (lf 123154631229492) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551866543) (lf 981890277923356724) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909840411) (lf 1103500665894404116) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 8191237162221244547104) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1630343) (lf 3391797) (lf 108863999836230) (lf 1630343)) (node (lf 10847144907794593103878) (lf 1117015861950873696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 7527136375461634375738) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876195) (lf 16442523728) (lf 1876195) (lf 1876195))) (node (node (lf 5435957261) (lf 3318163) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 123158724870216) (lf 12819226795) (lf 12819226795)) (node (lf 100344827939107644646129676) (lf 9150593972437638709312) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1648386740299874350) (lf 8781623031379431981064) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14563860617) (lf 14630469643) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 9371810775139363586092) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 9371981940512506298464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 828752501456273430) (lf 2023607) (lf 2023607))) (node (node (lf 12819112095) (lf 1026920779927552054) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 1026937269984591924) (lf 106115691389105) (lf 106115691389105)) (node (lf 999919527894007962) (lf 1103473178505953306) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 855785095276511268) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 972878685722574886) (lf 1138821)) (node (lf 12953329823) (lf 954868683447631936) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 8264979114614571089974) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701903) (lf 1103489671851704356) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1155085) (lf 3440961) (lf 972885277557784644) (lf 1155085)) (node (lf 12550774955) (lf 12482723892) (lf 12550774955) (lf 12550774955)) (node (lf 48933166964745) (lf 8412670162993851039802) (lf 48933166964745) (lf 48933166964745)) (node (lf 125909316706469) (lf 828747002958528520) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 9371954905720602493000) (lf 13893198023) (lf 13893198023)) (node (lf 2097328) (lf 675616916899020812) (lf 2097328) (lf 2097328))) (node (node (lf 10404368998033136959498) (lf 837764098019508268) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685107373) (lf 9371927868729675431980) (lf 12685107373) (lf 12685107373)) (node (lf 1108007568621060246) (lf 1103512759717183496) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105533) (lf 828753601236353050) (lf 2105533) (lf 2105533)))) (node (node (node (lf 872488965) (lf 3244321) (lf 7969849217236121141290) (lf 872488965)) (node (lf 3422904355) (lf 981896874993221639) (lf 3422904355) (lf 3422904355)) (node (lf 55531042021381) (lf 8265042165009354391606) (lf 55531042021381) (lf 55531042021381)) (node (lf 17114587295) (lf 134701583564842) (lf 17114587295) (lf 17114587295))) (node (node (lf 385041) (lf 3342667) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 119858981978166) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 7527172407557188288576) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941351) (lf 7305703361494888349704) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14295408787) (lf 3473789) (lf 14295408787) (lf 14295408787)) (node (lf 11363716796102272647188) (lf 954857684640104492) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728595) (lf 9371954907919625748556) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7969849200743446724620) (lf 2023651) (lf 2023651))) (node (node (lf 14832378011) (lf 100059182432267) (lf 14832378011) (lf 14832378011)) (node (lf 106115691405495) (lf 900822184887795764) (lf 106115691405495) (lf 106115691405495)) (node (lf 16711950553) (lf 1103500665357533196) (lf 16711950553) (lf 16711950553)) (node (lf 140204310388959) (lf 7969759139746015428640) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 8191237171017337569328) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 1117009264881107028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 9371900852629469298742) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490649) (lf 1103500668712976446) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1695883) (lf 3178841) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 109964048269376) (lf 7449485359) (lf 7449485359)) (node (lf 8043708269824413548682) (lf 8265096213702441074752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973761194) (lf 7453376393276635529224) (lf 15973761194) (lf 15973761194))) (node (node (lf 1499287) (lf 12214255627) (lf 1499287) (lf 1499287)) (node (lf 105015642841239) (lf 7822257251347178405932) (lf 105015642841239) (lf 105015642841239)) (node (lf 46734814781461) (lf 9372062998708729348180) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 7231916391796985692180) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 139646432870411) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751548590) (lf 1116998268757737524) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 104576584816600607743361050) (lf 1103472078725873686) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 8191327234213792120864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205138888510980100) (lf 3522869) (lf 111063023288394) (lf 9740205138888510980100)) (node (lf 100617059360931) (lf 1144039658134208523) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490512067) (lf 8412580091001303466042) (lf 13490512067) (lf 13490512067)) (node (lf 15504007363) (lf 828739306377019400) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288604689) (lf 3490145) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 139651399532616) (lf 16040583343) (lf 16040583343)) (node (lf 120960038027460) (lf 9150620994035402981440) (lf 120960038027460) (lf 120960038027460)) (node (lf 1958095) (lf 5903624713299868942348) (lf 1958095) (lf 1958095))) (node (node (lf 14563942549) (lf 15301640199) (lf 14563942549) (lf 14563942549)) (node (lf 34638576115739) (lf 9150485875051465343020) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967054547) (lf 1103458883646619656) (lf 14967054547) (lf 14967054547)) (node (lf 1693419988264583256) (lf 7231889371298733047830) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14966579355) (lf 918836583665713159) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 1008926169741606964) (lf 106115557171377) (lf 106115557171377)) (node (lf 6241869901) (lf 1103492969715548186) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 101166076461092) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 891802893152731172) (lf 155653)) (node (lf 1318945) (lf 981886979388424203) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 1035951066443415604) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 14832853205) (lf 134702523744288) (lf 14832853205) (lf 14832853205))) (node (node (lf 13490069641) (lf 3359035) (lf 122058139566174) (lf 13490069641)) (node (lf 1035927981061849222) (lf 105564659515436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503843527) (lf 8265042167208377647162) (lf 15503843527) (lf 15503843527)) (node (lf 57731139264549) (lf 7231790284410349322248) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 11879456909) (lf 3506533) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 126457528238156) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 828743704692031500) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563942537) (lf 15436177510) (lf 14563942537) (lf 14563942537)) (node (lf 11585104749883086422042) (lf 9150503889449974857772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16577667271) (lf 1103472077786349576) (lf 16577667271) (lf 16577667271)) (node (lf 1153058410180837560) (lf 882806692101259286) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1204359) (lf 3277079) (lf 891803991053746214) (lf 1204359)) (node (lf 15100813457) (lf 1116998270033264704) (lf 15100813457) (lf 15100813457)) (node (lf 15235342531) (lf 7527136373262611120182) (lf 15235342531) (lf 15235342531)) (node (lf 12913288357382577569822) (lf 1103503965503078436) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 112709673787525) (lf 3342661) (lf 972886377069412422) (lf 112709673787525)) (node (lf 1417261) (lf 14630469684) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 9150566947541339553850) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 7305631303900850290696) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 136354475212896) (lf 3959873587) (lf 3959873587)) (node (lf 16040845519) (lf 8043735291414593568844) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 828755799320117260) (lf 1007715) (lf 1007715))) (node (node (lf 14698143899) (lf 954857684640038923) (lf 14698143899) (lf 14698143899)) (node (lf 1564735) (lf 9371972904725949218860) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 1103466580496564236) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 891797395594592282) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 891806191687614506) (lf 2483134469)) (node (lf 11476983971) (lf 1008918476045942860) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 8043699250522946633782) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018385) (lf 134701986414640) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385055) (lf 3211601) (lf 385055) (lf 385055)) (node (lf 103915728511141) (lf 139650191573046) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 8486403099391829803072) (lf 1663051) (lf 1663051)) (node (lf 1108012517094375590) (lf 101164197216264) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 7084369473998944649260) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1745107) (lf 8265123246295321624660) (lf 1745107) (lf 1745107)) (node (lf 1728691) (lf 8191327223218675843084) (lf 1728691) (lf 1728691))) (node (node (lf 12684894357) (lf 112155286732811) (lf 12684894357) (lf 12684894357)) (node (lf 106115691372703) (lf 1026922976333217844) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709622493385) (lf 1103469879568367636) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153061708849987774) (lf 101165808025632) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 73735) (lf 3178801) (lf 8191327243009885143088) (lf 73735)) (node (lf 1026915284114751620) (lf 1026940568519524359) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 9150593966940080570422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191840) (lf 1103503967650562116) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1695903) (lf 3440987) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 8265123235300205346880) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 8781541966586139164680) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659209) (lf 12885426187) (lf 10134659209) (lf 10134659209)) (node (lf 7010591510958326464662) (lf 7379562415175108132908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 9371972930014716657754) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2040055) (lf 7969885233938512265236) (lf 2040055) (lf 2040055))) (node (node (lf 4228112411) (lf 918834388870463542) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 954875276826345524) (lf 1581121) (lf 1581121)) (node (lf 122610245066907) (lf 1103489670912180246) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 828755800930730020) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286731) (lf 3244303) (lf 828755801064947750) (lf 286731)) (node (lf 1297089473536073758) (lf 1026922976333217803) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 9445602264933327044768) (lf 1144039658134208564) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101305037) (lf 1103500666699710496) (lf 15101305037) (lf 15101305037))) (node (node (lf 221195) (lf 3522875) (lf 972881979022901310) (lf 221195)) (node (lf 90067113590792198824411146) (lf 119858310889516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964805) (lf 7822338323837052616762) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139018789) (lf 8191020976244990836744) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 792721505079361672) (lf 3260783) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702701) (lf 123159530176596) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 8486457146985404858440) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 7453151215494289850380) (lf 16040911023) (lf 16040911023))) (node (node (lf 972865490509791368) (lf 17046757502) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911211163) (lf 8412670155297269645356) (lf 105015911211163) (lf 105015911211163)) (node (lf 14161600663) (lf 1103486371437723656) (lf 14161600663) (lf 14161600663)) (node (lf 1007725) (lf 891795194960723990) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1335435) (lf 3195163) (lf 7969786166841337839658) (lf 1335435)) (node (lf 15101075617) (lf 1008916274136809479) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 8412580088802280210486) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 134702523793446) (lf 15101321375) (lf 15101321375))) (node (node (lf 11610988677) (lf 3260743) (lf 1071965570348154950) (lf 11610988677)) (node (lf 24741897609229) (lf 16643981364) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 9150593969139103825978) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273252903) (lf 7305658325498614562824) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 139653278580836) (lf 12282388643) (lf 12282388643)) (node (lf 53331750395921) (lf 9150539935839179931724) (lf 53331750395921) (lf 53331750395921)) (node (lf 811059) (lf 7010555458514021908492) (lf 811059) (lf 811059))) (node (node (lf 120407194820755) (lf 981879286095626284) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576148527) (lf 918834384642424884) (lf 34638576148527) (lf 34638576148527)) (node (lf 1549291054346960968) (lf 1103475376589717516) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 14093884496544902398014) (lf 7231862355198526914592) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 101166881570864) (lf 4630814725)) (node (lf 15235113123) (lf 1117004867103031372) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 9150503894947532996662) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332555800609) (lf 134703731900490) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1187979) (lf 3342673) (lf 1187979) (lf 1187979)) (node (lf 846773498580123788) (lf 116560715481146) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410416455883) (lf 8043699256020504772672) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755017) (lf 7305766411889671651336) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1252030385236402182) (lf 112159246352395) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 105015777091763) (lf 8264961094718503436332) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794259) (lf 8412724220483030745172) (lf 1794259) (lf 1794259)) (node (lf 958549) (lf 720657309608706068) (lf 958549) (lf 958549))) (node (node (lf 846764701211852940) (lf 116557561364532) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911309487) (lf 900825483422728244) (lf 105015911309487) (lf 105015911309487)) (node (lf 1794139) (lf 134702523645972) (lf 1794139) (lf 1794139)) (node (lf 17249067201) (lf 855771897110446112) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1122439) (lf 3309873) (lf 104465953325118) (lf 1122439)) (node (lf 56628540137507) (lf 1144034160575987723) (lf 56628540137507) (lf 56628540137507)) (node (lf 8412670172896167501956) (lf 9371981917422762115126) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859683) (lf 134703462809670) (lf 1859683) (lf 1859683))) (node (node (lf 1140957193) (lf 3211615) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 112163608428616) (lf 12819243183) (lf 12819243183)) (node (lf 51132727140365) (lf 9371927879724791709760) (lf 51132727140365) (lf 51132727140365)) (node (lf 69826438291535) (lf 74773770665992) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416458903) (lf 14228185172) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651826838) (lf 8265006130714777223212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237829) (lf 9150612004428334268512) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783927) (lf 81370840432660) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375858207) (lf 981884783653765174) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 1144026463994478644) (lf 175926222913568) (lf 175926222913568)) (node (lf 999920078253867162) (lf 134700241584150) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 7010555471708161441828) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3178773) (lf 891813892429758502) (lf 548899)) (node (lf 1319071) (lf 900825483422728199) (lf 1319071) (lf 1319071)) (node (lf 5033730115) (lf 7527109351664846848054) (lf 5033730115) (lf 5033730115)) (node (lf 1810637) (lf 1103475378200330276) (lf 1810637) (lf 1810637))) (node (node (lf 1269899) (lf 3350935) (lf 972881980096708670) (lf 1269899)) (node (lf 11745468587) (lf 136350985551916) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 9371864826031473524794) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678058756990325784612) (lf 675614716265152520) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 139652204838996) (lf 11879686289) (lf 11879686289)) (node (lf 6375989319) (lf 9371927884122838220872) (lf 6375989319) (lf 6375989319)) (node (lf 17181819056) (lf 666609717644263436) (lf 17181819056) (lf 17181819056))) (node (node (lf 972878685320413320) (lf 819749693805658123) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 855787295844155546) (lf 8265123224305089069100) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16577519767) (lf 1103500665089097736) (lf 16577519767) (lf 16577519767)) (node (lf 1711434936395595868) (lf 972859989864153110) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1597603) (lf 3326235) (lf 999900283755282474) (lf 1597603)) (node (lf 2886000675) (lf 1144024265575612488) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 7527172402059630149686) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 134701315325990) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046280383705464964) (lf 3162443) (lf 130849266532432) (lf 7527046280383705464964)) (node (lf 11068532859376786292772) (lf 109963377180726) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119310502125765) (lf 9150620990736868098106) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526567) (lf 7305676339897124077576) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1243039678052057092) (lf 3391869) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 29140480991253) (lf 837764092583641132) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396644407632502292496) (lf 8412724216084984234060) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007267) (lf 101164465651724) (lf 2007267) (lf 2007267))) (node (node (lf 10805797013) (lf 1116987274916986924) (lf 10805797013) (lf 10805797013)) (node (lf 96111964126363120197550110) (lf 1026920777309929524) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16711885013) (lf 1103490769752735756) (lf 16711885013) (lf 16711885013)) (node (lf 141304358887647) (lf 828755800662294560) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221568645) (lf 3195179) (lf 7969849220534656024624) (lf 13221568645)) (node (lf 55528894275619) (lf 1026937269984591883) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377215173) (lf 8412670160794827784246) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600452128) (lf 134705074077790) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1695889) (lf 3473749) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (node (lf 13893198019) (lf 9150503900445091135552) (lf 13893198019) (lf 13893198019)) (node (lf 16040681643) (lf 882780299124572168) (lf 16040681643) (lf 16040681643))) (node (node (lf 1237139) (lf 425995) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 7084387488397454164012) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 9150611997831264501844) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 828753600833699860) (lf 2007253) (lf 2007253))) (node (node (lf 990895282450497676) (lf 125351036878855) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 140200551866527) (lf 1008911876090232884) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584825608357357961290) (lf 134700107366420) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105569) (lf 891800692518862880) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1122313) (lf 3424565) (lf 108864000032838) (lf 1122313)) (node (lf 10847144912192639614982) (lf 1144037459110920203) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736542807803314182) (lf 7822284280641524072506) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789635) (lf 1103503968992739416) (lf 15369789635) (lf 15369789635))) (node (node (lf 2214731785) (lf 3342687) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 125357748158536) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114897932) (lf 9371954901322555981888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584176538181550126) (lf 999873891047030792) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14564139159) (lf 15033491552) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 7527172396562072010796) (lf 16711688377) (lf 16711688377)) (node (lf 9003002018649834406036) (lf 9372063005305799114848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 7231862349700968775702) (lf 2039929) (lf 2039929))) (node (node (lf 14966595743) (lf 1116992772475125814) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 1035944469373550644) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810525) (lf 1103475377529241626) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 101166076264484) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 999900283486847014) (lf 1204357)) (node (lf 1319057) (lf 981890281211904064) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 8412553067204515938358) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701855) (lf 1103490771363348516) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 9887652990688889487364) (lf 3522881) (lf 999906875724660804) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 12885426228) (lf 11745452195) (lf 11745452195)) (node (lf 57729259986953) (lf 8486457139288823463994) (lf 57729259986953) (lf 57729259986953)) (node (lf 134155788370116) (lf 7305604282303086018568) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 136354072559706) (lf 3691421747) (lf 3691421747)) (node (lf 14966972619) (lf 9150611991234194735176) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 7969687071156861091852) (lf 1007735) (lf 1007735))) (node (node (lf 10404369013426299748362) (lf 864785695783780396) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1548475) (lf 8412724198492798189612) (lf 1548475) (lf 1548475)) (node (lf 1108004269683425430) (lf 666609718516678668) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2007261) (lf 765696606027989018) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1409359877) (lf 3277089) (lf 882798990822244394) (lf 1409359877)) (node (lf 11208532131) (lf 981896874993221643) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 8412616117599299239990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371954918371161129118) (lf 1103500667370799146) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 647185) (lf 3391821) (lf 647185) (lf 647185)) (node (lf 103915728511147) (lf 123157516910646) (lf 103915728511147) (lf 103915728511147)) (node (lf 118760746303684) (lf 7822320312737077985344) (lf 118760746303684) (lf 118760746303684)) (node (lf 131407143297191) (lf 855785093397463048) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220741) (lf 3506557) (lf 1220741) (lf 1220741)) (node (lf 1387172460461588500) (lf 981879282806980652) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107603027) (lf 9150611993433217990732) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 891789697402585100) (lf 2023635) (lf 2023635))) (node (node (lf 10403094669) (lf 102258474123275) (lf 10403094669) (lf 10403094669)) (node (lf 106115691405487) (lf 918836583665713204) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843417) (lf 1103503963892465676) (lf 1843417) (lf 1843417)) (node (lf 140204310257855) (lf 828759099197227040) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 891809488611885104) (lf 11074183301)) (node (lf 125905692565667) (lf 1117009265149542484) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 8412697182392592056374) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179297) (lf 134702925938750) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1302663) (lf 3227993) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 112163071557696) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 8412670166292385923136) (lf 1679437) (lf 1679437)) (node (lf 15973564586) (lf 891787498379329544) (lf 15973564586) (lf 15973564586))) (node (node (lf 100615985488019) (lf 12483354682) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 8043618180232095678508) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133264076869) (lf 8412724223781565628506) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 792714905257377812) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846487) (lf 837769590141796363) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751548574) (lf 954873077803057204) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 122610379350219) (lf 1103473178237517846) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 828753601907441700) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188989884648439812) (lf 3359031) (lf 118759604551760) (lf 1188989884648439812)) (node (lf 127005875298467) (lf 1117019160485757030) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893181639) (lf 8486367067296275890234) (lf 13893181639) (lf 13893181639)) (node (lf 15504007331) (lf 630578719991365640) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088337) (lf 3514795) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 116561923440716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713499443340) (lf 9371981922920320254016) (lf 112713499443340) (lf 112713499443340)) (node (lf 1958063) (lf 6051198665889813790732) (lf 1958063) (lf 1958063))) (node (node (lf 12416360585) (lf 15301640203) (lf 12416360585) (lf 12416360585)) (node (lf 34638576050203) (lf 9371846803936382615596) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564352199) (lf 1103463281693196296) (lf 14564352199) (lf 14564352199)) (node (lf 1693419988130267224) (lf 7305676347593705472022) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12819095703) (lf 918836583665713163) (lf 12819095703) (lf 12819095703)) (node (lf 106115557105825) (lf 1026940568519524404) (lf 106115557105825) (lf 106115557105825)) (node (lf 6510321749) (lf 1103500666297057306) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 7305766427282834440228) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 972867685371740196) (lf 286725)) (node (lf 53330676293649) (lf 981886982677020730) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595545776) (lf 1117015860944044084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832853197) (lf 1103486373048336416) (lf 14832853197) (lf 14832853197))) (node (node (lf 900799099506311300) (lf 3391803) (lf 7969876249829001691198) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 109962706092076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486430125394151096454) (lf 8412616119798322495546) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162520133) (lf 7305577260705321746440) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 10805715081) (lf 3457383) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 136353133035596) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5436465227) (lf 9371864833728054919240) (lf 5436465227) (lf 5436465227)) (node (lf 17114718383) (lf 7010429357724455305228) (lf 17114718383) (lf 17114718383))) (node (node (lf 14564139169) (lf 16644104312) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559979) (lf 9371864818334892130348) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564253847) (lf 1103473177297993736) (lf 14564253847) (lf 14564253847)) (node (lf 1040507) (lf 891813891356016662) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335431) (lf 3293463) (lf 891803992664358950) (lf 1335431)) (node (lf 15101075617) (lf 954873081225707592) (lf 15101075617) (lf 15101075617)) (node (lf 14161633475) (lf 7822284278442500816950) (lf 14161633475) (lf 14161633475)) (node (lf 15101321435) (lf 134701181108260) (lf 15101321435) (lf 15101321435))) (node (node (lf 11611021453) (lf 3162439) (lf 108858631127110) (lf 11611021453)) (node (lf 26941055131685) (lf 15033172020) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 9371927876426256826426) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273482279) (lf 720650712538939400) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 139653010145376) (lf 3959840803) (lf 3959840803)) (node (lf 53331750412365) (lf 8265096220299510841420) (lf 53331750412365) (lf 53331750412365)) (node (lf 1007699) (lf 7010528436916257636364) (lf 1007699) (lf 1007699))) (node (node (lf 12550627475) (lf 954857688331354156) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244535) (lf 9372062976718496792620) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769429) (lf 1103469879031496716) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 972862188887408666) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 93465468338218) (lf 4630618117)) (node (lf 12013854883) (lf 1026932871938015243) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 8265060179407863906358) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018337) (lf 134702926594110) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647199) (lf 3244369) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 105565599039546) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 9150485886046581620800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870067985174806694) (lf 972878683709308936) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256632915856606773254) (lf 3441023) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 7379517379178834346028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698586323) (lf 8412697198885266473044) (lf 14698586323) (lf 14698586323)) (node (lf 1108019663920054450) (lf 972854492306014220) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12684894349) (lf 112159514787892) (lf 12684894349) (lf 12684894349)) (node (lf 140200686117047) (lf 1035930175722176564) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272277) (lf 1103472078591655956) (lf 15101272277) (lf 15101272277)) (node (lf 1153061708313116862) (lf 855771895499833376) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 188423) (lf 3211569) (lf 972874283515314224) (lf 188423)) (node (lf 125355399856260) (lf 1026940568519524363) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412634141899923931268) (lf 9371954895824997842998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564941984) (lf 134703328591940) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1695919) (lf 3490139) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (node (lf 59928551710733) (lf 8412697187890150195264) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 909801896888844296) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416376981) (lf 13422878792) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925158) (lf 7527136367765052981292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974708232082422267924) (lf 9150621008329054142554) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130743) (lf 891794097059708948) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596059) (lf 954863182198259723) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 981896874993221684) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245001371) (lf 1103492969447112726) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 7010528450110397169700) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3260687) (lf 828759099599880230) (lf 548875)) (node (lf 10625756967207516225552) (lf 1116994971498381370) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602263833815416992) (lf 1144040757645852724) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1843421) (lf 1103503965234642976) (lf 1843421) (lf 1843421))) (node (node (lf 352267) (lf 3244351) (lf 999903577189777470) (lf 352267)) (node (lf 10994466657705893576714) (lf 123156845821996) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259987013) (lf 8043699252721969889338) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930162274341) (lf 666607518621007880) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 125358553464916) (lf 12953460911) (lf 12953460911)) (node (lf 5302214727) (lf 9150539933640156676168) (lf 5302214727) (lf 5302214727)) (node (lf 17114718415) (lf 666609716033650700) (lf 17114718415) (lf 17114718415))) (node (node (lf 972878685320429716) (lf 17046683659) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 102816351084699) (lf 8486457131592242069548) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577716423) (lf 1103489669972656136) (lf 16577716423) (lf 16577716423)) (node (lf 1007709) (lf 891795196571336726) (lf 1007709) (lf 1007709)))) (node (node (node (lf 1597579) (lf 3244315) (lf 855785095679164458) (lf 1597579)) (node (lf 1335331) (lf 1008916277022687304) (lf 1335331) (lf 1335331)) (node (lf 46734143692867) (lf 8486367065097252634678) (lf 46734143692867) (lf 46734143692867)) (node (lf 140202833862863) (lf 1103489671985922086) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 13758472325) (lf 3293511) (lf 111057654382666) (lf 13758472325)) (node (lf 59926403964941) (lf 17046683700) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 9371954898024021098554) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808136231) (lf 747672310303211528) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 136354877866086) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 9371900864724097204300) (lf 53331750363153) (lf 53331750363153)) (node (lf 679987) (lf 7969786150348663422988) (lf 679987) (lf 679987))) (node (node (lf 120409073901723) (lf 1008900883591462956) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 954863182198259764) (lf 69823216705591) (lf 69823216705591)) (node (lf 1549304248956297288) (lf 134702523580428) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 14093884496544365527102) (lf 7969732118148251156512) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 972878686393663536) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 1144026464867303500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 9371864823832450269238) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332287299617) (lf 16443179088) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1187975) (lf 3375445) (lf 1187975) (lf 1187975)) (node (lf 846771849111306380) (lf 119859250413626) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893214411) (lf 8265060184905422045248) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738633) (lf 7969849198544423469064) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256632915856606773254) (lf 123154362793995) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 8412535047308448284716) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 9150593983432754987092) (lf 1728707) (lf 1728707)) (node (lf 958517) (lf 8191075026037589147668) (lf 958517) (lf 958517))) (node (node (lf 990879889287708812) (lf 119852807651339) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105015911309471) (lf 918839882200645684) (lf 105015911309471) (lf 105015911309471)) (node (lf 52233044189211) (lf 1103486372243030036) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105593) (lf 882793493264105504) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1237127) (lf 3326257) (lf 972881985465417790) (lf 1237127)) (node (lf 56628540203047) (lf 1026943869403299936) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 9372062982216054931510) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 134704670638160) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214731789) (lf 3244383) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (node (lf 59928820162573) (lf 8412724209487914467392) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 8191327221019652587528) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14563942551) (lf 14227767307) (lf 14563942551) (lf 14563942551)) (node (lf 9076653868811560468630) (lf 8412580083304722071596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 9371972933313251541088) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 972858890352525332) (lf 2023655) (lf 2023655))) (node (node (lf 10805829787) (lf 1008906381418037302) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 981901273039798324) (lf 106115691421873) (lf 106115691421873)) (node (lf 999920078253801626) (lf 1103469879971020826) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 909828290939273254) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 900825487650652224) (lf 12953329823) (lf 12953329823)) (node (lf 5033746499) (lf 7822257256844736544822) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 134702523777060) (lf 1826911) (lf 1826911))) (node (node (lf 1400971) (lf 3375425) (lf 891820483728162884) (lf 1400971)) (node (lf 102815948431523) (lf 139649520484396) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453641) (lf 8043735281518988918842) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076771388835266596) (lf 7969669054559328321544) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 123159932829786) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 8412724213885960978504) (lf 7449731143) (lf 7449731143)) (node (lf 1949872) (lf 8781316788803793485836) (lf 1949872) (lf 1949872))) (node (node (lf 1269787) (lf 819749699509993516) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 8412697176895033917484) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1108007568621060294) (lf 1103503963624030216) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2105589) (lf 999881587628425238) (lf 2105589) (lf 2105589)))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 101166479114282) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 954875276826345483) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 7822320307239519846454) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699612367) (lf 134702523826218) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 139275) (lf 3195211) (lf 1071975465952804952) (lf 139275)) (node (lf 11068532859376786292748) (lf 112162400469046) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 110514274869385) (lf 9371981919621785370682) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 7969759126551875895304) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220755) (lf 3416479) (lf 1220755) (lf 1220755)) (node (lf 1387172460461703204) (lf 864785690750517292) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12396644407632502259728) (lf 8486511192379956658252) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007251) (lf 972878683977744396) (lf 2007251) (lf 2007251))) (node (node (lf 10805797005) (lf 1144008871808172039) (lf 10805797005) (lf 10805797005)) (node (lf 96114251527134608588390430) (lf 1116992771199516724) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1777877) (lf 1103492968776024076) (lf 1777877) (lf 1777877)) (node (lf 141304358887615) (lf 7010528447911373914144) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 882802289357127728) (lf 10000375941)) (node (lf 55528894341157) (lf 1026937272601968724) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 8486457137089800208438) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944727638820388896) (lf 16443179112) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1302667) (lf 3490133) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 136351925076026) (lf 3288719399) (lf 3288719399)) (node (lf 14698537163) (lf 9371864829330008408128) (lf 14698537163) (lf 14698537163)) (node (lf 15235375275) (lf 7969876220142187741192) (lf 15235375275) (lf 15235375275))) (node (node (lf 12282224791) (lf 1138740) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 7379535393577343860780) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 9371972926716181774420) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 7231889370199221420052) (lf 2023543) (lf 2023543))) (node (node (lf 990895282853150860) (lf 125351036878859) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551833759) (lf 1026926274868150324) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584825608357357961242) (lf 1103466581167652886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105537) (lf 891800694129475616) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1188959098322862084) (lf 3473717) (lf 1071965575314260038) (lf 1188959098322862084)) (node (lf 10847144912193109417990) (lf 1117018061242564708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736546106405347334) (lf 8043645209526441345082) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789603) (lf 134704670769240) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288473609) (lf 3408225) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 126457259802696) (lf 12819226791) (lf 12819226791)) (node (lf 121509793849541) (lf 9150611986836148224064) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958119) (lf 5534689831825006821388) (lf 1958119) (lf 1958119))) (node (node (lf 10805747849) (lf 15033171979) (lf 10805747849) (lf 10805747849)) (node (lf 136352328261814) (lf 7822320301741961707564) (lf 136352328261814) (lf 136352328261814)) (node (lf 9002984002601856041108) (lf 9150621013826612281444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466164312) (lf 7969732112650693017622) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579287) (lf 864793392365174842) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 1117009263874179124) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321755) (lf 134702523695130) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 972878685588357156) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 101166210678822) (lf 1335429)) (node (lf 1581217) (lf 1008911876090232839) (lf 1581217) (lf 1581217)) (node (lf 15235326147) (lf 8486340043499488362550) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451359) (lf 1103492970386636836) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9887797105876965343236) (lf 3547567) (lf 8191327254005001420868) (lf 9887797105876965343236)) (node (lf 12550791339) (lf 13422362676) (lf 12550791339) (lf 12550791339)) (node (lf 48933703852101) (lf 9150539925943575281722) (lf 48933703852101) (lf 48933703852101)) (node (lf 134155788370084) (lf 693629116385280008) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 139652607492186) (lf 3959857203) (lf 3959857203)) (node (lf 16040714443) (lf 9371972920119112007752) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 7010501415318493364236) (lf 974947) (lf 974947))) (node (node (lf 85232590957989897410068490) (lf 918828887084204043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 9150593961442522431532) (lf 12953559213) (lf 12953559213)) (node (lf 1108007568620961942) (lf 1103463281961631756) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2007229) (lf 972878684917268506) (lf 2007229) (lf 2007229)))) (node (node (node (lf 2483101701) (lf 3326241) (lf 7969876238833885413418) (lf 2483101701)) (node (lf 11476967587) (lf 981896878281670732) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 9150485880549023481910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 134701583761450) (lf 1843297) (lf 1843297))) (node (node (lf 253963) (lf 3457357) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 125356540198966) (lf 97318390292621) (lf 97318390292621)) (node (lf 972888033719779464) (lf 8043681241621995257920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805189808295) (lf 882806691161735176) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1745045) (lf 3539325) (lf 1745045) (lf 1745045)) (node (lf 1499191) (lf 1116987273641361452) (lf 1499191) (lf 1499191)) (node (lf 5704933443) (lf 9371972922318135263308) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 891789699013197836) (lf 2023603) (lf 2023603))) (node (node (lf 12684845205) (lf 102263909990452) (lf 12684845205) (lf 12684845205)) (node (lf 106115691405471) (lf 954865381221548084) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711885001) (lf 134699570495500) (lf 16711885001) (lf 16711885001)) (node (lf 140203773386943) (lf 7231916398394055458848) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 891809490222497840) (lf 13221666949)) (node (lf 125905692565637) (lf 1144030862041055239) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 9150566945342316298294) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345490593) (lf 1103490773510832196) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1433735) (lf 3342681) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 116561118134336) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 8486457142587358347328) (lf 44535388921925) (lf 44535388921925)) (node (lf 15168258218) (lf 7969885227341442498568) (lf 15168258218) (lf 15168258218))) (node (node (lf 12282159251) (lf 12482723851) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 8264979109117012951084) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133264076821) (lf 9150593986731289870426) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800679) (lf 855765300040679444) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128799) (lf 837769595577647158) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588751483038) (lf 1008916274136809524) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122610379350171) (lf 1103475377260806166) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 747687703466000420) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188989885118226438) (lf 3408183) (lf 12348883024) (lf 1188989885118226438)) (node (lf 127005875364007) (lf 11543150636) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486189767) (lf 9150449853951027707962) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859779) (lf 7969624018563054534664) (lf 1859779) (lf 1859779))) (node (node (lf 5436219409) (lf 3391845) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 119860458373196) (lf 1450033) (lf 1450033)) (node (lf 120960038027404) (lf 9372062987713613070400) (lf 120960038027404) (lf 120960038027404)) (node (lf 17114718439) (lf 6124985642184786214924) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563844233) (lf 15301959780) (lf 14563844233) (lf 14563844233)) (node (lf 11585104751532957909034) (lf 7822338316140471222316) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967054535) (lf 1103464381204840456) (lf 14967054535) (lf 14967054535)) (node (lf 1153058410315284696) (lf 765694407004733462) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14966579351) (lf 918836587893719098) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 1035947767908483124) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321741) (lf 1103472079396962336) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 7969849213937586257956) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p38606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a916c7a7077105260328148a4570a1c18c833f07ca0ed2914c33f0501489e32490eaa44b46f446347e1893a01943f052239012032a134c26904e5246649b89190e6148861d48ab0a43f019401f8076a43b46f4434521b87ce0c2290cc6490a6d485e3d386f4a42b02cc167517980ca469c479884f04e200440039178a34f01943fd8827234d484e032814c9123243c44851818196460410851f9822e078c047837d068206648fc9211a34a20ba42dc8f310b5228e48f88a2a41f098c133920d847e0b32458c8951161482e02c82c3241308fc130480b9016032a8c7c37d0196463c0cc50eb819614dc8758808a40f0bbc3895205a3ca0fb2901c105063148068df8208a3ff0c4c166519b847a466a8fec06501da027403c91fba37a200a8fcc117028d0a361be828ca2c701c48b151f785da0f7a8fac08f051947563a491d4a3e70ea41f451f183d607a48a7838123df2514443c937110d47b603280f503ba08240a391eba34a20ea42cc90f10b147a64668895100d479e08282c706314796492889aa3c701640ea47e591e61f928f0c2eb0501477e3bc91dd8f2a248c49b8934a3b7013c0eb51d9843e10223f6c7ed11ad458e1759162a3af445432951d58eb21de2471c93711c5474e17f91458dd61c52442d1451109249649389249023204406548d1926e23428e8c5bd0cc9473e3a7831f0671473618f8336a39707e41f151c98d9243528e3c325075e0e024a0c9431282453a40bc81712621fd28e2c5250c79470e11e8260a36f1d3c18f91b6a38301a4407884d01961bb413c518d851e2156065918d10a9214e49788529097247c42551bf907646f648f87f6a35f01a48d751bb80ce05220a7c067029d46e607f80caa36f0cdc8998380a36b250c44251b381ca0f8a8d8c74f066e45343bc486790aa219c18351af807a01da400c931100143668b583068fe31cc43ca90d9122d1eb63f887aca3531d243f8914e9093023c034823523520a3c42491a192622152423c06923511f9e0ed80cb013e202449787fe8fb7211c42787db0fce1fcc45791a09157203406547e18196202440687db0fc21fcc45591a1a34201ea8d6c91f115546ae42788f3115d46a611a8272a34f01dc002814690cf24c443351a3a346032a8d2c91f1045468e411891f1019053e065880d0fc2208c0a7486d8fce21b28d0c00908e5467e497881ea2fb019c8be519d80ce00fc07a916980ee032c8b487f2a3370bdc0388351050146664878830a2eb45d4423519783c6051a8cac2f706d5464e4978846905b24c441648a7925e229a8c8c0cb101a1f844558470a31f20b48c6c9311015462e1fb83dea3131f6c8c3c83704154616423892f106d460e0659181a2d220da8bfc0d1063145f608b917b819620343f0882302912096412890f109945e60a3807722ef207c8bac92f0fe545ce41c91719262205a8b7c7e7109d09a642780cb0fce2042131c263003e09a20d9c095036545b611a82708367048c0d9516b819621948b4c92f1011459e06880d307c5459603882f722c708f4140516180e20bdc11e8282a2bf1d643d590c70eed457601a8260a2b71eac3f8c9410fe224ce4998794a19302540d943dd8eb243221edc3dd01c60f6a8acc7c90dfe1f0a441c77306e2056c1968368889f1d5422786110ae51fbe3f78882a26744cc4425157848e09243a3511f8742185488f47ed8fda24aa8aac15b06d5454e2168502a2a31d6c3668776a29f1d6489b512ba25622128a6c92310e724dc43947eb924a1fac44d83e8a27b0bfc1f446558f2a195489e89348eff1d443e7877e86e71d441b987cf0f01452e87c8036a293016413251478ec21eb28a2c7f1112e0faa8a1c3eb068e450644b887d928621f289fc65111a244f649b88f6a277087409f81d0a2731d542a285b70c2604fc2ba51378f0e1eb289ac9412267250c43850fb8c261e8a43ac79521f621d23bdc7490ef544c630387a29237246c39848d3924e234a897c1290e8d44b646788e192862382895c943124144a60858318a24f1d443bf51258fd622041a35123924e21d2890c317061e03a288fc2230152074a86fc73521bd44761d087a2a2370bcc15151198c0e134c27d51178ca24456492892711f11a763a9869ca2271d841d58344a22300740198464a21f090411f8396858308fc16082a2a21b16442c4812c8b3f10842cf510ba2163bac24a8edea217441477684991db944261cd83968f071d943c151078f9a0e7c3d151058956124c771510380e61dbc2434001801200140008509092611c40a49101915a43fe4878824a1fb1e5448090fb924e24e287cc24104861d1a87bc7650efd43d6389871b05de43ce29280e8a1e3183427f48eb925e23aa877c60d0a051e163a88784a1db01b40848086a1d724bc461459f8132146c26d45998b3e1cf42cc50e98f2a0fa449a89371131439e39b90e58c2a438e1d187a2a1c31cdc86fc3a121bb18543d150db8baa1e5447090d9928624ca86bc245054543563a487790d26434e49188ff926e23fa15ac2b50f2a218c48a893aa1a318343d150cf8d7a42e2866c5f70bad432e090812b03a143263bc87ab218f2484862c9431281430e3a0873d0d8a1b0417c8280a1831d243ae877aa17f15242a58036a17b1d243bd8723066d42ee3c58325074e0dfa85cc24505e20a223bbc7490eed) (ReplayFast.packedGroup 6 0x204c3f988b125714af63fc92bb907a082a95cc079256f002423852b58c8e082c8f5d1eb23754abe07e92aea567158409a52b18f361c6a957c64f230f23f48c35211a37648440cd52ad91e61bca955c02704c14aa61388293067e0de41ec52a790da0c22952d24300fd4a8e1bc8198a54346f403c529f8a461064243524b81ee12b4925529d882611ca94dc76b0f814a660f1811723754a5e44e8794a52b0bec949c52301d14a46021809ca51f114434e528d84c2090c36f528ba1fe46ea944c7bf05f60f82433c2d510cd4a1e87e8696a50b045c0ed88030ffe20148d2882b107a051c0cc8209067e4a0e1bc83e507b14a068cf8148a4ff1064234527d900649ee8d291baa4f30b54119886790ce0a3a93bc795113a0faa20fc41f083a1d1a938c07724c345dc8cb524b8a1a14ca3dbc2fb0f6e0f82924c7cb0ed618ac3e052438fe6467c8dd523f90fa21c2422c84510ad48ee2fd8906a47324d447d86509183230449a522b90020272911c84d21fe051a90dc77306dd48661498857242f46940a3436da2da213487f919686cb0d9439f836ca35746ac23951fd80760272406c071101947c6038922a901303fc40451c78a32485a8e0c1e722f946de032924884d301a413447ad8f0e1eb28d4c2e523811f9e07787e6a33b03fc930515f812248ea8a3c1e323e11f6e03587daa20b07748ce428d811e0a3287bc0f924954336285921892870b6490d493f85c6490a49ec787235124ee04591fc87bb1e1c1ee49398ea243da3c1c7510f0524de0ee9270829307740a449318a1248e2497c08b247d212616e8848924f1e2c8db491f8f16471a48ec05d04c1246e3c3915e922b1e1c8a34913895a441203bc06500ed01f6032807c80f3019403c407f80ca01fa2ecc7890bb117563c485d48d2b1d2c34a46978e961a5a0ccc08d033109c603482708143022c050428f811e0a3a0cdc08d0335067e046819e88eb01ac23a447380d611ca04ec08b0139132604884c888e301ac238447980d611e223bc06b08ed09d6034827484f301a413c427380d209ca13bc06904ed052e033814a829b019c0a6414780ce051a263c091098d027e045809e8147022c051433b8e9e0cea19cc74f06710cf63a7833c8acf1d342b3456b8e9a15aa2b4c74d0ad115963a68564866f1d3c19b4293811e0a4a265c09109951de63a487788f531e1c3d4437f8f160dfa2edc7890bb5175e3c485d692231e2486643858f160e121c1c78b07050e063c583808efb1d243be45638e9a158a3d5c7870f551ebe3c387ae8523023c148419d811a067234cc74b0d311a463a586908d271d2c34945bf8ea216fa485c9271235220649388809203249c4804907926e247245ec9371179217e49b885e8fbf247c3ef48dd923e2372422c91f1089206648f881891fb24bc91148b5925e242a44fc92f1169227644f889c911b227c446487b913e21ea47dc8fd11f5239e47e88e691af23f446b48c191fa2302481c915120d22fe48a88be916724544594895922a240a3f4c9430fd11ba644a86e8921f225448948f5912a23d246fc89511bd233644a88cc914b225445248f391e62442478c90f11e120f6487883c8fbb24c43ee48439262210a3cac93f0f2924d649e8794923b24d43ca491792761e52484c9390f291cc648e87308fd3245c39846e992121ba200bc7e9002d1f8e3f180168fbf1f7c00b47dd8fba005a900c0f500ca48028b6c06922d9465e08b8067232d44ee309913aa453076c91451e180e247828e6c74f2399446e04b911a8583025c16044db8132136a05ac09301691a7e3a9869ea19f01c4867428180e20a02144c07105110a160388284850701c4141428780e20a1a151c0970545435e04b90d68aeb1d542ba448780e6121a351c7530d451a863a986a08aef1d542bb45738eaa15ca2bcc7550af1021e03680868f031d443c050ed80a643b285cc071217148069008076a453023491452498c9e12b492452758cfe00da3fbc7f7123e21a41844863922a218a8d7c0f7235d073e3ea871a839b073c3d081cc8b7f16fc87b526585b203ec1f38304901349942858649101224bc4618534911f4694447527387360e528dcc63d117715342f848598f921f1a418c8591061224e8d3840d91e6224a202c40d0f361012427c895117520ae497882a8fcb005c3f2884ea31303ec04891b90c9e462440452718222051a937c1f101d149b601a846aa4d708f4133526982a604b2407c4810b39032e065880f121e23c4310485590aa0a4a933c06d00a6021a932c0ff0a16032a931c80f019546e628391b8a453044c0cc51f980d247e22e5c5cb0cd5208e0c4859c9037243c40d480d80ca032c032880d123e208c9148146a4c3125c299525f950a2a0c1d48a96a4bb023c0a7525b914e1fca919c0cb2466202292cd1eb042145b616e916ca4af22a445bc931116d495604b82e901d101ee03280cb101224bc3f9807b000e09a2929c31501d14946074809303a5207e8c4881ea49f230c29b524d80e20bac074524b894614c2924c07f248f46fc108524383ca02349215245868245e2921c1170682053a920c4dd0a6548fe01d80a0a47b46f442b523b81ee143c3f052378a0e019420b9236a473019491bc49708e548d605382d0a45f48bc0655233925e230c299523180ca125c23b522f901a46f403d48139026)) (q (ReplayFast.packedGroup 6 0x74a4dfc2af02c604bc89c8a0313be024c04a875d137e074c2fa86090c1e281c504853d0b4e4e5a4dfc0d7055e26fc4ef875d063a04bc89c8a03028a03641d0833907b227dc438887b10fa24b41a390c10756169c50942afa8b244e4501874d13be024c04b8095039a05b41108a090bfa27fc3cd83a313361e1450785a721823cdc8198e5312460abc48349ff812602540ea87990c2a18244ff8a070f12516c3c28a0ea8b717f43a680990126169c8608f3720f2248c2738906a8b3024c04a816902de0732a2bc90b128d4e562d3853d272a2422a2ad3d90ac5514e37c8718a8a31d243bb89230fa723fc48387250d251e063b285c30fa61e02990c92d0ef1284e50493211425513e178824505055136254868d15e9512e8bb8146a8930baca20544780b602d2a22c24b049a1d1aa21c08f05aa2042a20c23d050550fe08583ff063150f63578476a877024428888fca8730b8c0f688aa9fa719143114fd19fa219143278fd29fa3427c3248fd0a86f1d7c3d55435821650ce0f980e8a863042ca17c1f501d150b617482bb047e0a8a4a0c941124150ae8698778a83f01bca0f5429a81603a404a8396a84f1d743bb542589c6137c78454238e9247748605421a4b611c2a0fc0730b31507629187c0a837040c78754198a12125c1a5d25b08ed0d0e1a187230695505e01d84e3013d50562e984c6a8271af4144541185da0f62a07c2ed063150369128532a8030aa4a0091aea567012c959540b812e0bcc0745409903204d299ac1c92669205e2538561102e01e2a03c1290716432431983daa80b044408b8ef8902f205c09a540382524322a00d22b0fe945ee033917aa7ff078c93d882f03314ff60308036a7f70b5411982a7051d4fe628b86a908e54f8e28d93e2a34707748d1814ca7ef07e41c682f307b123e61c6911a91ef17f432888f711f22344492856b0aca123c3908776a7eb448c44d53f387760cac1c853f1875e43048639136a7df185405981d6a7db19bc34953eb8fa61e8a9f4c60b0ae54f9e17983e0a7cb151c2b942c185ea0b029f0c75127c14f8e210848688db02cc168446388c6008423653e18f9e1e8a9efc05b09f24f7620d8464a7b70c7443d8336a7b3235c49a53d7840a19929eac6190bee194a9e9c6050a8e15d29e8c787120d4f3e46888ff0d224f36395856289e7180421c84f2a7970ea41c153c9885a4c3a9e3c60701664f160d581d4a787056c9e0c7730b414efe3b98368a77b11549ddc5450aed4ee611093b78faa19aa9dac31d07560d1a20ec7410d3e1a74030841d08c94ece2a28574a677134c99d53b18faa1e8a9d7c77302b60da29d6c29b22114eae30b85eca72f4e5c2b253a9837e1e8a9d3c6730db14e961d28392a747181c26985eaa73f18249cf53a18ee6056c2db859aa73f06ac2f6539d88aa1a729cdc677006d4e663cd87128bb318642ec539791ae24ac3bd539591a615929c9c7590ef54e4617983dea71f248c3bd538d8fae1e8a9b2c7c926c94e2e2168690a713050c2bc53878cee19d401b53858b4e454c2b1538383564e062a685eca4a70c34929537f87361e8a9acc5f926b14df6383870526ee199a9bdc70701d14de68f283eaa6ef089410c80e8a6eb08143335373874a0faa9b8c29b0db54dbe0c081d0a6db1e5438e877aa6d719cc34f5369a3ba1dda9b3c29b07214d9637c8712a6c71be43e15361863e0e129afd1dd0ef54d76472935b924a1dea9acc53d0bb5472e179838d23954d5e03488af235a45bc455800d04e54d56049810301d14d4e00e8260a4a3185488f83a124a14d4630385f0a69f0174133534d900222a29a5c417093a4d2692d8472813b010c03380ef013a24dc9a3d19f0ffd0ed616c83e707694d163a98266a687010407b84a900f14d0633c86d8a67f183c0eb525ba4b601e2334c6310a9a17aa331c6690f32198a99ec1e90682051a99dc54d0c06189c2f553398b06065299bc0f3008e13ac0505279854e49e299ac1c70f4549d634092748d731acc35c8746a66718ac330518f811e0b7c8c74855811e0b7c1be8854a6634684149532f8c1a13ea8bac49d0d5a01f4201d17504e50ff620183fd0f454cb62a28572a6570bb408583f706314ca6118921f22ea09c2993c50b11f94c9603781fd01d14c8e1f9831887f70fec3d153218ed61f2c31587c4a63f00ec25184eb00f24c768fd809ea63712b403c93198ffa233429b5317838a1e8a98ac7110f454c4e38787c0a6230fcc1ec530f8ce61a72986c6f90db94bf61ef83e1073a4bf2954c2dd046a023c03488ab1022212c42d92a8a61746940a653098bee2422983c2ef063149be037926ea60b19bc34b53038c221e8a980c37d05be20ac42992ff00220a4a97fc37d03ca066297ec32b072d4bee1df80e8a5f30804879484584660a3c422825aa5ef19e436f444f8b66151422752f58c9e14c2979c41308e14bc637d80e8a5df0e8c16752ed8d4a121a975c20b013e200441c52e9883e11a2973c6010f294b96139801508e54b8e16b86ab0de143ce17d90f2a5c319cc36f52dfa2e204d296ec82504ed4b6e415819aa5b30c7c1bf52d7a50201da96ac4eb013d4b4e19f83d8a5a3059c0e652cfa33e4a62966c64f04154b2e8dd92c9a1fe1f8a963c33f232d083e0ee820ea58b01fc940d2810fe54b0e20c8464a58300d423352bf91fa) (q (ReplayFast.packedGroup 6 0xe4aa58c413091a11c2a57c231295b0b9413954ab8a6252a695088c6a94f148c24354a58f924c4aa51c6790d81528627c949f8836136aa4ec0d101a618cc1f1549b8226066aa4cc76d0f85525e16d80f1115517962f290c8a92b0f0431990c8a927455c14050dd873a4372a48c5d3033d48b60f682e72459523e03381eb102152362f3859ea9170b7413c548983d2051aa43c607099a19a2908c1e3022e4842a42c101010d520e147885d121e1bc2a40d3790ef951fe3688746a8fb065c1c053f387324fcaa3dc071050600b40745479924623fc348547787321e8aa3ac6ff28e71da43e054718dce13c2a37c54528db1dcc3a354678dc6519a19dc72d067551a60ad8773135a51a2990c7210e464c82a35c60f0ccd450e3b683c7228551a62a685eb27c61682a33c4350d9e1a42a32c1f32815518e3ac87768ab71cac2ad8696858319cc97082c10db151862698500a8bf19c434e53dd8d3e1a7403093dca8b719cc14a86da89eb245c45f84f4a8b31e6426784fea5ef17dc30c85d4a47f0e8c05982cca2b3111c22c80369e670eac1f54f258b8e4f4a50dc099012e4bda43ac74f10e9282633884810d8927be4849123066d100e201807886eb0dd44b049ed8ed245623f4c7d70e291e061588f2486eb1fa44c583750f0126fe337874b0fe1265e04c80950c1217ba3f4c9970fd226fa4e9c60d13bd26fe4e989ef13a226fa398c73113d3235c2b147e9932e1fa44e8c6130742517a3f4c7e90c7e26fa4e3c61509fd26fe19287490f16036c06c80d70046024c04a83a1043e074c0e692510bea182409789c7067221ec3ca86e713a11fa631f87490f16024c04a87e9074226fc50489e90bfa24d446b821f03a60734304812f13d926c637587aa93431bdc38a499786ea265c4df89a0935b17042cd49a1934e1d741d089d31362268429e94610c1226b24d0c5a70bfa026404980950ef6248c49588d111f651642b28563040a04bc32b81d50c2a268427584df1e6526fe04980950c2626fa4e6c92310e6473a4dfc3a1247d0dd61ba89bf139a286ca2d54618132025429d853d0be226b2a2fc7552719517619c887b125a1deaa2dc9970eba0e844e9928d1362269c2fe85a70ef6248c468821f28b3024c04a81d3039a18240978a2113594ee6049801b012e00b413382cea72f024c04b82cca72b225443b4a1b873e286a9a5c31d067127364e68960a51b024c04a8613247f04fc0ea49d38742024c04a89d2a3ff1dbc40749cd86ea27344df4f2d8e920ebc1ee4f1f92fe1b244c24a6b855a0a9c796487590ea4732509c92310e64732501cf1f05523fb24efc099012613fa4e9c60f044e074a4e8c099012e1b9450949cd8742036c06c80d70046024c04a821f140607340e99251025e04fc2fa8609138e473c43c887b11ae27344ef8a39144228fa4e6c78b0e9229aa4e3c78b0e92274c4e389cd13a21b9c9ca4a6b8dce1e52510c53d0ac927b62b2853d13d9283e04c80950c0a4a324dfca0f137e48fc5358a21136929ae04c801b012e00b415292e104c926fe049809523fe26d491f85f50c2618543048a5d149a29ac3a6934b137e04bc10f81cc937f14f404c8097137d4d2e373878b27b14c862b292d186724a5e43d88d8a51b151c2f8523f8742024c04a821f03a547fe1d091d98126025c16751438f9a1f12892c39f0126006c04b802d220e41ae9a282cea05f245c44a86909e63143c9a54e538ce21d1a53bc2cf1493006c016826694431e8450dc093012e47fa509d2e11491281e3c5890693ff026404b930c93e71d744f949f7a24a251a4f2c9e5068d27d643d932093e70d1c3bd89e58fde24b24c9c8d7125643023f4c099012e1b944f947858c32175a273c03b00f247ec49742af855e0514049809528b227d43c287e909ce1e643cd89928fd31e143a480d722720abc3c5814501b6036401180990126025c04a83a507b20e8410f9251140607340e9812f0bea18243f489e913de27944f6853d0b4e159446b89350dc627ce97089f28fd31d243c58099012e0c943ae89f7139a274c4e8853d0b4e159446787e90cda1b7a4fbc75d064a0ce491f834693bf29142d38a3889cf139c1d091d89327074c0b181d489cf02643a491390f16024c04b89f713260e8c16682cf14060bfc12889ff140e3cc48358e470f460fa42fa8615113243a443984e7239a271a4c9c9f72272277c5018a07132628264f485a713dd281e50d85a71441280e04980950c1e08840e949df93ee44e43d08a031326286c2d393b91441264e3ae83250126025c04a83a713be40bc7988347040a21fc44081cd10e6226c09783e906720aa44c94a038f4244e44f485a7277227ba4ffc9ff0b4e286c1d389e893ff28841d389ee93ef025c04a8f9f20660df483749df8eba0c941d391428f0b035c4fa9459055e03644ef879b07460e841ec878493eb024c04a816d25a11e1604c80930036025c3c289f5144a26d41d3902f1e620ab49468ff293bf035ca2c9139055e1e2c06c8099012602544ef8205043e058c0b683d903aa1e642fa86150f0a29344fa8a5d144a1d341d38f3120d60fac273929693bf516489c8093012a07340e9812f02ce1e642fa86150c121e145268a6b14ba276429e8099012e473c43c88d7137f15a421c92e114ed0abe049809528b20abc0b38163137e283c3c287990f36) (ReplayFast.packedGroup 6 0x1b4039806f1d26077408891bb234a20ec07e820a9dc301b4039806f1d2607147608ed91d4a077408891bb234a20ec76e80fd04162536324894c8fbb023c11a87dc9dbf010c077809e9db301cc0368ed9030e3b7a76cc07300da244c76e4ed78c264eca76ac04302693b4e09a8819105d2966039806d14b23b4c76e84a11dc5296652c8ed909163bb252cc49514b13b2619f814c9d7f18542bc4e898ede1682743c2b10141100631088f5105107163e881c5030210022b3c8d10acd292e038806d1d5e03f475044019d0e292c7b28e8887f710041fd4eb991523a3e45b84c89d1301b47444e87949601b424b84951d1d292e039806d1d0e292a759c813119a14d2751c8f50c413a1e3e8818103891fb63f6877c9d0b0374012839d21913a0e43d833c8fa301b43e88e831dca3b12741c7d1092e53723e8c07320e601b40398e851d8107160e28617283d19763bc914d0671196607b82d70ae323f48bd87f3000a01da1f7c07300da123c88583ef09263bb2247c49b1d050fbe039806d22163bc20e2c4890fa2123c1f7865d1d0e125c248849b038a15c484d41c58cba3a1c3e8848f07de1f5432c81c50cd53a6e11a82689d234af403b46598912124424d93b10cb2398a743c3ef0cba29f60398a5a908f0b74423465d87de123c3e8848900e601b453e8edf1dba127c76987d500da01cc2b88d910cb929f6036848914fa3654775848b1dae15c43ea865c94fb01b42448493091a3b543ea8a7c9cf725048ea4a7d8ae201b46c9865da62e19aa2b8c029003215c430684648cb715149f44659805200643aa875308d10fbe74387d100da0fbc0c08ec887df1f442478e8714fa037c067807100de01b432e86590cb63b840c085c71d563a446c58ea30f4606fc74d81171cf60b7417182d71d663af475c82bd07de0c6273dc48b00da3afc24480290032119426e8e7b01fa01bc74881dd0a1245ea770ce8700da40143e84ed183560cac1c94a7d9d0e29f43e84e8d8bf22882743c7d100e606047428ee520e53a1603984971dc13a0e24b849d216529f6039806d03023b02247c48f12e929c64918873269529be1a0908894b7296c25684af2151296e85284b1214d1f463e8807300da292e7438f63095e3d9a47bc92311a215aa3e8c7d1092e3d923e8c77f11ed16ee3b285bb0fa2449a47bc06d00e23a0c746848f11ee29cc74786ad0d9e29c47688a6e91ef01bc03688f70b7a063247bc65d1d16124c744448f8c7e25345258a5b14fa01b474580711d063a340398e870efe122401480190b6e1604747848f0d5a3a1423494bf11ed533e45691ad21fe22ac00591ba94fb18fca714a5b8c7e1dfc07080dd00e601bc2d185ab0b4a296c2cc94cf0c7a538c9e94a59891e3b5247bca7d11ee2962a71ca4b29c553ae338869ea9d31d0439d859ca9c725343bf806d29d2538c77554e980da2534802c1811d891f9e04687e69deb19bc3484e9f85c64912525cef51d3e25348028a4b030212c403990a494971dfc52594e38b56169409f8a5aa3471f5ca3b500589363a7c77a8181093a25348594ef5929a3bd47b2c49d1ed93d86439833c9deb12243bf8073005200647b384b109523d947b08ef513023b442db84689deb1b344c34ee983ba3bda74fc94d1d3e3b9624e907e9d3f01cc839494d80e601b474f894d1d823b8625790749db7467c0a34ead8ea61e8a4a6c94d1d3e14ac2978ead095e12b4039807100de006401390271f1e42a47b3818702223f5c0a4882121fe20043fc921f235e401482f8261054a0b1c4978f3e9da31dbca5f4ecd8eb21ea275dc76f0cf21b1a75ac4d30db13ab64a684af095a3a7c5254e9d86820b8c8d14a4b80e60604854494d9d3e14ac3bf807300da25342d185ab0b4a193c5258a5b1d4a18440bc93b2929b14ac74f806d00e63b844a685290a5e3b7c0c081871d0e3a94036807300de3a4c0ee811100e23ab407080df01ba45ec17282dd05c60b5c7728eb51d9a3aec3df83f30c7a0f7c2e6838d24223a724a6c06d00e6364407080dd012202344a68edb1d3a179c31e87c929c53ac605985029d3f122c24b84950a5214ac297848901c20374038806d0052006477a8ecb1b323a647588ed929d21194774863d0f921c4ca7187bf1d3e24fc76854e9892a125c03684930b6e3bc2774c495092e01b42498ef103023a3c74c8ef51dd2061c7544ee983ba1734088921123763a7c41085e7116e131c77454e78752453aa72c39d07bd131e20b84c6a2fb078c8be54e381ba009486e90c8a99f1daca6754e19246537e4398336939b27343be4ec38fae447273dc06d011602444a68e7b09f23b0aa6ec07300da3b0424a8ecaa693005400393489d3301cc037806d1d3212547494ea980e601b475484951d49531e1ce94c6a9b7137423554d98bee1eb2a6bc7f3114e11c29a6d34d013d3bd6039806d1dea42ac2578ee09deb125c24a8ef4a9ab487c3f9826f11f9534e039806f0b394e569ca8336a9a34874183477f8b861d943bf54cf80e601bc2a2859ca447488c13c54cd87562454a65c3e9299322744a553ef87464fbaa63c60903560742a62c49d1f25530e24e8fd8a98318243d154bf80e601c4a5ec6710d8941ae3cf906aa9771fe44568497257152e636a86d70d810ed60ef83b4a96f0b5c13447db8fb609caa5ac129023e0742a59c32b0736)))) (q (q (ReplayFast.packedGroup 6 0x6451354bf875e247c8f787aa9c1f52fc322864f1c1d15962b291dd8e5e0ce284ec7870eb24d7a7a7d1dd0ef93d362d18f4d0c8a193c7e885611e9d3d367a68fcfa13a191c7e74bb98eb21d745dc54bf9c1a192473a54bb86ee39427b5c5a50b4e2f827a6c5611ed6191c7a64f7d840a3df2a55c0f929554fc63b093f0a56b078495a518f83ca463a42ac1e510a946de07c91b6a08703e4821481f81ea207a539c6c914e529ae07c94ba940729ac50154698a9a51a2a4ac1fb2929525e0459496a96f03fc184543980d250e27e9c50b1fa5506607c9418a80f0804a03519d8a1a46728a3c787228d4176049905c9dab044c76a4e87808a3a1a3eec0690fb952460f39490a8c3181ca30546f8eaa51baa1ec51728794b5607992d4a86b0bb4a1a53ff822e4ffa2ecc5f70bb14f1e1ce93c6a63f03cc98f428d85be0a32866c0fd2199250e07d8942927700ec49d43dd8e920f72a00c60928013e1e0fd8f869d631854758541385f2504aa56c3ab12294a261009288a70718249c1493780ce24da497c0ed125d49963e692648bcb07ec2f254758f9251d2a42c04f2909435e17890d6a9171abc3ed5401835617ba9f4c1ab269317b43a28396a62f16cc99652eb811a023c9b052df8a4a4b5e17a80e8a57b095c15c52ab8b8a1982940c22728d549f611e8280a4f7189c2dc8660a4cb0f1ca4c51ed8b8216628f5c2eb050d470e018801d04cd46be1ce8390a24f08f4142510b801e11c213ad34904e943ce3a186c4a14b014c8e15099854e49923edd3490fb5425e29282010f7e18f2778c23529153bb6319938094b71dc433886c0891f123c8854913891e3bb44898ef0891f123c52d50898ee616441b545e58256179282ec06d020243ca821c4ad0c9e14da813c8250299099611f8264a04b151c2f64fef8cfa00da7c6c1f9071a0bcc1a9812307b2472c0ba90c90a9a52543b58596903f078c40f9196887f0134250868d087d3e1e28e85e70c793b9e33f84d10db13abe30783a327613aa63b786c09d4f08f41444ea185360b2274cc2eb05053a568d684709d031b8c3484a738eb619bca3c877894b30c743f84a4b8cde1b243bc892311fe24643c68690929f1abca5643fb8c2a075a00cc01907f601bc0368e991d290fee1fd801900de125ca62494d8c2615e23e8c5f90a7a158a1f7c9230bf214f47c341c58f52431c3bd4063846252da00cc3fb038a1f441f78f8d003229640c3807100da018c5258ea1129a01b403881871d4207747f7406387de16f41fd81c50fa20fbc7c6801914b2125428481870b46044403185c31d52077407e894d2376253c53991a51d3a45ec41d82d7042239f63f5877c94b3061c088807100da3b9c7578ea70a1e105c0ee91bb105222c423c86ad1dd9006652c83ef091200a400c8e7d0b6e119273ec3ef14b23e343e88187038a044403684dd09f239f47408ea703ba4092740c1c500863e341f787d1030e03cc75481dd129a4baa73ecf8d07f601b473e84951d01409693e8edea00b1cdc39985a09ee307747b84ffd84c21a82280c6150a013fbe10581dd022247aa7eac33f27ed29667c68a589f471ffc44f84c89f1b0fec0e283ef0fa2061c7c680f5007a044496b4f8d892e530a7c3c8d10ac50fbe1f783fa9efb04bc0e64f7181f645ea7b2c7c90f453d8e39e874506dd3cf626e84649e3320ec1054ee583ba3a4e08891ba94fb07841054a6f83d646ea1fdce9300e60fec83a84af20e50fee1fd8a7d1d2526be9e9846487f7061c1fd481983d6051a1fdc3fb1d2601cc7ea8073095e3f5a1fdce9300e601bc1fd881903ba3e342578f8e90333a4c0e2807300e201bc40c90251f1a41740888ee490333a4c0e280f500e601c4257894d041620ec8de8819235e409a40cc07320bd0fee4d78a6f129a3a4c25784a3038a03d401e812f0912037c06780730052006479e811103ba0fec1f9820b10760c6440c93ef026a155c2329098929b18fc4a643fb87f63a4c53784af1ec6071479e811101ea00f409780df00e63c641f28f650aae184c09a81d7102a206c8f3919f0ff24cf490f8ffc9ecb12240e28e9314de128c2578f631e7a044478c83e5025e037c06780730052006484c846527de0c627b1c07300e2409a79ec07300de3e3a78cc07323da0d048454a6f9d260714039807100de41cc8128f8d02223c641f283f314de47b278cc12f00de01cc7c6811101ea00f424480df019e00a400c831927de429c254909700ee11943fa855725bd3b9694091ae9d0b181c27f43fb9d2607141fd87a10f36199c31f80f5007a01cc0378e8500ee1fe441e820b03ba076c7b84e858c4e3a12748c09b03990fee1fd8e93038a3a4407a803d01be0374039807100de40947c68fa303ba480493883e5073a0cfc1a083d921110fee03981c107f63cf4748c94d12e926be0e2812f00de01b40c543fb838a07041fd8e93007a26bc4a6807100e6409406f80cf004e0e741d183a10546410c748831920b93a4607a803d280126be0ee80f51d210fee039806f1f0e3e3478c894d01be01cc0378027073a0e8c15189af1efa0aa415683fa9db31e740eb43fb8f421e7c0398ed907f63fba770c11124f53b760398019004e4d1470e4ed980324aaa1fdc0df019e0fec18c4ea581ea082a749c07300da07147608ed91d4a3b847498edc9dc707741054e938c7e) (q (ReplayFast.packedGroup 6 0x42722dfc7cf0b7d58f62a78746ac7745c4454563991c2175a89fc4330a56169489f87d091cb239446987d0ac6f016c0ea5635a2b21a72b19c69f0d3a4576030915d08c94f9e1cb93e707254dbe0c3936eac6318549f0562f8bfe17f45f2562d920e25143d4562b920e25143d756298c2e4e0ab13c6712b5557b60cb95ecac4b1c14389562385f20a02b10c701224156ae2408ea89a4f0c741a348d5ab56349a45fc5a5086614ac2b184f1117e2352b0fc4330fa1445e88b877aac3b14f4488561b83a2075408180b4ac33056c90d4d45803e00d42324d279a4e17fc2fb8d249a4f349c2fd8d44a6db1c84a2a4e538ea6394a9afd36d10f60cdc394872326bd1e1629e87848d9b2c443668aeeac2f18cc9c1561588961a82b09c67704c153d630a80af29e958466a885ab1a21583e63285a5187d4f666af93d8ac1b0c743ae8344ac1718543a991a29abf17f42fc8d5e9ed7582c66d4bdf9abe14f46a74bdd97ba2f8460385a517ed2f765ef8f6b0b562f725efcbdf0b522fc2b05c5ab1979314e62985a9187558262fe85f919c9008e04a8023211954362fe950ca25b17e48965607ac0a0e426a4c5f71a9144ee3ac875d0eb631b2847c613027e44eca2381d49e9f1d247a7508d87260e5404b96049f97025404b83949f8f3f1c847864f1f953f1e32386451f8d418632490609f933f248468649212558161988333006d580e04a809303a9580610e81d702020632affc677049d57f61e08408a6db24b49b655fb85ea1f0aafcc13522e6082aafbc7cd07821f12a38c7531ec923064609470abeb184c98b55f38446102aa65d4cb0f5557c63a990dcabdf0c743d594df128941360cb85da90c3413443055ed840a0742af5c32b07a20e4aaf4c32b07a20e42ab3c75d2acd579e33886a0abcb4754a92d0d512461cb4a6f53958e464e5281ad5250ef940c649690c09f6b40c47da86492069578e3728a72abc3095c5474c058ee219f43a34bff980a17dc5ff55df8c2202bc22e8502a5031f5c94055dd8e924d7aaedc52b0ca157663e490dca6d31d249b455d78e860e428ebd1d70ef55756195946eaba717242ba55d181f6018aae7c3ab2b9a193432083eb29922452ae6c3ab218255444908643218a2452ae5c61911ca251c2ec95c9a29e4e960cb93a4ab8f1d3c9ed55c5875643a2ae1c7d70e25314662885f718a557065c485f7171556fe3a78906ab7b095c58747eb8fd61de2addd11728c5562617f958893d31b94483490593d22412542c257150956e62fc860117cd22be47988aeab6f0a0436355b590f656b2ad9c5a5086e158aad8c61523454e3e18e8919271d56be21c93ceab5b1c8c19b4bfb8bf217f45fd55ab8bf218042fe8d309ac317e42fe8d60ab53169c63055a78c1a1982ad2c73f0e861b024f7c74f13dd4b46968856aab47007c8f055a1840a4dcaacfc257239319bc3ad91c8ab3b169c602539b8d461a7c22f939aab370e9489e55998dd65602acbc7870eb2559a903d2070e355656336959384a21a7a49cc5c31271394e3b98e52a8ab1d34a2a559184ae558eab190c0a9c353843bd5579873a06acabc558f8a9a56363b9815b0b35562e3b9815b1359562610283ecab0f16a486055858ede12042cb55838ec61d2c36491deaad71d6cab5558185fe1c5aabfc5a72acd55f612b957b863a0cda9f4c609073a4fa2741ce830f293ff601a80211ff955e62f695778e6e1e8a9edd3db0f2955d61cc832b07760e4a7fec42908363ff2ab9c3ab24ed55c617f82c8a643169c2b2d3210ac953b69e794ecaadf147c38c556d8aaa06c42f6455b8ab6158aab5c6c90ef155a63718a72a3bb47742b455678e9e4d7a25ec4bd00aa1302ab2c32b079e0e4287ed0fd0d25558e18e94e0aac3473c19c831d1839557e3668b28aabb54943bd555b813242fc2b98575083604ec01b555981ca0f82aabc721226d445632991150eed55563b58746a713184422e938898171d243a58c0aaaa70e9ca7f4a35803228d2518c0191461285e00c8a16aaa30eaca7f554f83f20f7aaa6c19726c14e162d393850ef9552e0cb81d2aa9311447585547a40a1deaaa2c15b23d9550e3b083ab0f55550610a80e8aa7f04bca9ec19703a94e1630a892311a24e12a9dc8e712921ea2a9cc7d50e2554de3b786c6a26744cc96c55358752475489592d8a29b473c8a691d4aa6710a4a98c41b0d3954be126823f0d3d4d763ac85a726ba548aa7ed4fd128d54b62a88036aa5744d43d545658ef6248c43988d10ac954a6a70877ca9e71e1ca79552792461df29ecd3d90ad141461e78368a09b448c19e4fbda09a3ef43249050aa4b3d8449155238a7a4bdaa90c0370666244e2a88746891f123c489512d8a7a44b49ac551f8b461662896d12d0ac554769e78922aa371d0493455198aa204b2a8bc6191cf554563678e7aaa2703fc91955118faa199aa87c7330f4554362d3856aaa170c4416853eb8ea24faaa84d1150ef9541e9b091332399541692982d0aa0725043bd4cb1875232c2a80c0610a05114e2298502a6b74d6c44d4a7194e24302a7fd379218153f649291d4a9f71d243a68bf6a9f307bc07454f786261fa2a7ac45f0a0553ce483892323a953c61d48926a9df1e1c48394ed9246518a4e0c0191381538e2d285a71a3953764918776a98b063c25d818aa98715ac94b833c944f) (ReplayFast.packedGroup 6 0x259aa7ec2f9050533ee3ac9640996b1ea43d7875f196a0ea467d41c58eb2071232cc0690cb130c663f83af18614f060d485f0a17b0ea489b91ef070542ce0b7946506c9263623286750d3d258e2fe85ff1a5d257689c93de92a7069410a81d0891f1bec4ac8299052a025c14592fb0ce6123c34f942d05861a7c128869d131a42cc4a98963226625724c6c98d2167456483c80e9010a592a83cc1a1026e08540e64f37a2b235c63b98551065e1d1a247c95925f6123c9b587cf10f350b438d47578f5635c43d4448f87461bec37b895905320a5497d86730eae1a7434f8061089a0b0ca53844d012e21e450b806d091e259a50bc613217e00dc09d857490f3184c2b781d703aa07bc8648025043a03a23abc75307465a9c37d86f712b21b5414a86eb25f619cc152869d0d3e1074161806108ca1064208942d04a24444145875710f2331c62f8bdd142e3cdc8998cad193e3dae2d28c889e6f1b348998be18b52169c6424a1798be0a2c38d87991e6e2f8450b4f3797ba3dac663487980c2119420c8411285a0944888842d051621e47a3871b0f323cdc4fc8be1984205e40be81d3091e065c644950717c13cde46a8759216527e679b904f20f241f407884e30a0e27e2859c8f7025e30827a3cb330d9a2364676c7d1163d236646c88d710f624ac85e8aae9843075c0ea8215219121e67a39067215242c4078850f13f2138c859475791aa01842328419285a0944888842d0516168c38d87992ce2553c864821503f607dc9e081d70b423084097875719da23dc5568ad710f22ba247bc77b11ee1b32676caaf2aba2cca610c3771842414c8388fc507ce33b27b5cf6b2d6e348e30b94fc98bf348c62f9610ad6f056cac685990a9e121a90dd0970c7a07fc90d56b182ae0632b50d6a1193d35c6aa183a91836186460c4d678f5e50dc6b386191ae15a86649843319115a7e10a8202a2ab1dcc8aa560f9972541c60843ef8efa5a7c1f796a09e5b02cc4e34c2198423cb2b05c15b06c921e61d4831f10f14546b078c589ed754d41ee83ab18a6169c60b4cc79ed6331c67085a519e53dae7b585a90b4e3302691cd231ab616946ba4c5f8b52169c68d4c21a27e30844a2888718be316485d8c9e9843550c6108c6b8ebe31aa62fc88711a21f4465290bb18bd3086aa18c210f5544fea31960b12353cb689f8ceb18535ac4a31892311a21f446148f2d18ed33b667f8cfd1992338c67683ef22a15ad61d4837e98eb31d41d78c26ad670eac610c3a918415ac66138f2d18e921e619c887110f246d446b837f0ad6327a9e0c161278133ae675861919e544fe46a94fd227e33cab57c881128d582eb0589230752234460b87d118315ab608f81210e8d5aa683d8a17082e41d2aa0c21d2a8159c60e9817b03a9285e83d907520a63ce483f850f01e2138c4fcc4c92ce2028a4e0c9c1146a006450b913313f10d9e1b7836702ae05b40b390c903995a9630485eaa26747341d4913292b31bac97d83a30ce61d4c36f80990a3e1a7434f841b00c2094412e86f70dfa0a0cb5484db0c121e8c38882cd12b2029c01b80e90352155431a85ec92b318244a989592d4a26344b1801900e601b44b3895d09820ea49b78197124d5aae50991d492b326344b189592caf595caa156a98746185498a923ea27f33546758ce1227e331ab53c60f27615a9603780dd07be0d92a98c5550bd94d262d48bf8a5f70e8c339829b0db64beca9881ab0c124d241ca82fb0f7e080497e5531ad4a19cc14d86db0dbe147ca9884daad4b19cc14d86db2be21c4491f54fda9fa3b32b51c39103461edab50d52917f15a7ea948c008c5b18b4331567f814e0b32b05c3ab12354bee3a9967f2c160a6c33986df0db6147cb4e83a30132136c01483bd072a068c37e80e8877b0ef497d569d8746029c18882ccac7314f42fc9638ad371dbc36155e584ae5792b4cc1ab0be15a5e06980d107c15a56110866a8c5f1984335862f26ed2c6e3e88b1aad27183c1ce93b0ad230884b45568f85da0f82b46c3ab07d1341621c8d04a66716f4999568b8b724eda999c7cb26655a263139382ac7358e449956878c2e5442b42c39d07aa068c1c94d05886e3412383c3d30e0e1f0a9bec7cb0c1e4df43e055fb87a657ec1c856838c2615d2b40c7d7081559fe30491a2acfb1a3c3e8567b8fae44842075395a72a1a4a7f7c76f0e8e19ec7f745798dca15e29afc74b0dca4d7ab3cc8cd107d59de29e95c99246248447190c52b92175aa81c7592a052c2e2fe8b0aab9b0e740d595cd270515e63a5825712122404891833d066e04bc396965b0af1573631a93e698a317dc62895cd19b159d68f48530a6bf095c9af56738f921bfc3895671913e1ffab37c7c90f852c8e3648b22a71f1d749c75297a52e15a2b36d5f301d159ae21c84371a0559a612b8aa69ac335846a85667960217ec58b5665815e0feab31c257152d59862fe85f71a95597e0cb81d08b8716d49d943738b860dcab2ec7211221596e216869698a317f462856598bfa5702b2bd1352af5218612b8861057159563af87acaca717f42fb8d46aca317f42fb8beeac9f1694b26c4370fa1592e10e810cac93059c0b681d0a52701cc949561d91ca5872b23c59b0b3a148431e56458d3a590e0308260ac831dec86387aaac7f153caaa442b8a9e11ec215509d8e92))) (q (ReplayFast.packedGroup 6 0x289a7bed1d307d13c9618f88f6946b453418f96dd1efa23da513c367131a289c51a845b21dd28d6513836720c204fc7924a27944e28d41b386732dfa2634b1989d321e253d426787530faa1a7c903826126ee5442b19c6732c65289e89c8a26ad8f2b5c574912d155941863a996a7073a40ae33990610d3d289e339869d06ce1d4cb5386732dfa5bac4c6842d22ba43c42698a27155a2ba4b7983a9165e5b3cb639437119e1bac8da902aade70e7456b4a27a1e2133c26989d30ea65a9c3ac877b1246234451393990dd61bf40e293772d0d4576339915d0d3d5bc615383e8addb16f43138664994f1e243c58ca6adab4824b66c6f70db55ace3919136ab27564c8e654c3854e4b62896c3a9226653c48e6828b032e21c436d85ed218a427e37586170f5d23066448bc9192614ac3a786e70bfe2302830d0932dda5b6c11f96f286cf44e41b34cb588c211341ce96b9013232d4b0296ed03560e5a815c6db20530a2c96c4cb581320a84b0290bf142e3d1c2b796d492271dbc4894ca58ce61bdc36d90d72d3531fe04a8097072d2f7e5ef8d4f0bfe34b25efc5fd0c0234e21b3c36714625bac4c686731f861a7c34e84c501324f7426984cf04a2591421680612412098436d823d0dee1bf45ef8d6129865bc409781972a8207325efc6eb205231fc5ef96b3074a58625efcca520c22f7a63fcbdb19d631fc89a8cb4a0530e741cb819720553df60cb8f7c9fcb427c8434781a0521e047f2502b962644b458e4f27940640ac79382b11fcd258e4b18d510c0234ea816d0c903a53d1e04c96f69e5f18f47c38f2184020e4a676c79b0e292d0e2fe8b14855b2d0c8168f2f055a3fc25a1cb43054e0ac47944b439e420aa47f44ac787560ea45a148f787520e0246cc7a720111d5e5b485fd16d90fbe0e9817903a90d9e47b96eb131a19cc7e1869f0d3a4f741288d132c8a10b422f84d304c2482438d8717047a1e6c37586f719da0e941c883671e8e23641f78ac7063e5bfa1b3c3a527261d640e28921218a5b341b3875699db33ec7a38ced0ef95bfe65387d1194128ae2fe8656944f289c00c87d1145557c62fe85ff1995428606680d90631427e84f87a7214148169029392aa6358448bf546d835254c28bfc54d28d940d68dc85ee9853039cb8248f7adfa19cc8bf94f511ee1c4434f92090db523deb7e917f131a5bac33996c50a0610b427f84d322523e7caf88aeb11ee1a7c1288d131e8e23648648ac7039a04bc81a48f7adfa45fc4c696eb0ce65b1427f95f115d63b1c3a987a309a644a447b93930eb2248486293990dd630a43ab56c585d20bbc36d48f7adfa45fc33988f70e221a7c36d94f5241123deb7e917f2be22bac47b8c5189a63f0a575c67329d61bdca1686da91ef5bac57596eb2d8a23dc57185fd18a15b16b7596fd22fe57c47638673131a30a634f96451a2651241b3c77306cd23deb7587592dfa45fcaf886731f3e263434f869d1a2650b421690c90db60734375812f11ee30a28bfc6730ea645fc3d1871127ba4e9a8bfc39d1f11420617482a2a0c3359c4a288e31626548c58e4fc38ce61a7cb7c96b88d9b1b342d385a915e53f068308fc09f3f038c8bf4f89adfe4daa763d6c5281d207e7e18ec7210241f47cf8f890c92207ab84d6ed2e0f482433996f8ae0b035418c52d5808e4b52b75c7d707421d4cb7587a2ac8b1d0c1209644add71f5cb7596fcae070c4cb80c7d70e355bfe33993dd21254d4e0fc90c89a2700c49a94d099a12344ab7ec6730c2a18249b596ed2df74824b7cc0610d395bde20d8036adeb136c28e8598a9df1d24a7756f381ce0a8a689d1d51246238c58685a926b2344a684d1d50b4e16ac49295cb1a115bc66ad912d1ad15bbe8dd800b11f95bb633986db0dbe1becb6dcffd09b5590618982d0931b59043eb83a10ea643ecb2096db2dd21854351805b13195b6eb2087d72dd2182430a96db2dd70c4c38d56db80b2098433b96daadd31f5c1d08eac884f109c26d56dba416016413080352db61b7ab73c67312b132966b3894510e6238c5568b25239a4bdc6524c5398a616ac61f4c6ba26e245463554fb8e9e53eaa88d5112d8219aab72c521090d5b8e1b78376a76b1d849da56e199720e9c63756df840218f407383deadbb0ea41f55135a26a4732b6dc0b501aa136a849c673274e1b7c11f96bca0cb13649d34fdb9fb6424c1f39064ac8319ccb20869cadb306942f656d7942e04ecb6ac39d2da7069c096816f03a15b4637b93a6987f30dc61d85a7187d5b3e4a2894711a224949c996c693cb1d644f29392ad9b2b8c30c8ae0ad971dc4b08874698635acc61854c39822530c6ad56c98752304a910c13f27a544fe01e8078958b2b1456c83a715d52b1e5fc87d118012ace5639221156530a689f8c28a0ab151cb524f6b998e0ea4b308f6b19592f865f08b0d0b56320a81dd0551ffe0a9c81d566199c20ea464f4d61acc23582093c36b024e1d1ab63cb1d0fa22c4a676c92311a233b458a56c581a603441ef56c3892a12bc76056c18af6160487c56bf8ee6244ab20c95d2c815af636f86fd05455906b20805b2d715aee5bc85a716ed5ae633986df24121a7ab08c32d2c212dee5bd8b9f0b4a2e42b38cb5f07522db2b25c54d2d4959069b582c30d3625664ac86daac230cbc01b4ac787560ebc56349678032) (q (ReplayFast.packedGroup 6 0xe061928380ae7f21b44a1516b85b645aca5b573d8066119a8fccf071dee3be477f91f91e0149660ee9259028d5cee16a8308a59b22944034fc980a61a741334fc781fa4b326bbcfc71f9135ae12282f10501354e6b58d530b4e35dab96d35708e609a6007801504d14bd624992f4915f22bc37846518a321434328434980ce01a41a452c986925cb403392c8ae73134c9a8573785f20a1ab9ac3990bda17c428e841b077a4232a92c15b03254e56a92871f27295496a928778a9a303dca688078a71f1d3c9c757338a0e14cab98c61729995cbe33d84830d8951463a594510e3e1c7487e572d868a0d240f491baa8af515c89b572b8a3a136ab94c7450e7e166a476c621033620b447657278cf21b0ab92d0bf0ae555beab786fb0db15c8e26c85eaae4315442ce5681873e0c4cb40571f80c23d1a4fbc76113ee24528c5c1f3231548be032922eae3b1e742f6571b807a044c07a900b8336402c03c571983d63a4ab8bc51529615c5628494b0ae27025c17880e8ae23143c20b8470ae1f044c0ed819a849b0a8c12686d8ae1b191c0f08ea4902f00f440b570b87f20fc43d157058ac210f2b7fc6730db55b1eb638898adfb1be436d50258c0a4092b5bc1df2d6d5bde07b8078ade71fe403c56eb8cf24dc2b70c74507254c862fe9320ad9f5b3c1b756df8a1a081c919547d864a51f2b6dc5ff120d5b5e07f83ecadab0e741c956d1898a1b62b67c3a52a055b1e44396b8aba7184c09f95d2ad730c7c1c056b781ea08248df8078ad53065c48f56a58c2644728ebc5fd0b4e475ab50c7430e760daab4cc325074e0d12b1ec6f929ed4d9e1cd9366ac674dc414d95d6ac1f1e6c38882d0abfb1af4a7e4a6b8a1229aaa5bc2db296d4cb63e6932c8a0302cc28055b98c125a6282ec20120b93a861cd8ea09d0f03c4743529181de4a42a36c60928d9329e3c38ca698171d3c60551f185d647c252cc74f14b1535603494d49013078440451c785ce471aa67c331235d292e3a58a4a9d3b01a474e51c1811a47028d5c067299d253e35791ab129d54ae251804100f1547e42687f900ee001c139542194d6125c87f814900260014a105511811a45f2a85c053229527a63a589e88fa71d2c3e9430b86220c2c07454b58bf62422a0fc05f08c94de69bc8778a6f71c149bd53e585de50c29ebc3cb079203a2996c3992bf925064a09462a4d3186448a5221814e542a8aec095013217c28a8c15f06d544b6b0896bea1df056cac68745277d423e3808ea8a0cb1c0c38b50618e7a1cfc0965039815213fa011c39d012a025c06b80d925fa008a7b5d605006e04dc0d385511ed540b608080b4889b19d4226869c88c31184666860119b140ae068821d2059314e3048c52a01720b43fa4fff8d761d1a7fec6170cc93cbe10083de98a75a942f8866903f603a251ac7710d89289eb028a269463314c8a848d99ffe236480540e1a2720382513c613217e5b5c01b49c18cee097434f40e181c2270437b871693833cbc57580e092b319c49ee96d0891f1ab457b40e1add603842478f2f26d619cc4ac942d144d263619790c8891f5bac4c680e10746123c797902b05a2097c12882cd047e025c14589c1146219cc14a8a350a9a3ff436a85f1032e5b1cb074a3581c219ccb7593dd1469123e070902b2dd61e64304848f0e3140ae07096eb26d60aecb734cffadc233fa513cf2d13f31b5438b49c193f23cbc9b580e104ba097c128861507465bac4c687530ce6256414a87a30d3a0a2c04b844b138200dc09b93ef28b255024fcc98d2dd603845138f2f07464dac12f82a50ea619cc4ac82952d4e1a749ee8097285a119451a88bb0cd200a42088419034a550407481d7021a05fc0be89f90d9a5aa27fed3a720ca135c2a680372a8206a409b8155296a04b27dbc037034e42327b5c15502593cbe97d80e09a130cac8aa4a27944e4c3a65ac7732c79329609b9268944f5bac30480e1144e106c51a4a27944e038251ac48f274d289e232825f26d52396472952281c30384a2f94eb0ce20184b6a4367875254ac8e640e181c21f541b385a32dfa5a52501c6fd2d8a1c6248ec61727ae0faa460d5b917de17ec5f244618bf217ec66540e186ce168cb7e846101c2230462f40e188c20d9c2d196fd118211843398fc309a61a74230844b08be5bac070898d2dfa0d9c48e8f6b16f62be451885a30ea619cc7e18099099e289cb0896b72d7e5b7c31e8f472c323e7c10a90d7047a280c7db8b250c9e40e2513c3db06ee4f8c834849320d924762d18a271183116c996446186ce118489c8c5e88c30384b7583670b465bf44c68461123a4f946638bdd144e15345bd87870ce61a841289093225a131465696a11181289e6638bdd0d9a4754491892d110e227451a8be0923b11841b385a324424572230d02b01c30d9c33980e10d3a117c22d96b909a6317c07086732dfa1d4c1ce87a306ce168cb75898d08be116c22596b901324f8c267846114625814797951f2d6e05540ac8f4705421b6c3db839088c3331c1ce86cd23aa24b444e846103a608141f58967074a4232230c6cd013213141ce85a3032e3e1ca0f96051a110386b7e898d08c206ac07044618ce60e740ea84610d42443c48e4461873a017cb5c8ffd211e1192070d6fd0ce61a748ae8461196a5ae407096da86cf1d4c1b39693194a) (ReplayFast.packedGroup 6 0x25fc36585bf12d1596e29d872b2cb62532b00c39b057e0bb41cb81f901d157861d1966cab7b19cc019829b06664dc497091090a3e06c426d5505812e026497054df8c664a6aa4ac79d0f2e16f433549879b32261c739522185f61b6a381c70317ed39a625484af093a3984bc98e6a9c13133c36c4987892e39b2381c43917d50ffe39c879f005a025c00d809318fe41ac1ba401987fe1c0c00c8e5687ff168ca6940199c1238e44c385a3025e1ccc39b80192c02167423e83fe9ccb23fca6f872d0d29397623e859c9c8b1b8c9ca4e4187ea4a2200cc9870306006471c87030ea236646f68e45007a044407b8e5c9c1338e470489870e06168c39987510eaa1cdca698bdd2c0216742cd85211c82060c7328d9887ff1e743cf810b2c060ffa732c03d0e06261c71c85a329a61d44704875517ba580439987370b3616742908e41003237b40888e7301f2397603c87f3233e5e3c0a58e5d067e0fd41bb43ff8e661ce43a8943507fe4934b7140199c7238244c387030b461ccc3a887550e6e122400c8bdd2c0216742cd85211c82060c6cc84ad1ce5397e088814a846f08c411b83369c83168c097879f0322041ca42979f010e385c00d80551c921584a8295bc897f164425f4e39930e05b43818e569c5f142423b4e098442261a4fac75d13ea55ea4c3c5a32f325e944c38751154e169c5564987af4a15842d1812f2f4606340ca87030f3a1d4c3cf87510eaa04ccbd68377130e0f940eb975d2f324884a4a93ef014e02b471785911c1210642354e099cca38246c781e1240138be03785a30ea61ccc3cf87970e6e165caf08e1b1c12363c72f920b058e099c07a8e390816390411e849b05aa4be4717948b1cd157861f287530f3e1d542358463006a122413396b707e63e3416454958ea6098c71352218b460634bae81f702461e7c3ce81d7130e1d440ca837700de1ccc3cb87372442102ca4a95e10b2e4484bcdc7352f3557862c895e0a92b1e7439987390f3e1cdc18582bf0722432431885eb0a36165a910c25103ee1d441bb806f0b461ccc3cf87970e6e0fcca4a85972bc20b24910941d239557863a98e0f2bc148863cf922128160b22af0d5e11641525609187350b2252547c68f870dbd5eb609785a32f465eae0ad818cad6f36146ff96b71c315ea634a97a78e5a0cdabd2c5a3025e5e8c0c697a502b61d5455c57a5af4a1d5455157a5af4a1d443aa8b12af4b0c742d1812f2f46063419f8751032a0ddc38181450eba1de4491892110e621f41a383a52af65a04aded5bd0eaa2a2aadec7530eaa56f2bd1c7031c22395c0b88ded1ce63b940ee97a1a34a20ec7e3579f8ea6014c133823f04c61e7ca4290ed05995e7639987370b3955d60d59574af37147429286d8acdb0c2cb3657998f3a4edabcbc8af08ed5dd63729774af2b0a6c9f9579380c25882738c2d704e5383e2d18e0f1c16191c3278e70af2313e4235534d81e65c44271934caf1f07a4749578d81f254aabc5c75d26f1538e6aa94e31ad95e162d497849a17345ca718d0aaf13025c04c86deaf0f1e5c389920729a61ccc39b90f501d2148c2cb57858b563532b10c7530eaa49fab00c7330e6e07d40f8859a930f1ce43cf8986a9a71ccc39b94d2930f31fc15749758f2e1c4c29184c092db4f9438947038b461c0c4c385a90b4e1e743cb9695025e1e743cf96030ea625d45798b2112da2c8a4c3c5a3025e1d4c3a8898b1656261cb108b2f0d962be4b0097850e661e5c39b80d508fa43d42cb57858ea2261c4c58797240e1e5cbc1871aac431d442d18703130e262c097896d15f2169459282212c4125b6097879d0e6a1ccc3cf8737090216742cb86c10d8a05644b657838f3a1e7caa080e9020a075ab00c7330e6e056410a96010b3558863ce879f0f2e1d440eb9485032a06340ad815906ee1c4cb10871a92db149417c896d2f0255040eb578182021302b00c79d0f3e58043cb975d03f643d24b6c06f025e1e743cf960301d11c0e3a987350e661e5c3a887550e6e25b4587897116261b3c3648aef162212042ce86c10b2e07fc292870301d21c6c08484c0aeff12142cc516b81fe45aabbec77106dd5dee2d0859b0b66529abbcc6790db555c61d390bb07d20a2cab850fb8eaa0e8c87d577785ee524abbac25727294f3e9e794dca583007c96057738e124992896d12d006d4f9629293e4a803134ca0057718ed618ec3e254ed8866180437186cf29d95dbe292851d26813c860fd8f208ed31da438486c2aedb15342134d318c2a183c3048d309f2f078c0f38f96aed703dcb9d534f847a4d3a182c305243d57963ac86e52bc95da62a297678ee6056c2ce57658eaa18143d14ecd8c323b32afcc11103ba57e2bb1c7a105995c963099724a05b013c81653a18a8a4e82bb0c3af064a0dfab66c6792d995d7e37b9340aebb1e7c3ce81d0aeb741a4356901084ef0b8c13b4f9d8d5a5cb263ec08f011a3e72617ccfd18fa0ebc617548b8a2e522abacc0ed00f159760ef80fd10251ea630c90c511c259743d45757886a3a02a64d4c91e655d565958aad04ae2a52ba9c03f00f15d4641e886aae9f0a1c141835722ad5d3608b819aae971c3414e86daae930e840e95445a88a0a8aba3c51d0bce527aba2c51d293d4876a22911a860b487418257438d5a1f6aba0c4170a1e11cab9ec01d2e79))))) (q (q (q (ReplayFast.packedGroup 6 0xa9403b87f30fea1ff4429882b1086233412d82591b4e368c09781bd1bee0a340ed920107d2226443991cf067204640cc4da3807e381407a80770ffa233403a818b00de5d740fb8dab1b4639226d5c7530f2e1d5423184891c9e433487a8e549b4f13746d18e4924da393472785070a66122424b96211c95368e3468e568fbb129403e47059bea377c70180f524e100a6013803f0626129401480f900f21fcc8cf97e31b5e1d441bb8705067e367c3ee818702ea369c49b8da28fbb1c146cf80191b751c163a88377067e059c0bc8da31b4e0eb60ee814c80531294152893b1b71009e252870501f200a41d682bb20d61d4c5248db7061a1f746d680271b6654ac3fe88cd0a66141428585091b7a3b74a1840278fba1e5c3898029075a1d4c0308267047a36ac382879d0eaa0aec835846b09fe009c07c8a491b6e0c54186851f24de29dca1a8da303b23a7c6d84dad8ea61d5426e8dad00c211aa6d6cdad00ea36cc02097dd1be236fcb669449294e36ac6da823505ba45d26f8c5c10985139e07684e68e0b129438247dd854a24ea382c0291b720eb401d82bb054a5b34a248e311c7608d416e828f247a5d621d6c029054a5f846d44029858e398401483ad0912128cb108e1a875b00a47308e29058e0afc70a808f1b6e0c5418681b7038637c46e3803d022601cc04980650f2e1c4c29193e500f24d5493794351c4a1fcc0ec8ddb1c32142c8cf882b11fa06641d6814680530b1c70e830d062a36dc7148e612fb600a470d84130082125c28482bf1c2a024c0328739036e070c6f891091b8e044c03c918f0fea38643ee81f32316384c382924c8053125c16380930ea61d5402d926d1c3e02cc2358029036e070c9f28df11b8e3894089803d0ba6079c80557db8f2e1c4aa6dd1e70a6549b602d87530eaa49b2950c4df2e66479e74788c49cc30b1c7104e29858e03e47104db7861a0c4c6db80f501da37fc8f38da69b6f12946db87530eaa0c3418982a51c52388473091e7057601846dc906b29b6139a714cdb7054a38a4bef92a1127636ca950c2bb20d61d4c3aa82a500c211ac26e92a109ce369a950c75300c2099c01382bb0ea61d54835846b09ba1e743cf82a503a624ec95088c72f2346f403f52a1a19a14cc6de850503f629da714cdb70ea61d541638e1b00b638a4936c41b2f2138a66db82c71c36016c15f8e15011e37fc032879d0ea61d5439b830d1c3e141c9508079000a00f46e381bd016637c42f8918f08c649b423581db1c325a2c20c97db106a204c0cd82e10ba638a484b8e24afb7387445888cd246e43343528e250506425cbed52a18a0e1fcc3fe88a7119a433482185331c4a388c26e857f24da387491b8e270d4a1ab41418e129b6f0c3418982a5085a01049508db7058e38842518079237a1ff446397e52e66387abf2c2c71c420afc18688b1119a4334712851d2fca3ac4bf38e26afcb17342f397e51be15f9e26d859f006a104470e96cd0506142423986ad1c255f960ed80792e361fcc3fc8dc7105620f47e3819b1c46045c0b48dda9b6f0a94189830d25420104216879d0f3e140cbf18db91b52128c15d906b00f21ff446690cd1b7a5f7429297331b6e136c2f381d2ae67137cb9957e3854a5f86252893aa54301046ff8e0b23ce128c6d392a1266d5f7e49d8da8afbb1cd436d57db9c52387470982e5291549b63a98755003e49b2becc2e500f529de3a9879f062a494c92a809314ed4a869508802afaf2bbcbeac5a715e55f4eafe8712afa30cfc06280b903d24ca472d83511c6552ee3a894baa63703e498d57cf80323732be6c0191b915f2e3a883771c961ab471657c78b82021abe2c18702f2365400c8d7c9cd71d441bb8d8a94fb20f453e4987a3d214ca252c3150912261cbe384a51ce63984735849d2d22364a734d44f28920b3a252d7cb094a5f1c4c384890f3a1d4c3cf87970eaa1c4c6c98e611cd2118cb1097c4af97261c73957c7930e5f1c2548e72af93146488257c7930e12946c957c38ea20ddc72b506b806a008483557c18d4a1bc26c7d347029912964c38489062a021c02a8e61130e39cc2528e6f0312393a4c3c9870942127c2518e771b32062472b498789125f04a4289872c42399c2578d8eac43016cb104987930e12542578d90af831e5c38984890f3a1d4c3cf87552f86118cbe097c589fe1b5416757c39cce12bc2558d8f1cc6062472457c18f3a1d4c3aa846300c213fc20d8468af7f0b8437957278dee5c9abded17b23565eee0098470af7347acbdbcd6b2d995916b228262af6b0ea41d58c1aaf6718f481a80e8ad930eacb6457b198b632841d38ce2af5f2a745428ae4af5b1b9c15c569180aa021a977d3dd08c544ae27b85dd2e892616a82898494c7183cb484985812e5b344c247f18d0a1fc2522d0c1225642ea2e2c5c5276d00be01787432f1128fe5318a450bee28fa531c5fb0bfe298a78fc093012e4bba4c2cf1f13095326a6494aca62f115498b57a58f921c4a81ac0db01ae026404a903498ff0b7c0a74767812602540bc81d2805f0e6463f4023805e006c01143738ece0dcabd1c32b18fd2616a828984af3f036406b837507b143ce39f90f2af333bf43468f08af2703cc2718532adc715bc23456b7a35a11cab36c097012a262a939c097012a49ca4c5c3990729261650d89851316) (ReplayFast.packedGroup 6 0x3e4a54973286db142c42a409d81f649e2014d5fd04921b7a013c027005202746c197c5004e362c04ec09d00520db40c181891b8a0064706436d805238141b681851ca10db6be7809d805205f40bb8e048053009c3a88315062600a419f83771cd601b404e805102ca021c0bf8de1091252ec0ee8e4f01fa193c7e3883f119a433425285370a72395472585050a0e137453b8e4d04b318d42cf409d86261d44014833f06ee3734152809d1b5e009c73582591bc205cc71c94ba84b34a440b7c803234a3b9204ec3130ea200a419f83771b9a009c7358315009e0064be394ba805308140138313054a00a4038825906da39ac6c98d7f01fa07740b7818b1afa0d4404e8111126e36346bd8821057e0b1c8d08d891b0a08cc19c828d0a0a142c6c08a7703f6365a0b7c313004e0db412c8d7f1b2639ac0b7802900e21ccc39c879f0f2e0c54186818106d21d9c4118e6905061c1401a85050b82121a411c27d2fa51d9e399873904b20c4c013836d1cd605bc0c083691afe364c0148071062a364428487050ece00a2382c1dd01fa024c15f81bd1b1236040478117232e053c8d282e11076366c10592f90c92365a1b6c16f02fe05bc102879d0f3e0c548ed97c684b305bc01381730e0905be0b7825906da0594be78e508fbb11fc847436d8f2e08143ce866b02de096401487330e720c541868313031e014408c8f1f0ece0afc0de910906da0da4a5d8e4f1c6e37dc723864f06fa306a1b6c7970e6e1f74143871300e20db23eec7970e661cdc38986bd0b391d9e3cf87971cd21b1637b871284b30814362819282df00a410280270ea61ccc3cf87970ea21cdc189837706aa0d440b78d7f031a36349a78d8504b239a413e97d30b39096615282bf1b1206f411982591b0105be0be802906261d441bb835502de37040ee8dd31ba25e840a6416f82fa1d44189802906ee0d441aa82a5003237a40b78e5b126e0afc16388211c7a388c8d0823305be0a3a08cc75324d500a601380291b0e04647198e2d02fa5f3208cc1891c5900a601481190d891c160ba8d8a8d8b0c4c013815b1cd50466014816502e23734014817302e200647284029854a00a436281190e0a06246f0809d02fe06246e64705831236ba08cc1192f391b1608c8029004e1ccc39c8313054a39ac6bf8d911af60dac0ee80ef013a35f40c08d95029a20a44668d93094b142432784930a6d046601480270f3a1ccc39c879f0ea20c5418982a500e604641bb836f094a35fc6bd809d1afa1d9c0c087970e6e0db438944a58e721ccc1898751005204641bb836f02fa0624152816f00321e5c0398737062a1c4c6ea898506db4be4ac6416f9b7637a404e8dd282330814013879d0e661ce418a8313054a0dac7358daf1bc202746e6805102fe021c728968b096e393c2818e490c9e13ac6234029840a009c3ce87330e720c4c014811906d639aca4284b92d16394455e864f1c9d046639c87330f2e1d44189837706de1c4c0138073057e148c53b81f9023235fc6c4836d1b0104660be975c8053129415f802706260464014816f1afe36246c98d9103ba0b7407e85091f3905be3998737104500a66cc8e3f1bda39cc736817d011e0b740ee80fd0a1200a46ea41198e661cd4362873906d65f0cbe58ac0805304440a7402782de03d408c83130ea20ddc382835306a20cfc01482bf004e1294ba987f3233e464c3ee9329018a45b40a68dde8fbb377449b91971b9206f46f9416f82320c4c3a883770e0a0d440b7833f00520afc013803f1c0638048b691930fe61f72382c16f06261d4408c8377067e009c01f870502ea06044218e071b8a37640f48111028e43fc3fc87dc908731fc08c875106261c140ba8da31bc60b7c0ef80f5004e08cc04787390e660ddc1b78071005200fc15284a51bda5d4c3f987f5245e214c4218505051a096c53b8dd70d1a07ec6f28deb24da14446f34da381ea009c189875102320ddc19f81dd1b5931fe189875102320ddc3828175030205bc19f8029057e009c01f8ddf1b96380c49b80f51b551c160b783130ea204641bb833f00520afc013803f00ea31fc6d1818d037a1c1401480750ea20c4c08c816f004e0afc1bb8c7f1b4606340de833f054a08cc6d980f51b4d36ce7038dd904b237ba6d3c02900ea1d44189811902de009c15f837718fe368c0c681bd067e00fc6d38de324e237e26d8cde91bfa096612c91969b4f009c119802900ea05bc0c681bd007e0a946d88dd7051a215c8de8da69b63077c01383130ea204641bb833f1b5b00fc0a68daba1fe1fe46d3c4a500f1368e19f816706aa37146e58dcf1b9203d416f932898ff05bc189875102320ddc03a812f2f550ce60478c7e82df04643a8831302da05e41bb833f00520afc0b78dcb1b8206dc6e1919727fe209c1be916f1b9e0d448b68dc884b320848d0828c82df04643a8831302da061c1bb833f00520afc01380191c7a37a411981112fa2051c41091a1057e38f439a8739061a0a940db91091bfa0a3472d96fd23150466014811903860afc04980270e720c541868313054a38dc1198dcd036e08548848df70032044c728816f04b2391c146883125fd09666f08df71c6e1ccc39c83d925fa0cfc1b587a5232e01c4926882726f6141447997bf1cb1046670280f5004e00a415f8e370466024c01f831505fe)) (q (ReplayFast.packedGroup 6 0x375c17583190052570a6ebcf011dfa3c0c16582a71521374e6cf8249048e16141228251020e042478182cb048a3c041538f111e1e3bec3278d9f1b36198c5474dd19b5639e26e7c0f900f137367868dcb8daa3c026e4c0ff0a6d371624b84931cf206147884dc3854e0c1a6e0c3551e0936f628b84769b77568c0434db9a4fa3bf26dbc2e1290536d61a88f049b6712dcb484db1811e3a6a6d7cf0127ee3be26d6c5831ded36ae0c18f049b2f217478a4d919012231a6c4c1891e0935de07f82e5092e522a6b3c1f51e252126153884899ff261478a4cf78a123c3a65bc6ab08065f62658c8f3119532ae77b8c9d8b223c4a201c003001a100a4a7c0910a0e01ea486c5911ded234e9228ef6911f13740ec8d9f111e3c1c0f281e91df23bdc2f381232192089486e87b51f0d223e05c80c503b2367c3df970b07be1b541bc85331e024cc4462485d85b61aa424a85092f2d207e47986f0901346b423b46e99e0a16fe0b881751cf2126c788447b88f6076c0f081df1df23c4c783817102ea164473c8f111e16126c2df91ad237a4ae22dfc58b0b26367c43485bf2eee3bfa2dfc5911f1a3c0478581711cf205d4788849b0b7e3c5c94483e507e60c2478145bf8b7e50f4004925a8b7f145c11a894e88f705b477d442585ce143424385910b0e1a947898f110f4e07b437a8fd311e224321ebc1711e090e1e1c383a322350ab61d180a703ad00a61eb8029040207cc2df82ad0b72198a1ebc6bd0a464f8c24384250dbd0ab601481f9040207f40f981d901ae1af4038847b1b220cfc1b083c506a20f5c1e782ad10121d042be854d0aa21b7c2cf8cff006e08f440f94fb0b3e137465386bd074a1bac0c984b7261e3ac476388d317323ef47da82a727f631fcb2c885710ba223c8d28945029a241c7c28f8b0d121ba25cccb99151d234e7f58fab1f323dcc7fc8117256a03fc7fa481f80e200dc11e8351067e207c25b8eb11d8e413c83e90331fee03fc93c488f8f561d646b3480980523644100836103fa26b23b3c6e50dc62e1a156c5452ef505e667785a719b900a635e82f900524f8c2df8a770da2223c0bc87970f361f5c3ea8711055a05842c6859522ae504a156c6bd0a460be436893e30dd63624a2082c91b221dccab2834f0e8e51bc8bf85850a761624bb684dd042a0ab421684c302fa1d9c547925f1aed1d9e469903b0ece5ebc5cc8fdb1f820a9c1f38fba8ecf1d9c7f88fe91f5e401c8048f77011e2022469c42d193a10b44698f4d0ac22c9c5688ae307523d42469cb0d15be234c6bb4c9daf5e2e646bb8f4d11a52e66b348b2091a72c541d48acc855b080c0cb84dd0592131415694a1037a234c5478fd11f9e426a469c8d319562e6481e903f1f723dec64e9040995741647df90571f02416c64ec0fd02224ad25ccc08f05aa0a9c7ba8fad20064004404c0671011234e7a98f57054e3d6a156c2c907f604bc1568d771e4e2a3a156c2c9055a2a5cb3888d316b60ea45b448d3acb2234c2b48b990f52233a469c5a71b2d0ab665382ad11a632746558cb10b4e33bc1d48ca8996332c467b4cab8e9a1b949ec85a72bc632ac1d48cf0993b598463695e319be0ea464e4c6d99ba0ea464d48d3994e35844698d5b1aae578c6ac48d38e9a15a446988cf0dca23842ed8d6491a724cc48488e111a6176c2b48d4a985f30bc65b83a718d9369e6348cf9074e32ca6d1cda3185a0ebc63d4da387560ea460e4b55985e0eac1d48c1e8b0b16142be8746958f2b1c5a28b55075e2dca563cac716a60e9c5b14d9b8b12163c8ab4d918d7a5cda6c4c6bd05f20a1c9df82472bf933fe00f95fc986330c467f4c79a18231a2615cc2b075e31e263fcba71742169c5c9488fa8821a7a0bcc0290a4605e426e859f2eda0db631a8c1a82f3362403880d70052108435e82f9050e0584afe801f1b0208f429193e302f20db4447974f0b8238f2447c2a50e6e15f42c4976d21c2223c30a8f9f04061e8c0e082ac86db05e401486bd27c617041b6420981ea08221b6c2a51b1201c406b802908421af417c828702c257f400f8d810a460db463f976d21c23e7c38d488f854a50fc99a82ac86db0a9435e82f9050e058419f95fd047a076406881fb0b125d3c72d8e231bfa37a416f82a706fa465c721888f23e105e66c4807101ae00a421086bd05f20a1c0b095fd003e360419f822f02f207ec2bf85892e9e38f46d88e5a82f3362403880d70052108435e82f9050e0584afe801f1b021dcc19f8247045e148c36893e3091207646c882030306366c6d187470afa05e426194a106da3bac7678e8b1d6e3bbc74b8e7f0a1603cc6d3436d80ca139c7a28f431e763ca478e80f906d9369e08883389b471cdc4d64d9b8a9a5c74a984d91834a07bc01486bd05f20a1cafe93e30b3e364430a85c12b1a5ac439b93a89b2f071430c8a8c9b2312e463f871b11061cdc6c84d8980521af417c82872bfa148c2d18d8918fe1cdcbb6871b110636468728f9e9b1b191401e850b2635362603880d70052108435e82f9050e0584afe801f1b021624ba7871b004e220c7cf4d8796d22db42d38b709b0358449df4d7d8a1614ca63fc1610ee6166a60dc6092db129de3e4977090ab185427d484390863da42728f0e908713ac26f8f0c90470df414947678ece3f8c16c8fe68ecf0b5416f8fec8e0b) (q (ReplayFast.packedGroup 6 0x1347544305801e3c0423c86a5289d080e78a830504063c5c73c80f51e0e076407180650fc20cfc8b18efd007e5cdc1408d6b00ee1af41178f010fe646f478582df1bce214c28a8f1303f6208c77c47e19cf203d40ec87e11dfa00fc70f80768fc3080c78b8e7901ea2034785849d0fc201fc78987f303f621668cf83b7a32e3be2182c2031e2e39e407a8f0703b2038c78182d907ce0c1419f92a7234d0c1673c8f0707ce0b6407a927d1dfa00fc18282a71e02433c85c8f0b0d4a1b547988f0c840739e407a8f0703b2038c70a82031df207ec78987a710b23c0c1db8943067e21a493e91bd243e3bf242cce7901ea080c77c81fb1c2a3c4c28c8859067e458c77e9105112735ac0478f0090b33c1c78987a70a321bac07a81d9234e23cc8e386a510b251244c791051df90ede07a83e711260eda406c0e30d7a51023f0c0f50a2a508478742039c2a076473c808d04063c2c35485170fc1080e1028145032e080c6cf8d9b1c2a39e44068e598a1a3c3a406c117011a0764071880c9c2b038c73c80bb05c20b9c16d8f011e0e3c0c12281fd03f23bdc77c881f1dfa00fc9388dd7867e0a0240fd163079e50b2350c073130a03a4a0582d305ee0bb47808eff1e0608d440f827310a2243c971462d85ca1414290851b0dea3c4c7878f0d095e03e44a7861d0a6d11fe07c922e848f07cc1008efb2f923c4a014c245047a091c17b867d005a007c6cf8dab010e18b4785858508fe12dc78a93250d425e640c780292646375a316c67d08de3aa2247c2e11e2e0b547818c9d1c2909d613a86a52e6d09d605d82751e06458c3168efc84eb0b547284075867e01d4035850901f2396c3f991bd114e464c72c848f1dee09d477f8351289e3c1c68b8f0084eb12743568274891f01d472d87f3114e396424e846f06aa05d477f84c1091d396e24b80f900fd39662848e790d4a48c2728cd6b1e01345e0f48de681073bdc6d58efb1b5a0424175833f05061a9404180870912345c0c794c509723c247878f0b0826142423988ad21fe053268bc109010e0bac141833f03123c446d58efb1e1e345c2408f0a9a2f03f41d68cc3894a233441440839b563bec08482eb1e2a2614038805300aa5e64af38f091e0a0d441a78f071e1e12841b8818901060c647888cc32ce6193c68f8d170752198c3ea8c8721ea0e6c7904e4d821649ba721c5071c7f10542644e3d8a12231c8d694b09c77105c2394e39a5ba053271bc4890952121c20c8f08903f261435686ab1e164a5478b44259e2e143407f86a505a6039c24084251dee019c0f48e331dfe0bc4780881f288538ce0f48067068238c4455814f1096004413c4e31801600349114425890610926d6c1dd03be3bdc1af8f06993b023c35e8f0b00d603ac06a80d101a6033464e8e79020e37ac7878efb1e06142416a82a721b20c1c0f0886f1e2623346d684a51e21327635e8f0b1e2a03ac01f849d00f21fcc3fd8c9d10da3c0c714c2d51b8532767878c9d0a12143478586bd1e2d3276787803f0d4a3274a0c8f0a993b042c77d80eb00ca023c35e8f1705c2441447e8ef703c2327270ecf0f0a12142c64e8f0a9c2b042473c810b1df63c3c07580d31c2a3bfc70e8e190505387e8bb92129c3b03ac0848e791e1e042c77d8e151dfe034c70f8f0b1c3a0a0a70fc10b1df6042473c8f0f01d6508270ec0eb021239e4787810b1df6385477f8247049200d40ee806501aa367c24385850912366c78897531e26193c3f987f9237a467c475883d1bce0534311820f1e0e0cfc3d283e52d2d38666cf85090a163c2c6cd8f129c2b023c0ee82dd2652441474f833f0a1614347828f071e263c5c709c3f32511381e77d85c11e22063432785911e26142c0f086229c070b541538305250647d2700c2f71b3e00c40948e010e8e5afc3b782889c0300c417b86b51b6a0a226fec8a71b6a433c85c8f0b0d4a11dc24e8f148f7b0bfc10285e5810a04322efc50b244d06ee6fe8eff05ae0e342f2820105e6367c1f183d90f7a1ee43df94451e2e441c2ef90c9036606ec872810f1dee3bec2cf8f0d0122144c7b84dfd871a179410082f31b3e091486b8dfd282642e41f183d92682441c30a948c9bfb367c6fe4df3871a179403982010a42502c07582f31b3e37cc7818109285a39e477e8e011dfe4ca419f93111e0938066b58dfda89e1dc41ac86b70e8d37e6782919b1df937ce1c685e50402367c6f98f0d0bce163c86486d7225d37ce6f98df78afe3c426f9c067231137c63558f149bdf231c46191a52ddd37ae036810901d137a60ef82d911f9379e04782df115537960b68f049bc7107c9fe4dad83ba36b26f0c5831e21377e2498ddd9b123c426ecc6ad1e292106083941b1cf2371401f8dce8c5b00fc798428d848a08f4787850900d636ac77d828d073e0b3a146c245047a0b2c0168109249a3c3c00f808709120bac780808f00e20b3c3cd839b21ea589478983df219a3c1c46682df2cb900a6122823d059604240168029059e4934291939884b7143478b4029848a08f40149399059d0136016823d1dfa374c122801f010e3c5412484b70d425e646eb924d1e1201346cf82470b0a3c041178dd9054a096c42088530c5a07cc0f78f07051a3be2316cf0f1e223bec327862d1641376611e8245003e3bf46e980871e2a092425b86a12f32) (ReplayFast.packedGroup 6 0x148c78584170a4a3c4c16e8f0105c63c1c064810f06f20e3477c85d3292220d442784ca88f70b943878f1686a703140f6847b06a63c1a6e6c8cd1b91370673c84ad0c8a057403f850b02ba4c626b3c15d00fe34069128dc890a307842ef462d8d560b941398851119a243c316493183d246f4033815d1bce3c043f988a7028a002c00988fd05c60b6477f8f031a0239e4a2786a50d7a24c47854d01848a020c6b54cff83d2243470f8cb782ba24fe0268078921b07a4033815d00060024002803f028e3bf441491a5289222c435289311e161af478b886b8a1a0b9c455447388e646b446390cc908723d44588f090be65c5478545f38912193c0ae84991e26142c0f085398a62137413b859e893312243278dc90a1a126478b44fd82ba3c3442185070a61126678a898500e6126478387bd25f11266327815d07ce250c435883d041e243221fc52300520bbc67f8dea88470b5c07d81dd046209cc8b7857f1e26142ca478db1127d09de2e6862084b303d403c42038d4a11da0f7d1ab08e101f678a807d08423c3420c8f0908223c3c27e88430a0e362478784a102ba36ac77d8f110c9e340c29888c7114610fc77e90ed039d01f62908dab1df65b942bf85911e223bdc03e8eff0d7a3c5c78a898503de3c3c060c50d018107be01482d305b607ba060c1dd00ce057432784ab1bde14da03ecf1500fa3c3c2908dab1df600a44c280c105a60b5c0f7cdeb1e050306b7286a50b223bdc0ee807b1e0e05746d895111e0237cc77c407d9e1e36ac77d85911dee07742c496e50d4a01b40148d9f019214342838f171e1a1ae404c807b1e0e4be43df82fb1c720cfc1f180812c0901ee1a0902704ed00a603d8e790052122478780d11e0a06247889691093e3c2203dc0291e1e01362578f1480533c3c026850b1e2601f47858df700523bfc787804d0a163c4c1008f0703fe3bdc0fa8efb03f6501403e8f0b0a0e3c340ae864f267a20a4466853909ba0962026cf0f03b201ec77d804d1e0e07f40fc82011dee501478991bb10522334866404d9e1e057402680c100f63bec0148eff00d2076417181ef1dee07fc2ef8f1283df00a477f8f0f02ba0b8c71940c19e1e05740148eff011a030477c81f703f23bdc7198f0680f73c3c0ae804d00523bfc0ec8dab03de07cc73c8ef91e0e0234171807a82bb03e407e815c809b1a9403e8f0b1e1e00a477f804d1cf236ac77d8203096e12e478a8f091e221aac3278f17198601f47858f0f00523bfc03481d90846126493188fd11e2230c29884dd0b3e173431a86211e2512660148eff05ba372a211cf0f1e1a210c20a91e70a61080e6d58efb00fa3c2c78780291dfe039424393e30832108c78684fd012250940ac8ef71d3a3c1c0fc82011df217cc78985d31a010136352807d1e163c3c0148eff00d20764072804d0406121c9f184191e1a0244a129232809b00a477f82e304de3c1c6b3804c840732dc7888f150932000c1014cb780fa3c2c0148eff03b212d478a8f09196e010478b922f1987023c49fc0911b9907c624592f280fb01f40ac8ef680fb3c3c0f88efb0a1203f4a108e7900fa37720f8cf0f0a1200a40f88efe80fb3c3c28480291dfe01f477d81f19b5607bc0f98e791df23c1c07c893e80fb3c3c07e8cc300523bfc1d6807d03e1359e8bb807e893300a477f84991e2612c403f87f3237a467ca1c807d1e0d080e0148eff00d207648b4808d1df207dc0fc8202996f0b9465b48238cf21b54361480d8fe601fa24cc0291dfe07640ff82011dee0ede74f8f068407234c78341f186823c1a0e6c0fb01ee05766e88efa80fb07640fe81f9101a3bda026c1fd03f20edc77b40298052013473c8dc103990136026802903e23bec07a806503fe3c4c0fe8f0703b201dc8de807d1ad63c046f380dd8a163c3a03ecdc10051013601480e301ba035c6cf803f00823bf4784823d05060a043b8835d02ba378a014cef700fa3c5c02682030052126240fcdb51e0d080e77b81d91cf2126407a82031e22053487f87f900fe1f862588f1480fb01f43f0804d9b1201323f0ce79103e3bec3f08d66903f3bdc102820303191f8611e8efd007e0914780808f03b23bec0f98f0705be3c5478784af01f2142c91744999df6039407180dd01ae5502101ce7901ea1f8478b807d047a3bf401f80770fe6467c10181d909312036a0291ba8fc339e407a81d9048e00a43f08003000a00fc0a78efd05b60b841018f03103e3c023f0c02901ea07643f080770016512a3f0c06503b203d4014927122d23be417381f91e0d013677b81cd067e36ac77d81d901ca063c1a88f070fc2013403e8f1701060b9c78180fb07ce0c2498588688fc336ac0c78ef7039a0cfc77d83ad104220b42cc81cd06ae0d440fd94050fc20914a27807d29451f860fd8ef91e0e4bfc78041cd9b561f840fd81cc8fc3038c14080d1003e0394026815923da021a24cd1bb03f2501203ed5fd1e161264071828102ae3bdc78a833f05061a940ec814d105243fc45887f91b1239e424e807d001211d224cc0e305063c54afe8f0b05020cfc35281d91e2212640ab8ef7029a20a44588cf708ed092641488b108ed091e28b85191e1615fc78940298dd60cfc06880e3050235ac143823d1e023bf404782e10492091c0148e7884930cfc071828104920a1c37580e50406)))) (q (q (ReplayFast.packedGroup 6 0x3be409581290622043c0188d9f103220a44588ddd029e023c048800f1e023c3423c86a505121b5c1b087468aa31a9414143059e0e001c785810f02aa3bdc2a88819105222c48d280b71dfe07ac03383111bba053c6f383048aa302dc77f833f02aa001c30b84fd1df204ac0188e89050902de2a88f03000e3c2c4138f170d5e210c0aa8ef703d613f477c831100521c1404780b71c623c04719833f1e0e3c141f9838d07b1210e0aa8ef7021e0ba41768f011e0e0d044268818904f330c382cddd02aa3bdc0f583110be7043c8bd455182aa3bdc0f58311021e07342a88f17198645ea2a8c1cd02aa3bdc0f580071e160c44289c6af04d34d5c134847889fb055477b808d000e3c2c1888ddd1e1e14248be43b59c2a3c0a0a5cdb5050103061f29288800f13f473c80c10d4a001c19f81551dee0c441da8eff06823c1c782814b017207ac0ee81e31e263bec77c83f527ee3c0411a827323261fcc03f857f1be63c520a5c3b51dfe00cc0158025003a055477b800706823c1c18880c10d4a052c289833f00523c142a88f0307e60f64b028f0f02ba36c478093f72a3115460aa8ef709fa39e406086a50622043c0e6928b2a3d144e17682f31e063c040e68db0876b052c003833f02aa3bdc033803123c235ac1408f031e020bdc0e68f0703d20ed4a2183a710da5cea27ec0c109020554019801d00fa021c06a91030aa236242cd414b89fa052c78344fd8182001c19f81551dee0d04bdb8efe8297052c73c850501820094014827928165b3213cc08500fa06ee787850b1e25052e0a580bd018e030435281551dee0c44087807f237643fca8f8eff0d7a3c5c78a82471be5052e06381551dee043c92140c19e1e00cc0a58487000e0cfc0aa8ef70622009401582791e2615fc06084fd018e07740f481e31df63c1c77c94351e0606ec2898f008a6701040ae87050a663c3426e948c8a2739e4788815d091236746d0807f0ff61ff443688cd2ed60c1c29b85330dce192c93b44fd8066052c0aa80c11cf2057424384891dee043c95240c18066052c13c8f130afe3c44243848902aa3bdc188810f1b5612dc77d8f151e12077432780c123763c5c414843f119a23d478185f309f909e60ae80330296121c24481551dee019c18881eb0a1609e473c8dab1df637bc86642798066052c243848902aa3bdc188810f237645ec87f80032de5096e1c68f008297055477b8311021e1414290851b1e263c3478781eb012205748bd400782aa3bdc188810f000e1414290851b1e263c3478781eb012205740a740079e1e00cc12d84870d4a0c440ae88431e2615fc788807d1cf238e40a584ad1e06209c87f851322de1fe477f8079000e09e271cc8431e2615fc788814b21fe12b43fc893e90870574019825b090e1a942a881551dee0c440878d9f03d6142c0a7808d1c623be477f81291ba1096e244814b21fe1fe412d8e7910863bfc289893f1e05387e71c8f08927f073403f45138062144c1758e1e9087096c73c814b21fe1fe4413916f09120c44730893f1e0602f4289425b829620a446684891b5612dc25c8efb1e1e3c24788864f09fa210c7818513087e096a49fc489062224fc03c4e61adee24fe00382708297055477b810f0295144e0aa8ef7021e144c17782eb05da0ba478b8eff1e0e3c0478a86ab291221364128ef08a27055477b8311021e0094015802901d237ac075810b1e1e39e477d81dd028e053c87f80030ff224fa1dac08f02aa3bdc188810f006207a41da8f030a263bfc175884d029e387e72c8f170d7a0a0a426c2eb0062375a289c1551dee0d0411a81e90622043c90c43b582aa3bdc0f4808f00ce0c44087884d1e1a0ed477f8341242e22ac2838f0e876b387c77c812b0252055477b81e900ce00c46cf8dd1076a039c28285210a460a24a218f131e2e0cfc206922c876b367c70f8ef9025204ac6e8884d1e1a023c0198031090e39a42448513076a3c5c19f9412909b387c77c812b025200cc0188d9f0a36213477f8dd1090e122473083b582aa3bdc188810f2912208441390ff234210343fc83b51df636ac73c8293000e01e2426c1551dee043c1a0916d109a43fca444e1f82aa0e9414581971c3e47e272dc5210a363c4c2e98f0c9c3f023c18881551dee07a4033828b032e396c93190ff288623cc0188e1f1e2e5f04734c1551dee07a4188810f0062053c730c33f0509387e17c86bd1c3d396e0aa80311cb6504c19795189cb73c5c28c8f130db61d0c8864e39a6863c5270fd2c7051138566cb8f0e9be712c47884ddd82ba3c3a6e8c6b70d7e1d1a265c03105050c4618884cb103e0cbc6cf82e705be3c5c78086d32d7d132e18882d300620a0223dc4971bbe39e21b1c6b51ffd0c4677f82dd1e020b8c7838311071a00cc0158025003a58141728f170062367c36983631e261544a90859302590d8e77f82dd1e020b9478b86d51e1a0b8c7838311071a3be41bc82d71e0600ac1b18025286a3bec78780c9018a043c32485d329223a8c41a43119dfe0b5c781802900560b4c1b182e31e0e009407482dd1e020b9478b80311b3e446c36983111ae20f621b1ceff1e1e0b7478082d71e060b8c78382e51e2e02ec169810f0052367c2928f1308f6132c1f1918b07be0cfc1978efb07ca0fcc3698649024e0d8c92c8ef689970b9478b851f1e1a) (q (ReplayFast.packedGroup 6 0x3c041c6942d04623bf213cc49d0fb5030e4c2807d1cf200a41778f0f01d2147c78685231e1648dc45887fd095e0574041c07d00fe39e203ec02900da3c544c284f71e2e09e4061807d1e060bbc38080e880fb3c3c06182790d4a01f478584f71e2e3c544c2806d0052142424a808305f203a428f83551e1a231c20b96b6818709e478a81091e063c3c03e8f0b092a142435280c31dee11ec14640c39e2a04247818f0f00fa3c2c24a850904f21a94061828d9b223722061c27909ee3c5c0618eff0d6a3c3c0848f0301d61a9403e8f0b1e2a36ac77d8d9f0c7e1924789828d05aa0b647808f071ad6425c1ac917e851b077424a8509235611da061c07d1e163c5478784950a12042478180eb04f21a946d58efb05ae0f5c061427980fa3c2c78a8dab1df609e477f86ad051a03ac0848f031e1e030c16b8509092a0f5e23d8ee92e590a3603e8f0b1e2a09e477f86ad09ee3c5c4c28dab1df601b401480831e060bbc2658f0f01d23c3428484950a4a105c2398f1281073bfc03e8f15130a01b4014828d01d2020c787428d9e2a01f478586ad09ee3c5c6d58efb05ea0bec7808f070be6211a13cc07d1e1613dc78b8f15130a36ac77d806d00520be4b9b944f29fa51046d68f01003e3bf413c80e9010e12241468dab1df613dc78b8f0f0a4a3c4c324815d0a0a023c03e8f0b00d614dc2ef88c905aa20f4781821107ca30a213cc08f00fa3c2c03580eb02123c0c78782d5054e142486c407d89ee3c5c27e807d07ae3bf413c8eff1ba653f213cc4f71e2e10fc78184fd07ae3bf46d58efb04f2232c43689431e0e231c425807d01a6073429180291b3e0b5c1188dc3061209c478083e5067e1ef4369969707b2121c1c4963e87af01f427b8f17087e3c0c27e8f0f01a607346d58efb28823bfc03482d704f20f5c77b81dd010a4f8c78685071bdd09e603e8f1509ee3c5c21f8f0309fa3c3c0e6852304f20214243407d9e2a13dc78b843f1e063c3c0e6898500da001c35286bd1dfe0b5c03e886910de212c4668273045e08c477e8053006e09e620c84211e123c34250973280fb09e478084f71e2e10fc78186bd1dfe0b5c3528f0f039a36ac77d83d7060e3bdc15286af1dfa108c788864f00f91abe029920884f313dc78b843f1e061af477f82d70d4a13f40e68dab1df60f5c77b81dd04f236c227ec4f71e2e148c78a898500da00a427e80e88be7212c434894289fb36ac77d84f71e2e0bec78381df05ea3c04047843f1e060be477f806905a60734787894310d2219442588fd22da142c1a08caa89ef36ac3758499a7321c4c3cc81d681870b5c28484950d5a372446391ad10964b9203ec0c31b563bec0ee82d700d23c540e6898500da12ac2ef8f1300fa021427b850d1e2e4be424c8f072e7e232a27bc2d700d243aa061cdab1df6077416b8069039a3c5406184f71e2212ac6f78dc889ef0244786851b0842023477c808f1e02030c6d58efb03ba0b5c0e68f15130a01b40038d9f097215fc9f191030afa1a94a858e311c663bf419f8f0708462062209c50903ba124c209800f2f79104e24984128997147c1778dea88f736ac77d86490c9e3784789441383ba07ba1dac50909164a721aacdab1df614242928f131bbe19246e440839e163bfc16b806b02ba14146cb8f170a3e14947868f130122105c23d919103c23bec6d58e7901065c42188c1e11df50c1678181cd050608f41228efd24f23c020a6c2f10afe3c442568d9f1e0616446cd8ef7127e1fcc8cf828505060cfc17b814d03d23c1a178d1eb1e1e0a26782833f06aa0d4477b8cff1e0d02de06994411dfa1fec43687f310a60bc478382891dee0d540b680b703be3bea144c7f310a60bc478380d328823bf43fd886d233e07a476480b781d6034c05b828921723864780941b21323bea178c0d328823bf4075802906a20a2485c822f1c063c02134c1cd2f21052e77b81e911a501ee73c80f51df6379477b81cd1e060bac77f82ed1e0e0bbc78b86ab017201ea05bc06521723a9c7808efd011e0b7c01f9168804b0bac0a54007800e3c2c67b8f0f004a09a477d40259bba001c7858dab1b8a39e4012808391621ff403f4025800e3c2c6e2802b004a020c78b80b71e2636ac73c81551dee0c4403382f11bba330c95f80290a4a03a427e8ef900665c442388f0d002a104c2f384db1e1213dc447426981063c5c6618ddd02aa3bdc188810f03ba45ea041c0b71e260bc46ee80071e16055477b8311021e00ac01482691e063c3c0418efb03ba508473c8deb0a3a3c34048917a81073c3c0418eff0622001c78586af1b8a22bca1e4269800e3c2c0418eff0d5e37740aa8ef7062209a40ee8efb1b5639e46bb8f0e85e3020c77f80071e16055477b83111bba0bc478b86af1c663c1c17683b485e3020c77f81551dee0c4408782fb05ea3c1c78081e906824972041c08305e23c04047831105d63c0c0e681551dee0bdc78381e90be5020e27e8ef9025604a40aa8ef70622043c0188d9f1bba020c78b836319860a2419f814f03d2380478340839e1e001c78581551dee043c01880831cf2125c26586a508ee22b487f8281067e522440f4083800e3c2c0aa803105023c54041885d1e0502de01880b71dfe0c1417b8dd70e0920669fb91cb0f9a51ca382c0b71dfe0c1417b81551dee07ac0038f0b09fa) (ReplayFast.packedGroup 6 0x35dc78b92890f7e0cfc1ef916d04b50736006806f1dee077477d941b03d63c4c0f18ef9019e033403e8e79000e367c2c481cd046a14cc784423580c2106401b858f21f10736006806f1dee077477d941b03d63c4c03e8e79095a37da0cfc00d00de3bdc0ee8efb283607ac78980eb00fa39e403f8dc5095a37dc785416d816e3c0c0378ef700fa196473c40dd80de3bdc00680eb00fa39e4047808d017e3c0477c8fd522f102de026806f1dee0034075807d1cf2042c77d81dd22f23c1419f83f30106023c0468dae810701bc77b800d02163bec0ee80eb00fa39e40328570809b0034075807d1cf201940378ef71e0e07a404188ab109646940268eff068202dc0089488809b013403e8e7901ba00fc77e815d847a003406fc0d3050103760378ef71e0e07a403e8e7900ca0034075808322d102de1a08270810701340378ef71e0e020c77f834112b5020e449804d9e0e020c77f804d1e1e002c001833f00de3bdc05b87f3233e522205bc07d196e39e2026c06f1dee07a400680eb00fa39e403288fd0fe63c3c05b804d1c3e3c0a026c06f1dee07a403e8e79001a03ac06780cd000e367c782834f06ae030c77e803f009a48ba061c23d1bc502de03e82891cf1020e0378ef71e0e07a400680eb00fa3a7c73c406f82b601ba03dc6490c4501be037807d1cf201ec77f82f10ede020a03dcf0f00f63c2c2c38f110b223c4c03e8dc080f701ec4538f0f00fa39e424b85091bb211da041c07b114e00340378f0f01a601f473c8d9f05e21a94a49858d1e163874918407b8fe6003478780eb00fa39e403d8f110b0e3c2c24b807e80f712b403f406f80de3c2c2c38f1100fa39e43f0806f1e16164478985871e2201f473c8f03001a03ac13488c71e1e142c322853680df3c0c03d8eff05ae020c3f988a7232601bc6ec8273002a11d2037c0830fe63c0c03d8eff05ae01f473c849b1e2237642c1806f1e25020e03e8e79001a03ac374807e80f700340698d9f02b601ec785858d0b2a524a03dc15b001a03ac069807d1cf201ec3f9921f1b7101ee0ad8f03001a03ac069807d1cf2229c78285bf24fa5c4477e8f0d243e02dc35284770a2e3c5c64e8dca80df1454453800d01d601f473c806508ee11e424b800f28360c4447e400d80de07340618f0b01ba0034041852100f63c4a041c0831e0e003406e80c31e1601cc014815d1dee078c0f58ef91e26025497c80df1e2d057678780dd01863c2c037807d1cf2161c2c88f111e2612b43228d6681070034061815d1e15003678780dd01863c2c039806f01063bfc16b807d1cf2073401482351e02025c0cf8f090082128cbc6922f08061fcc3fd8091001a1a948c988eb10da3c349f182710a36502c0748f0705ea0d0478b8f051dee52dc0b683ab1c0d067e11a8f01012e3c3c06e80c31e1601cc03780831dfe0b5c03e8e79039a01940148419033e22ac0488f0d0a36502c0748f0705ea3c5c21280831dfe37c44c1419f846a3c0404b8f0f01863c2c039806f0052091c0cf8487281603a478382f50849067e425807d1cf2019403781cd01ba020c77f82d701863c2c28d8f0d0122202c41685211e2650ec432830907ca039c11a8f01005209e4783828d0f4a0f849c8833f06f20e341388ef90022396c0cf428d80de020c77f82d7039a01f473c806501ba030c785851b1e1a0244409890f0a461bcc78b427980de020c77f82d7039a01f473c806501ba030c785851b1e1a024440988f50a423c4ca1d88651e1e148c78b87a712863f4c7828efb030e3c4211acf0f01ba030c785806f01063bfc16b807d1cf207340328029011e08d46d8944311561a9442d88f3237a5e347848419048e529c2438f1701ce45ac14986f307ca0ea49548f06848f01f473c806f091209a20ddc1dd1df505760f481ed1955037e3508f1481bb3c3c06e8f1300de020c77f82d7039a01f473c80df02963c1c0618f0b00e614342838f171e1a026497c40df81863c2c2c881ba8187037c06380c281bf01f473c806f039a020c77f82d71bb209e478a40c380de020c77f82d7039a030c78b85170a25030e03780831dfe0b5c03e8e79039a3c54356849d22be3c3436a8f01108e464c406408381060be4ac0806e8107020c787407b80f63c12041c07100de0bfc0148f15130a03a41828f1500de0bfc0418f0b0d7a1c5a041c06f10ba1c2c78b406f9e0601bc78a407b86a607ac77b4075892e373a037c07d1cf201bc352835500de261401486ab0d5a3c5c78582ef252501be03d898100f6020c3b8807300e243cc037836b1e1601f473c80751e1d020e782807b010601cc0388ebb01be00a470983f328ea0f82041c07d1cf201c477f806f1bba3c1c171814a80f7030c78b898500fa39e4014808302ba3bfc75d828d24aa03a4780807b05da023c4238f071096464c3f9807f00fa39e42588f110afe091ca1c8f1282bb020c0618985005249342428f0b2b4a3c3c03e8e79093a26140038d9f02ba0d2c77e9163047a1dc46f18f09076a010445887fd1b9d020e03e8e7901060d561788efe869701f473c849d007e14141a5408381863c5c4c2807d1cf200a4172828d24aa03a4780807b108e464c3f980831e16145c13c408380fa39e471b8082851b0b9403e8e790a0a377413c8f0b0a42146c7878f131e1a12bc4a7862d03ce07b411a8ef91e0e))) (q (ReplayFast.packedGroup 6 0x167240fc1e103be250240ccc5309ae0db40744817873a18240d5961a901f1d443b2976d0e8d2036339928f01c11fee4b6871a8fef023c8c647e180be5b8a3edc2a1049d1ef6286951288f711ec3e247a7a2820d121ddc3bb06564eba3c0c75d0e0b1d248ef4701878211ecafb46e98c66563a369c3af16c11aee3c5832512311abe31986a18a9a4e8a349d60b110653f233dc74f0f0e241c49e95971132191c1f546439cf6190432194808cb3011c21e92cd013d18b6372825711fe21ccbd386928c4719b438f89b10db517ce05f87412e71177e1d4909d2726540c4968643113a5b722dfc9f7128a221c90888f68b5b284c9c9458d8bfa55fa299d1210fae0132294d2750dbd141649c837689fb149417d82010f7e13f428280950a520e840eb85330b1a1e5cb3d85ad030219aa2d6c52505f61efc27e82010a0a14a41d08533012a59ec8e281ab06e20f8a2c6c4fd1d8614a22b8c5ff2bb514ce17d82010f7e13f428285290a6647140d583e31d8601c439c837122a914ce29984fd0a5215463ec911c8a6716f4a69452985f608043df84fd0a0a0f7c0d59097073a1f54a4a87a28a271424a10450583a65d24a7244fd8c12183c84b44f78e860cbc1969634899716ac294861b2b75123e9eb8a7726f5120e22886a288f71f34204840727ca1f0a23cc09b05521e0223ac031006a35149cd846888e7017c974445d80b64ba221fc673084b5bec34f44238df24992205c2bb0d5d100e0839464817b16b446d88dd114e20ec23880c7017a082a1fac3a7075e33221f9c4a707af5c348df8258876f3f1c8b992b2876b044c40b43878a2250521b0c1d300ae07421acc05d23c50d5e48487250d210d561cf976486a71704407434d8df20d2e3b5966e86831b9c3718b968677147ca504311806a0a8c17a8ee68613134c986430590465b32178c29b07360b3a146c8ff10e60cec34942898faa434213cc74f21d109d6baf96cd0b3e52e20abc15706564142138c6f72dd509a637e92f084b710e4740424788ba3afa122c72521a908d61d181d0841319ec24186c0839b026428e942e83770cac4c6419fa9fa1b6a0b6ceef1de61e9c767415d8b6e4eca0a6c6eb2dfd052e07d90d881bb5d8448f828f1062066a067c91f075e065c9d5950281870a6c36f40bf89a61b7a05bc4491299020e6af8d491a9d01f63c4874d2c7101de28581ed11f901be17d9432809b0e84205402981fa4c9a012c23d2892098cb21945e801b016c7a3400b899e4d02003c007067e02dc77f806f1dee002c006802522c63bf42478e50804b001c19f80b71dfe01f473c800b1e060b6c16a804d1e2e3c047858f15217209d435d94b91e19001e05b8eff00de3bdc03e8e790106002c00680eb000e00a40128f0305aa0b640268f011e0e3c2c78a8245093a01fc05f88590fe5009605b8eff001601bc77b800d00ee3c1c0618f01091e3bf411e8024818701dc78380b71dfe01bc77b807d1cf2020c00680eb000e00a412280bf1df249c401c803f1dfa0aec1304077801a3c3c05b8eff00de3bdc03e8e790016032406280eb05ce243478b80770fe624c476d40bf871a23e48648609055902de782807d1cf2020c77d800d01d602dc77e921f0ffa233400582dd1e020b8c78382e51e2e3c3c16b8f030192367c78a86d3095e433429b8f130c7e384c84b834d22fd02de00582e31e0e0b5c78183f305ba3c041728f17001a3c3c0378ef700fa39e407580d3005250b41c68ef90df23c541f084af067e498403f4083801600340858f0305b23c1c16a8f0105b63c5c16b8eff019201f473c80831bfa1fca041c00d02163c0c0268f0b00160b6478382d71dfe21046fc404d80160b6478382d51e020b6c78b82d71dfe36d4867400b80de0034075807d1cf2002c04180b72836142c286804d1e263c5c77f814b1e0a390478340b780fa02dc086800c816f020c00580c700de3bdc00680eb00fa39e472c8f0f1e2e142c0268f131dfe3c1470983b68107002c063806f1dee0034075807d1cf20cfc04191791dfd020e787804d99ee3c2c03e8e790a1614347898f170d7a0532005c06f1dee02fc0dd80bf033e1fec43687f3114e01bc77b81e31df2013405b8eff0016020c78180dd06b20d840ae8f0b01863bf40678f01048a23e41c382d0819f00340758e2881870034a0d80d3019e03340038d9f047a030c784855107690576006941b00de3bdc0f58f1300fa39e46cf814d0b12374206ec00d017e067c3f9885300de3bdc0f18ef9009a02dc77f800b01063c0c07580d300fa39e4014815d1e0203746fc415d84464fda06ec2331c0502fe02680b71dfe002c0378ef7001a03ac03e8e7900ca45a4002803f029e3bf419f815c801701bc77b800d01d6034c03e8e79000e00a46cf808f0122023405f800300163c047868ef900ee09141c687f311f243248cf85e1028e0ab4b8592d2816f01340378ef700fa39e40b687f9107a3c1405b83e507ea3bec0ee8208816f01f473c8029039a3bf4118800d01d6034c026816d0fe6464c138833f10a602dc7818e031e0209cc0378ef701ba4fdca6a81e31df1073600680eb016e3c0c0e683e50fee05b600680eb00fa39e403b819f000605b20e6c0b71e0601340378ef7001a034c03e8e79005203740b681e303d6077477c8f131df6506c0cf87f30ffa464c46681cd1e16) (q (ReplayFast.packedGroup 6 0x12dc24481dd05be104c19f8025289e1a9405d893710524694458883b04061a9471740bb9ece142405d4025897608140a280a3047a014c17b9441029e0094133818f23363a8c575414f891212dc25d82df08260bdca2086a5067e03f40ee8205028a028c029806d031e466c75f8111126e20a4458814f067338bc822908b2146141c19c42f7891212dc25d82df08260cfc07e81dd0146014c03682d305f20bdc1758ecf1d7e053c1d68111216242a482490950a1e0ce2209c0fd03ba019c11e8d6b22c60a048b2912705a60be43528ecf075a42a48249095216e1424047880910d50eb607e81dd00ce193c2099045211642b404783e70a1a460c10742df83ba028c25b823d1eda429c08882df1ad6458c140904720c60b4c17c808f01f645ec28b90b485bf122425b90a701463db4772882911625c44857805300da053e11e8f47065e04641338451028f3a241b196fe8147028c0be907e8147028c0878ec91dba077476d833f097612dc2448147234a20ec0a782039f8e42a20a7c10f03ba0cfc0a38829116203f408e823d0a12080ca278c7d1285028e036823d2e3e3b7476d833f1d9212dc24480531d8e0364a2086a50146429c857850f0175028e0518089012a05f476e8edb067e3b2425d84b701fa053c83a40a381b2510435280d70126025c04a8edd1db60cfc76484b70912032405d90a701460a9485240bb88ee22b487f83ac814702ec8228f3f21463e9416f84e321164a14051414f83ba1424209814f022e3e9a767cecf20bd3b760b2817d1f153b6e25b823d00da449c0b290c306a53b3e831841320cd3b260bb817d1f893b1e8ac82669d4f3a9c75b4ebf9ebe3dbc7b68f671eba0b642094eb780a649aa753ca5b096e517a751c23d00a601b4939839b2c0e0e4413380330cea0cac6ee80de8cc319ac0fa86609d3f030c28f93709d3b0164133422b8456043274dc7870f1632e274bc4b527c53a2e34082990db5394e1cd829b059901c6038803705060a042aa8e5286c7147ca7e949f0aaa0d8a744cd6b289e1dc4a5c4e7f8aaa04b273cc09725bd39ae3aa93029cd3430486395429cc316a42d38b789cb71e1cae340df81be021a72cd663155d390e02a846a8dc315342cd4403820e01b40cb860908063904370809900de390c728c5ed0e821b6a721c197080601b408386091c821b8404c8e430e861cd439d863303061824b8581f300da041c07482f702d60dac64e83da9c87065c036810708061b843048e41013201bc36d46e18c1239040f985ef0be21d0437082fb00de1efc81a822725f9390606d84d70bde17c497c87410dc1100e304810700da025c20184d70bde17c497c8e398e821b6271bc7c327ca1f12719c6790b0938c604782d51155131e26392572e2138a63e494529bbf377c4e091589c3f0a6cb7f46c38e7e1d0c3614ba39c3e34f43738ba29c3f1b943718b849c3b1b9470cc6e31511385628f949e9be3065c6f84e138ebe186489b47a78f4e0faa703c7890f162f02701c28b070537f6262975e910b0e9c4428dca8ae715142db85728cbb1d7432e45738ae636246fe93a09c0311449874dfd88325b920aec54502ba16dc6c48139083215ca6fcd6c9191537deb0880370d0251ba486c6cf0dc624326d0c3a91bc91fb636787ed1b4137ce30c8da69be35b1c1f54def8a3e136a6ebc7a10f3622644a283eb1bae539a6f2c3eb23ca47526efcddf0d39378e14a86dc9bc31d0ca8d4ddfa70e097c3514ddd938258d26eccdd91075360606c96111b0137668d292989b031dcc8ca8d809baf08147fe4dd387525acc47b4dcb874e0e026e2c743065e58d26e1cc6d1aad213642693928b7f0e9c19285bf2959370617182df201936ee12894f09b731d7c1b34da78752540a6d1cda31b4d36d637c94de904b0e041bf9299104a211a6d8c639283936be1d78914827304e40a08036929f076c4a748658dc621921a9c76f06a536b60ed971a87e701041f9441381fa104a6d5c1dd2425129607e84a49b4317f4ad94d9f874257ca07bc0f700fd131e28784c68b93137c72144578b92115a1aac7d706a9100e036840283e314240f84d9d8f924d8a104c76f0411366e0848dba8ed319e43b44d978cfa5d2a6c8c03b2eb136262db97689aef0bb48c54d678ede5cba6afc0712e2535262d993bc836707dc0d94cff8f0e55ca67bc06d2a15330e0c390b28e631d343984cb7873a3eda635d14f18d5049e19781269957149490d4a4b8eb6292a64ed6172b99314e37292bc90c31b9443048bf8bfa22fa602c6132ab5172e30685ca92a718244a94a778c7e5962510c7c92c491e162fc878494270cb460249f78c1255e24d8c6cf2abd10062008e92931b1b6436f852325ad26061318267047e5d8a4b6c05d2295253e077820a92870a14141833f05a6053a49fc2a923f924f63ea95a692730bdc14349318bfe10e42d393ce921b1d24484936912021c7ca3348dd8baa131442a48dbaa3a1df223dc7cd08f5234e3eb83170e3518de31b94a4915f0c4c90796408e4b4da43bb872528f1224e1d193e088af050422b8576911f513c1c8446d874611b2437c7d90c1e19aa436c53d1442175c434c12f2cbd219630095ae90bb1d24a79485b8b52587a42cc22128d521368f296dc90871f5430686669083116ca2f48318b5253b2413c46308d2016c87848238ede) (ReplayFast.packedGroup 6 0x3d360369606861701b41854f4b80da4f5a7a4c06d2e693d1e036937a9e8b01b49f24cb780da32da7a1c06d1ed53cfe0369540944f01b45134f3b80da3d1a79bc06d2a610ef603683bc942f01b450b4cc380da330a798c06d2c213ca6036967a9e4f01b4b024f1d80da423278dc06d273530160368c049e2f01b48ac4f1580da5192789c06d24a93c4603694309e1f01b4a054f0d80da50a2785c06d28693c2603692529e0f01b49aa4f0580da4dda781c06d24a13c0603692f89dff01b48904efd80da43d2074c06d01d100de03680369df701b485f4ef98df20a6c6e287c093ff065c2eb47cb9d464dc2317c06d0f9618ba184c6f909a60c2475a824d0e760bcc6ce463780da0e8430487c90df227fc3d187330c6e36749eb83170e313bde036876d26f93bce1f4828b05fe48fa740d4550e425772319c633228524164f48b568b8b180421c85c50e3e1c844828e809de32194a6e4c898c2a02a48154be197c23222777c68f0d1254a2775c3a3016614040ea84c520993ba637c92489dbb185c9ba46bb8f9243940138e288d0f1aec34387d0884f0bcc126842724393b6e18c810503a537169868dc52df93b6603689ff144207bc18b8e289da31b2457b44278e7a109c17c9312875b0e6c1d64ecf8f0e3b269b28afa814b01b4b9c81b12746134c1c685290dba4be40528e849d8f0a6caeb80c29b6b209c88c4d1d8a4a46e2687c7c91b6934166878d051a393afe03681712e4600da75bc39d27893a9e3a38ea380da49d2744c5b727a538ee0a286e09c5f10e465e4dc58cfe5caa0a6c28b0299366e319859a9aef180c9994d17873a0e8c5ab4cb58f12436a4b3c0ed2652487c062944a80e701b4059846d061a0c5430a93ef03aa04642678f2c80db259c039806d098217044b34cb18dc61afa63ec2510b59296e3eb8e6a93271f5c87d49438c32475a109c5fd0c3221b2106c2130172083249bc603276124c60138eae9233065c6e5486b873a3b42404c50908e11c062e684da8deb0e9cb7890ba8d9709449b546bf8f1252d232ec31d0cb919de05c80788c17169c4c9950c8b8b1b8c49845778faa1c6224cc60b2555123e75a8741274511ee30585c488270a841cb440b80be58da1d6c29b275a0e5439c8743065608043d187b726e10e3e3a3838f28890e661cc83c11f961c021b4d3d708f508a6114840e86c72be459586cb165d0bd636c86df05ea51121a5c6eb2cad0ce633b823d0d3d07be24793d70695060e18f8873239a565448c415789c624ba05dc0bb02ad0146028808682af121435e806d0e2e04241758d9b010e056c00d805102ae15fca18818e82af1afc35e87171b3601b4084848505d6021c00d80e902ae0144a4294750306061424c418382b643bc6bb818e829f0e8c1644119812a53e205dc6bd273202eca42818302fa1afc2a683fb04e9037e28d976c817702ec06f8d6b069e374206fc6b70d7a1b6a05dd485030605f43cf8ed8804b01b4029823d0232009404380df019a034ca2080bb0d6e053c20c912c8177014c012808701a6510437b8053004a021c0699441047a02ec06f400faf7a003c0f741bb823a179c0dd42f98bc6147421341bb837646bc86442f780e232c428682db0de90b7e1cd8390814732d48964025804a08f40a7823d01450a0609c857684931d1c0b8c55502e1080e1a9854f2a5905c62a98036829f014c13386711f91051e2cc854d0c79009611e802501473a64a7e8716804b014c11e806d004a261405184b701763adc8ac86b5023235c205dc23d14b6099a051c4b7017612ec11e806d014502ee0128985096e08f4029806d01760a0489382f9040649aa05dc26702a64562051d0c31045009601280a31f2605c483f40a380a608f4133824905f249f411e94fd0d6a014c08c806d0146025c79b40a3847a0924a7e86a5028e053c24484b70146009405d850905be024c17b8f491f223e0c7bf8f1b1c7603fc02182a9245622a217bc2f902b649f216fc24905f249f411e8053023201b48ac94fd0d6a35c2124c053023208f403682491d4e0a0c06c82670d363cda124c23d224e12dc029826704071a6c754414f847a014c10182491ad6053a124c23d00a63a9ca27814e8407106c029806d047a3d1c04c811905f249f4b08836308a23ada0a3d44908165b32095c15b1f2902ee7c7817120e901c62868536804b028c25b8489047a00940388d6b22c60a048b2912705f202ec7eb818320e902ee3528067028e14240958477235a080c7ac8f5d01763d7a101d78f1f9a060c83841479eda424485a978f0a2e0922038c0a3096e12240298119047a01b419f80711eda429c72f8267105211444589711215e02647a38dc5028d01c611e805300e2513ca7e814fadfe099a05dc0ff1a2d01c624486a500e202ec095c829116238ba05dcea70d6a0cfc0518053023208f4036919704ce397c0958f4a80e33a9c35a827f0d4a0cfc01280a3097612dc2448053023208f40368fd721523d9c083818304ce111c228814f02563e9403881e3232e20a446688b12146141c05d40718132147c26d8dc500e102ee08890a900da428c05d90ab0a4a080c0fa9355067203cc79f4203a0ba5e4c79f412b888e02548ac812b2d95053e2238771028a025c36a8dc522b25b2c85183690256141c97c8fa51f2e42ac05dc5d30c8a1002012c0a30976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a61b895c30d7a1a4c1e183c50452148c29295448d27570c05d86928d831b243728a928d270dc434946bd8176126235bc6011a991ad63648b230bfe2c1227dc6c916610db62a6836c893326c476889b115e9093612686dc88e7063c028819284531f5c4c28eff01d24ac4114445d8bfa1804580434f873e22ba140c7d5093108261e683cf01d1062e3cb871a817702ec0b6c6f709021ad20a0c2c91d3a0b3209cc4fb08ba13fa05dc0bb02821bac09c86ff02da071430b93a0828302eca9c93a10b6e345a05dc1410c2e04e405d86eb0dfe07140b640bb82b60a0413f8209130a11ccad28f31069e121405d818a88e705043b885a102b60a04239857f0d6b19e475445a18e821624360447390461adcbed87468503050409c87711d761b0c68a967302db0a0457d41418dee1dc44c282090282056c73f827f02da1b042be848501765f6c7ad8dd1069e062e79f813d03150d760138f9e85031b3c59641419cfe05041ae9728828339fc4c2815b2efe166405d814106a254940b0cf0b0e2d0506ac68737130a39fc0ad859901765dfc13f9475028204e43b8828108e60582140cf3f03190586097934f02c233246889321197d09d6413932e828316f40a0416d8e821adc2d041619fca05b4a2688d882833d743b882748273168c4c28f831ed21d542a28f8d1a2e1bfc0b08d671b121acc0a091c5195607d41968f31050204e402a96b082831d5474481411e6d058635e86b5104605841ae917f2389345e4c2820902b636242428f8104fe09f405d815d027206347888d169f03056c2a28771130a3e04b4d82010cfa057430296732c8d3e367c193a11ed33da4beb427582b609d27c1c6f72a713e0636196189ed31b3c2d48b0e9ebb1f544c28d1e84eb241413a4e7f8ee25c9a68fc93d0ff6089a68dc7590bee186488b4d178f321c5268ac6170b225b3a688cbe30d9e3032664cd6f0d9e346a65fcd110d9e355a2b3c77b2aba5174491868d0e5e159a645d5a1298d321e8e693f523e532161e8886a946b09f451a4c83835239fa640c5251eb931c609d8036987f17fc2fe8b03187b113c5874c3b8bfe17f46944c398dd633ea61bc78722b530d61e280e898470e6cb194c13aa86474cb464be18a9e3da25ddc0cf15f12d1e2fc853d252e473a32dc5b10cb51a1e29e8686920b189c37046858a324362113c7d50c1a19aa067c68513a2089cbeb8227120a3b249c98921218a2b241d78af324d22bc43049393124243141d78af324d22bc449188870a9a033a482c2270d0a4d947678c41187a304c61b8c3f18764e4c2fe8923120a0e944f48b47043e5a02482d365188230fc9c98923110e30eca8186170c3230e43049381032e5ae45d542278d0a2ad47648ac9044e183c3eb8be112092df63b78274920b4fc430b92808fe3136436c4685a2721fc43ae936507ea0f6c342890517762df46638cc127e21dec30b8619124632fc443860928fa4e025becaef2faa2df25ddc90526ca0f6c1fa87f10d0a1f54307822117762f862d1866a97771f549f8861723a12df619290c127e239a442689f3124624b428c8887113a5d8447b91f305aa3e0a482d36507b60fd43f88685190e320c6388b7d17c2321486085fd124624145dd95512b2e4c8410286e3025e3e02482cecf12092df663887d50c1e2df437186e519022d5c68b80b3276208847c781d696fb183c3ea8b7d0b465a525bec75d1d9e5544a8195dd040a185c300884319011a163ae93651d9e322c68f8d1119921a1462f8d1b2182554c2fe8923040a577444389e90dc60e045be8d07032e0e8c3c0c0b30c2a074a342c7d50c1e2f8c11086850dc61b946838f9116f91a16110860f1d9e1a14b768d148d0b1d7429e85f90f0221d43428a588fe34d941fa83db188230f4609913918463e343ea860f175608843f886e30dca30d45a38f919d5e4fbc7c7c66b0302391a3f8c7d52dda1fc26fcc61710851fc618f8c370eb21d247678c391bf214f442e87f110e93e3661f8c3b1b4e37cc2ef861718721b8cb2584d318693e1630c94d89f0703ec8e04f81a7de32027bfcd6b2d3520961d783250eb21dec4f289231242221c43e88252c1921be113886e9dd718547754df9986e17e461c470d8e161c3407443f59bf2308c6fc83f518e137e66fc83a72d9231027bdc2cd21f23a72213c7c90df2109c6ce4f778eaa5a926e2c76b1b893be63e490fa9b8b1f2477c4427884e3712123c12d048e00da7bac63901d138de3e683f71c6d3dce16a900c878f0f1cbcf8f4a9edb3db454f4f6f825e3daa7b6c257150d3dae9f7958908d939e61d1921483fb07f42d045c78c26171cb4a4d9f878259b46cf831703dd367e1e0966d0f9a367c0f7ca2103dd18be307862e80db01b473c411980da04621b4c06d06d10926036824882e301b40b8439980da0e62051c06d01450a060368280840701b4101415d80da05726fbc06d1bed25b6036896c9c6f01b471b413980da04e26efc06d1bbd39060368e409b0301b46c0498d80da26326eec06d1bb9206603688188ff701b43fd452980da14a227bc06d09ed073603681cc88eb01b423a4f6980da3fba299c06d0a6509a6036826883df01b40f7400d80da00327b3c06d2e3d01be036806e9ebf01b4b004f5d80da57827adc06d2d953d6603693869eaf01b4bd94f5380da5e0a7a8c06d2e49) (ReplayFast.packedGroup 6 0x3f9e33f831186223f3a657ccaf19ea0e9c6334fe58cfe3f42685cd0b2f0a538a7f1c7872c593f6e14f8fce9a7b0eac6634c7598ea1b8c3728b7e9a533f6c69e8d5498eb2e343738d28982f5ec463a83a90756305a69ec433086e34f27edc435086e34b27ebd7891fab09a47e54fd38e9643f2126c487294e4f8c073824c9fa35af436c41fd8e7e1d1410081fc81475e240514fcf89a21b7a334c4d70cd13f363c58cb29227286c4894be1ad9a4f8a489c67912262f8401b4f7f8c2618542314f358dee3dfcb6646ad9f9a3aaa23fc47f245e03b479a46a98d521aac35690768d53405435490209f9b405424b90189f971b6c36e80991d453f2602f84689f8303bc8c04007807a00ec003421181ea08426fccdf91d9641fc24b90749def039c8d949058ee616f40ad89048c5718ac77b4fbf8c123ab268fc7d51a3d3c1678283609f7b333c21c8cda969b2d2c2fe8b4c89eb10b427a4d9bab5231521abc7791246249447f83568d0f234434346918302059c2a6876b1b3515a647f88d10d221cac2b44eeb8b523bc2746ce8d0fa204bc7754fbba90a3aaa7dcc5bd1f5d38be21a8e2e9a9b157c6a64fb79e3e3c2491a80e89f6b0944ab843d587aa594c2fc8d5c947f283c51f4faf8442089a7d6c60117053eae2ff8c8c9f4f2efc2fe8bc29f4b207cae84f9581663e527cec28b2ec13e661d186152a9239fa7cbc5b9210504ee0a1813b1eb13dd67588f3b1e593b1e3e4937e8c7718ec7ba4d178dce18042198d168b8b03f4afc45a18ede1682067c775019d0f1e1e083c68933169c2e24073874601ca1b1c49906c501c607f8070927f03b449f42458e3a091223ac02d08e901ee285807a9cc303f4730451381ea144a75bc6091d6d36c61cd8ec68ceb1dac6d8444b8cea112a05bc549016d23762fb88dc9f2b17f49c243578e960d5a7c9c06522d13e4628392a09e9345747a44f8f8f0e515a3dec2db0f793d7e0498f5e91db079c47648198a9a206224ec49d2e8509163c6824488f30bfc23c4475803e11d26f4c0fb1bd100a60f0802880f7078403d4e618a124bd243ac78b10e92dee7308b7a9e9b3f2c7a64e61ad7639842d58b8a9f1b41c47c0cda30dca2b1a7b4cd570bfa35ba786cc550bfa31821ead6531a990f4e1ea83d31e193bae2168eea99bb3a349ea92290f09117622e8b0d0bfe2bf261dca092c46589a2e5c79b059108b63ec822d0b951ede55385a7154506860fc87b682a306840a8969e985f18ec94d4b55a39a55ec60e41af835e2d542f787451e412d560d785f08ff72d54617448399de17f466e447b890653d4b09928e85031f5414087fb08f52b5656986c915a91ade61d86b71a692b9e57286c915cd3c6e6ac85a71ae51bfeace8bf48d871b0c37f8b2316412fa6b178bf10c022fa2768cc670b4e316a762c0d301a2035411183e30a650bde07f82f69d774304496889d1cd25664b464ea98b4e4272504c76f14113a761d196d29d131b9cab34e7fa8e2038272ec5450af1380649990c5295a0eac32392769bf35b0c762849d20e537463ac87aa9b130eac57d4d67a8462eaa68bc7271d013456438887d22251c9e3938562835b05c40d6935082974304496889d1cd21464aa8968d03c2052a688c6b5169d33263eb84070812086c77f4cbf82f606042044a7794ee57042fc8b94991702ac27f405d80b201740eb4c839e7e075a61fc613262d2ca678b945e81774d9405d4b1b82a604dc64145518c1e1542588c1710bd526c63a986731ae122be100863c833f513c0cf46c19e2e3d6434e40bb915e02ec3608e01130a13dc3b98753130a19cc9878d711bba1d1c22c8fc324125db428f86da915f4dac05d488f8b823972436c28329fa516a225c44b0d39209e351844b1e351b063ba80e101751ad69c9892d113a248c44383a90b5a530c8f945c78faa171a349c12f09c11a2e1028df889c3322c4354445888a285a114c6e32db502ee05d84e10452183c3498219044a1a2cb494693ad1612622b3c32b0acd1a2e4c282692fb5138611484e107a21a263b68d9c8acf223cb0c44e18176159c3448b0315522c8424c8c3f09f61d643c382290ee6056c2e09139115e2c3c8eb88270b4e16342b2820509c204bca63935d16311a2605d856715522c8424c8c3f09f6113c58785a70aca04bc05d8499089e2c3c2d393931246238c468861504520e7461f877302b6170434488af040a531c4368b188d131d6405d84990ee6056c2e0844f115e475c5874567817613ec3ac87870d922c8c2b386931556163489c8b108acf02ec27d8b230d921d643c382290932113c5558b110d86159c2c69393025e1b043448923278e234458d4229845202ec531849884531a2c05d82290df213ea114c0bb0d6a2c84114868b0dd62b4c5728b29075250dc4a38925272623662d39139161d1ad63ac878704521a2c37580bb09321b2456a8ae707521eac4a390c5124a1ad44d893928d6b1d2435a869312651a2ea9c97a50e2e0bfc11480bb093213ec345913916421d645698ae5161e47cc2d3935a8d171b245918aab15aa2b9c64383a90d1623642ef89b1889e1b0a46cc6c916461ad43498aab0cf62b9a457c6170c321b8458c4827904e2c8c3619116904f2c8488b86ff8b4e2c3a361c6c91646169c58846bda89e510416446938d921b8c58244fb89f62cb21e2c22d2d15)) (q (ReplayFast.packedGroup 6 0x38346ca803f2401409e100902707c5436e7dc90cea1ab598c54193f1150121a68e788692d714346960973d0019381e7038cb6a1531dd48548c5ea19f5c0c86350cb9d8a0a6cb4e50c3a1863502863c6831da142febba8b5a9da3098c00c4c679e8e3822620cc671da216ac2278c409fe33bdc76cc06f1e2a1b6a4a0c7d7073e410248dc91b1fee25021e9c42d0d290ad63a586e504ae0ad2058d0091d6a223437590be81570e6c14d82f1016202ac7c880931e4e3d347f883d31e8e133c36e4de387360a6c75082f11f22024c0588f271e9a3fa476c4c13a3aa24b444e8e7b0c920faa45dc4d30c0e40d42a6948711764e8c0fd84ff01563d5c1348de2979b550c7fb94ac857b1f5437b96cd0e32009c15e828897570a6c1f04b45925a227449090c5124623445a290c720ce2f8c5d58c131799431e496889d124243145fc8bd118262eba5a2c92d113a24848628c011762304c5e94a85968a2a144fa4b3d9676419c59e50b18c5a2a72703c2a11e992ee630b848e97371d643ae8e0717712d4e372977521611a1e3bc89230eea1d2c653870513d22e4c63f8b5316c61a1c5cd50418c0e134c89887370e6a17ac9a88eb503f6322c1344e07aeea2d4a3e9c74b120e1f4c70382572081423e766908f25ed029626980c31b621d040524d239d6a4e8c3758d22a18735cc24c8d58a0cf10dc8334f7d924224b4862889d1efa1eaa85fc94b2a853f363c38fcca16f0cac85b466d82da1b0a32dc65b0cda51ba683d3651a0d42de9b3959b1d4142d61d290b385fe1faa817c6791eb5219e371843906ad1c7e14596b486af1d241ab871f0e3a40ba136c26d10cd1c962d58724a16353bc55750af81c60bcc8154b9d9a6a1b9c5ce47258dc61c92486c25728a11c9648684350e4942b65fc849917d942ae84e8c0ea1471b943718b38a073056485147db8d021f6a0d6c01d0359180e3ea86029fb719fc81c4fcf8cfe3f6a7c8c67f1f9d091e2fc9676816f02dc1234dd78752375a641d6031905214607e88509ebf10547c841ad81ae06b275fd09b1d7d06ee0fd81ba8fdb169c3f64e4181aa390276cc1051ebd006676c801895630c7418f8ab080335c0c00c500b8c02402a84cc0c31d3e136a805c6e32b7d3cd627d86f729ed38668a28ecc956f0c4c0e74019956e386400c8f3501765dd454b4f3580322aba545c24520161c1200cc9d1156e02ec8ea89230f0e38649b580192bca3874545401994fe006405d91d512462fa43c389e8803302ec00c4e19a6d62cb455b89d101764dac70c4ab7956e23b633c8f348ad3146447640199c3a1f643c391d512460e843078e19151657945518aa110ca180421c856900321e8a545ca8914fe2a2c30095be9c332c0c58786011c31425621c869895272a443648a92956f274455b4b8f8b5615c255bd36b0e9221bc55b84fb0d861e1c9c9892308ba38744834ab790de44ec9b58ab7212a50ac84c828d851a2e642d387b7162a5794545428d8d324fb437f8f1b23aa248caf2828d0ac22e3a854c77517ba57945bd4ab790de44ec9b58777124621cc55b845d1c322a5c596957d155d429e10f804ca14b59e486650a38c6a47b2437c5bd10dd08ae042822aa137025404c85eea1331adc42e8b2ca12b31d43bc85a712462e6480088731b3655ec6014a0f87425302301c60324f526e61d18fbe933b26e44cd83a913391c9e50785471eb510ce30085a908661c9a848c39d2bd12c4679d8b1082a70e9417f8e7c825b0e7419581a7026e054c865812ca11f1bacb68508d8ce61b7c70a96fe8e4f1d2439389230eee1c749b6472791a21c9a610c3a106e2087c207466b8c2600740a18c2087770dc41dd46678cce15ec335508b843e0dc4a924e9d8ea63cda50bcf270c26285c77d80370ade3a72841c6092dd141f61508a26a0ef0c941c250738df25bfa56cc78b15b121161d292d885bb0b74422506b95161b9c57e47278e4e241a833c5a90fa1418e37186e51691387670e90629c331d643c391d50e0a248c83189e91c31418e54886e7160510060f58400a0bf5bfc9d382a301ce527a82dca8f0bfa2a2a82cc1770981415e6f5818ca0a31be43f8504f899e03a2826c7b50fe141262ff85fd16fd2ade55b8abea08b4114b33500795ca2b7656e8ae309322b7a55bcab9157a2adc8038ac0a08f134c30397390bde1d043da8eb4a08b17dc2ff8afea0831e243c58b5c8583134c1604d4f9a9e10e469c4d2985f63cba39ec73b0e7a409c7974d059a52341281fc74b250d40f63c4878b18ed40ee36d86dd0cfe136a81cc4d50e1e1b6203ac03f00e940ce3dd972b0db119b6336938aa05709a436d4ffd8ece3ff2188cea3062200da797d54f1e5e17b23f8cfcb012e3a8c3f88036a04f0bec17986daa0171c7c7e950099b9617cc85d44278f921be43b58d0f084d401e36484988f831f2437c8427884e1f02801c5fd195132663008c989c031b8c3ca4caf8f0e1d24ae78e00985732bcbda8c2a91db045c47650018dc61b945c14fff8c2a134c81c88188be70a2c0cb85f29ffb34fc3738ba49ad31e1c3c48d689a670d046994ff98dc61b945b34ff78c2e3fd6375848e87c30e441f08ff1872207e41cb4fefa7c64a7c36c4fe5a7c6093401a8fe48e4b1c743924fed9fda0ebc1d58c729fdb30541d48c249fd706ac304855309b217c27f4c0e72ab1) (q (ReplayFast.packedGroup 6 0x114c83c8f748a6702cc1d1846d08872ec4907424d91da0d8a0bac68302ea1b2412687d51eba1b1455585a315265644560424d82ea4d9447681510d921a0c59184fb15262b9c56086e5195e3aea0bac68302ea14cc341877502a2110c0ba8377019e093477483db1736098c3ea85c70442216411386170b461ddc4918b450c5a2b1c86a8ff2888705440ba8ee91736274c3ea86150886168c9db86610ef208141128923125a09a444e871905fe0fb48588a85166d110e0ba81510eea0ddc7cb428d873a577c2248e0682eb1a0c131877502a20ddc3838175004606bc1ce8b3d125623ec30a84dd0ab60a3472b907f1ff643745cc868720e21a44703801f007202bcaef813d07c60a14a2c8f391906110c102901f011603cc04f82d32152194c03480770ffd1a461318ffb1dce3f3c37d87111e7e414c7e283e72f5d1a1e83f8fe92d2e22bca0790850e2e19240378fc4851b05440ba87070046156c229828c8ab719e4b6686f72ebe19d414f84cf1e7d0a36341826302a2008c1ce83751e86381c79389390fb505d6341828d019e054438383db0eea0ddc131824d02ea16ac5cc8c2b1fe509367f384d31d0a5d7ca42824c82eb05443838b9b167a248486291390ab6110c5a981748ab73584343428d889e054438383db0eea1a0c1bb82630ab61a4414686e51f0231fc6c38ff320da304c5cc455b967a248c33c86f71d6a156a348c77502a20ddc38383db167a248c47f87c50d22170483747c587b61a0c88c842d20e21fec7c08ef48e0f18543e494531f3e1f141ce95d92a1e0d3439a932b2dfa1c1c9fb8eda8ceb0e7430a86748f8b50441a645338faa216411085c714c6274c30a839d2d2610241f18a830e721cd429980a91765112622484d110a91a4665381510d063e0456387c51e9e5dd4348455b82a21a0c1ed8f8d0ab52fc62348fc92cc92f0e439888710d12ece79082689763185405795008e1b19e438695aa88a71854057845295ab0a5491f4a838c2a43c4281933f09a23f2252dc1a7072d20962698db48fa7134401b47c59e9e47249ca8bfe8c7718ec0d743bf99b217dc66d41af873a0efc3a081ae8d2324b444e8923110e1a442fb8bb117821bd45e94691925a2274491888717aa2ecc37a8bc28c7718541ce863b2aee0efa33ac3e3081214ca31dc1ab208d156e3e9844394ee5dd4215cbfb2ca22fc2203c4390ab654321ccc60928da3afa1bac4d1088619fc2154175951e2a0454183af123649a4546415182a22adc0ba415182a22614341817526ca1f5c87d94f721961bac37b8269042e5a041d286c319f63cd20bac175218d0da61d086150f9a543c1ba83991c6e0da20bac1510d9e1a0c10f8407045a05d40674407843e054436483a10d064d943eb8e6b02ea1b1427d8ad515822aac361882486d3085c11183690742437c7f8840686d318541d087cd21be543c63383688813069c09b81d086eb4cb41ba84088c7318541d083fb2e9204dc9a944098c2a0e843e6932d0f46102420790df21c20bb41e5863b0c7200c409b8fd1099e3d4a31dc7cd21be447c6338f02849b09346fc41518742433c52d8150878f18549c6415182a258f41e343c98c2a44941d087cd2a1e441c39c83c921be439c05993ef2e9204743e28639a6a63ad43df93a287931f341d083c12d0a57ecafb8c810f850f1e10f81510f9a433c30a83a10f4632fc2078c4107825e7c1e583c90c7618e41e380a907f604dc34846398c72521c33a81b3200918ee1d087cd081e185488f8f032c9218ec33a9004997f0544620831714420f1a620c3a1219e054430a8c408d231a4486447c5aa1e1f140fd90c90bce13fa620c7cd2a1e36720a8c21f02a12cf68ea877d0ef21d746204151a19e054405986152e920c4cb4091cb247d21863eb90de851b1a0c89d942b051914ce77386db054200da1f1c13d2cc90efe26995b8849f1b6414f904e835f18542698eb5280206ac0d78d1c82a3433c0a881f9843e05d63eb90df2f120e840ba83bf03f203540548317021a3ca40be83fa83f30efcbc483bd04d238220bac61507424e3439c87d7214e5b5418b81a30a65054686787d721be5e247628151204e429c1878175039a3d1436c4175a19e436c3ba87d721be054481390a72f725e24762868304c618541d0938d0e720f94204853303b207ec0e8836103a64dbc097817d026e026c6ca8311049e0a2c3db886118fe45345414151a19e1f5c86f97891d8a1a0c86d82630c2a0e849c68151215e0f8c10b81751caa381470b8b990c92393a0bac151219e1f5c86f97891d8a42bc1f181f90742185477b9325271a1ccc870936f0b35054686787d721be5e2476290a721ca433c3eb90df197e436c85397b905fe02bc04d97891d8a1a0c131861507424e3439c90e1081214cc0ec81510622093c14581752152383c2448b991c4a37fc71090a51f8d05d69d186150d062cf49b78175032e1df4491888711a2238c316936116ba2d7c5b1821316b52cf61318e0d1c4639d47378649173105d63be892327461ccc0ba89ad11a2217c34180cf167a1b9415b45338fae437cbc482691c1214ca65fd0cf0fae437cbc48ec50c2a32fc85783e3042e07e4ba44cbfa19e1f5c87093a321be5e24762861507424e348538cbf21cb085c1348e091dfd32fe39990cf0c2a0e841fd9749036632fc2cd4d959c46) (ReplayFast.packedGroup 6 0x34723abcc9f0bfa32b2335c171278200da18ac5f50cd60efc18a80b309a613fa335c0bb0cd623546da817507a919ae22e80bb1b6a1aec0ba863b1e1a3da4ae78bcd195225144439008816302c453b87770c760c22058c7cf1b7629dc3bb863b16be1d5c33583a91bee185c0588b4d1fea208a058d3a30e8202c26fbc7cf1b761d6453b87770c762d7c3ab83a9226e25144438df120122d326f8c0bb1cf536ee5c885fd173d36de0d485552e7132666da83a30bea120c7b48c9b196e2fca55ccab90bfa2af218ad5f1062a333a648cdb7193232426dbc5fd1f55156e1d182d1059202b42ad47cf8ea217d43e78db71126530453b4db78746416a676c2ff19d92d7e5ad85fd16bd2f563b083af0f56251444397610be6247a5e8cbd10bfa2f521e5c3cb2ee136d630a83a327c23e626cac197296536261d693e89b032034846930e9acb0a6c1ce8e79247e1f2e8e1931517621f2a6a4c251113a3dba0a7c74f0f161e54446887504a209e496c82ff0516053a68ecd1d025e473c4388873236a226477992d89a3b185405983a327de07541028df0837706ec0e9461b8c3636da65bc3a9016632dc44c8873110e473ca9f96b8996f5b748f9820505fe1e0423681971b7524c649881ce98370a2c128913297f71e1cae24a078e9e281a559cd8915691d8e3b1875f18dd1fae01e931a8e23179cb9545178086044c046806b0a2e0b6c931880b233220040cd809f0b9a137426d4705a0ba13f2342c22301d117a69f99795087d17963ba913917b91656a6187ea88bf0e741e895eb2bd2069c22f82a10b29117e22f86a28b2b3d64b0a8cb689831e54ada8704893b1d841a296af12290b16128801885030ea43648da12a6a5dd41ee8e7b0fd603ec0f082e10d09098605d95e4833f0e948598140800f125c0034195813254cc0ca84db261e4dac07380d501ca147c8468b230e2e0aec3eb8318832b065438b86d10d3e1bdc0cf81950e361e643e792b10e2e1b4434e826108aa39fa130c2612a66065438b86d525621b4434f869d00c2147c37e871b0f325c041a684650502168c03080990ea65b9c79f801d03a63cec05a978117f64e02140c34d032a5c0438b95330daa1c6c3e786d10d3a1bdc34f92b100c23d34140846506ee2acc837904b202241b48388e9709760b5c07f90691d7a142424e42818132065438b86d10d3e1a7403095331d3909860ca87170da21a7c34e87530bd2338439f917f032a1c6c3cc87cf256239fc0ca87170a3e1d4c368869f0d3a17a467080990e2e1c6c3e7869d0dfa5c041bb8f3f04c207dc2e0859504d202142604261903253140de85e4832b1d4c0ca87d7141d0656162936b04c217842f48281069a3e1ca9980990ea651b40d58c1b285a14146148673261e5b147c486db00c244a46f58711262a06fc0ca480f96c21b9c649450584be097401b41958ce602643a985c10329001e0038078832b065479b8504858b09842f48281069a3e1c9cf936b04c217a41a68753058a4e64368869d273a347467042c5a6d650b413085e10ea64c54b7f42618ce61a7c162879b0f4209849c046d38da62d42162c2c50e223efa162d5330ce64c3c36d80611e3a50b2130c5dd26d61c4c9038ead0da218d434e8061058a14741a680990ea637acb228261101e2fecb6084c101c10a063ea87130da20d3428f869d293e0a0430193dc850302641408cda8e2b50b438a4d1d8eca0382670c74721f204a47b34cdb8efe038203fc0f500fd33665748ad707522cca4b6c06b0122143c455411b8236107c4b64cbfa18a384a657d70704c52e768008b9c9903529c3894c67a6ca038262ccc590bfa319238fc72d0e3e188a620c45101c130ae73c8c139762099a603c25726092ffe3a78e8297f7163c2c490f887b3034c06883d89767248c49088e3218a423a078c0f11c612eae28384df21ed2e6e1c594028a2b467c45385152f7629ba5c5c04100f25e3407a8fb2958b34fc62483ab19a12ace5598ac4904f01940358ec0904702ec1ee44598902056c41142cda72247dc1664297852e57fa0afc459088e057c78b4457938200dc12f882682bf057c22b8d810505115e3b9845682774e7409d8d4891bb10b446e4b53889237da5a2c6731d69263628d898c96871e1c3c48d64833f08f40cf4b3d898a14a2591c2690e2508a63a58228962f10b4a304b0b964a17f458947718ee25b3486b972695cf3ac4796842d098a239256cc7870f162d8a563caab161a17e458b4aab8bee2c2a4a6c78715b1115e1979150860b16cc22b83048817184c0a1840b12992a4e6ba85fd1ab52a169c48a269507301c2fe8bf6921b33842fe8cf28fb71b943ed48af8742087c1f147fb86564d9a3edc2571fa51f166a184391ab51dde8248fad17151c1e19583d126cd093e8158269049d1a463ba8bdd06a61bfa343cb43164d19ae5d085fd17251986372890c877f58241df45c7981217f45fc45738dd64d022adc299073114ce0ad952500a2063a268c44f0c2215ca267c0ad0cd5111621b843519950c563008cda860b11147a8401d803a06a409b961a82eb054430a8175074602cc1828e53004e0c3498a8ec717561d0c9b8430582a205d434187750a665ee418a8f2d09a2133c75883770ab6033cb488df9090e440c182455b82ea0e8c3418533004e185498a8e8b1e5a133c04c8f090166)))) (q (q (ReplayFast.packedGroup 6 0x406428584a101d6005429888c51002120c49740158216403c0838eab2032142c25084eb0daa404c806801501e3099442b401585520b54035828f27f608bc00a8fdd1ece3a5407881e703d63e6c0918f7884ef022c03590190942214403d90190a16128413b8eab0212403c16a900d0afa231c8d6845c84ef078480c850b094203ac06a842b118e23bc29884dd09c613ac80b901304ee527a215c4a104cb46f46c8407ba0420994807810b1f6201ac25090190856433446388c308f623ac377807a890f1734a4f447b894246b46de442b9f62022c80c84a110a10996045806b2032128416d807110a2231c7d891bd020e10aa014c0f7202a4074014901702023aac80c901d07b2099480943d99756231445b85c884cb405c20b81031f620784082900f00d6406428584a101d609948068e951c61099602d9017020240641ec807505863f0c13240759d5601d47ee43d9882e406428584a129ad00a680c850b094203ac29b81031f6201ac80c850b0942231c46191ad08f6442c01440f7a03a190c07b901707b23c8c23dc10508f50f6680e864301ee405c1ec8eab021211ee80782db05aa11ec81043d981ee405c06290190a16128407583d90fe61ff447588cd0a710f662508d9081ef406428584a10c9a231c46291bd100203dc8078105021210ac79140f78942406471682db05aa408480680f71e46138c7438fdd047e4b5480980611b223aac083848707b23ec2243c0d5019a106425b8037090e440c35996ac81ef128408080f71d551936250901901d614c42718f23020a37248074643a032407428580cb1e460404081857d1d563ec480c84a101d6190a325c5872035190e03288c7118646f4014800300f115f6250901901d614da065d019203a142c25080eb011615f47bc806703d6032a2bed019203a142c25080eb01aa034c066857d1f62041c7268eab201e00ec68080788be73aac01d90190a16128427194aa8afb40740f0808b2032142c25080eb0afa032e47e80cb1186173429884dd09c6190a2bec205094201947558085145a161c33144a1a032128480d84ab8956407a250c489203203540668e2d092a407c25784a11d56404c0848101020e015420c857f201e3c8c7d884870b0e15f480e864903c23de4033864b05b20b6c16a90112042403435986b907123d6c2f9464ba032142c04580eb1d66032c26e84e30b9a190e2cf90168be70b64808870922cd125680c9015092a407a2e3d013095312a480f455f8a2213222aec4e709070aa423dc6d520191176b8884598daa405a215cd911d550f6676f8f5486730ce4b1143d587b23c3a162c8c3208502c62a685c12b09020e22e8ac70d5e1174058833f0bea0b141ce863b08560f540ba93e1010510ae22e82c5073a0efeb18880c858b2b1c058845d058a1a1c26983af17aa1bac24786dd0c2e0a2c48a91ef2ec102c655c9365158e1dfc05880bb161502c622e80b1054a10ac1df85c6885711ec07043bf88ba18ec1df845d016218ec22c842b0eae24342af8a8304ae249c2f9913288571174058863b23aa5dd44908fa70aba43141d494e71fee37421dfc4590162120c2158b5f077e0ea48a686431a9a1ad22e3c0b115263da4bba85c68abf11643ab83a9121915765e8845988b2157405885f52dd21adc0a880bb2eea2fa222ccac70bea11622aec5f5158e0e849f58bdf08b31f5c870915d10c21f5c5018ffe858b2b442fe8acc81632b1c05882c520b617d422c9035128113362698f2c88b30f2488391250446085c39a8f471d6910ae8018c9a877f300c2fe8bf2858b02c43bb85f511262f7c22c80bb077e248c439842b19222fa416291cc88b317d40a896e90d6d10ae46a957502a24bec35b40b1816211721dfc8d517be47543be864b12c50c560ea828b2a99090e0d5829b1b1102c63e78b0b077e1f3c0588243016636d418a83a30bea05d49dc84590856094423684cd158d10ae3c993950856594222ccaab074636d49dc80b30bea1164128846d099b13fc266836d1e1111663c9939523921932215c77d21a615721dfc7cf0162090c1df8175121a31645a6863b01050efe3e780b1077e020c21586af152510ae041863b0eae24341d185f5196e2a0a1dfc7cf0162090c0598793085611641df84d328c25d7c2168a7319e110ae121831506560a6c1d187931cf20e5c12881ab272a10aa22ccad10f9e02c435d84588abb1e4c58b869888b30c5413382431ac2354422c892310e615741748c088abb35843c9855f0aba473c539864d8a9a056c34844598efa55ac2d18c5f1e36153422c4267874647546d083a9124624b41028887113a1e044e683e8848736d418a848316be090c13386e91952193460149cd85fe065c701923e8dd336d41ea83a30356321443587811ed20e941028de48c9b36d41ea83a30bea32dc7b482e90c97168c37442e9863e1df44e695291a9224b2133c2431b6a120c1ea8f0d0c7632a453b8c02848736d424183d50bfa090c786863b193629dc5f942438bfa36d45af848307aa0c541218e7908da0bfc17482670efa39f449683a5113a21ac7b58c9b025e27345f942678bfa295c1ea864d0c96521c79f8fd8848736d42fe83d5179a099c121823f017d2f366da83d5074617d41ac81ab0d763262133cdb504cd2d7e6aa85fd1ad90c5618a8b0a969b1d5c5418a77874e) (q (ReplayFast.packedGroup 6 0x128403f40b7a032000c28490150b223de42bf901b0a1a408480f84a101d60494755821d00ea3ec441491a50c9e237c41d85af041e02ec0604003a032000c05b901b0afe160c7bc81491d5603c410e8fb08293405401484a101d603440698109020e403c7d881dd001e0b6c16a9021201a1efc125838905465c0c9c840b7800602dc092c5a300521cfc3a284a120320334084810700aa403c7d8864f024a167420c84b71e4e3cc4b7291670d4a1e943df82f7204104960808f230212403c02a80290e7e1d14250901901a60334716835b024a164480a808502ca3d54021934d202e106c79d8cf71e4e092c23c82cb22ce18bc5bc40b7800600a480c80d11d5608747d880b71ef20d6c2c8901514d620f47e381db1f360e2ca4e8b9a816f406410e8fb100ea20a4466904280eb08747d881dd0052128480c80eb1b56052494c833f000a3e6ca0383e5016d000e01487430e7e1d14250901901aa034c0668e2d2022000c79182111f62041c7888eab201e0b6411581e503d23e6c7bc8591202a36443f988a710125c4420890170e22338426e807484573aac01d808b094203ac9174211a0221284075820503be08447558109201e101416c822b203615fc2c19015001e3de2115c2111d56042480783e705b2077c0018f2309424064327808b1f82287c1158a148423077c0018f230942406401d80f12036193c08dc25901ef1fe441e8ea48007128480c80eb020204140818eab201e3ec41f381df01e2406c05b800304ed03c62bf847b202902de327924704b100a680c8029016e38b428685090a0e408480a90170b12163ca3f40b781e23c8c05b901b01ee3aac0818fb12032193c98d8211202603c479181031f6203dc7558029203203347168005007a00fc7aa8fdd058a40542898f790b26162c08d42c581e23c8c0818fb101ee3aac01484a101d616449628f7884ef01946f482c4842302dc80d80f71d5603c479181031f6240643278105201e00a4250845d17161fe43fe883d119a01c4810857d018e08441f283e720221efc844969681e303c406680d50052034c20f8fb11e22403c07b8eab016e406c25090191b22139c3fe82a9119a403492590210daa09dc283901681e3033406a802901a6107c7d88f11201e03dc755808b00ca185c250901901d638ac26e84e309da13bc27590172026106c3888f9b01e2408428682db1b221fcc45a88fd0de61bc40f2965481e31374014901909c6405c275901308361c447cd974505f244ac06680d501a6107c7d88f11201e03dc75584a11c5a1b54368900d0e8e0b5415487bb06fa03c4148437d9c5a0de41be90112e1634a220fc0f71d5600ec05b901b0052128480c864f04b21fd43fc8801107a253c7cd856f2026107c26e84e30a7115be07b8eab0076128412c87f51002145e96a901881ef0404791901901ee404c27580b72036041c7d8864f094203ac96a8805100e20f44668531018e3f1a263c5911ef103de07b9015021200a47168419096e5b942c486b90e2d03de0808f23020e3ec405b901b005240640668e2d01ee404c02a84c709ba138c80b841b05f25d1438885cd1f36076c28b819b021e045c75385931ef1145e41a88cd0949131e80c8509020e3ec405b901b0942398446388c5235a200495b848382023c8c20fc0eb013d03de0838fb102023c8c80c84eb1c7a398205bc02901ee40542418f230c9a02dc80981090e2e01ac80c850909d6131c80884a101d6107c84b863f0d0e14c2263c1071f620424807808b0942406407582d903be48ca20fd01909d6142403584a10b9a107c7cd85e7098e405a20fc047203213ac0838fb10212403c3f382d90e0a404205bc64d020e3ec4084900f09063c8c045901901ee4054284806b005203ac06a8055097602dc26e84e3202e106cba2871108ca17347cd856f03b63d54b8785172332408493186d51ee502de3268109201e120c791901901ee405428484a101d602dc7ee89871d0d02de32680290942035406880cd1c5a12ec02a85810b0615ecb60841f06d633dc3a3869b26ca4ba423387e10c2216c405b85c30c7a06c45dd464d89063c8c80c80f7202a1424755864d04ed1a1e46391ad03e101d68078fdd00ea47ec743464d89063aac79184a104ca137401484831e464064271901709d6404c20d87111f360be406680d501a603dc80a864d1f623c44807850900d638b42c085830e8e3de436881e3292e4082326ceab08f64062321cf9b0a735d1c80b4483a03200a407b901502023aac0818fb108f7160c2898f7888bb04047559015094203ac02080790fe6406445381f081ef15fc014d01901aa0344069901d0a1600a43248fb1020e3c1c7558f2301ee09de250901901d650346c840f78052005480a80d101a6035480c901d0c923ec47838f230c8a406c71684e309d6405c8098e331d2d005606880d301aa406480e86491f623c1c791810b01ee405c13b80150e2d09de07b901701a2034c06a90190c923ec47838f230116041c75580650216403c28584a104ee0aa480686d520420b6c3de919d0c3a4ab4465427781a2034c06a90190c923ec47838f23020e3aac28584a101d6261c49740f7a03219247d880d101a603547838f230a16105c80c84e3094203aca6d4029a03a03dc80a80291e4609dc7d8810700f617cc80b407b820e3aac085900f00f6) (ReplayFast.packedGroup 6 0x24da03fc0050c7e43fc41e92991dc603247cd405fae2a4062020cd9101da4c72004c5912039001680c80c5203600143278fb102c601fc7bc80c5203601040049019000a193c82c8fb08083002480c804120260014062901b0c9e3ec407a84890a1a142428385270052408480a9017201e12dc755855d01950016002901d2032000c02f81631ef2034c28685072042405c37e81cc81a7017c07a901501a6078c08040f5800a40740fa8041202640640048003096e148480f8eab130a03e407482d30205034e062901b20320024244800101821fcc0698dcf1d55034e0bb805f8082404c062901b203200242448fb100be12dc0b290151ef214240ee80c111861292060c8a7233e11c400991ba80bf3aac80c8fb1000a40740209013018a406c004848900763c8c0de8f9b03b63f1c41d91a500be03da01dc0fd007636443fa87f9100220f404f9417129e1374321405f9d56001480e80c5203640640de8f9b03b63f1c41e859114d64052002c0c52036406400480051ef2059475580c100be3ec2060c00502c63de202fc489214a5c32002d019018a406c004848903d6017c75580c1233e03d48dd8fb1000a0f5a02fc0c5028a185c020901300be0022060c48901f2142c322924e80bf12dc2cc4041818a406c80c80090912017c80e80411f6203047bc816507e63aaa060c0fd0a1619140608f9b022e4ad2060c1bd01823c8a020c101203201047bc929921fe1fe4bc681771d5501060b280411d55017e0698fb102ee017a078d3472531017e00480c5085a034c7d880f11ef24064755805f2f1903d68cf810681a710b4062800901a63de4078c165097d034e0ee9019018a406c7e3883910024b5479181bd1bb23e6a062c5c100110146bc88eaa8083070c98f8f2280130144004901302f605fc7d88eab01ea010406980790ffa2334062901881a701440bf8eab0012171a062c0f1219a4072028c13f20361e0c004901300a23aac25380c5145228cc2d38a2e818b406c09f878326ca317c09780c5198e034c5188bdd063a34549a540d3818a4d94001853302b63424b0581f32d4242bc1ef40c58012404c80d80511d56129c062813f0f06342c8458e2d17760544ad88d04818b0024987405f836a1fcc9678f9a8013047c80a800902fe3aac0bd81691f623de428990188013047c80a901b00be3aac24d80c509ba4064284814901f23ec400488b101a5002626e811f202a04fcb888471202e00249ef8079263a3c8a0a4c5090936398446391ad237a11c40048258818b047c80a849b027e507c20d9017018a5c4479188ad038606f441e8fb11f36076c090cfc72031017e02f8003010d047e03f8149027e017c93f86730242047c02f927f0832119471696ad2aaa1d946204149827e017c93f8419006e3d640a4901b0006407cb488eab09622bbc57985a70f062be20a4c13f1c5a11d4120858480a3000c028412582c63ec2083d2990201040ea888101836a3e6a07bd2991ef1034e3fe8d910197070c79140c58936105c28794d71b2102de0bb8fb081434054b888477202e0cec354407f930a407a03dc0f3130e027a014c50d0a1640847a2901c802b13ac32c4003802a3c8c082900f000640740148fb12032192428584a100f6373441f407b800640740148fb103c2406432480eb04150056001901d00523ec40f090190c92142c25080eb002a14c403ad2bb1191005680c84eb2026005480c80d509ba138ca4f90168053000c80e802901aa03440698f0702163c8c807807b1eaa01fc41780a1054a0aa403a900d1f36079c12582a302264a8a050c07f1006034406980d51e0e3c8c0838eab0076005480c80eb266e055c0509013202e1374a4f407f81a2034c06a8f071e46041c2158eaa80f7000c80e81b51f36079c014807b0482034406980d51e0e3c8c04581071d5600ec085900f2032000c80e850b0942364423f87f505b20b6c16a880120224084806838905461b541528157202d01ee06880d301aa3c1c791808b020e3aac01d810b201e4064001901d0a1612847ee8d9108fe0ac43fa82db05aa2004810900d02ae116200ac5cd2032000c80e84a1016e3c8c03f8fb1020e3aac03d8645002a406c80a80c50b0e3de407b974d01963e6a07bc265105d032e085900f020e3aac2508075127503160018015202a407480c8645203607ac2c38f7880f701fc7d88107016e3c8c001901d01ee031406585f3202a01ec80b40f781d640642508003203a142c31088f1119214da03fd0190006407428580eb00fd0306275967525a902de80c8003203a142c07581031f6201fe32481e10c4223d441f820a80eb00a43a1873f0e8a034c71682a505520302001d0190006404c03f8eab2f1a1fcc3fc88a7233e20f40f890150afe164480d8f7900ea4a648088f9b2f1e07a47aa80b7019306d47d840b78c9e3a9203fc003202640640758101020e01fc7918fb1202a15fc2c8901b1ef2193c28b8805107a3b8a03fc003202604047918047203213ac0f888a91002120a001d019000603240638509202a15fc2c8901b1ef202dc1b2807f2022106401484a1019a04240838055096e101479396e513da0fd203fc0290e861cfc3a284a101d6035406880d3019a38b4755807f1f623c1c7888f23201e00ec95294d1022e0a941548f9b01830e3c806407f9d56406432780f71d56))) (q (ReplayFast.packedGroup 6 0xde414f829320190156004901d000e3c8c00281b72672001c7918009203a06dc7d881c10bce06cc091851d2942404c0fd8003013203a480c901b009e015426e805f053e381c7808fca80bf127c0028f550ac2012c2088421087a405445188c71cc101560038f2320364064004901d036e3ec432785e70a3a5284809849f000a3d542b0972b291a104405e9014801340640038f23203619140db8fb103c203f4105883f119a015480980092199015607e864503c2082c41f88cd093e4332021c0031b6501060b58fb0802b3aac80d9019000a36347aa4013883626bc2cf40098926002480a400f8afe00ec80e4007a03203cc0028f550086003c80d80072026127c2b092d5002a200c0099408800f003c80d9019000a3d540218007202e138c28384ab00f5001e0038419001e406c80c80051eaa010c0048041203a1914285807b26361374755859f00aa12dc4d74041800e003c0028041008f16440c74041800e002420c8003008e02640028f550086364402084dd0b3e1c442e680b71f35001e007901b203203cc0028f550086026c80a84930a1201ec26e84e3202e026420d805f1f6201bc895871105f25d147cd85750b9a01dc75580b7000d01de20d8403032a390a037d019202a142480d8493203a191498d85371d56230c28a816b1ef1017e28480051eaa010c249807b09c6405c26e80f30c9e1294464883d0416253c0f08f9b0e224072007d01901e600147aa804300be01dc80a806f202606140078fb102e6405c7bc84e31dca4d1c04f406f8a1201ba03bc0f3000a3d5402184b90afe161c80e8f7900760444410880122e24b5404f8135202613742ab8055258501be275848b00f5017e80c80051eaa010c755931f2026017c02084e3001e405a02fd0191d564c7c80980f30d5a00242bf9017203a505c40191a5007700147aa858700fd003604c800309f2016c01d800d096a4f8c2bf859f0732365c40c403b800a3b5c27c841b00b611ac01d860900dd00ee001805b09f2106c2358099288e00ec02f806f9c2a5bfc905936a80bf51b42828f590d3d00ee00184f9288e016c20d846b013200143889745046a3bb440c8295043e5b9a006c00309f2511c1d1800d27be43442da856d1cfd003680a805b09f2000ca23841b000a3d5424484bb0b663aac80c901f08d600f407c8509138201e4028800d0fe6231c08788a7018202847bc858328d9003e20d80990006022c0078489096a12ec80a8eab104e406480f80f91b22142402887f3118e229c238847700261aa4060851f1ef2160c80e803b1f6201bc937400f883600147aa800f001215fc2c3901d1ef207ac749882121fe20043fc8d911d5601540c28fb10b6e3cf476f400fa032017c75585b7001d017e079805f202a14240028f550086106c5358079103646643f987f50ffa229c40088cd08e2004c0608f790b06407401d8fb100ee3e6c0f38ed52936027c49d81990aae173426e82a506f235142318e1520bd00ee324803a80ef106c80a805f01e600147aa804300f21ff446685090fe6229c238801301823de40fb8583203a01ac04580990006031c28f80e900df01bc16980772021031e80a8509000a3d5402180f300f21fcc45384770d52407a060ca6b21fe142494c8a6f1f3640749208710801f4f7c79180f300be106c80a8509000a3d5402a846509ba030480d800f02d63ec476f91e91cc1003e80a8099000a000c7bc859929d2063c28e81cd05a6003c0f48ed9202103060028f55030a05cc7d88f791dbe077406087fe80bf106c80a80051eaa122424986ad203601544ae81850b6e11947918fb102e6137476f816f1ef10026244800300be031c004405f8912000c80e805f2d22032202fc41b0a36034c2cf85cd0bc240640028f550a16017c7bc84010a5e192429580cb1f6203be0db8f2280bf1224002858700be4ecc02a846481a7122428d800309ba13e480c8f2301e6142c0658f792d22017a065c08b000a3d54001811103d645ec74982d3104204644008edf1f61032675580c7091200147aa803d1f36032426e84f92032017c79180f31ef203c404f40c9a7c619e42cf902525dd031e2bf901b095a406205bc0051eaa044c3f987f5105620040cd800303ce079480e90110a3a3c5478580b6818b5c5cb1d92b280ff5c647bc405789ba138c232805b1e450026b488eaa800b38b400280091e46000c02b807f00123c8c00281cb1c5a0a2203fceaf0169011e6d98eaa8013001431f80092026011c755807f1f62406401d84ad0b7a406a01dc0ed1b2200ec3fc8a7d203902de806893f201d01fe110800480bf406475584ad0c961ab2023c0b7203200140049013008e000c0bf901b0c7e0814331805f202a124c284807f02ca3de203fc1dd1dc6030441b405f896e1644239404781de08847d84009801203b407780b71d550026004901b02fe3aac98f90188013017c7bc800900fe3e6c002863f094e36443fc883d129e0492004c05f1ef2002480a848d008e13ac80c4047808e010403fc1651d5500260da8fb100be3de402380050c7e01fc26e809f100a20f410581e1001101fe0da8fb1008e001431f807f013e1ffc402889f107a082c06381e1203a523471f901680ff1394062901680bf011c03f88ad100a017c04f901509ba139480b859f0b9a03149088f9a818b167c0028e2d037e) (q (ReplayFast.packedGroup 6 0x1c7d8843d1142229444f87fd070e36440778f9a801f003400080050b2215fc0c84003a032407c0028f55001a3aac01e80010012405c28380f9095e01e43fe88cd00063de42c885870a6e4074322901a80070034755901f095e00147aa803d01f201e43f9919f237a26140008419000e3ec40018e93253207ac7cd901d0a425b940098118801b0004021800d203640640049017000a3d54809804b082a127c26f8561087a228444f85c8801b001c0c28fb0800312540038fb12032000400780f90019003e0049017202a5c4445887fd000e3ec400080051eaa44fc006c16b1d5500060008009202e405420b850f001a3a3c410400d8012405c80a8f790002003cb888489082e143c00680051eaa044403580071f6202440018e2d1cbe4a64bc7833f1f3640449338fdd0092132445c87df045e08cc80693f711f20fdc1f883f9266a0b42007c009202e105c2878eb8801b3de480a8009202e00147aa8eab007a1ab4b8888ad116243fc3fe86771d2500067bc901909ba00147aa81110012405c80a841700d6001c7d880910006138c26f8f232026511c0db8f9b03c6003407c80ff1d56403c0c282bf058e406c8068fdd000208cc965400d83c600147aa8111202a001c7d88009202e003441091a5105a25b40cd82d30ba640740fa8f070a4a408416d82e1201e0afc806400d83c600147498f54800f00147aa800d03c2406407e8649041620ec8d28007005201fa003c00d2032192407e80071e46011c8098003009e137402d80b5001e024c30b82050012405c0028f550832015c23385570c26415411a80511ef257e401e8fba80a306cc0918f27142e141414b404f801a406432480fd0012405c28881e100ea14d2014d019202a013c35684930051013e0049017082e46b44049018808f003c0038f23001a40643248009202e0f647dd400f801a406432480fd0012405c28880051eaa12240239015001e404c025841509be0f642988eab118e12e445197052035003e02390150912003480c864903c200147aa84b7001e3aaa023c489001a40640f08009202e105c0279013008e406c40488ad107a3f1a027c009202e105c00690190c9203f428884df0a62231c8d68808808f122400690190c9203f40f084bb00a23c62014c1732035003e01e811a801b40740068009202e003c28790150b220014102818e801f011c810800f2022003480e8205000a000c0148055009e370403681ff031d015680e806b202a019c263404f801e4044006901b03be002480b809111fa20dc0904047801e4044173800d203640741028005008e4054035901903be002480b8091255d010626f9018805303f480c400f801a406c0028f552032193c00787eb1d55003e006901b2032000c80e80071e46024c7809021040a003c07e864f005240540049017082e407c9fc91ad118e1292014c00301263c0481082010012405c29080e905a60bb4807807111963d7c47990130de2106425b92ec801f406c0028493008e4052006d01d0afe003c00680070d5a5214791400da03a15fc80a8009202e00140068f54801f15fc80a8009202e00147aa8489001b160cb8880291ef1002680c800f1f62017c8098009000a3d54006857f0b0640547bc850909164bcc014d1011dc900360078fb1203203f480e81e10c92082c0068836801f003c80c401381c6406475580f900ca000c009901103d241940148f131bce4032009c2fb02c1003e02f9013001200343f9978d030a3aaa006c05f20260024453919f03e2003c80a4009800a001c7918059009e0034004901309f212dc009400980b200247cd8055203a079c0028f550226406c9598815233e5c647bc9019076e0102006c055203a406c80a80051eaa00247cd8113000e3c8c062800d2025016602a8015203901560038f2300aa02cc0028f552036001c791805509f2404c2b0804b2032127c26e80091f36044c959881d114a11043418263000a001c791805509f2404c7aa80091f36044c26e901920364acc025849f0ac2207445284411fba1a3480f40558a3a00147aa80091f36044c0038f232036000c02f901300aa02d481680211d564acc1da84db102a02e42e692da80ab00147aa805f202614740048f9b000e3c8c80d8003054a0154010804f00b2136c7558fdd0b9a129c6d68fb1039a0b4c14a900d04660a3c42b91bd00df5e3480c405580be404c02a80051eaa00247cd8113000e3c8c80d92b3102a01dc7d881c900dd01de0028f55203600247cd811303b60edc80c406f87463e6c04c8005000638b411a87a3039a0a54806930120223c043dc83f90db63f2c6f083da80bf001c0068f2280ab00240038f23203600147aa800300aa178c2ee807700be158480984f9288e016c037407780aa17742f18009000e3c8c0028f55000600e4025901309f2511c037cf490759017e0028f5500123e6c0898ed300aa17341bc80051eaa00247cd8113033901561bc851d00123e6c0038f23203600147aa80032942404c025856100be3ec402a81cc80bf044c769922880ab00147aa901b000e3c8c28e94a120261584025837900123e6c089809900060b4c14f900d026a2054429930100be0a44808822f04660a947808fdd2dfe4522004d0192036001c7918009203a14742f394a1202600147aa8561009601547bc81b71f62193c2e2405f85a6) (ReplayFast.packedGroup 6 0x1d5430980a305323a2c37e81bd262a59fc40c41bd806a1a0414c81bc837f02643e941bd8db637bc36f41b58d5e22ea0d9cb1d16262b5c5a38aac835b0ef41c940df8a9a037cb7a419da39e2b4204dc6130caa48e410285a303ae4eec04d84f483331e5481f819390f65e9a0c7d1cd15a106160d38f9121ba3a8c7a681a10db502563eb8094830719bc3ed417f80de4e9c3eb83db032905de8ee812f00e60944bd4416f8e4605ae05d877882d3448c365957a82cb186412341638e9e09e443a879505fe09444469029059105862fb86192c55057e1d4871f0d2d05761d48d1c82af094407741498b52236a0a2cc3f000904ee3ae8d26826b1b9460341258746133a091c39d081104861978ca4823f5e24815411b807a0c2208bc67d1469044e0f1974c821f00c40d6400b8e16002a083ca3f0105040e3c581828203025c83e40fd8e9249da07cc5a91a2d03de39d903281eb426c58840f18eaa1c9a077c3a31f6d034e1d59514807703ec06940058efe0014128936b15ea3db401d8aed15f20014128936b15ea1b8c9b28afb01de2b6c3a480f101da24844968925218a227407a8ac929ce47cc35f861705fe156c57840f595f20014128936515f603bc07880ed125a227485b8ada81e32be4002825126d64d9457d875901de2b6c5598bbb04e23a841b190b281430ea438f4005953e2be401d8aed1d9e00147228af501e203cc3738a8725f62b248e696ab10e22bec8da80a081e300ec57c8aed000a391457a85ff00e22bca002caf901762ad4abd956310e221cc43e8899049a2be405d80ef15b64dac0029365156500162d18af9156a1d74077837715b6349cb0683e907d6051413582ff040a00140c992671c525a5a077c03b15f22a7c00c825101de2bd40788ac9239a21c486291b501ea02ec55a875d01422bec1d79761029a1eaa07aca9f239a21ec49696ab13ea1de457d8ab50eb65dcc57b40f38e921302078c0f115f61f340778af50ea62be401d8a9f0032094457687491d9e17a497d8ab528ee2a1c2fa86e727b503c63d280f101df2be401d8a9f003209440a8936501762becb5583bb159100ee077803b1f722bca01dc63f153e2be4079803b01ee210457b875b0ef2248c4968873110e227407a40f78c2225a49b28af515f605d407b85a30ee61514ac684d102ba056c30b832d04fa0dbc1d28df081ef03cc308875515b62bd4bba8a8712d20ba46b28ac880772be40798adb15e62bbc04185a726421df40978923125a21cc44388d111c6227407a8af52eea2a1c01d80b305d22bc475b8ac881eb2be456d875301c236d43e496732bb22a1c57b8ac90eb647342ca86f50df20e94a4c8ab481e702ec55a817511da03cc57a40ef95f22a7c07780bb156a05444768af500e203ce987936b08b60944366956281df3b243d280ef01e3038457a40ef95f22a7c8ea8921218a1f5cbba8a87073e0c4c0e78af312d2410470c8af0800b41c405d930f26d61a6c12880050ed22bec55a875d2d361bacaf78a9e800b2bdc7f7800481db02ec8ea40d3863a550ca568e5b222614640f0806280df01bc9b540cb98c635cc1d58cf081930c4c3eb8c20818f2344471803a80875b3414a86f71d165d7c33c82712ce6517c03393dd1e2e1e640218b7c818b213456840c186361d1a05ecd9d2b3638a205cc43f20e502de09d80e0816b020c42e40a38a8a0c12050d073051621141a640958ea619cc2128a0f1b01024e2258456810b097c33980a280ff10b4758407b8452248a03cc3bb02a101de2a3841c80eb5be434f407180e219cc9478ee90b760382038c7532d2616ec77480e10ce64dac0e7869d0c0650b4846406f8e2a5bfa033caeb134101965b08ba707522dc202fca311a7a317a02dca991502095c55f40599cb22cb202bd7551c2d01563d187390721014e318938280a3081cb6b8a2a809f19cc061825d04be56f426c803680970ea448d40478a7a2eca021c1950aaa3cba020cdb709a63a147968fff015e3a8c188829d017d00f699d863a807714f474640298b5a4e4c1288923110e009630a83a301660c5473c4015a17247ac16440138752208a007c609048500361d594ca8013056c00495050ee613dc1b54009a6d6000c244823d00121a942408c3b067e209c0068095012e024c04c89851e723b2c81b907b20ea3e8407697410a1e22b48d690ff232e3e2c1af907103ca379a006c753001219c49b5823d187635c45944009a6d6449ca2080d9047a057c34e936b224e45843a193ae80074daca82800300a63d64360869d251e08fc25b800911a63f5c81c908c8013000c0298f590d3a1b0411f8035251e00243a9800f02121c6c958800d1e6e4232007c00300a63d6434e84b70d82090401a928f1bba00240128753260e073c38d92b10f92003479b8cab2a8900363e4823f04820034b51910e801b0f6c0ca85288013000c02995051eb21b0411f86da800f1d6c3b14003a61e12ec25b8451006600ac0aa808523da5c84001813720c10016bad9070800707ec3888269274d0006000800f203900060068015000612240068eab0002002480b84b52032404c07c978d0ffa2334b994003801a3aac00190130952003c80e8003202600347558001000a00ec87f87f900dd001600190130012405c020800500063d54809901b0ac200340049017001e407420a8eab007a))))) (q (q (q (ReplayFast.packedGroup 6 0x259408281cb01da092c10780b4849735dc4c7420f820a02ec02f896b12ee254424c835512dd072e4b2810502a202d6841897c80f32594491820f00f2221c05a875506aa18140e591a30469072e443885f0116023c0e5824198a6255205ac887016a09041258a0104b34bac4e5424b820a0544443842301761f5c45e8a0f0e6e1cd4121824b25d6284469189fc849704144ed8d231389090e048808b0dc613ca120c1052aea054205ac0b5046901e603c8922847b27c4abd89d680f3238c03c89d103fd08d64eb92eb141907fe4718887011a02440f2823525d607fa11ac8e3110e280497581e480f3041403c87d7011a024453393591eee2952107c20f2e060414115c7750423367c04a420f8ea6248c471808d0122083c11587d700e22b442118211142108c64cc88e310e6217c04680910116023c12882b9066e1e4c373872f13fa176c84984d3140908ae491820f0ea601c42118923110e4bac55387d711c6023404889db0bb2283c4e742118bb2283c502420f910e0234047895f25d641dc4dd41ffa6b228120f2c08d0122272c9ac89ce8397041403c899925d626420d6cfe9207505263a58e00824b27f497d8a46820b1dfc4c440cf9b9626ea05ac1ab0c120e84044808d0122022c04787d7234627dc39c8df51bf6369428e81ad0daa04143f440a3a272028a058c7410a96151c2a481bd2132049401b40a3807605d40a8805f010602c40518b0d2cd602d46238b831486340cac386cf0b52248c490892d11fe234443e889d03ee158c69d872b0e5e083c0698e692aa25a3434a91130d4a14647d240b582ea028c586803b2cd6020c02f86830dc655a406780b516f1033e3678148816b346413880ce814700ec05a80a303961262051c0b50162020c01d817500be1a0c0518d07019e2dd413881e4814702d421b87ed0e561b3c2d3877d124623fc34a8251016224b444e892b11f6020c028892110fa221c29e872f02ea054402f8a8907460844ab880a3045607fc118422b8d9e05d41d583dd0996034caa8861d2d1a444c3758617040a0bfc0318e8b045628f2118cd4104e23252108cc4503ee08d462740a3874610dc3f6872b0d9e169c3be892311fe1a54468856b009224b444e892b11f6248443e888710e614fc2a0853d0e5e1c840ba8151047a0d240658255042227f496481ff04de028c0a580d28423003c57f40cb977a2ce40078be6816b05d457e80b50d9e032a05ac0b10076017c3419365019e2ddc05a82711a19032e04187248163020c01d817502a2017c3ba8cc70162032c6658c27197a1b8c717875d0a5629cc3bd8cdf124622f46fe84f0819705d40a880cb16ce28646128cbb07461d7436787ed088a1dec395853d124633340ff88ff110e18241b68669001e335c34a8f0918e609447ce82c88197054434186e31c5e126453986cf019e2d941388cc4816300ec0a88775198e020c0ba8ccf1f7a2c3466086e30d9e236a051cc4f17da32547da957a80774d9405180b1227202d40b6803a816b1b8c0a8805f0e9255acab491c9124624b4492843904a2221c44e80b51726316c1d195711942003c35f8d4a816b1b2405a403ba272020c05880a30dc64d9401d8439161a356462b83ab0cf62fd201dc1750d0600ec27d90c28077260c04186e302a2084463180cb154e1e1c3a482790f2a24cc07e87ef218a00ea108cac1130644ec37183ab0cf62fd437185a70c164e4c7348923124223fc468887d080e158c024872f0a8214fc8898349295e08c43f240b1a272028c9b28151016233d467184990d9205b467e40b182a202c40b68cdf0d9205440ba8adc8163020c05186e302a210e45398ea902da33c2051c15126ca05d402f86830422335c6678b67184a028c66585a727262484862822f18e63fb46d792690c2e33340588cd30d92401a117c3a3001e333430c80470e86091a108d13904224d94244817500be020c0b6822f161108f644383a72d3242ec028826d07d108be0a88175151207946958c430d9255ac1d589231cf6221c30b86191a4a182400793812d5232320f2c17502a2169c9c98923124224ac47190c511f608bc62589e113c61b2411a8c451d9a1e1468d93d51c261bbc0f296de846b4e4c496889d001e3fb460a83dd2a065b748f982338dd6185c10282ff1d1608aa117c5a71cd21bac745939312424314a56861d0c2e24ac47d8651075649a4496889d02ea53fc028968d040a0bfc16d822b147a28ec86c422b874618242ad805d073108469b281751a7605b4107c175188e0eac5208a431a6e1b24ab58e7b07ba24b428c86ef113a0fa46f280fb03c2461a0ffc15102ea07de3e486f91442343c1a68c2f207637141ea41f1a79a1a520f4cf27072d078e2ef864129cd017e89c805e83971b3c002405f80be02ec04193650dca5dd4553885d03962fe42d38f4f0f121e2c600803d1795017e0f481e30ede078c9b2815101061b940f886cf2e4e3b3c13589e910fe017c9af8d6680bf1dd402f85e52c1a28c20f8d3650eea07c42f295e518bd07c69b280830dca19845538175039507a60b681e3a6ca020c372868303c64724545808316621b0c84e41e382ea095c04193650dca2a9c0e586c90dfe42aa0e5c85d215906fe30a88550a0602bc0df41c9878630d20cec19d154d070e7bd82c88383483416840a3abea11541d193b9089e) (ReplayFast.packedGroup 6 0x35bc02f8ba0822f02ec3be85a302d61d6c8ea877518be3c6c0ad848123fe045caa2854d0b42471406b84bd0405090e11e8c9a84832d5c1b98b61017609044cd8ad10fda126429e8b5900822d72120cb57133618ac5b188311f722d6211ed0bf177d03ce079871d0e5246c2006c00d259508d60068280829700340a54231801a461a107c00d1f2507fe006965c80c7003403141e9801a3dc20f2c00d291d0756006917a839700343f14017801a005a0dac00d102506b6006926282df00344054145801a22aa092c00d1021046e00687de820b00348d440ed801a436200ad1270029033e2a6847d0c62165a061d365163d01be3e486f900dd02d65c4805f1a8d02c621084290d8d02ae3b794bc814b1d84a5f4091810621d2047c61528e20efa046c39d0c2a36d491f8e79004e1f2a045c12f004902261ce81ab1fd619cc03a842503d101e63a692e6809f4d245f1400d80f204140068923009e05ac3ad9673130501e6082800d1246013c0b5875b130602ec3be80ed227229842d38f8314e9013e4ad800d128a248c44c810500f243042d1804f295a185c79982050c8e198c4bb404fa6ca263a006c11b011604140278251028a0224006870701da44e4530400d809e094408d808905e23a840a2808b020a01e41f2808d001e02b4052877b0b46371403c83e5001e06f417f839b053602d437582ef07c21d0c0618c0513ce0034530408d80f20f940558de28113221c03c808d011e022406789bc8113023c0278251028a046c045888710e6041404492eb14022774860934b0b4604bc9b5823502ea02c4b41408f809e09440a2811b0116221c08280ed011e4bac5088ef91401023e89c89ca809f022c082808f10e6013c0489139139655ec4f340a5820a1d7489c89e68123046c0458873020a1c1c076816b2b5a276a047c08f110e21cc03c808d047a372c97589ba809f046c0a280a50122013c0e586f9168902460528091011a238c9ac8557023621cc0ff81e50e0e55ec4f5404f814a051408d804f0ea619cc12f825d074626e430483990f6a1eccb7f93a70fe20b0c2f396ad03a9013e02780a51aee022c4398105024a023e047816a809f02946bb8145023621cc0448707009e0492052c11b00f20f940b7800f028a029445e8887035a08d41218264835b051405285570236022c082807907ca0224021807113061d6c3bd85a712ed029608d8089014a072c16086070ea64ec40da416f8122023447193590aae022c439810503ca29b4abd80ed13d50516048808d11c64d642ab811b011601e41f2810526d605bc118814503fe29b40768de282df024404688e326b2046c45e888700f20f94107824304d505169b58557023602ac11881fe8237217c89c811b02de06b40a2411ba2720904128936b012202344719359049644e445e8887020a1d2408d82430c0226cc11a8a670dce0e7430481ab120e35e47b2424b84a244e445e81050e9209049b5811b048618044d98a7b0dce4f42120c251134a272c12b936b14a905be0458873020a2644abd833702de265211ec9bd2af62772047c88710e602340478723070a0cdc4de4125820a028c11e40c1834e3a8a045d139110e02240608145011628dc12c8a01014a04946da8a54824b041404580c1146e05d405d8145125a227452889cb11c621cc082808d012209041288337272a1cbc3c985da811703040a2892d113a238c082808d0122022c0479359024a092c13681cb14ce07fc14d8175017602cc79541cb84a2022405281cb01120294269888710e623fc0828337046a05d4396850101760f4a136c091011a238c9ac888700f20f94135424b812202344719359110e01e41f2824b04d728f4007826593fa4bac4e2424b8122023447193590462299c120c10500f207fc85b81748463221c08280890122022c26980a5046a05d405980bb1e81072e4438079011a023c4de93cb1b960e0c4ed89bb074a1a22092c145110e36d434189c525d604920a2c11b26d625bc048808d11c64d64443895512d625cc975803d0461046e4b7811b10be022c0478241133e2644048808d11c64d644d5888725d600f44cc411b91c6221c03c808d0122023c52a8a4726b2299c08d803d14f64f2c50640c1925a227442f81050e92022c047814503961804060824b26d626cc37382b7120e0bfc3c38e2914f5092e048808d11c64d64443887310be01e412881ad13562644abd92eb067a265434989988183024404688e303964d64443820f04a20302107c07907ca4dac12540c189ba221c43980c1041e55ec97589f125f62772107c8e3110e01e4044808f13ae26ec0f290bb009e26f2060c20f11c6221c03c8089011a023c4eb81e50ea619cc12f825d25f605c44de93cb13b60e143b680c0841f072c048808d11c64d64443887300f20f9419b831b041e092e533800f0469083e08287750112097c12e92fb03fe2c6c360905101c1072e443885f14aa4dac12881ad134a272c97592fb140106b6045808f2f59051645e824312dd02d603c83e50536308c00781ac80f3259405a8079041e041203cc10500f203b44b28423131d02d69b5825100e202d403c8965020a02444b989770396263c9c9935d0b5605144b741cb811a023c4aa8d9f2a0e257a05ac965020a02d430396e90396083e0a8897c839701e408280ed131e18cc4b240b580f2)) (q (ReplayFast.packedGroup 6 0x5ac04085f5054506060b38b1d0302339c3718ccc8303002c491888710e602ec3ac83a905461e647be417d810a2c740058921218a248c44388ff0176059c5fe8bd317de0ea4133871f04b62f9a042c01f0f4a0384a82936b138213dc0424173a3aa24b444e8921218a248c4438f252a6a3684a7391f30026079c17080fb0a321fda0b3c173163a059c064815082e7007c58e81670d060e840b94167963a01340b3880d02ce4dacb81970882cf007c2a8801f163a059c65197032b623b420b3cbfd003e2c741d0816702e70f1c76841679aba007c58e804d163e0e849c689930c2a351c00c85a718f905263718787207e064c0a44159803e5a4a088c761075e36bc48f87ab0ad20d1a084c673052103ae00f80e38c2a3b0a060c3ab10e221cc8628899123a52b204ec4370009021e496889d1246221cb6e91f3013a5ad2034c0c103d1016e69983410dca2e0202cc0fb0de2243c47981b503ca01a41a14057863a0eac3ae87a7093a583432387ef2061011688a8d7d0cad00fe848845f17624822016cd6b2ef1007e00f818a804f039406a8b22803f007c0168371003e395c05d80270ea61d441318056803f23b400f402d805a009c1ae875106ee1d4c1318e172f5e016c9b2968f00b20eac723402d86ba1ce401682ed05d65862016c33f003e1d4c39b80271852480c1319129063242846f580eb02b652541a98005005a35ec6c28d831afe364c0228b9903ba14ac6c7809e805b009c89490a1185237ac39b801f02b60d4c01680050ea6098c19f82ff0ea200fc6ff8e0b2eaa5ebc2569365240a016201fc737003e0d4c002875304c6480c3aa803f1c4236a46ed84ad094636ac7118e1b1042060423188011b8e137476f403f8e6e007c1a98005225252548508c290ea61ccc3a887552eaa02a47a9813d030239bc2ce84a324fe398a016c0050ea61e7c3aa8e4f1b16128c24b8e491c96118c20c8bf0803f1cd4bc4801f0e6a00fc043802d2d8a37aa016d79b005a4012043c01f02e600fc00f81092f0d00fe00f8109004e3e7c0ac803f01ca1ccc3cf873719920ef41009005135a3f9201fc01f0212009c0ac80e30f3a1ccc3cf87970e6e05f4a1f81890b3607ec0e8402d8a465f6a00fc0270ea61d443aa801f005a0f94187831707fe07bc1318087000a0d8c6cc8e27007e5d5402c81511cae2c3ca1f85a91c22207c9004087805a1e741e285c1003e0ffc18b81ef07ca1ccc39c879f0e6e25d477f81d9043605640c689ad025e185c31a8f212fb6130c375842d010e04446cc8e731cee46dc70841118ea61d5427d86c30389021e3a88755036500b600f80270f2e481c3a987510eaa098cbe1837722520d8c70b94950b825d5436194ba803f009c39c801f2c324cac176915506e2480c3a9826302b60cfc3cb87370e2600b427e958c805b1d4c3a885c103020d8c71a8d991baa389c6df8ded0222259a00fc027005a059c1758283003e00d42e087530f2e1d443aa800506c611a47338d9919021244736402d85d61ccc39b8e990212007c0168087050e0c640ad8883111e07220b3c2eb004e0a1ca2781bb0e6a0dc40b386de83771ce4a92932b275d059e175912924061e743cf873702b65634a92816706a206ea160cc8723a60d9a15fc3a90c3232d40b082b9898a15ca08ac74d0c3204520f4c9070f2a251403141158a7a3e3a060c74b0f2a21ec483894510fe1d7c3378a592a864d2c1d593b524ee2fec08a86ef0dda07a2053c0a7015a1fec1958209275a030474f42a39b42081415142358eb2002c49090c5124621cc05d91cd29ce54d4009823504aa186a046c29b01190ade29e861911ba1f420e0c615074602cc87182b1004e1cd423681c12ade320c09e934485630c3456a42a9827e320a151c3a910d10a7630b8398852f4e947c24223a67622ea0b3cf9f185250fc8509056823b0cc4209411781ce3a2c14a945b185640ea086caa725b22b4205cc0bb1f2902a62d481168103118481e890680df5a6437a82dd1489015637c80b91c3e01ba026d70301721f341e5804d08460e8431b87cd010218543d190e121be1ccc1ff836903de088c88f80a9115e0fec08e818102ce32241e080550cea09942ce86d50e120dd494f885481033b44026c081009903dea848652809b18dc3e6821f021a01341e4830b0e1e3f6c3e180f70f8d020610f810d010203547a394f6821b0e849dc408186163d2c053810d07421f3420783c10c6e18e40be8081003226040eb42939732063a148c4251b010a3e1ed819521250a063758db883ab07ac0ea427d95862ab45749657166503d6ab680f483f707ec77e418f831e2a9a13bcef9017109b633995bd05364b846ee93dc80c7550ca56851907560c7444e887b0fde0fa41f5957b222603ec0f0806281e702ec079426b8f124c22092c0ff0a160492132c39d1c0d092e2ad860906da19a47844227873a06ac40b860906b105ae005892301761d24483885d0f122c7a06fc0df17f1045e2d58b0c81bf17e458f400b8496045c0058a6302d5002e08b87d501761df42d1975f0cf21bdc50d815b04ca09b406f893d044e002c135426d920a286c37b86792ebe1f54bb3958d0b3e1214113826b8e32280c78842658a9e1084bb3425986560f3413f961882d705ac3ad80bb0efa475469085a922723562125cee9022f4d9489c81168407) (q (ReplayFast.packedGroup 6 0x15c5b787d104a610bc08d80771076083205fc5a900ea248443e892311a2221c4398c2d14e204cc098831d19f2288c6d18c7b2c1a540c67d89e505ca08dc30b81e100df1bac03787d1085e0032037c05701ba123c07c8cd080934d9402489d5176a30345f983ab0b52561ca7f950319f6248c496861703c21464443889d2d1a03ec16d82310c32015c9c18609270224645e24049803e4d9405f806f073a030403a8923124224ac49688d111c621f447d804918d231545a780f918925a4c01e861518c2015c9ea82050425012647188d106f24d943a4875d063a29c4ab183490092030c6ab8ba5026203e41298d3f007a015c5a1853d0fa217e4217890702360acc41788b92a8e48a49ac855f0bad030e538831d0eba0d2444e95511cd20eaca8189e52d1a146416d81e101f63b840a240c1803e5a9c054406f803e02fc9b28da300de168c2d480a918aa355c5c68c9b0c1e08840608dd7276103063078873110e2f0c5aa90bb0f360a9cb98866480df4d946d18075124624844968873110e21f444e8b552ac2012419a806f18d2344460e406f87d60fa407d93650eba04ecb06834903ba0b5c0378c9b196601ac73495030a3208c205fd365054a0e8c05f8da3018201d44918921125a21cc44390c510fa22745aa83e904a20bfc164828b25b230745058cb300c65834a81826f0295030600f80c0817f007c05f80c19d5e02a205fc2a526ca01d44918921125a431443e889d017a31545298d57063a4ed4031968d2a865544a56911303d609bc37680fb01d902f6468800f1686015c14d853d0bf2216c0638d3f18922b14311938e81571854049c01f271901de30c93f10bee18649348ecd1a364f545c783b30762194429781ff035a213c8cc92290bb2175c2a184c880eb4e4c63c406d803e038c7688151009a2cb40028ab7227202a400f8005156e4e4c49090c51246234403681510fae00b45078d35161a216c02b406d816622bc1a7402d803e0e843eb83131c32530402b400980ae00b4004806d0a9a02aa036c01f00121dac3cc867300ea5414018824902523bb2004c06d0ce6002436c81952a0a01dc987936b0ce6002436d823f1e2e111c17995050ce601d40b8879b0f324c3c3eb8f2f01ea06c47938f2113624f9a004c09300ee1e6c3cc867300ea4c3c9b5854d00121f5c69481a12512443c07a4093a61e01dc223806d0f3219cc03a936b2a0a0654970823f0cd501de03680770126336c055c7990ce601d4055904d1d7d02ae00f936b2a5e43e43d896fe81274dac68987c90ce601d4036930f2222024c018886d0f32007c97d867306aa065439e812707b5024e01980310f325414335406d8f3219cc03a936b2a0a112c2698b45017e08fc0b880372e724e8c08781b100da322c7e8402d803e1e6433980752a0a015c06080c3138205c4055844b168a02fc049902f017a00b2055c0c30ce601d44e0930f01e244e4888402d805a02aa078cf3b2ebd030e339807518a2256422680f111d90306004802d141102f600f86d50d7204a42f8402d867200b202bc77f00ad02e614d82df07c23fa405ac2fb207501a63c3874f00d102be05382f081030ea40b1405b8eda02f202bc0c30f4a016c02b82a502122c62035c31d0756573c2d3856513ca554473495030262081c28c81d480af007c02d8b1d02ce01ac0578eaf010202d405c8ce714ca31746ae8ca30756015c1388d63227209bc6a385a70296540a05cc081015e4bec56740b5810202bc02d8bfd25f62f02040c0af016a020455240b582ce2b82057c05b0f4a04245cb408180d62aec0b3805b16320c7c3d296e702d20a2c44496b480b7007c58e806b01463abc5468aa5003e02040358b1d02ea1a0c0b380a31d5e016c3ea875904ae567c1608f8319d1020600f8b1d02ce01ac051860f2d261f5460c8c7717825644abe85a3018101ae58e800b125a227449090c51252240c491888701760cfc3ac8167010202bc05a8b6b13522d746d091f30026539c0f082db01f61464035816f0fee20b4008823b033623da05acb1d0016020405787a5021202e489c8921218a248c05d878702ce017c1308bc117a627a46d094e70d162302057c01f2272020458e87a52d26020c08480b5015e007c58e969300be2c62057c7a502122e5c00f8b1d2d262e542d380bb09322e0405783a502a502be00f832b073a5e8c58e800b124623441c896d5053e0a840d381bf085a158c29d8773071e3a9c36b80af138d054e30a816716d60e74bd18b1d01761d6441193790dd608141f18675025a3a8a082c3a5051902e6491887302ce339c6518bfd239a0c7c0434081a2720202042c01f0166184c1d187a3056251641544081803e021458e80bb0016059c0408eaf017228746738c7715be33940468499045d02e600f80811d5e02141d1810502a64ee40468083163a002c49188d110e623fc05d87590f0e2f045688c9702ee16342d380b90e5e3bba0a9ca69011a328a082c081010a2c7400589230f0e04140a98bc1191e402c64b4153837a0e8c58e80bb0eb20a6c0cf87fa820b007c1d18eaf163a02ec6a38d5d194606f42d3829b0ff6054c0a04081810a02040be406b87525ad41c1872d06520c9c0cd8833233223cc08281ad0de201ac358408186f20e8c58e800b1246221c43980bb0f4a059c3a491cd239e094409780730302) (ReplayFast.packedGroup 6 0x238c2eb95c9032e33d41018117a6e652ca07bc15b22724d9410f8221042a03dc07f80c50046096479f40ffa6ca168c054800523fe12040a340f7844244e45868aa7017e002c491888710e6087c9b2821d040a02f4076cad1033a1e2c18f80c5032615842ac81b12016292c0458b04818b08845538ad122722c3405f800b1246234444388730176087c9b28083040a00e402f886501da03143e8808b1a62333c1518d3a81db2a9c4398ad1031e1a3c50340bd804602f201cc221004a2a9c1028215043a44e410f80bf024a002c496889d02b64d94041819b19de35bc195856507d604bc1d284e10ace0e449d7977d00ae061c6af82470c2e5dfa012c205042a088410e9139043e02fc092800b125a227449588fb124623444438873124a02ec19f936501061d2432b80f70a1600e40768c0d14f233e42b283ed07d604bc07f82d903da06d40d688f5112218941dc826b0fa247342748251056634fc0128ba481db02fc1028221043a44e4005892b11f6020c05d80f70c2e056c3b993d500ae1b842a6964b0c124e04a3485c102f64f0c0db851b190609fc6618be08073002c49588fb040a44e411080830cae02ec07b850b0c2e24a4459815b0ee6045c9ea861d00ae51b4370854d2c9618244cb938128d217040bd93c3084206dc076800508de146c64180370a5e10dc25982d30072083a08bc21f2272088404193650176002c491820501ee017c49588fb0cae142c496889d11a221cc19f8117168226dc5b983ed00a20fac16c81ed035a224447883b90c4a4734b3e8a06822f087410f91390442020c9b280bb040a03dc30b815b0ee6085408b86e127061534b258609030e4f0c2f694690a3606dc08c827f059a0d9208bc21d2272088404193650176002c491820501ee126430b88d102b6085402b964f018e0014527818d04d2045c79f4125801624ac47d80bb01062b7c58680f70c2e05cc0cf80bb01ee002c49588fb0cae24b444e8923067e4d941f583ed05b207b40d08bf914be049420683b90f160ba41148d2e8343002c496889d07da0bfc1f583a5125623ec4918787109a4f541148057272e21ac0208c8c833f2b7c9b28d571bca4f54636938300ad05ce04180bb161a03dc30b800b125a227449588fb26ca05cc0cf8d5727064f5402b4173810602ec58680f70c2e002c49588fb26ca017c4d38b93213a4f5463a805704d2123a05fc00b124a02ec10f822122724d9404182050e921e841ce83a3038e06e405f805f15b224240d880c503422da459d824313462e4c2d6825502e503165d080c516d90686005892311a202ec0d041b180be002c491887301764d943ba8c7f1b0e368414985a7047902fe005892d113a248c439892526ca020c3a48fcd1212067c05f800b1246234405d819b034303dc30b938100ae18643e891531ff9067e56f8dc307d5066e67780c51add064e3ba8d530eb605e405d936526f20e942b38dc30b4e35bc6d08ad0831b11f48f6418ba3de0e020c4c3a3024d03be2e5829501dd0616195817d275a029c02b81971ca644f444c889711c64314aab891083031d3c499417d8356182414d800f13165a7472083bc82ef0e84049408ba39a473c128808a82e335dc02b401f803e070a0b7c01f0309059e00f90e282a7007c49b4151803e3a9a09cc01f0271052e00f87c0828b007c213413b803e244a099c01f298104c600f82f48253007c1444127803e4ec208dc01f2629043e00f944481f3007c6b840f5803e3cda078c01f2d4d03b600f8a1281c7007c1fe40d3803e43e2061c01f0f4503062fb89112bda194a05fc5a7052502f6104856680df018c3ba8c6680db181c02b4063a27201bc00280490d9e01b4031812f018205d406180e3017e02f2061c175014618fc36791d5124224b4862889d018602f4b46865d01a60eacaa182db167627241f585190606078411840c3814618fc36785a9106202fc73480d30a32030a060c01f01820122071d365000a1b3c3ae8779124621cc9a58bed17f2013c778406380c6037600f80c19d5e028a031c6cf00c602f40ba80bf8b521b3c8318433017e549a05ed365175e316caf28b4a80c7028c11093650d9e1d743bc81751246248449688ff110e21f444e80c100c610d4ab497570d321cb406e80bd00ae531c60b824307d20d1442490ba81bb1b3c77540638d9e1d743bc892d113a2484862892311a2221c47f936501ba10dc8338a730d32015ca63806316721bd45de40638c5a018c5c340dd97ca18b45bf40c387561d743bc892d113a248443e80c31672270c79983e9103e03ec180823081831b3c3ae8779124221f449693650ece31d485185a9018502fe5d6862d169102f636784350bf60d5a037d139000a01240368adf086e16a4051806f1aee01dc367817508c63bc466b8d770b7a5a241ed8fed210d01de3ac875d186501be00280490d9e01b402b913926ca2b7c2d4906711ae24aca3194271865012689c806d000a4d940248adf144630b45eb8cf90b520c7403a8a7112462484098813310e6221c468887d00ee02f46d18c7b2c1a540c67d89e505ca08dc30b81eb00dd02f600f85a900ea24ac47d8921218a248c4688cf9073a02f45b780f919a2185401e805727aa4ec467740778b5201d449588fb1242431449188e311a230b45388133026204bcab18cf91446081405f94c7017a)))) (q (q (ReplayFast.packedGroup 6 0x2ec044d5df1e62196a035c24122722d6a008c07500ee002c05d807b00020224008862d15b201ac00f8241227208f200fc8730d061d2418f91cd010e44e400f40899aee022203ad36500e902263b6814a80eb01d42dc8fae80eb3e0c3078077001624b444e807b0002004403a806b01125a2a00fcffd003e241a044c205043208941f683eb05fe2674134857680d701ec0358b6680ef1a0c03b407b8d06248c005807780c6298c051406ba6ca01aa03ac8730c5a095cabe80bb0d92473460f406b80223fe400086830e9201ac031860300ae329c91d406b800202ecbba8ad9201644e456f404f8002028c02f8b6d00162b6403d8b66802344e400e8aa10002013c0088adf087255a47c18bd880231e1c000874900d6226444d889d120e249403c800b177e00445d7404f97962fe43c584390c0255a47408c0f02da013a035c00100d61e1c7c18075177e2ea45e386012b0501d68f982ff039d01ae00080bb10ba180411e80598752016200ec6e30dca2ce4372800102ea002c49090c50176183c3ea8b35166e2d046d08edd29cd000689c8001073a03c49b2839d0d06028c02f8083161a02ec005832b1726249442e8c75035e015ca8b95cb074a1314baf856680030e74000860f0c2a182403a8056800300041ce812680034d94011839d0d0601ac03a8057035600747f5811d006e00041b0407581460cac005855701064d942e6816b0ece0594800406b8146002c49188e311a24d94011839d007a015c833800508a60dd413283cf00d6047401b8121025a1d0410e824e80d7065c0d3838d167a4d6202ccde510ba39ec10285f52d0d014e37190948077173400489b880734daca82828f004b0224084401187561d741928039004a2204b4c8347228e0044052891f110a0b944468887129622648a791f30a320162008c75d004a2204b4c8925064a4e4c01c95cf0e9200441d58881068e1e3c2e785d1299a532448580fb04723b8c8c28e70804b0eac4448947004a0e048a785cf00ad00e61d5803900ae00ec44489470702173c8a7403b8072015c192875d0f1e1d2449288810ef25a6435386ab121617440524039864a0eac3ae85cd004a249444087792d320d1c3559211014900961d585f51112251c1c09761229e37440cb828b0c2e1bac7284011864a0eacb4c8347004a47cc1f580fb05ae3b8c41d8839109620b413988470226004495a90bc804b0c9444c8897110e4314088401f970e18045c94001843e007c0318221007644e49b28083040a00041ce83a31b463f34012803907d603f444d80b5124a01d201cc08317ae30b40bc8cd11d122dba012d13926ca087c00f8063044200ec1ce8da3040a009403b8cf902f230e40294025803e018c110803b22724d941ce821f1b46087410a820507d6226c49280751b365e2c4c280248003087c00f8063044200ec89c9365043a085410280010c2a0dd40b6913b13be114c134805300720e941328da280a72b7c677805323ae00865dc80568003000410f801f00c6088401d85c122724d9410e8215040a00843a1873b0cf21a0433f913b00d6368c054860922ba00e456f8cef17ae30b40bc91d7063a27cc30b8e3a816b2e742d38c748153007c0318221007644e49b2821f1b46170410e8215040a015cb238053055e00e2035c21f003e018c2e09365004632747a1806b08fa12f2035cf3f053e02d41c840218042087c3ba801f00c6088401d913926ca087410a820500d60f6c6d19789023e3cfc14a8caf06ee00e4bd78ff280d7008410f9365043a08540118f3f053e047a010c21f003e018c110803b22724d9410e8215040a036c0738fe91032015c02980210072368c13284d504d21b62010c01f004208141109139043e036c10e80e710320854031803b00ae014c06d936501061d2401c8da321322afc5968e1d19fd000610f8775003e018c110803b22724d9410287450a9a015c02980a9074a368c1c883771ad6000459082e3157e2c3c554806b165902a689c936500c600ec1f5889b124a01d46cd866d2f15014e9b28adf00ee33bc4a18cf88073018c01d936507d6226c49280751b365e2c012c70d0d85007e10f822122724d9410e8215040a002c0ad892d113a02fc01c80250b4602a42d3800515be014c1f583ed074a370c17f805f018a007c2a68f63017a039c0c6976f0d79007e0ad87732c8e166c4478609003e3d5a062cadf01764d9459d89a3172608d411e401f8ee60a5400f40bd842a088489c815b0072009407f821f0b4e2b7c1029365001624b444e821d017e014c1f682ff07d6370c1d285a30ee6591c7b1944f28f606c413d814080a744e456f80a9000a168c0ad93650106014c02f80c501fe02f2062c32b001624b444e892311c6056c3b99365111e0634067853b0c2e015c2eb95c9032e045c5c94053865644e456f80a9000a168c005892311c6056c05d93650106355c6f28193074a03fcbbf91ff10d60e4c30b853b13fe015a01cc00b1246234489c8221161a03dc06280530232015c23e80050b5200e2062c0c5044244e45868aa7017e002c491888710e6087c10280ec818b03dc110815b2272121408c80c50b4602a4a7487dd0009046607b822122722c3405f800b124623440ad93650106087c102805300ae14f408c86170b3206342d180050073593401c41198656002c496889d1246) (q (ReplayFast.packedGroup 6 0x749c98921218a000c0009503295a0e944358abe803f00749c9892b11f62484862892311c62344001839d0002002c581897b06f2003430c8d1b1d9a4f542b895030a4e14b400281df05ce06b48cc8cdd161e184c09f95d30a76030200ec00d00022362005c0010016005e9b28b2c8017002c9c9800b00060034000892311a2238c00b8b0f007a0adc02b40178006113c03180bb000225fc006803d00ae0414a8b400b801a00042d585a7187a0012001c00d0c7e000400e800315a644e49b28083161e2cb42d38565025e005c30a802915221ad400540178006000489c9365165a0074569800d161e169c2d6825127260c7c00c808715c9002e0bb8ae48007005c9b2877501c24dac128800d0c7e002c0419365003a1dd400f85a30b4e2b3458a88752d5641ac05d970300060ddc01689711bbd00b609b81550321007e9b582510016003431f8083003a007c3be892310e623448e68acd066e1cbc9e48562803f4dac1289365003a02ec558817f0dee44eca70400b987e4dac128801d0eea01bc005892310e647344b08020803b1dd400e801f12ae008613b80b6803f0004554401d80022aa400b9365155e003431f87b7272624945518a9b129a020c3a4890915424dac9c98921218a00343738a7f005a097412f8673008e2a7402b829d29cd005e9b287751019004e3508056801b00340008013002e2aa400e8ae5000225fc005892310e6056456991cd063e021c3158b2c803b005c00987d9156e007200bc07100270034005892310e600043ba8aa7164225e40098ae3002e007c0108ad1031e0c7c9b28087164d008601f8024803f005c547800116420034553800b124621cc9b58b0104a21b9c0c7833d01e604bc1139044802f0004590800d0016248c439936b04a24bec0c7401380022c840068aa70016248c43985e90ce6564c568400d800200340268017003e004c5538b21157a2b4459383af02d222244a39761029a3742009c0710002004a00bc017003f5c0c0064017801a00043ba801704222c8200bc0010456004e024822d1da10036006801300e22b8a009c013001a19cc02a807100de4dac97d928f164e2a9c55e8251069605fa009c00d0ce61dd402a806f251e00e2006c0010092298c5904001a272000406e800d12620002006c0bb0016248c47f804b04a201044399365003e00040278053001a335c5e78ccf239a017a006c01f0096094405d800b124623fc027805326ca21cc000800d149e2fb48e68337192a1c8c05387fb216a394a006c0410096013c041868314921d6405d800b124623fc1288053125a227449588fb11c62344439801f00020e8c006818f0b4e01440108013239a0cdc7328f6113f60c6c1918321087610c40978017039623348cc804519ba081402b86091636254c0eb805d055a0b0c7ea4013801624b444e8bbd1be6369c8f980132dba08cc02b400d80020e8c05d800b124623fc029801f054a0de4195800d154e0594065400d865600041d180bb0016248c47f8053125a2274439801f066e39947b0872f06460c8421b843b086204bc2b0800509c2015cae4861f0c32290400685c10255013e05d800b1246012c12882450002007c58682290016248c43980bb26ca28e45f28d2f239a32343fd83a52a2e05f402b404b800224c49b280830176007c025885d162a219c584404b8096000400f8f1f00824d94371805900b6013c5f28aa7179e169c6d386170495016e000801f1e3e012c371805a80bf08bc639405b82fa2b2a02cc6e31611012e9b28001003e3c7c00589250e92015c658804b16121d2400589251962007c5658041003e013c5f28aa7179e169c6f9404f8082002c49188730176007c34191cd063e021c803404b815e0002020c0c90001008621b81f0803f007c01081750176002c49182511cca10b475880008043000473c8073053204dc09e8f74803f00044988001008205d4005892301762a9c02587a5003e0e943fd804f00b20084111805680b32b7c1338bbe809f0214000404b954e00040ba800b1246133402b8021009602145fc404b8d760002020c001073e02aa010c5f70b4e031a00fc00b1242431405d8823229e545c3758020803b007476840018d0600040758ed0803b0e8430a80c2802317ac02b400180820074008805f00f6000456c801f15a208a45ac401f8022017c0008ad9003a013c03b800b1242431403d801f00be1d245a090a3154e078c4834041803a00040a2401d803a004402f804126ca2dca020c07700220074005892d113a016c02f8a96803b0004341801100ee01ec47188d110e6007422782930002012c02f80410b4e0312020c61513be010402b8df3056e2b7a025c61513be017c5688b5b0b4e0adc0208056803b004402f8077000201ac008805f00ee02ec00e8aa7166e17946f9804b00ad00763418077001601ec4398058802301dc005807b10e61a0c00889d30c56028c03a8089003a016618f91cd010e5eba00ec077003a016459b4089802201dc4e9862b152e01d6008807713a600047f380bb00f623fc372808900e9016605d805880eb01ec051878b002201dc4e9862b017618b44f486e500023f9c03a800511a21a0c412805701be419c02c8ade8147004403b89d30c5600047f38075017601ec47f868300d61b943168bcb10ba028c11e88250bf2015a051c9d31fce) (ReplayFast.packedGroup 6 0x65c03e93590c2e131436f87412b150266145838d1d22314a016c32b00d617e43a68789073a0e4c1c88197051600b400086e504ae051c15a8933122e01f421c843b08620c0c470886326b2314c2888fa3013d00b69b2802c80eb1e2430c952302c20ae4635406b811e01aa017c02f004501ae9b2804d00d6026406680d701b2036c011807510de3d5a035c39d009a030c068806b023a023406f874500c20e4c1cb803705e63c1206fc39d009a023408e80570cbe0382035c04d01be01aa068c04d26ca03a406880f500ea03fc2928e3881d30e7414f8397072a1d0c91040d1809a02341ce811d01a203861b08123006d034602680d100ea07d48dc40d181c201341ce80e9021603441ce810513f24bf2082c9f9072903a607481cd03e65b8402b40e1842e1a12046c08d01c203fa007d3651262003a035c03d00ad003e09e839d001e041200ec00515cd003e0cb806b025a007405b8619001e09c46d88c230ff6044c26286eb000e54ec2ec401da5f60004371812d028a5c0c007806b0f0e308c3fd801d0dd601a43d4818080d701ac09ec08f073a0416007829b072901ae03592fb00020e743c485f7053604b403986e3001e4d9c611839506361bec37e81a302ae04f2072c0a7019e3d5a03ac08f009a0412034c06b018e01a403a40d581ca035406d898c828f1d2c0cc41458bee17ec05b413f8f0e1e240b88054826701b407e8104800b169400240578bda015a082c5ef00ad03fe2f8805681fb134c02b40f589ae015a079c1a500ad038626c805681bf18a402b40cf8c62015a053c63500ad02863138056811f06ac02b408d8aa6015a030c55500ad01363048056807b153402b402781b6009a019d365101900769b2800380661bac001800f1845000eb8180b50006302c02a80ab12622a9c0268057003a17fc046401d80aa000c6059703016a02ac4988aa7009a015c03083a900021e1c01080cf120e24cc3d68945236a0074050913901fe00f481f404d87521e1c01085f71f0a1c840264033806624c455340338066015c2fb9703016a000c60580550f0e00840b08933074a0eac1d487a901523654055403392622a9c019808d899a02f2019c5ff00c25c0c05a80031816000402a8787004208a4019406180aa0084390875f022605b4baf83a3044644e400284c502a602f405388bf154d00ce06f8c3680074bec00185cd019e0e8c30489b92e0639fc9b58ddf0ce600249878061006603d41bb4003800636d405e80570bf602ac02a8787004253ec053853d2e0601c405a8aa707523e14026c2bf00771d7c0894021811e02d4067936500aa008400086e50dc6013405e8931056202341d181c10166133455380ab28b2015c00e80f30c2a02cc3c980cf0a7a03f479f954a80434d9402a80b5019e03840108071101a4dac55380bd0dce01341d196e725f6010c6ef828b241602ac08983a9020a015c304803b03520fba082ce13128a221cbb089b10151023eb8183a1009a1b943738001011e02f207ec5d711d2239c44689491ba5007630b801c81e744e405340df928a0e941d4954301561fec05440b98c2e1a8406f40af954e2b445cc8874815b19bc089400fa2725c0c09680b9001e0e6c8ec817d0536003c1cd82c9061a0b3c8ec812d2e0604cc05780ad0a520f84b47859f03f9003e0969703001e02e61e881f6801f04b414d8931074a003ca82826c801f5c0c00796cd02260e6c00093b90cde03f437180bb016e01cc062875f02fa015c08a86190636061405c400f801e03ca07ed6cd022600043378251010603f4082903e81fb5b34089800104a203f4337808301fe40fa07ed6cd022619bc12880832e06060481f90c501fa384c0078056827b27bc02a41338666296a096c39b25f64ee4046412b8dc60002092c1a900ad022e43988870115000e1d1800282071d7c7098103128900060008b2a823f000413e40658002019208cc001101d045e00086d282270004597411180025d52084c00119b1041600087c481ff000438140fd8002353a07bc0011a0903ce0008d6881e3000474d40ed80022e8a073c0011861038e000966081bf000467540dd80022932067c00113b1032e0008a5c8193000451240c7800233ca062c0011a5903060008c4c817f00045c240bd80022faa05dc00119a902de0008d38816b00045ed40ab80022f22054c001176d029e0008bf6814b000459240a380022cca044c0011721021e0008b9e810b00045b8407b80022e9a03bc001136901d60008c6480e700046a1406f800232e2035c0011ae9018e0008c6e80bf00046ad405d8002324a02dc00116c101660008c9e80ab0004608405380022d42028c00115ad013e0008b06809b000459f404b80022a52024c0011559011e0008ae8808b000458940418a8e015a01fc0b3038218541d1960f0236110a01ec251074604cc304866906da00e678480ee805b4beca828024805335ac1428939299d007e1d18128803b1864009401988a60dd41324017857a5b3437b87d521021c62006c60d0dee1f5438c866701c644a2005d4eb2d9a1bdc15d871680074a340104001801a002c000950500061dd4012400d80aa0002005c00325f600060008017003a000c1ce800d0002002c58185ff272624ac47d801f00ae18240d596292a06194c01483a5040a2b941ca81d324160062014c01f00ae))) (q (ReplayFast.packedGroup 6 0x3f2c026811a80170014005804d001a059a005c00b074600140038010801301340b39703000e1b8c000867318ce00d40048ddd06ee04940904011809a059cb8180110dc600043398c670012377407c8376802300f4128970326ca01cc060877301a600848998c8705160bfcb738140801b00f400680cf014e00e2006c04d0022015c07a80f30071002e1d383a3000e4d940028021001600049dc86e300e601340b3803d0b7e185c008805701ea065c07989271e120944077400b867e001c9b29703001e4dac0bf82510dd6047a002d703001e01440039365000a01cc02f86e300020084987936b074610b412880252dce2d1c14582c3025e54f4a834005800a001c00780c50196038c3718001004201c4021936b161a044c12891351c250016003800526ca002c371800100e200b2005c931016d0016010831f0016000437180bb075200c4089975f02da131404e800511c9002e1d1800b074a0ea40ca80c9004a319c6ef936b274e4b8409b82c30df61bf4641400b8a7a1e4400581030225001e009800d003a4d94003803300021e4c010831f002a017c62f809d25a20e8c0978615038202cc15894591905005600e8021063e00343c98015002e044cb66975f0516131407e80a506fe1864445888d11ce252caab85d4802b007400380132e0600341bc80e30752005406340178ebe00840099703001a007400b91370116251200bc15d0171004e006801d06f24d94003803300021b943c9878d011201ec5bd8087013a005cbaf81130cde1d7c00f806d009e1cc429d801301fe185c0cb802f0ee604c43a18138805f0de408b8053031631aa00fc75f0f261e3429e86190fa21cc4b0e88cf06f632fa00bc4c511ca03f2006c01d06f24d94003803300021b944e9801f011201ec7f3827501fa00342d18d1e801b14f4000809d06f21e4c3c6800d022619bc3af804f0e6100363b796cd002e365c006810e803b007409483a300660004372802e803b00cc00086e5003a00be011805a803b4d94003800f00de01645688015803a02cc07e802e800f4d94051803f074604a401d93652e06003c1ed80e702da044c0038015009601b400980a713be01040678f090dfa0a5417e404b80a2044c025804f863e0082025c033000219bc05281150089010607e80131916039201fc03300021b94025403b81d61dcc019800106ea1b949b2816d022619bc01d802300ee022402d806500f61d7c010831f0c2a114c7988a63010e045401e80fd01fe04940a8403b806600ec07c803f1e5a114c7588e8b1e7500ee3408f2d18261b5c73c4037a2660aac64340358e8201846ee841c805f01b427f402780aa1804010802702b200bc61b86eb0c1e008409f812702ee02d467690e8805f000c02a875f0ec2044c3b880a88053008449990c5122a1eb4054875f0ee2044a013c02710de02d2013c3a902b202aa012d3650052009437180010ce61854011804d0f321a7c34e8027090e21e497040258c2a00a405d8073004200bc01240318ebe19bc08a402f8046185402e83a9009a184c062853d0c1e02dc3c887990206019c0894029809a184ca7d802f26ca008c08480a30bea1eb401d87890bea24cc86287ad0e4200a2017c60f009a1e24309936501461864586874d0bea185405b802315a200b449991b5018e0ea43d08aa7021a09e40b18875054e021a016c0c70dc61b9c000808726d65b9c60d8aa6805317d465a82b90f5d009630a8001004a1b8c02740258032012402885f500324d9443a81110212053c0234023801e4d940178025003300b4007839d00020564031804100324d94035878900ea184c08880231cba2a9a011c6e502861e243098e5d0e961e2448489012cb624d44738055017a186497b809b098a137cbaf80ad207d006600c806326ca01ac017803100461cfc1958f270cf25b34baf86f7053e1084adb402380c600640359365005e00c409d4019822605640318041005200b400086e50e960e749b2802300d61e2449a88e7006201a4022853d01461d7c4df80190f0a0c6c14b401982b200a4000802d018e00645534031806200d4340803680d305640318041000200b4014806b0f12008c513867f00fa01a4553407d9df6184c2bc406982b2018c0208001005a00a4035878913d2251402a8e132baa01a2031c06300eb01140148001005a012400c804680c700a49b2802f0a8a4e24031844916a600c454240418106003c0a28107008100a61dd80290ede19e40fc96cd2ebe1bdc0358d6b01621c0406a95368053056489c8083043e0eec01680010dca1d2c1ce811326ca07e4049800700d61e2405280290092028c30c8fe30d56060a014c1592272003c05280290222098c7d480751efe093407b902280eb17047f0864f1fbd01a605483ab016900de01b82a11f961b7c28f870080830e7404780410816184c1ce808f011a0474638961a80c70e74aef8449144e04040b7811c805b003c025401980d617e40348019074a00b200cc01900ea018c060401984ae1b949b2806b00d200bc3c483a5028e006404e406380ea095c21c93650292018a03ac2570dca571c3c4806a80d3095c37283e50e9a4d9403587890bf227a449995c7128a238403e806302b201d4034407d8dca1d3403587890bf2245c431893311c2095c1ce832b005a49dc0a38bff040a02740978099072e) (q (ReplayFast.packedGroup 4 0x1c0018083000a21d4128936b0221001e01180508007000c007805080070014023800101064d9400780f1074604240b14001808a011ca7d80010046002405e80030bf2001c0508843037204ca001d36500aa02ac1d48003027e1f54014861710b100269b28026800301c400087d5008e0024002800d10ee21c443d8873112a43148da88990022009400c81890016016a008c07100021e2c03c893100220ea4b6e91f3040a0bfc00980bf1086427c2bb401384ae057a008c07100021f549b2800b00f500369b280a3008e0034002807100021e2c31f91cd04ae004c498801080270c7c44e888d2dba47cc79296b501f6076c16a83072ea2082a008c0791f7202fa006c07100320142005c6c5026a044a004c047008a01249b28023000a00241d18931010601fc005842d08724c3c000400b81e201cc040805c8013008c216800500124c3c000809d14c6001404180ae8013008c2fe842d001221d4028400984a21a8c08840078252020a002c00500121b9c003936501da008403d867300460254212869f00b60214b6696ff04a20a040894009800e0014076867326ca01cc05f80210046025434f81190176094401b4005800e003c002800d0016002402e400d81ba5414095400bae060014003800d0016002405d400d8746025c00d802b272e) (ReplayFast.packedGroup 1 0x77f22724d940009703000602541314003a6d60004b81802300a201240028111012221bc000c0490002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38606 : (runProg 6 (evenMask 217) (s38606,get4 s38606 0) p38606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h90 h104 h107 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R Z7541 u104 104),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),Z4383,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1650,(R Z5396 u90 90),Z1650,Z1650⟩,⟨(R u62 Z2365 62),Z6298,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u76 Z178 76),Z3575,(R Z7763 u28 28),(R u76 Z178 76)⟩,⟨(R Z964 u84 84),(R (R Z5058 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z1799 107),Z5521,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6729 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3778,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R (R Z5141 u20 20) u84 84),Z1184,Z1184⟩,⟨(R Z1975 u118 118),Z5655,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 Z2857 120),Z6889,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4170 u20 20) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1470 u30 30),Z5260,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2221 107),Z5966,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3120,Z7240,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3424,(R Z7596 u28 28),(R u65 Z23 65)⟩,⟨(R u78 (R u76 Z797 76) 78),Z4444,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨(R u65 Z1698 65),Z5429,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2423 u43 43),(R Z6382 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨Z270,Z3632,Z7814,Z270⟩,⟨(R u117 Z1067 117),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1830,Z5550,Z1830,Z1830⟩,⟨(R Z2611 u118 118),Z6780,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z422 65),Z3858,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R (R Z5172 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2021 71),Z5701,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z6955,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4212,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5297,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2241 107),Z6031,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3209 126),(R (R Z7360 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z7664,(R u1 Z39 1)⟩,⟨(R u65 Z845 65),Z4525,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,Z5453,Z1738,Z1738⟩,⟨Z2455,Z6502,Z2455,Z2455⟩⟩,⟨⟨(R u7 Z309 7),Z3677,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1107,(R (R Z5097 u20 20) u84 84),Z1107,Z1107⟩,⟨(R (R Z1869 u104 104) u116 116),Z5591,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2660 u116 116),(R Z6841 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u76 Z481 76),Z3880,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,(R Z5207 u90 90),Z1358,Z1358⟩,⟨(R u57 Z2093 57),Z5746,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),(R Z7025 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4266 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1583,(R Z5332 u90 90),Z1583,Z1583⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6102,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3258 u125 125),Z7440,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3530,(R Z7723 u104 104),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4587,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1758,Z5488,Z1758,Z1758⟩,⟨(R Z2501 u104 104),(R Z6610 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u71 Z329 71),Z3733,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z5119 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1927,Z5615,Z1927,Z1927⟩,⟨(R (R u117 Z2771 117) u125 125),Z6866,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4136 u20 20) u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1385,Z5233,Z1385,Z1385⟩,⟨Z2151,Z5822,Z2151,Z2151⟩,⟨(R u57 Z3031 57),Z7145,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4325,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1604,(R Z5361 u90 90),Z1604,Z1604⟩,⟨Z2330,(R Z6194 u28 28),Z2330,Z2330⟩,⟨Z3322,Z7497,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z7561,(R u1 Z7 1)⟩,⟨(R (R Z779 u12 12) u14 14),Z4396,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1655,(R Z5402 u90 90),Z1655,Z1655⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6318,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨Z194,Z3593,(R Z7777 u104 104),Z194⟩,⟨Z969,(R (R Z5062 u20 20) u84 84),Z969,Z969⟩,⟨Z1818,Z5530,Z1818,Z1818⟩,⟨Z2572,(R Z6743 u104 104),Z2572,Z2572⟩⟩,⟨⟨(R u71 Z366 71),Z3817,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5147 u20 20) u84 84),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1984 7),Z5664,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2862 117),Z6893,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4183 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1484,Z5269,Z1484,Z1484⟩,⟨(R u107 Z2226 107),Z5982,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3430,(R Z7633 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z801 76),Z4476,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1704 65),Z5435,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,Z6398,Z2429,Z2429⟩⟩,⟨⟨(R u78 Z288 78),Z3644,(R Z7828 u116 116),(R u78 Z288 78)⟩,⟨Z1079,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1079,Z1079⟩,⟨Z1834,Z5566,Z1834,Z1834⟩,⟨Z2619,(R Z6791 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z430 65),Z3862,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R (R Z5178 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2035,Z5711,Z2035,Z2035⟩,⟨(R u57 Z2944 57),Z6978,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4221,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1557,(R Z5313 u90 90),Z1557,Z1557⟩,⟨Z2256,Z6046,Z2256,Z2256⟩,⟨(R Z3232 u64 64),Z7398,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R Z7683 u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z4532,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z5458,Z1743,Z1743⟩,⟨Z2463,(R Z6538 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z316 7),Z3692,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),(R (R Z5103 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1894 u53 53),Z5597,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2668,(R Z6845 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z3885,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1365 u28 28),Z5211,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7051 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4273 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1588,(R Z5338 u90 90),Z1588,Z1588⟩,⟨(R u76 Z2283 76),Z6118,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7457,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3547,(R Z7734 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z4628,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1762,Z5498,Z1762,Z1762⟩,⟨(R Z2505 u104 104),Z6626,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u71 Z333 71),Z3741,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R Z5125 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1936,Z5627,Z1936,Z1936⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6872 u116 116),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4144 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1390,Z5237,Z1390,Z1390⟩,⟨Z2161,Z5837,Z2161,Z2161⟩,⟨(R u121 Z3055 121),(R Z7158 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4332,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5366 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2339,Z6218,Z2339,Z2339⟩,⟨Z3327,Z7508,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R Z7588 u28 28),(R u1 Z15 1)⟩,⟨(R Z783 u12 12),Z4419,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1659,(R Z5417 u90 90),Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R Z6342 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3610,(R (R Z7789 u104 104) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z5067 u20 20) u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1822,Z5535,Z1822,Z1822⟩,⟨Z2581,(R Z6754 u28 28),Z2581,Z2581⟩⟩,⟨⟨(R u1 Z389 1),Z3824,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R (R Z5152 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u7 Z1992 7),Z5671,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2913 120),Z6897,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4191 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1495 u125 125),Z5275,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2233 107),Z6002,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3188 62),(R Z7281 u116 116),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,(R (R Z7647 u28 28) u104 104),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,Z5441,Z1720,Z1720⟩,⟨(R u107 Z2438 107),(R Z6430 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z292,Z3651,(R Z7838 u116 116),Z292⟩,⟨Z1088,(R (R Z5088 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1838,Z5575,Z1838,Z1838⟩,⟨Z2637,(R Z6816 u116 116),Z2637,Z2637⟩⟩,⟨⟨Z450,Z3868,Z450,Z450⟩,⟨(R u121 Z1279 121),(R (R Z5186 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,Z5725,Z2052,Z2052⟩,⟨(R u57 Z2948 57),(R Z6992 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z644,Z4228,Z644,Z644⟩,⟨Z1571,(R Z5319 u90 90),Z1571,Z1571⟩,⟨(R u107 Z2269 107),Z6066,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3242,(R Z7413 u28 28),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R Z7694 u28 28),(R u65 Z63 65)⟩,⟨Z864,Z4559,Z864,Z864⟩,⟨Z1750,Z5465,Z1750,Z1750⟩,⟨(R Z2475 u64 64),(R Z6554 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3708,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),(R (R Z5108 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1903 117),Z5602,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),(R Z6854 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4123 u20 20) u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1372,Z5220,Z1372,Z1372⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5773,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7086,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4284 u90 90),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1592,(R Z5342 u90 90),Z1592,Z1592⟩,⟨Z2302,(R Z6150 u104 104),Z2302,Z2302⟩,⟨(R u126 Z3302 126),Z7464,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z4654,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1787 u43 43),Z5509,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2535 121),(R Z6678 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3754,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z5130 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1945,Z5633,Z1945,Z1945⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6879 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4152 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1426 76),Z5245,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z7181,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4347,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1635,(R Z5375 u90 90),Z1635,Z1635⟩,⟨(R Z2346 u125 125),Z6238,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,Z7518,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R (R Z7592 u28 28) u104 104),(R u65 Z19 65)⟩,⟨(R u78 Z788 78),Z4428,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1689 65),Z5423,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2404,Z6366,Z2404,Z2404⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3615,(R Z7801 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1826,Z5544,Z1826,Z1826⟩,⟨Z2586,(R Z6762 u116 116),Z2586,Z2586⟩⟩,⟨⟨(R u1 Z404 1),Z3835,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1229 u84 84),(R (R Z5166 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1997 7),Z5688,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6910,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R Z620 u14 14),Z4199,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1530 126),Z5290,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2237 107),(R Z6022 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3202 126),(R Z7310 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨Z35,Z3470,(R Z7655 u104 104),Z35⟩,⟨(R u1 Z827 1),Z4516,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,Z5446,Z1729,Z1729⟩,⟨(R u107 Z2444 107),Z6462,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u7 Z304 7),Z3665,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1101 u30 30),(R (R Z5092 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1853,Z5586,Z1853,Z1853⟩,⟨Z2656,(R Z6829 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u76 Z470 76),Z3876,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5197 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2056 u56 56),Z5736,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2953 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4252,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1579,(R Z5326 u90 90),Z1579,Z1579⟩,⟨(R u107 Z2273 107),(R Z6082 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3247,Z7426,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3522,Z7708,(R u65 Z67 65)⟩,⟨(R Z885 u20 20),Z4570,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1754,Z5471,Z1754,Z1754⟩,⟨Z2481,(R Z6566 u28 28),Z2481,Z2481⟩⟩,⟨⟨(R u71 Z325 71),Z3715,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R Z5114 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1914 117),Z5609,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6861 u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z4130 u20 20) u84 84),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1378,Z5224,Z1378,Z1378⟩,⟨Z2140,Z5782,Z2140,Z2140⟩,⟨(R u57 Z3019 57),(R Z7116 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z705,(R Z4308 u90 90),Z705,Z705⟩,⟨Z1600,(R Z5347 u90 90),Z1600,Z1600⟩,⟨Z2319,Z6174,Z2319,Z2319⟩,⟨(R u126 Z3306 126),(R (R Z7481 u104 104) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3569,(R Z7755 u28 28),(R Z163 u12 12)⟩,⟨Z943,Z4689,Z943,Z943⟩,⟨(R Z1791 u43 43),Z5514,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6713,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3760,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R (R Z5136 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1957,Z5642,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6885,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4164 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,Z5251,Z1447,Z1447⟩,⟨Z2187,Z5891,Z2187,Z2187⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7217 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4374,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,(R Z5381 u90 90),Z1642,Z1642⟩,⟨(R u62 Z2354 62),Z6258,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3355,(R Z7528 u28 28),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,Z7543,(R u1 Z4 1)⟩,⟨Z754,Z4384,Z754,Z754⟩,⟨Z1652,(R Z5397 u90 90),Z1652,Z1652⟩,⟨(R u126 Z2377 126),Z6302,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u76 Z182 76),Z3579,(R (R Z7764 u28 28) u116 116),(R u76 Z182 76)⟩,⟨(R Z966 u84 84),(R (R Z5059 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1805 107),Z5522,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2560,Z6735,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z362 71),Z3780,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,(R (R Z5142 u20 20) u84 84),Z1196,Z1196⟩,⟨(R (R Z1976 u104 104) u118 118),Z5656,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u120 Z2858 120),Z6890,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4171 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1471 u30 30),Z5261,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2222 107),Z5970,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3121 u116 116),(R Z7246 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3425,(R Z7610 u116 116),(R u65 Z24 65)⟩,⟨(R u78 Z798 78),Z4445,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1700 65),Z5431,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2426 u43 43),Z6386,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R Z271 u14 14),Z3635,(R Z7821 u116 116),(R Z271 u14 14)⟩,⟨Z1070,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1070,Z1070⟩,⟨Z1831,Z5560,Z1831,Z1831⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6783 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z424 65),Z3859,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R Z5173 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2022 71),Z5707,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4213,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5301,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7378 u104 104),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7668 u104 104),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),Z4527,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,Z5454,Z1739,Z1739⟩,⟨Z2458,Z6518,Z2458,Z2458⟩⟩,⟨⟨(R u7 Z310 7),Z3689,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,(R (R Z5100 u20 20) u84 84),Z1108,Z1108⟩,⟨(R (R Z1870 u104 104) u116 116),Z5592,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2661 u116 116),(R Z6842 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z484 78),Z3881,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1362 u28 28),Z5208,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2100 57),Z5752,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),(R Z7027 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4269 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1584,(R Z5333 u90 90),Z1584,Z1584⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6106,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R Z3259 u125 125),(R Z7449 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R (R Z7725 u104 104) u116 116),Z88⟩,⟨(R (R Z912 u84 84) u90 90),Z4624,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1759,Z5489,Z1759,Z1759⟩,⟨(R Z2502 u104 104),Z6614,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u71 Z330 71),Z3735,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1928,Z5616,Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R Z6867 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4138 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,Z5234,Z1386,Z1386⟩,⟨Z2157,Z5823,Z2157,Z2157⟩,⟨(R u57 Z3033 57),(R Z7153 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4327,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1605,(R Z5362 u90 90),Z1605,Z1605⟩,⟨Z2332,Z6198,Z2332,Z2332⟩,⟨Z3323,Z7501,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,Z7563,(R u1 Z12 1)⟩,⟨(R (R Z780 u12 12) u14 14),Z4397,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1656,(R Z5406 u90 90),Z1656,Z1656⟩,⟨(R u126 Z2386 126),(R Z6330 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3595,(R Z7780 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5063 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1819,Z5531,Z1819,Z1819⟩,⟨Z2573,Z6744,Z2573,Z2573⟩⟩,⟨⟨(R u71 Z368 71),Z3818,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R (R Z5149 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u7 Z1986 7),Z5666,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2863 117),Z6894,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4184 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1485,Z5270,Z1485,Z1485⟩,⟨(R u107 Z2228 107),(R Z5990 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3441,Z7634,(R u65 Z28 65)⟩,⟨(R u76 Z802 76),Z4482,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1706,Z5436,Z1706,Z1706⟩,⟨(R u107 Z2433 107),(R Z6409 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨Z289,Z3645,(R Z7830 u116 116),Z289⟩,⟨Z1080,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1080,Z1080⟩,⟨Z1835,Z5567,Z1835,Z1835⟩,⟨Z2620,(R Z6808 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z431 65),Z3863,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1274 121),(R (R Z5181 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2041,Z5712,Z2041,Z2041⟩,⟨(R u57 Z2945 57),(R Z6980 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4223,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1560,(R Z5315 u90 90),Z1560,Z1560⟩,⟨Z2259,Z6050,Z2259,Z2259⟩,⟨(R Z3233 u64 64),(R Z7401 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R Z7688 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z4546,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z5459,Z1744,Z1744⟩,⟨Z2465,(R Z6542 u28 28),Z2465,Z2465⟩⟩,⟨⟨(R u7 Z317 7),Z3694,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R (R Z5104 u20 20) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1897 u53 53),Z5598,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2669,(R (R Z6846 u28 28) u116 116),Z2669,Z2669⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z3886,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1366 u28 28),Z5212,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2119 121),Z5767,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7066 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4275 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1589,(R Z5339 u90 90),Z1589,Z1589⟩,⟨(R u76 Z2286 76),Z6122,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3293 126),Z7458,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3548,(R Z7735 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4644,Z917,Z917⟩,⟨Z1763,Z5501,Z1763,Z1763⟩,⟨(R Z2506 u104 104),(R Z6634 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨Z334,Z3750,Z334,Z334⟩,⟨(R u71 Z1161 71),(R (R Z5126 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1937,Z5630,Z1937,Z1937⟩,⟨Z2825,(R Z6874 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4147 u20 20) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1391,Z5239,Z1391,Z1391⟩,⟨Z2162,Z5838,Z2162,Z2162⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7164 u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4339,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5371 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2342 u125 125),Z6222,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,(R Z7512 u28 28),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R Z7589 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z784 u12 12) u14 14),Z4420,(R (R Z784 u12 12) u14 14),(R (R Z784 u12 12) u14 14)⟩,⟨(R u1 Z1663 1),Z5419,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6350,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3611,Z7791,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5068 u20 20) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1823,Z5540,Z1823,Z1823⟩,⟨Z2582,Z6757,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z392 1),Z3825,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1223 120),(R (R Z5155 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1993 7),Z5680,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6898,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4192 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1496 u125 125),Z5276,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2234 107),(R Z6010 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z3191 62),(R (R Z7285 u104 104) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3447,(R Z7648 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4508,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z5442,Z1723,Z1723⟩,⟨(R u107 Z2439 107),Z6434,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u78 Z293 78),Z3656,(R (R Z7844 u104 104) u116 116),(R u78 Z293 78)⟩,⟨Z1089,(R (R Z5089 u20 20) u84 84),Z1089,Z1089⟩,⟨Z1842,Z5576,Z1842,Z1842⟩,⟨Z2651,(R Z6819 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,⟨(R u121 Z1280 121),(R (R Z5192 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2053 u56 56),Z5726,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2949 121),(R Z6995 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z651,Z4231,Z651,Z651⟩,⟨Z1572,(R Z5320 u90 90),Z1572,Z1572⟩,⟨(R u107 Z2270 107),Z6070,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3243,(R Z7418 u104 104),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,(R (R Z7695 u28 28) u116 116),(R u65 Z64 65)⟩,⟨Z869,Z4565,Z869,Z869⟩,⟨Z1751,Z5466,Z1751,Z1751⟩,⟨(R Z2477 u64 64),(R Z6555 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3710,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5109 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u117 Z1905 117),Z5603,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2758 117),Z6856,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1373,Z5221,Z1373,Z1373⟩,⟨(R u121 Z2126 121),Z5774,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7087,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4288 u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1594,(R Z5344 u90 90),Z1594,Z1594⟩,⟨Z2310,Z6154,Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z7465,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R (R Z7749 u28 28) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z4666,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z5510,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6682 u104 104) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3756,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R (R Z5131 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1949,Z5636,Z1949,Z1949⟩,⟨(R (R Z2849 u53 53) u56 56),Z6880,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4159 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1430 76),Z5246,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2183,Z5846,Z2183,Z2183⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7205 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4348,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,(R Z5376 u90 90),Z1637,Z1637⟩,⟨(R Z2347 u125 125),Z6242,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,(R Z7522 u28 28),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7593 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),Z4432,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1692 65),Z5424,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2409,Z6370,Z2409,Z2409⟩⟩,⟨⟨Z247,Z3616,(R Z7808 u104 104),Z247⟩,⟨(R u117 Z1058 117),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1827,Z5545,Z1827,Z1827⟩,⟨Z2596,(R Z6769 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u65 Z415 65),Z3837,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5167 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u71 Z2016 71),Z5692,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6915 u116 116),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z621 u14 14),Z4200,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 Z1535 126),Z5291,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2238 107),Z6026,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3203 126),(R Z7322 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3471,Z7656,(R u1 Z36 1)⟩,⟨(R u1 Z828 1),Z4521,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1732,Z5447,Z1732,Z1732⟩,⟨(R u107 Z2446 107),(R Z6474 u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u7 Z305 7),Z3670,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z5094 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1859,Z5587,Z1859,Z1859⟩,⟨Z2657,Z6832,Z2657,Z2657⟩⟩,⟨⟨(R u78 Z473 78),Z3877,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1312 u28 28),(R Z5198 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2083,Z5737,Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z7005,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4255 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1580,(R Z5328 u90 90),Z1580,Z1580⟩,⟨(R u107 Z2274 107),Z6086,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3254,Z7430,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,Z7709,(R u65 Z68 65)⟩,⟨(R Z887 u20 20),Z4582,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,Z5472,Z1755,Z1755⟩,⟨Z2486,Z6586,Z2486,Z2486⟩⟩,⟨⟨(R u71 Z326 71),Z3725,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z5115 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1919,Z5610,Z1919,Z1919⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6863,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z4131 u20 20) u84 84),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1379,Z5225,Z1379,Z1379⟩,⟨Z2145,Z5788,Z2145,Z2145⟩,⟨(R u57 Z3020 57),Z7120,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4311 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1601,(R Z5350 u90 90),Z1601,Z1601⟩,⟨Z2320,Z6178,Z2320,Z2320⟩,⟨Z3318,Z7483,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3570,(R (R Z7757 u28 28) u116 116),(R Z164 u20 20)⟩,⟨Z954,Z4691,Z954,Z954⟩,⟨(R u107 Z1793 107),Z5515,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2547 121),(R Z6721 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3762,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R (R Z5137 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5645,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6886,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4165 u20 20) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1459,Z5256,Z1459,Z1459⟩,⟨(R u107 Z2216 107),Z5954,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7230,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4377,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,(R Z5390 u90 90),Z1643,Z1643⟩,⟨(R u62 Z2356 62),Z6270,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3357,(R (R Z7529 u28 28) u116 116),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R Z7550 u116 116),(R u1 Z5 1)⟩,⟨Z758,Z4391,Z758,Z758⟩,⟨Z1653,(R Z5398 u90 90),Z1653,Z1653⟩,⟨(R u126 Z2380 126),(R Z6310 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u76 Z185 76),Z3589,(R (R Z7766 u28 28) u116 116),(R u76 Z185 76)⟩,⟨(R Z967 u84 84),(R (R Z5060 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1808 107),Z5525,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2564,Z6740,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z363 71),Z3782,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R (R Z5143 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u120 Z2859 120),(R Z6891 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4172 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1472 u30 30),Z5266,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2223 107),Z5974,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R Z3123 u116 116),(R Z7249 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3427,(R Z7613 u104 104),(R u65 Z25 65)⟩,⟨(R u78 Z799 78),Z4464,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1701 65),Z5432,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2427 u43 43),Z6390,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨Z286,Z3641,(R Z7823 u104 104),Z286⟩,⟨Z1076,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1076,Z1076⟩,⟨Z1832,Z5564,Z1832,Z1832⟩,⟨Z2613,Z6786,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z427 65),Z3860,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R Z5176 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2023 71),Z5709,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2942 57),(R Z6972 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4215,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨Z2253,Z6038,Z2253,Z2253⟩,⟨Z3211,(R Z7381 u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R Z7671 u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z4528,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,Z5456,Z1740,Z1740⟩,⟨Z2459,(R Z6526 u116 116),Z2459,Z2459⟩⟩,⟨⟨(R u7 Z314 7),Z3690,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1113,(R (R Z5101 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R Z2663 u116 116),(R (R Z6843 u28 28) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z493,Z3882,Z493,Z493⟩,⟨(R Z1363 u28 28),Z5209,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5761,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2963 121),Z7031,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4271 u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1585,(R Z5334 u90 90),Z1585,Z1585⟩,⟨Z2279,Z6110,Z2279,Z2279⟩,⟨(R Z3260 u125 125),(R (R Z7451 u28 28) u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3545,Z7727,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),Z4625,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1760,Z5492,Z1760,Z1760⟩,⟨Z2503,Z6618,Z2503,Z2503⟩⟩,⟨⟨(R u71 Z331 71),Z3737,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,Z5625,Z1931,Z1931⟩,⟨(R u62 Z2790 62),Z6868,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4139 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1388,Z5235,Z1388,Z1388⟩,⟨Z2159,Z5827,Z2159,Z2159⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7154,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4328,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z5363 u90 90),Z1606,Z1606⟩,⟨Z2334,Z6202,Z2334,Z2334⟩,⟨Z3325,(R Z7502 u28 28),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,(R Z7568 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z781 u12 12) u14 14),Z4399,(R (R Z781 u12 12) u14 14),(R (R Z781 u12 12) u14 14)⟩,⟨Z1657,(R Z5407 u90 90),Z1657,Z1657⟩,⟨(R u126 Z2388 126),Z6334,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3596,(R Z7787 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R (R Z5065 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1820,Z5532,Z1820,Z1820⟩,⟨Z2576,Z6745,Z2576,Z2576⟩⟩,⟨⟨(R Z386 u104 104),Z3822,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u120 Z1212 120),(R (R Z5150 u20 20) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1987 7),Z5667,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2864 117),Z6895,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4186 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1487,Z5271,Z1487,Z1487⟩,⟨(R u107 Z2230 107),Z5994,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3181 62),(R Z7273 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3443,Z7639,(R u65 Z29 65)⟩,⟨(R u76 Z803 76),Z4485,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨(R u107 Z2434 107),(R Z6410 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u78 Z290 78),Z3647,(R Z7832 u116 116),(R u78 Z290 78)⟩,⟨Z1082,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1082,Z1082⟩,⟨Z1836,Z5570,Z1836,Z1836⟩,⟨Z2623,Z6811,Z2623,Z2623⟩⟩,⟨⟨Z436,Z3864,Z436,Z436⟩,⟨(R u121 Z1276 121),(R (R Z5182 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2045,Z5715,Z2045,Z2045⟩,⟨(R u57 Z2946 57),Z6983,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z638,Z4224,Z638,Z638⟩,⟨Z1564,(R Z5316 u90 90),Z1564,Z1564⟩,⟨(R (R Z2264 u12 12) u43 43),Z6054,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R Z3234 u64 64),Z7403,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,(R (R Z7692 u28 28) u104 104),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z4548,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z5462,Z1746,Z1746⟩,⟨Z2467,(R Z6546 u28 28),Z2467,Z2467⟩⟩,⟨⟨(R u71 Z318 71),Z3696,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),(R (R Z5105 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1899,Z5600,Z1899,Z1899⟩,⟨Z2674,Z6849,Z2674,Z2674⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z3931,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1368,Z5215,Z1368,Z1368⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5768,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7077 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4276 u90 90),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1590,(R Z5340 u90 90),Z1590,Z1590⟩,⟨Z2295,(R Z6130 u28 28),Z2295,Z2295⟩,⟨(R u126 Z3294 126),(R Z7459 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3550,(R (R Z7736 u28 28) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z932,Z4647,Z932,Z932⟩,⟨Z1764,Z5502,Z1764,Z1764⟩,⟨Z2507,(R Z6646 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z335 7),Z3752,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z5127 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1939,Z5631,Z1939,Z1939⟩,⟨Z2842,(R (R Z6876 u104 104) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4150 u20 20) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1392,Z5240,Z1392,Z1392⟩,⟨Z2173,Z5841,Z2173,Z2173⟩,⟨(R u121 Z3057 121),(R (R Z7165 u104 104) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4340,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5372 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2344 u125 125),(R Z6226 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,Z7513,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R Z7590 u28 28),(R u1 Z17 1)⟩,⟨(R u78 (R u76 Z785 76) 78),Z4421,(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R u1 Z1666 1),Z5420,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6354,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3613,(R Z7792 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5071 u20 20) u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1824,Z5541,Z1824,Z1824⟩,⟨Z2584,(R Z6759 u104 104),Z2584,Z2584⟩⟩,⟨⟨(R u1 Z396 1),Z3830,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),(R (R Z5156 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1995 7),Z5686,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6899 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u76 Z598 76),Z4195,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1497 u125 125),Z5285,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2235 107),Z6014,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7288 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3449,(R Z7649 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4510,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z5443,Z1724,Z1724⟩,⟨(R u107 Z2440 107),(R Z6442 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z296,Z3661,(R (R Z7848 u104 104) u116 116),Z296⟩,⟨(R Z1098 u30 30),(R (R Z5090 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1846,Z5579,Z1846,Z1846⟩,⟨Z2652,Z6822,Z2652,Z2652⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z3874,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1296,(R Z5194 u90 90),Z1296,Z1296⟩,⟨(R Z2054 u56 56),Z5732,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2951 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4248,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1574,(R Z5321 u90 90),Z1574,Z1574⟩,⟨(R u107 Z2271 107),Z6074,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3245,(R Z7424 u28 28),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,Z7701,(R u65 Z65 65)⟩,⟨Z873,Z4567,Z873,Z873⟩,⟨Z1752,Z5467,Z1752,Z1752⟩,⟨(R Z2478 u64 64),(R Z6558 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3712,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1909 117),Z5606,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2761 117),(R Z6858 u104 104),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1375,Z5222,Z1375,Z1375⟩,⟨(R u121 Z2128 121),Z5777,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4289 u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1595,(R Z5345 u90 90),Z1595,Z1595⟩,⟨Z2316,(R Z6162 u116 116),Z2316,Z2316⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7469 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3566,(R (R Z7752 u28 28) u116 116),Z141⟩,⟨(R Z941 u20 20),Z4671,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1789 u43 43),Z5511,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2541 121),Z6690,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3757,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R (R Z5132 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1950,Z5637,Z1950,Z1950⟩,⟨(R Z2850 u56 56),(R Z6881 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4162 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),Z5247,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2185,Z5852,Z2185,Z2185⟩,⟨Z3071,Z7207,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z740 71),Z4364,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,(R Z5377 u90 90),Z1638,Z1638⟩,⟨Z2348,Z6246,Z2348,Z2348⟩,⟨Z3352,(R (R Z7526 u28 28) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,(R Z7594 u28 28),(R u65 Z21 65)⟩,⟨(R u78 (R u76 Z795 76) 78),Z4440,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R u65 Z1694 65),Z5425,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2411,Z6374,Z2411,Z2411⟩⟩,⟨⟨(R Z268 u14 14),Z3619,(R Z7809 u104 104),(R Z268 u14 14)⟩,⟨(R u117 Z1062 117),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1828,Z5546,Z1828,Z1828⟩,⟨(R (R Z2607 u116 116) u118 118),Z6772,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z418 65),Z3840,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z5170 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2018 71),Z5696,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),Z6928,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4204,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5292,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u107 Z2239 107),Z6029,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3205 126),(R Z7341 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,(R Z7662 u104 104),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z4523,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z5448,Z1734,Z1734⟩,⟨Z2451,Z6478,Z2451,Z2451⟩⟩,⟨⟨(R u7 Z306 7),Z3672,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1104,(R (R Z5095 u20 20) u84 84),Z1104,Z1104⟩,⟨(R (R Z1865 u104 104) u116 116),Z5588,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2658,(R Z6839 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),Z3878,(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5200 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),Z5741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z7017 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4259 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1581,(R Z5329 u90 90),Z1581,Z1581⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6090,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3256,(R Z7434 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R Z7713 u104 104),(R u65 Z69 65)⟩,⟨Z897,Z4584,Z897,Z897⟩,⟨Z1756,Z5482,Z1756,Z1756⟩,⟨Z2487,(R Z6594 u116 116),Z2487,Z2487⟩⟩,⟨⟨(R u71 Z327 71),Z3727,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R Z5116 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z5611,Z1924,Z1924⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6864 u104 104),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z531,(R (R Z4134 u20 20) u84 84),Z531,Z531⟩,⟨Z1381,Z5227,Z1381,Z1381⟩,⟨Z2147,Z5817,Z2147,Z2147⟩,⟨(R u57 Z3022 57),(R Z7126 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4315,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1602,(R Z5353 u90 90),Z1602,Z1602⟩,⟨Z2323,Z6182,Z2323,Z2323⟩,⟨Z3319,(R Z7491 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3572,(R (R Z7759 u28 28) u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨Z958,Z4702,Z958,Z958⟩,⟨(R u107 Z1796 107),Z5516,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2548 121),(R Z6726 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3763,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,(R (R Z5138 u20 20) u84 84),Z1177,Z1177⟩,⟨(R (R Z1973 u104 104) u118 118),Z5646,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6887,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4167 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1461,Z5257,Z1461,Z1461⟩,⟨(R u107 Z2217 107),Z5958,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7231,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4379,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1646,(R Z5391 u90 90),Z1646,Z1646⟩,⟨(R u62 Z2360 62),Z6278,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,Z7532,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R Z7557 u104 104),(R u1 Z6 1)⟩,⟨Z778,Z4392,Z778,Z778⟩,⟨Z1654,(R Z5401 u90 90),Z1654,Z1654⟩,⟨(R u126 Z2382 126),Z6314,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3591,Z7772,(R Z190 u84 84)⟩,⟨(R Z968 u84 84),(R (R Z5061 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1814,Z5526,Z1814,Z1814⟩,⟨Z2566,Z6741,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z365 71),Z3789,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5146 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1981 7),Z5662,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2860 120),Z6892,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4182 u20 20) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1475,Z5267,Z1475,Z1475⟩,⟨(R u107 Z2224 107),Z5978,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7250 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3428,(R Z7616 u116 116),(R u65 Z26 65)⟩,⟨(R u78 Z800 78),Z4474,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1703 65),Z5433,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2428 107),(R Z6394 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u78 Z287 78),Z3642,(R (R Z7825 u104 104) u116 116),(R u78 Z287 78)⟩,⟨Z1077,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1077,Z1077⟩,⟨Z1833,Z5565,Z1833,Z1833⟩,⟨Z2617,(R Z6788 u104 104),Z2617,Z2617⟩⟩,⟨⟨(R u65 Z428 65),Z3861,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R (R Z5177 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2032,Z5710,Z2032,Z2032⟩,⟨(R u57 Z2943 57),Z6973,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4216,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1554,Z5312,Z1554,Z1554⟩,⟨Z2254,Z6042,Z2254,Z2254⟩,⟨Z3231,(R Z7393 u116 116),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R (R Z7680 u104 104) u116 116),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z4531,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,Z5457,Z1741,Z1741⟩,⟨Z2461,(R Z6534 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R u7 Z315 7),Z3691,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R (R Z5102 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1893,Z5596,Z1893,Z1893⟩,⟨Z2665,(R Z6844 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z514 u12 12),Z3883,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1364 u28 28),Z5210,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2115 121),Z5762,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7032 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4272 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1586,(R Z5335 u90 90),Z1586,Z1586⟩,⟨(R u76 Z2281 76),Z6114,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3261 u125 125),(R Z7456 u104 104),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3546,(R Z7728 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),Z4627,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1761,Z5493,Z1761,Z1761⟩,⟨(R Z2504 u104 104),(R Z6622 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u71 Z332 71),Z3739,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R Z5122 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1934,Z5626,Z1934,Z1934⟩,⟨(R u62 Z2792 62),(R Z6869 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4142 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1389,Z5236,Z1389,Z1389⟩,⟨Z2160,Z5830,Z2160,Z2160⟩,⟨(R u121 Z3048 121),(R Z7156 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4331,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z5365 u90 90),Z1614,Z1614⟩,⟨Z2336,Z6210,Z2336,Z2336⟩,⟨Z3326,Z7503,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3386,(R Z7578 u28 28),(R u1 Z14 1)⟩,⟨(R Z782 u14 14),Z4416,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1658,(R Z5411 u90 90),Z1658,Z1658⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6338,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3609,(R Z7788 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5066 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1821,Z5534,Z1821,Z1821⟩,⟨Z2579,(R Z6746 u116 116),Z2579,Z2579⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨(R u120 Z1217 120),(R (R Z5151 u20 20) u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1990 7),Z5670,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2865 117),(R Z6896 u104 104),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4187 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1490,Z5272,Z1490,Z1490⟩,⟨(R u107 Z2232 107),Z5998,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3182 62),(R Z7276 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3445,(R Z7643 u28 28),(R u65 Z30 65)⟩,⟨Z811,Z4488,Z811,Z811⟩,⟨Z1714,Z5438,Z1714,Z1714⟩,⟨Z2435,Z6418,Z2435,Z2435⟩⟩,⟨⟨(R u78 Z291 78),Z3649,(R (R Z7835 u104 104) u116 116),(R u78 Z291 78)⟩,⟨Z1086,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1086,Z1086⟩,⟨Z1837,Z5571,Z1837,Z1837⟩,⟨Z2632,(R Z6813 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z440,Z3866,Z440,Z440⟩,⟨(R u121 Z1277 121),(R (R Z5185 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2048,Z5716,Z2048,Z2048⟩,⟨(R u57 Z2947 57),Z6988,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z641,Z4226,Z641,Z641⟩,⟨Z1566,(R Z5317 u90 90),Z1566,Z1566⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6062 u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R Z3235 u64 64),Z7407,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R Z7693 u28 28),(R u65 Z62 65)⟩,⟨Z859,Z4552,Z859,Z859⟩,⟨Z1749,Z5463,Z1749,Z1749⟩,⟨Z2472,(R (R Z6550 u28 28) u104 104),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z319 71),Z3707,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),(R (R Z5107 u20 20) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1900 117),Z5601,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2680,Z6852,Z2680,Z2680⟩⟩,⟨⟨(R Z519 u43 43),Z3947,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5772,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7079,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4283 u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1591,(R Z5341 u90 90),Z1591,Z1591⟩,⟨Z2299,Z6134,Z2299,Z2299⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7463 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3551,(R Z7737 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4650,Z935,Z935⟩,⟨Z1765,Z5508,Z1765,Z1765⟩,⟨(R u57 Z2509 57),(R Z6674 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3753,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z5128 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1940,Z5632,Z1940,Z1940⟩,⟨Z2843,Z6878,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4151 u20 20) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1393,Z5241,Z1393,Z1393⟩,⟨Z2177,Z5842,Z2177,Z2177⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7168 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4344,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,(R Z5374 u90 90),Z1634,Z1634⟩,⟨(R Z2345 u125 125),Z6234,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,Z7515,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R Z7591 u28 28),(R u1 Z18 1)⟩,⟨(R u78 Z787 78),Z4422,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u1 Z1672 1),Z5421,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R Z6362 u28 28),Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3614,(R Z7798 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R (R Z5072 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1825,Z5543,Z1825,Z1825⟩,⟨Z2585,Z6760,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z398 1),Z3833,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1228 120),(R (R Z5165 u20 20) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u7 Z1996 7),Z5687,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6900,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z599,Z4196,Z599,Z599⟩,⟨(R Z1498 u125 125),Z5286,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2236 107),Z6018,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3200 126),(R Z7290 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,(R (R Z7650 u28 28) u116 116),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),Z4515,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,Z5444,Z1726,Z1726⟩,⟨Z2441,(R Z6454 u28 28),Z2441,Z2441⟩⟩,⟨⟨(R u7 Z302 7),Z3663,(R Z7851 u116 116),(R u7 Z302 7)⟩,⟨(R Z1100 u30 30),(R (R Z5091 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1848,Z5580,Z1848,Z1848⟩,⟨Z2655,Z6825,Z2655,Z2655⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),Z3875,(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5195 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2055 u56 56),Z5733,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2952 121),(R Z6997 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4249,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1578,(R Z5325 u90 90),Z1578,Z1578⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6078,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3246,Z7425,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,(R Z7707 u104 104),(R u65 Z66 65)⟩,⟨Z882,Z4568,Z882,Z882⟩,⟨Z1753,Z5468,Z1753,Z1753⟩,⟨(R Z2480 u64 64),(R (R Z6562 u28 28) u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z3713,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1911 117),Z5607,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2764 117),Z6859,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1376,Z5223,Z1376,Z1376⟩,⟨Z2136,Z5778,Z2136,Z2136⟩,⟨Z3018,Z7110,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z704 78),(R Z4291 u90 90),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1598,(R Z5346 u90 90),Z1598,Z1598⟩,⟨Z2318,Z6170,Z2318,Z2318⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7472 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3568,(R Z7753 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z942 u20 20),Z4688,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1790 u43 43),Z5513,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2542 121),(R Z6694 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3759,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R (R Z5133 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1955,Z5641,Z1955,Z1955⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6884,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4163 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5248,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2186,Z5855,Z2186,Z2186⟩,⟨(R Z3092 u64 64),Z7211,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4372,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,(R Z5380 u90 90),Z1640,Z1640⟩,⟨(R u62 Z2351 62),(R Z6254 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,(R Z7527 u28 28),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R (R Z7595 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u78 (R u76 Z796 76) 78),Z4441,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨(R u65 Z1695 65),Z5426,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2417,Z6378,Z2417,Z2417⟩⟩,⟨⟨(R Z269 u14 14),Z3620,Z7812,(R Z269 u14 14)⟩,⟨(R u117 Z1064 117),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1829,Z5549,Z1829,Z1829⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6777 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z421 65),Z3854,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5171 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2019 71),Z5697,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z6950,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z625,Z4211,Z625,Z625⟩,⟨(R u126 Z1541 126),Z5296,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2240 107),Z6030,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3206 126),(R Z7358 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3475,Z7663,(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z4524,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z5452,Z1735,Z1735⟩,⟨Z2454,(R Z6486 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z308 7),Z3675,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R (R Z5096 u20 20) u84 84),Z1105,Z1105⟩,⟨(R Z1866 u104 104),Z5590,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2659,(R Z6840 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),Z3879,(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1341,(R Z5206 u90 90),Z1341,Z1341⟩,⟨(R u57 Z2091 57),Z5742,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),(R Z7020 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4260 u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1582,(R Z5330 u90 90),Z1582,Z1582⟩,⟨(R u107 Z2276 107),(R Z6094 u116 116),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3257,Z7436,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,(R Z7716 u116 116),(R u65 Z70 65)⟩,⟨Z909,Z4585,Z909,Z909⟩,⟨Z1757,Z5486,Z1757,Z1757⟩,⟨Z2490,Z6602,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z328 71),Z3732,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R Z5117 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,Z5612,Z1925,Z1925⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6865,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4135 u20 20) u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1384,Z5228,Z1384,Z1384⟩,⟨Z2149,Z5821,Z2149,Z2149⟩,⟨(R u57 Z3029 57),(R Z7143 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4316,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1603,(R Z5356 u90 90),Z1603,Z1603⟩,⟨Z2325,Z6186,Z2325,Z2325⟩,⟨Z3321,(R Z7496 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3574,(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨Z961,(R (R (R Z5057 u20 20) u84 84) u90 90),Z961,Z961⟩,⟨Z1797,Z5519,Z1797,Z1797⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6727,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3776,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R (R Z5140 u20 20) u84 84),Z1182,Z1182⟩,⟨(R (R Z1974 u104 104) u118 118),Z5652,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u120 Z2856 120),Z6888,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4168 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1469 u30 30),Z5258,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2220 107),Z5962,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3118 u116 116),(R Z7236 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z749 71),Z4380,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,(R Z5392 u90 90),Z1649,Z1649⟩,⟨(R u62 Z2362 62),Z6294,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3372,Z7535,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38606 ok38606)
