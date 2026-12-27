import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s43211 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 1071967774337515594) (lf 90117)) (node (lf 10671579287) (lf 8265060162915189489688) (lf 10671579287) (lf 10671579287)) (node (lf 180325276262408) (lf 1116994974384062518) (lf 180325276262408) (lf 180325276262408)) (node (lf 1630361895557480490) (lf 7010456379322219577356) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 684626317392527492) (lf 963853892201398296) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875298467) (lf 117660227125288) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151123) (lf 1035947767908483144) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 7305703368091958116372) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 16107266160) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 139650460385406) (lf 1450033) (lf 1450033)) (node (lf 1558297154224209946) (lf 8855473106447699329120) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 6272613645666841002010) (lf 3162371) (lf 3162371))) (node (node (lf 18143619751945) (lf 1144031962157006934) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 17046683720) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 8191075019440519381000) (lf 15772475619) (lf 15772475619)) (node (lf 3457321) (lf 1044943976207532068) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1138823) (lf 3441003) (lf 8191291228506517274698) (lf 1138823)) (node (lf 123705863938201) (lf 1409180) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921869) (lf 8855473083357955145782) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833839) (lf 1044926382410612748) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887797105876965343236) (lf 126454307283046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10994736874783047434250) (lf 1117010363385823272) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 22817710100) (lf 8634040108973627719756) (lf 22817710100) (lf 22817710100)) (node (lf 16712130791) (lf 8781541973183208931348) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 1080963973643681803) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 1080983768879988826) (lf 12550856883) (lf 12550856883)) (node (lf 53332690034719) (lf 7305541231908302716936) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227913) (lf 6125057710773940551712) (lf 3227913) (lf 3227913))) (node (node (lf 10805780617) (lf 1080987064931844192) (lf 10805780617) (lf 10805780617)) (node (lf 516145) (lf 128657088397396) (lf 516145) (lf 516145)) (node (lf 127558718603428) (lf 7305676339897124077576) (lf 127558718603428) (lf 127558718603428)) (node (lf 3440961) (lf 1044939578295173158) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 16644276344) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 1144026468021420108) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317913796782) (lf 1044946173620207628) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253963) (lf 1409035) (lf 253963) (lf 253963)) (node (lf 8633913991695749628042) (lf 1080992560946429992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14967038151) (lf 9372026965513663807564) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 7674566193072293806102) (lf 2040055) (lf 2040055))) (node (node (lf 117108257235077) (lf 119855827861576) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 116560447045686) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699612319) (lf 7674512142180183867400) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178773) (lf 855785095008075808) (lf 3178773) (lf 3178773))) (node (node (lf 120407194820755) (lf 1144046255808168048) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 131956025983066) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 1071957875511640072) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293515) (lf 8781541985277836836906) (lf 3293515) (lf 3293515)))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 1523752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 101553901350691461298454544) (lf 1117015865373425760) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191877809) (lf 828750302298767380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140957193) (lf 14362402902) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 16107536496) (lf 4228243499) (lf 4228243499)) (node (lf 16711950549) (lf 9371972927815693402198) (lf 16711950549) (lf 16711950549)) (node (lf 17114783935) (lf 936849887629803542) (lf 17114783935) (lf 17114783935))) (node (node (lf 118207768879251) (lf 1144026463994478603) (lf 118207768879251) (lf 118207768879251)) (node (lf 136901614297241) (lf 15302344804) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321425) (lf 5903651732698609958920) (lf 15101321425) (lf 15101321425)) (node (lf 3277083) (lf 7674593222366639472676) (lf 3277083) (lf 3277083))) (node (node (lf 87971467526284) (lf 112160387203096) (lf 87971467526284) (lf 87971467526284)) (node (lf 56629748359235) (lf 139653412798566) (lf 56629748359235) (lf 56629748359235)) (node (lf 132506789404901) (lf 1044957168468213768) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490133) (lf 1044949474571059248) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 127558248497246) (lf 155659)) (node (lf 14966579351) (lf 8855446045267516456984) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 1144014369366540342) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 8781343810401557757964) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1138699) (lf 1035911486239457304) (lf 1138699) (lf 1138699)) (node (lf 1035927981061849222) (lf 136347495497768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916739) (lf 1144037459110920264) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 855785094202769428) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 17046757502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7583703081) (lf 139649520484424) (lf 7583703081) (lf 7583703081)) (node (lf 122610245066907) (lf 9150666047623862812768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 7674611231267590848538) (lf 3260675) (lf 3260675))) (node (node (lf 10268893333) (lf 1026940568519524363) (lf 10268893333) (lf 10268893333)) (node (lf 105015911309471) (lf 123158993305676) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442787) (lf 7305649318299359805448) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 1044928583178731558) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3285391) (lf 8781650092559614853200) (lf 1204363)) (node (lf 8264866511433774596240) (lf 12215091254) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 182524098199564) (lf 119859250413640) (lf 182524098199564) (lf 182524098199564)) (node (lf 110621361578709332299202606) (lf 8191147079233580695564) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 95117487743109) (lf 136349911933048) (lf 95117487743109) (lf 95117487743109)) (node (lf 129204361732267) (lf 1117012562409111592) (lf 129204361732267) (lf 129204361732267)) (node (lf 1745045) (lf 8855419052257054507084) (lf 1745045) (lf 1745045)) (node (lf 17114783959) (lf 1044949472692011028) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161207443) (lf 112162669420620) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1117015864433901664) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701903) (lf 1044912088490803208) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 7674584212968361459744) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1144037459110920203) (lf 1269787) (lf 1269787)) (node (lf 175926021586976) (lf 119861129461846) (lf 175926021586976) (lf 175926021586976)) (node (lf 65428391780423) (lf 7305703361494888349704) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211591) (lf 7674755353052736733222) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 12013854883) (lf 136351925371000) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 1144030866067931220) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 8781587004781436207116) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590002182) (lf 128654404042763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 1144050653250650152) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430036119) (lf 8634103163766457532500) (lf 14430036119) (lf 14430036119)) (node (lf 2040041) (lf 7674584207470803320854) (lf 2040041) (lf 2040041))) (node (node (lf 954848893111279762) (lf 128651921014856) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135802102669479) (lf 125356540198966) (lf 135802102669479) (lf 135802102669479)) (node (lf 1144037465621479582) (lf 5682272789415183171592) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293461) (lf 999900283084193824) (lf 3293461) (lf 3293461))) (node (node (lf 8043492070650799079562) (lf 981870490875019288) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369674947) (lf 126458870415456) (lf 15369674947) (lf 15369674947)) (node (lf 131407143526567) (lf 1044939576281907208) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440973) (lf 855785096081817648) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1630343) (lf 9060024331) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 14630469672) (lf 1368103) (lf 1368103)) (node (lf 131956429430988) (lf 1144040761672581222) (lf 131956429430988) (lf 131956429430988)) (node (lf 16174948529) (lf 6493992585651732906004) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731785) (lf 14630871130) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 100067101442102) (lf 7449600047) (lf 7449600047)) (node (lf 136354475983060) (lf 8412724223781565628506) (lf 136354475983060) (lf 136354475983060)) (node (lf 140204310388959) (lf 7305766419586253045782) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 118208171532435) (lf 1080980467862077524) (lf 118208171532435) (lf 118208171532435)) (node (lf 136351858475160) (lf 16644522104) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101206689) (lf 7674539163777948139528) (lf 15101206689) (lf 15101206689)) (node (lf 3244321) (lf 7674638258362913259556) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 123155503644696) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 136355548954736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465828) (lf 6124985642184786214924) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359067) (lf 936853188446388286) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 1044943977952362558) (lf 548883)) (node (lf 6509830175) (lf 11544002600) (lf 6509830175) (lf 6509830175)) (node (lf 129207314784459) (lf 9371900852629469298742) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207784521898) (lf 7674566187574735667212) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 614411) (lf 10469310471) (lf 614411) (lf 614411)) (node (lf 22542605918217) (lf 1117004865827602472) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 1080992560946430024) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 999900282278887444) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 100064618414134) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833297) (lf 1144026467081896012) (lf 132503030833297) (lf 132503030833297)) (node (lf 122060489244826) (lf 9372063008604333998182) (lf 122060489244826) (lf 122060489244826)) (node (lf 3350935) (lf 891813891624452122) (lf 3350935) (lf 3350935))) (node (node (lf 10268893321) (lf 1117012563415990362) (lf 10268893321) (lf 10268893321)) (node (lf 140200551833775) (lf 131955086458956) (lf 140200551833775) (lf 140200551833775)) (node (lf 195719848542244) (lf 7010510420318724866056) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244337) (lf 1044931881713664038) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 1008894837687255184) (lf 14228357204) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13758980237) (lf 139650460008520) (lf 13758980237) (lf 13758980237)) (node (lf 132507192090799) (lf 936849886958714892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552868493) (lf 116557292929064) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082649251) (lf 1053965465221333032) (lf 102816082649251) (lf 102816082649251)) (node (lf 65427317907479) (lf 8855446073854818779212) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577650871) (lf 6125012669280108625942) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 128655343566859) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1053968768185483366) (lf 30239992635415) (lf 30239992635415)) (node (lf 105785658228184424395685918) (lf 5903624711100845686792) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293453) (lf 7674593220167616217120) (lf 3293453) (lf 3293453))) (node (node (lf 10404368998033136959498) (lf 1117018060974129252) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 6644359235) (lf 128657222615126) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 1044931879700398088) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342663) (lf 1044957170481479718) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155205) (lf 3539321) (lf 1155205) (lf 1155205)) (node (lf 8338730055520019054755) (lf 1144039660147687524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843418185) (lf 1117010367815286870) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792661942320) (lf 7674521155976508391444) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433745) (lf 12214951990) (lf 1433745) (lf 1433745)) (node (lf 95119165653132) (lf 13691617356) (lf 95119165653132) (lf 95119165653132)) (node (lf 118211661586583) (lf 8486484176279750525014) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 1044926383081701398) (lf 2089087) (lf 2089087))) (node (node (lf 30238247673875) (lf 139646433034251) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642742935) (lf 136351656640566) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332689952801) (lf 6493929528659879837704) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 8191246169420499304480) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 83567715876888) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674885) (lf 139653010145376) (lf 15369674885) (lf 15369674885)) (node (lf 131407143297191) (lf 1044943974328483848) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 999900284157935664) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40133852274697) (lf 131950455947275) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239724199971) (lf 15704342568) (lf 30239724199971) (lf 30239724199971)) (node (lf 131956429430928) (lf 1117004865827602504) (lf 131956429430928) (lf 131956429430928)) (node (lf 974899) (lf 6494001592850987663380) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 15301640203) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 112162669690956) (lf 16040468655) (lf 16040468655)) (node (lf 136354475983000) (lf 9371972930014716657754) (lf 136354475983000) (lf 136354475983000)) (node (lf 1148553160883421374) (lf 8191246163922941165590) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7895918115861830975622) (lf 1008923973335646294) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276699) (lf 14362001480) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 6051252706886319079432) (lf 6913040483) (lf 6913040483)) (node (lf 3195173) (lf 936849888569327652) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 131951596797976) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 918836590779400246) (lf 127008023044291) (lf 127008023044291)) (node (lf 136355549880550) (lf 7453151215494289850380) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490139) (lf 909835988728627270) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1044949476047454278) (lf 1138821)) (node (lf 88521357631641) (lf 123155772080168) (lf 88521357631641) (lf 88521357631641)) (node (lf 1053962173263995018) (lf 9371927874227233570870) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69826572574823) (lf 7674584201973245181964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1663115) (lf 1278091) (lf 1663115) (lf 1663115)) (node (lf 1333091880732508168) (lf 1144030862041055272) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1744981) (lf 1144050653250650184) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7453376399873705295892) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 1008906381149601846) (lf 5570224147) (lf 5570224147)) (node (lf 131953275027600) (lf 1026938374328189014) (lf 131953275027600) (lf 131953275027600)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 7674701303260138422298) (lf 3547567) (lf 3547567))) (node (node (lf 10805780629) (lf 1026943867054456843) (lf 10805780629) (lf 10805780629)) (node (lf 1144019321196298398) (lf 119860995244116) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15638241507) (lf 8191102041038283653128) (lf 15638241507) (lf 15638241507)) (node (lf 3424567) (lf 936849888703545382) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 15302099044) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 1008918479200059468) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 7674737324360576057356) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112711552966797) (lf 131950455947304) (lf 112711552966797) (lf 112711552966797)) (node (lf 6862972516324592599178) (lf 1035953265466703912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12618104419007622332438) (lf 8855473095452583051340) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25233924214) (lf 8191048005539336503318) (lf 25233924214) (lf 25233924214))) (node (node (lf 117108257235091) (lf 112155286896651) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 1144046258291196016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195679) (lf 828743704423596040) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 828759099197227040) (lf 3244303) (lf 3244303))) (node (node (lf 102814874558611) (lf 1144040758250029158) (lf 102814874558611) (lf 102814874558611)) (node (lf 1859779) (lf 123159932829786) (lf 1859779) (lf 1859779)) (node (lf 128108608643239) (lf 909828288926007304) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490121) (lf 1071957877793341482) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 123156845821992) (lf 125905692565667) (lf 125905692565667)) (node (lf 62127843385361) (lf 1117012566838542426) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 7305604288900155785236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1433735) (lf 1138760) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 15033794656) (lf 3288719399) (lf 3288719399)) (node (lf 14430150809) (lf 9150593984532266614870) (lf 14430150809) (lf 14430150809)) (node (lf 1720444884563509310) (lf 1044931880639922198) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84023517438318590189256710) (lf 1008918473160097803) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 14228602964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556703776) (lf 7674521149379438624776) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522841) (lf 1044949473497317408) (lf 3522841) (lf 3522841))) (node (node (lf 720662262378037388) (lf 1026915283241828376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125358554235012) (lf 139653278580836) (lf 125358554235012) (lf 125358554235012)) (node (lf 8781695141208057757862) (lf 1044946173351772168) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375445) (lf 8191246178216592326704) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760533807327459983364) (lf 102264783036440) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 102266795638824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5704933443) (lf 1008923970718318664) (lf 5704933443) (lf 5704933443)) (node (lf 1666396739890462770) (lf 1044926382947483668) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 15704580202) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 123157785968736) (lf 12819226791) (lf 12819226791)) (node (lf 52232909905947) (lf 9150666044325327929434) (lf 52232909905947) (lf 52232909905947)) (node (lf 2040049) (lf 1044949472826228758) (lf 2040049) (lf 2040049))) (node (node (lf 1253401) (lf 1053959967663112203) (lf 1253401) (lf 1253401)) (node (lf 104466155454618) (lf 15435874376) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 7010483398720960593928) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 7305766427282834440228) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 1144016570135068696) (lf 10805829787) (lf 10805829787)) (node (lf 1035945575395639430) (lf 1008908583326974006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076604459) (lf 828744804203675660) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 1071965575314260038) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 999913478834339920) (lf 155653)) (node (lf 12819095707) (lf 8855355973274968883224) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1035927976699035702) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 7305604284502109274124) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 79174032212100) (lf 981868290710913048) (lf 79174032212100) (lf 79174032212100)) (node (lf 127005875364007) (lf 119859250413608) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107586579) (lf 1080983764853276744) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 7453277320681902964756) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 16644104312) (lf 11879587985) (lf 11879587985)) (node (lf 3288719401) (lf 116559775957064) (lf 3288719401) (lf 3288719401)) (node (lf 1558295504352788506) (lf 9371981940512506298464) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))) (node (node (lf 1261025489527668744) (lf 1144031961552699403) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8523341879) (lf 116561923440716) (lf 8523341879) (lf 8523341879)) (node (lf 15504007363) (lf 1044923083607244808) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 8191291207615796346916) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3457387) (lf 1044949476315889738) (lf 1204359)) (node (lf 123705863938193) (lf 12483657884) (lf 123705863938193) (lf 123705863938193)) (node (lf 182524299550794) (lf 9371981917422762115126) (lf 182524299550794) (lf 182524299550794)) (node (lf 69826438291503) (lf 828755799320117260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1207006482650996746) (lf 128653330300939) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 10994736874783047434250) (lf 1144031961552699432) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1745107) (lf 8855401037858544992332) (lf 1745107) (lf 1745107)) (node (lf 16712130775) (lf 7674755343157132083220) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 1144014369970962486) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1026943871886327904) (lf 12282388643) (lf 12282388643)) (node (lf 53332690001999) (lf 7453115184498247565320) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260681) (lf 6493992592248802672672) (lf 3260681) (lf 3260681))) (node (node (lf 12416458905) (lf 1080987063388209163) (lf 12416458905) (lf 12416458905)) (node (lf 516129) (lf 131955623329876) (lf 516129) (lf 516129)) (node (lf 1892455) (lf 8191120055436793167880) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 7674737338654227218470) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 17046929534) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 963886880972783700) (lf 7449731147) (lf 7449731147)) (node (lf 1144046262788374702) (lf 8781559983183671934988) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 385035) (lf 11543830600) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 1117021358502264872) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577716439) (lf 9372062994310682837068) (lf 16577716439) (lf 16577716439)) (node (lf 16712130745) (lf 1044923084546768918) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670533) (lf 123154362794056) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 117659958689846) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202699579551) (lf 8191020976244990836744) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195157) (lf 891813892027105312) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 1144046255204073483) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235375299) (lf 136354072559706) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288167) (lf 7305766411889671651336) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342667) (lf 8191264189316566958122) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 125355399856260) (lf 589864) (lf 125355399856260) (lf 125355399856260)) (node (lf 132506252353741) (lf 1144037463137697888) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 7305631310497920057364) (lf 16175145169) (lf 16175145169))) (node (node (lf 2214731789) (lf 14362001419) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 16644407416) (lf 7449468971) (lf 7449468971)) (node (lf 15101239449) (lf 9371981935014948159574) (lf 15101239449) (lf 15101239449)) (node (lf 17114718431) (lf 999900282413105174) (lf 17114718431) (lf 17114718431))) (node (node (lf 100615985504407) (lf 1008922873824018516) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416630936) (lf 15436562534) (lf 12416630936) (lf 12416630936)) (node (lf 123710025113761) (lf 6125012661583527231496) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 1044926384021225508) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 116558433779736) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 131957099724906) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835916005) (lf 8781650052977196253192) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359063) (lf 1044957171152568368) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 1071978769453793374) (lf 286731)) (node (lf 14966841503) (lf 8486529178191163850776) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385788735498) (lf 8265060179407863906358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139978) (lf 6125039685380314759180) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 106507) (lf 1080947482513244184) (lf 106507) (lf 106507)) (node (lf 1035927981531652230) (lf 139646433034280) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916691) (lf 1053968763756265544) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 891813891221798932) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 17046683659) (lf 1204243) (lf 1204243)) (node (lf 62125695639569) (lf 1008918478260535372) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610245001371) (lf 9372063005305799114848) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 8191120065332397817882) (lf 3293443) (lf 3293443))) (node (node (lf 88520954929289) (lf 1053962166686400523) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866551) (lf 125358016593996) (lf 140200551866551) (lf 140200551866551)) (node (lf 8634112179769926238370) (lf 1044925282630533128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326251) (lf 828759099599880230) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3309935) (lf 1071984268622544976) (lf 1335435)) (node (lf 1008894837821505688) (lf 1523868) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 182524299550732) (lf 123157785346120) (lf 182524299550732) (lf 182524299550732)) (node (lf 110621361574202983892762670) (lf 1044931879968833548) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112709673787525) (lf 327691) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 1144034160575987752) (lf 102815948431523) (lf 102815948431523)) (node (lf 1761367) (lf 9150566957436944203852) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 8781587009179482718228) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013756563) (lf 119859250413579) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 1144037462198173792) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 69825364451415) (lf 8781280757807751200776) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149))) (node (node (lf 1270031589404983306) (lf 1035953267681312868) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7453277314084833198088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 1044946175365038118) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 15235080355) (lf 1053954473460580428) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 981902378993926230) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 1044957168736649228) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 131952939163760) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 12215222326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16577650839) (lf 9371972926716181774420) (lf 16577650839) (lf 16577650839)) (node (lf 16712016057) (lf 828753600967917590) (lf 16712016057) (lf 16712016057))) (node (node (lf 954846693886673028) (lf 128649974579211) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 126456051843126) (lf 105015642841255) (lf 105015642841255)) (node (lf 1144037465621446814) (lf 5903633718300100444168) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162391) (lf 127555698163744) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539944263818) (lf 1116978479696379928) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15369674957) (lf 128657893703776) (lf 15369674957) (lf 15369674957)) (node (lf 127008828350631) (lf 7453376393276635529224) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457357) (lf 891813893100847152) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 112159246352395) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 15033172008) (lf 30239321546787) (lf 30239321546787)) (node (lf 123159329734800) (lf 1117021362931564650) (lf 123159329734800) (lf 123159329734800)) (node (lf 1085498367650955440) (lf 828752501322055700) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288473609) (lf 15033491552) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1008906383632629814) (lf 11879702699) (lf 11879702699)) (node (lf 123159665344664) (lf 8486511200076538052698) (lf 123159665344664) (lf 123159665344664)) (node (lf 140204310388927) (lf 7674701301061115166742) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118209782145171) (lf 1080980466318344203) (lf 118209782145171) (lf 118209782145171)) (node (lf 136351858475160) (lf 17047175294) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843361) (lf 8191047997842755108872) (lf 1843361) (lf 1843361)) (node (lf 3277089) (lf 1044931881579446308) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 125354526933016) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 139654083887216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465828) (lf 6493920523659648335884) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391835) (lf 999903583229689918) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 8191291221909447508030) (lf 548899)) (node (lf 6509830169) (lf 1277992) (lf 6509830169) (lf 6509830169)) (node (lf 129207314768067) (lf 8855401025763917086774) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 8191075021639542636556) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 10470088744) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 1035944469373550632) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569923) (lf 1144042956669141064) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 127555698065428) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570207763) (lf 918834384642424843) (lf 5570207763) (lf 5570207763)) (node (lf 97318457409680) (lf 981901278542774356) (lf 97318457409680) (lf 97318457409680)) (node (lf 122060489179290) (lf 9372063010803357253738) (lf 122060489179290) (lf 122060489179290)) (node (lf 3449251) (lf 936849887898239002) (lf 3449251) (lf 3449251))) (node (node (lf 12416393367) (lf 1144034161180262490) (lf 12416393367) (lf 12416393367)) (node (lf 140200551833759) (lf 136353133035596) (lf 140200551833759) (lf 140200551833759)) (node (lf 195719848542244) (lf 7305658325498614562824) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309873) (lf 855785095410728998) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 14362574934) (lf 1335331) (lf 1335331)) (node (lf 14027432077) (lf 954875283671515212) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735783) (lf 127555697999884) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95118293049477) (lf 117656804573224) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361715875) (lf 1080987063388209192) (lf 129204361715875) (lf 129204361715875)) (node (lf 65426780905495) (lf 9150593979034708475980) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957162926262) (lf 828747003898052630) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1243006692703223812) (lf 128655343837290) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638307581975) (lf 1117019162968784998) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658223678075989245982) (lf 6051198663690790535176) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326221) (lf 1044926383752790048) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 1144039658134208523) (lf 87421711769747) (lf 87421711769747)) (node (lf 1630403) (lf 131955757547606) (lf 1630403) (lf 1630403)) (node (lf 13208400238163494748198) (lf 8781442887394336833544) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408201) (lf 7453277332776530870314) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 1409064) (lf 1351717) (lf 1351717)) (node (lf 62128917192781) (lf 1144031965579558998) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792661942320) (lf 8191029990041315360788) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302667) (lf 1523847) (lf 1302667) (lf 1302667)) (node (lf 96768634421388) (lf 14228488276) (lf 96768634421388) (lf 96768634421388)) (node (lf 9076798001593970114710) (lf 9150566962934502342742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826438225983) (lf 828759098526138390) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 30238650343447) (lf 963882479503720524) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 139650191573046) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556818512) (lf 828744803935240200) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293463) (lf 1044943975939096608) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 1008889885857480728) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358554316994) (lf 128658162139236) (lf 125358554316994) (lf 125358554316994)) (node (lf 135805189808295) (lf 8781541966586139164680) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244369) (lf 127555698294832) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40134926016521) (lf 85772108619800) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628540137507) (lf 16107044904) (lf 56628540137507) (lf 56628540137507)) (node (lf 1728595) (lf 1035944469373550664) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 828753600833699860) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 116560716202068) (lf 11745452199) (lf 11745452199)) (node (lf 136354475966616) (lf 9371981937213971415130) (lf 136354475966616) (lf 136354475966616)) (node (lf 2089209) (lf 1044943975268007958) (lf 2089209) (lf 2089209))) (node (node (lf 7896026202252887867526) (lf 1008923970718318603) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911211163) (lf 14630469704) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181475939) (lf 6125039683181291503624) (lf 7181475939) (lf 7181475939)) (node (lf 3227941) (lf 999900283352629284) (lf 3227941) (lf 3227941))) (node (node (lf 4228112407) (lf 136349643374616) (lf 4228112407) (lf 4228112407)) (node (lf 117661100425350) (lf 954865387798429750) (lf 117661100425350) (lf 117661100425350)) (node (lf 136355549880548) (lf 7674512144379207122956) (lf 136355549880548) (lf 136355549880548)) (node (lf 3162463) (lf 936857586492899398) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 8781587036667273412678) (lf 1204357)) (node (lf 123705863954589) (lf 126454307012648) (lf 123705863954589) (lf 123705863954589)) (node (lf 8634058123378647646346) (lf 8855446061760190873654) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856897071) (lf 828753600296828940) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155085) (lf 116558702633044) (lf 1155085) (lf 1155085)) (node (lf 1333091880732491784) (lf 1026938369496236072) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 22817710162) (lf 8412670172889455689804) (lf 22817710162) (lf 22817710162)) (node (lf 7986798647) (lf 7674737328758622568468) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 1008906378532012043) (lf 3422773267) (lf 3422773267)) (node (lf 131953275011216) (lf 1117010366875762774) (lf 131953275011216) (lf 131953275011216)) (node (lf 53332690034775) (lf 6124949611188743929864) (lf 53332690034775) (lf 53332690034775)) (node (lf 3383707) (lf 8191210137324945391642) (lf 3383707) (lf 3383707))) (node (node (lf 101715094446217) (lf 1035951068658057312) (lf 101715094446217) (lf 101715094446217)) (node (lf 1144019321196232862) (lf 123159530176596) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108474425509) (lf 1044926382142177288) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522871) (lf 999900283486847014) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (node (lf 3422871587) (lf 15436316774) (lf 3422871587) (lf 3422871587)) (node (lf 6376005711) (lf 1035940076964331596) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485231) (lf 8191246158425383026700) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7526974222789667537028) (lf 136348502523944) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 1053968763756265512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14967038163) (lf 9371981929517390020684) (lf 14967038163) (lf 14967038163)) (node (lf 25233924214) (lf 6125039690877872898070) (lf 25233924214) (lf 25233924214))) (node (node (lf 117108525670547) (lf 116557292929096) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 12483739702) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025162911) (lf 7010429355525432049672) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260687) (lf 7305703374689027883040) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 1080992560946429963) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 125358956118106) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 936849886690279432) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162443) (lf 7453340383171314171946) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 136350985551912) (lf 125905692565637) (lf 125905692565637)) (node (lf 101553310987325458780586000) (lf 1144034164602814554) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074417) (lf 6051252713483388846100) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433759) (lf 13690830859) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 15302230116) (lf 4228259887) (lf 4228259887)) (node (lf 16711950551) (lf 9371954913417183887446) (lf 16711950551) (lf 16711950551)) (node (lf 1720444884026638398) (lf 855785094336987158) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 84023517546408279848181766) (lf 1053954470104891403) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 14362820694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321425) (lf 8191029983444245594120) (lf 15101321425) (lf 15101321425)) (node (lf 3162395) (lf 1044957170078826528) (lf 3162395) (lf 3162395))) (node (node (lf 87971467575444) (lf 100065759117336) (lf 87971467575444) (lf 87971467575444)) (node (lf 125358554316932) (lf 128658296356966) (lf 125358554316932) (lf 125358554316932)) (node (lf 9076843046387410583718) (lf 8781559980984648679432) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391829) (lf 1044943977012838448) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605864921497911300) (lf 83571943997464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952419553286) (lf 981884780365135912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5704933395) (lf 1035945568885194824) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 8781397857995132813332) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 15704342539) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 126456320852070) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 9372063002007264231514) (lf 52232909840411) (lf 52232909840411)) (node (lf 2040033) (lf 1044957169407737878) (lf 2040033) (lf 2040033))) (node (node (lf 18143619768341) (lf 1080981567373705302) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155389082) (lf 15704342600) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772459235) (lf 7305631303900850290696) (lf 15772459235) (lf 15772459235)) (node (lf 3227943) (lf 7453376408669798318116) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 918817891968155672) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 1026922981836488758) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098570) (lf 7453160222693544607756) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3318163) (lf 936859785516154954) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 127557308973136) (lf 286725)) (node (lf 14966579355) (lf 9150503878454858579992) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 1053942375476953142) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 7453178237092054122508) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 83572078723204) (lf 1008889888475185176) (lf 83572078723204) (lf 83572078723204)) (node (lf 819750800901554310) (lf 123157785346088) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430150867) (lf 1144034160575987784) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 7674638249566820237332) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 16643981323) (lf 14027071633) (lf 14027071633)) (node (lf 62125695688745) (lf 119858310889544) (lf 62125695688745) (lf 62125695688745)) (node (lf 12765570287405265141786) (lf 9150639026026098540640) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 828753601236353050) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929301) (lf 1008926172358901850) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732696719070564040734) (lf 117661435084876) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504007331) (lf 8781370829800298774536) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 1044949473765752868) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3506539) (lf 1044957172897398858) (lf 1335431)) (node (lf 123705863905425) (lf 11544002632) (lf 123705863905425) (lf 123705863905425)) (node (lf 1495239061920104460) (lf 9372062982216054931510) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110620845065368920025317422) (lf 7453250294686092181516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1207006482449645572) (lf 131951865421936) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 96218878664867) (lf 1008926169741606952) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916693) (lf 9371909871923351961676) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 1044946174157078548) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 12483354696) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1035951071141085280) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 7674476113383164837896) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 828752502127362080) (lf 3293449) (lf 3293449))) (node (node (lf 12416393353) (lf 1117015861950873696) (lf 12416393353) (lf 12416393353)) (node (lf 4228259873) (lf 136353669906516) (lf 4228259873) (lf 4228259873)) (node (lf 61029808365639) (lf 1044928581165465608) (lf 61029808365639) (lf 61029808365639)) (node (lf 3547567) (lf 8191246172719034187814) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 1116992773615976502) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 981901279482298452) (lf 6375989319) (lf 6375989319)) (node (lf 1144046262788341934) (lf 8191291194421656813580) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 385055) (lf 123156846141536) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 1144042956669141032) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038103) (lf 8412679184486756958292) (lf 14967038103) (lf 14967038103)) (node (lf 16712130793) (lf 828752501456273430) (lf 16712130793) (lf 16712130793))) (node (node (lf 702645114753925252) (lf 123151745351691) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015777091751) (lf 119858981978166) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144037465621479638) (lf 1044916486537379848) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227925) (lf 909828290536620064) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 85772107841560) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295867587) (lf 139652607492186) (lf 14295867587) (lf 14295867587)) (node (lf 128108608413863) (lf 7674701293364533772296) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375437) (lf 1044946175633473578) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 83571943604235) (lf 1237127) (lf 1237127)) (node (lf 1026915284114751620) (lf 13690830888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085556881) (lf 1144039662160953444) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175145137) (lf 1044923084412551188) (lf 16175145137) (lf 16175145137))) (node (node (lf 3288473613) (lf 14630838362) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 17047060606) (lf 4228243495) (lf 4228243495)) (node (lf 16711852185) (lf 8855491115348650704982) (lf 16711852185) (lf 16711852185)) (node (lf 17114718399) (lf 127555698081814) (lf 17114718399) (lf 17114718399))) (node (node (lf 118208171548823) (lf 1026937269984591883) (lf 118208171548823) (lf 118208171548823)) (node (lf 16644513974) (lf 15704997994) (lf 16644513974) (lf 16644513974)) (node (lf 15101321377) (lf 828747002958528520) (lf 15101321377) (lf 15101321377)) (node (lf 3178785) (lf 828759099465662500) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 117657945423896) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 136355146301546) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803303) (lf 1071984263790706696) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424599) (lf 891817192172601406) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 130857454469230) (lf 548875)) (node (lf 8191210140627843104918) (lf 9150638986443679940632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120410282221763) (lf 8855355989767643299894) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139946) (lf 6493974566855176880140) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 221195) (lf 1116976279532273688) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 1008918473160097832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698602707) (lf 1080990361923141704) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 909828289731313684) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 17046790270) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 1080976072298594380) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120410684874907) (lf 9371981942711529554020) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 1044928582373425178) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349911) (lf 1080983766396960858) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200551866543) (lf 126457528238156) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 6494001586253917896712) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 7305703377987562766374) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3342703) (lf 1071984269562069086) (lf 1597579)) (node (lf 1008894837821505680) (lf 1278024) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027432139) (lf 131953878499400) (lf 14027432139) (lf 14027432139)) (node (lf 132507192090855) (lf 855785093665898508) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 95118293082253) (lf 9060286504) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 1026943867054456872) (lf 129204227498147) (lf 129204227498147)) (node (lf 47834326425623) (lf 8486511192379956658252) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 1044957169273520148) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 119859250815066) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1080989266438127716) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 5534689829625983565832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 10404368998033136959498) (lf 1053967664244621323) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033746499) (lf 125358687682646) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 7674638242969750470664) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260743) (lf 8191291208715307974694) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 1080976071224852556) (lf 12013887651) (lf 12013887651)) (node (lf 53331750412361) (lf 1008923976758198358) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317723713616) (lf 828744804740546580) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187975) (lf 12214919222) (lf 1187975) (lf 1187975)) (node (lf 96768634470564) (lf 1523884) (lf 96768634470564) (lf 96768634470564)) (node (lf 122609976631495) (lf 9372062998708729348180) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039993) (lf 7305658333195195957270) (lf 2039993) (lf 2039993))) (node (node (lf 954848892909928580) (lf 136348502523976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 128655075131446) (lf 105015642841239) (lf 105015642841239)) (node (lf 1144036915530088606) (lf 6051207670890045292552) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3211543) (lf 1071957877122252832) (lf 3211543) (lf 3211543))) (node (node (lf 8043618171440365453450) (lf 10200875032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295867525) (lf 131956428636256) (lf 14295867525) (lf 14295867525)) (node (lf 135805726941383) (lf 7674737322161552801800) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 909828291610361904) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852209157) (lf 117656804573195) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239724216359) (lf 15301640232) (lf 30239724216359) (lf 30239724216359)) (node (lf 131955422757008) (lf 1144050657277231224) (lf 131955422757008) (lf 131955422757008)) (node (lf 974947) (lf 7305649324896429572116) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 15033524320) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 1053942379906416694) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867253227672) (lf 9150593986731289870426) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140204310257855) (lf 8191210135125922136086) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 118209782210711) (lf 1117009264881107028) (lf 118209782210711) (lf 118209782210711)) (node (lf 16644513944) (lf 13690830920) (lf 16644513944) (lf 16644513944)) (node (lf 15101206689) (lf 1044919785072312328) (lf 15101206689) (lf 15101206689)) (node (lf 3326241) (lf 855785095276511268) (lf 3326241) (lf 3326241))) (node (node (lf 2080595991) (lf 126454038577176) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 139654620758136) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957033582820) (lf 828743704692031500) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440987) (lf 127556101013566) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 1044946177512521798) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 112160655638568) (lf 6509830161) (lf 6509830161)) (node (lf 981896882577490058) (lf 9150548930943806783542) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856929895) (lf 6493992581253686394892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269899) (lf 1278087) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 1053958868151468072) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698569875) (lf 1117024657037197384) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 1071957876316946452) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 954863185621057590) (lf 1812127763) (lf 1812127763)) (node (lf 131953275027628) (lf 1144030865128407124) (lf 131953275027628) (lf 131953275027628)) (node (lf 120410617757850) (lf 5460866824533992112136) (lf 120410617757850) (lf 120410617757850)) (node (lf 3482023) (lf 999900282681540634) (lf 3482023) (lf 3482023))) (node (node (lf 88520954912905) (lf 1144034160575987723) (lf 88520954912905) (lf 88520954912905)) (node (lf 860289795624386718) (lf 139651667968076) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 195719848542244) (lf 7453232278088559411208) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309875) (lf 891813892429758502) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 14631010394) (lf 2617548835) (lf 2617548835)) (node (lf 114362968260748) (lf 963882482926272588) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192058031) (lf 7453340366678639755276) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093893) (lf 123154362794024) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167055019) (lf 1117015860944044072) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104422856248672326) (lf 9371954907919625748556) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039929) (lf 7010456384819777716246) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 131953878499339) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65424633159703) (lf 1144040760733057126) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195735) (lf 6124985639985762959368) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 828755800662294560) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 1080990363466727526) (lf 102815008792731) (lf 102815008792731)) (node (lf 1663171) (lf 136353804124246) (lf 1663171) (lf 1663171)) (node (lf 131407277777123) (lf 855785093397463048) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424585) (lf 1044931881982099498) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 1315073083908046852) (lf 11543314472) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 62128917192777) (lf 1008926175781453914) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723467824) (lf 1044917586854330388) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433739) (lf 1523723) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 14362706006) (lf 1433647) (lf 1433647)) (node (lf 15101255893) (lf 8412724221582542372950) (lf 15101255893) (lf 15101255893)) (node (lf 1720444884563640414) (lf 7305703369191469744150) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832447000599) (lf 981896874993221643) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 1523784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818464) (lf 7305586267904576503816) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326231) (lf 7674755349754201849888) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 1143997876691861528) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561924341892) (lf 131956697071716) (lf 116561924341892) (lf 116561924341892)) (node (lf 9076870068535266394310) (lf 7674755336560062316552) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260753) (lf 1071957878195994672) (lf 3260753) (lf 3260753)))) (node (node (node (lf 40134926082057) (lf 83571943735320) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 16643981352) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839167571) (lf 1144030862041055304) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 7305658332095684329492) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 117660227829846) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 8855491117547673960538) (lf 1794139) (lf 1794139)) (node (lf 2089201) (lf 7674755344256643710998) (lf 2089201) (lf 2089201))) (node (node (lf 7896026205551489900678) (lf 1026938369496236043) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 102816351084699) (lf 15033172040) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778806339) (lf 6493974564656153624584) (lf 6778806339) (lf 6778806339)) (node (lf 3309861) (lf 127555698196516) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 139648178307096) (lf 6375596055) (lf 6375596055)) (node (lf 126457193447558) (lf 963872587053187126) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925227) (lf 1044916486805815308) (lf 1925227) (lf 1925227)) (node (lf 3211615) (lf 999907981276201030) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1044957172628963398) (lf 1335429)) (node (lf 123705863954585) (lf 136349911810088) (lf 123705863954585) (lf 123705863954585)) (node (lf 1053962173196812426) (lf 9371954895824997842998) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826572574767) (lf 7453232280287582666764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1206973497100812292) (lf 117658214260822) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1400875) (lf 1035945568885194792) (lf 1400875) (lf 1400875)) (node (lf 186922681647124) (lf 8265105227498765598796) (lf 186922681647124) (lf 186922681647124)) (node (lf 7986667575) (lf 8191246162823429537812) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1035927978913873974) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1144031964640034902) (lf 1466419) (lf 1466419)) (node (lf 53332690034767) (lf 6493884492663606050824) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 7674737332057157451802) (lf 3178761) (lf 3178761))) (node (node (lf 10268876937) (lf 1053965467167572064) (lf 10268876937) (lf 10268876937)) (node (lf 1144019320927797406) (lf 125358553464916) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789605) (lf 8781397851398063046664) (lf 15369789605) (lf 15369789605)) (node (lf 3244351) (lf 127555698212902) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 6644097059) (lf 15704752234) (lf 6644097059) (lf 6644097059)) (node (lf 7449747535) (lf 1080976073238118476) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 1044943974596919308) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046280383705464964) (lf 1409031) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 1080990361923141672) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14430134471) (lf 9371999943915899535436) (lf 14430134471) (lf 14430134471)) (node (lf 3080313) (lf 828750302432985110) (lf 3080313) (lf 3080313))) (node (node (lf 86321931657349) (lf 117653516124167) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503480342) (lf 12214403126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202699612375) (lf 7305577260705321746440) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293455) (lf 7674638256163890004000) (lf 3293455) (lf 3293455))) (node (node (lf 120409073885339) (lf 1144042956669141003) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 126458467762266) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 999900281473581064) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195211) (lf 7674737340853250474026) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 94569074278532) (lf 139649520484392) (lf 94569074278532) (lf 94569074278532)) (node (lf 101553901283135817486237712) (lf 1035951072080609376) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194321) (lf 6125039689778361270292) (lf 16175194321) (lf 16175194321))) (node (node (lf 783713206245867654) (lf 14228185172) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 7449485359) (lf 15436447846) (lf 7449485359) (lf 7449485359)) (node (lf 15101255833) (lf 8486529212276024311894) (lf 15101255833) (lf 15101255833)) (node (lf 17114783983) (lf 891813891356016662) (lf 17114783983) (lf 17114783983))) (node (node (lf 84023517546408279781031942) (lf 1080976069815566412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 14631256154) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 1044917586049024008) (lf 1843423) (lf 1843423)) (node (lf 3195163) (lf 828753601907441700) (lf 3195163) (lf 3195163))) (node (node (lf 87971467575436) (lf 12483493912) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630279) (lf 131956831289446) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8191291192222633558024) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424597) (lf 7674755358550294872112) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605869320014209030) (lf 918817895927611416) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811120685952352403462) (lf 1035927976698888232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 1144031961552699464) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 828755799856988180) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 15704612970) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 128655344107626) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 8486529217773582450784) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1974497) (lf 1071984264730230806) (lf 1974497) (lf 1974497))) (node (node (lf 13745439023113) (lf 1080981565829988363) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816283967642) (lf 16107044936) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789635) (lf 7453205256490795139080) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 7674737337554715590692) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 1008889885857742872) (lf 12819112095) (lf 12819112095)) (node (lf 180325276262470) (lf 1035930181091246134) (lf 180325276262470) (lf 180325276262470)) (node (lf 1630363545429098538) (lf 7674521151578461880332) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342687) (lf 999910180299456586) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 1071971072872398928) (lf 548869)) (node (lf 12819095703) (lf 9150566928849641881624) (lf 12819095703) (lf 12819095703)) (node (lf 99739700883462732043010058) (lf 1080963973643829302) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 8191048000041778364428) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 83572548509830) (lf 1026904286984699928) (lf 83572548509830) (lf 83572548509830)) (node (lf 1035923583015338118) (lf 139650460008488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698586323) (lf 1117015860944044104) (lf 14698586323) (lf 14698586323)) (node (lf 135255098540210) (lf 1044931880505704468) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027202705) (lf 16644137080) (lf 14027202705) (lf 14027202705)) (node (lf 7583703087) (lf 123156845822024) (lf 7583703087) (lf 7583703087)) (node (lf 122610245066955) (lf 9371999954911015813216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 828755800259641370) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 1008926169741606923) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309487) (lf 119860458373196) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442819) (lf 828752500516749320) (lf 15772442819) (lf 15772442819)) (node (lf 3244331) (lf 828755801064947750) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3211631) (lf 1044957173300052048) (lf 1597575)) (node (lf 725166411895472272) (lf 116559776546900) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1495239061920104460) (lf 112162668904520) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361578709332567638062) (lf 828759097855049740) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86321394720901) (lf 131951865233419) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816082665643) (lf 1035947767908483112) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916693) (lf 8265123241897275113548) (lf 14295916693) (lf 14295916693)) (node (lf 17114783975) (lf 8191291198819703324692) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 112162668904459) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1080987067414872160) (lf 12550824099) (lf 12550824099)) (node (lf 53332690001951) (lf 8190984947447971807240) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326217) (lf 7305649331493499338784) (lf 3326217) (lf 3326217))) (node (node (lf 6789122479188201341064) (lf 1144037459715145824) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 401441) (lf 139652204838996) (lf 401441) (lf 401441)) (node (lf 56631493189671) (lf 828759097586614280) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 1044943976341749798) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 125356809093220) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 1117009268303659092) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983726) (lf 1044949472155140108) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 647215) (lf 126455381024870) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 1144046255204073512) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577650887) (lf 9150548947436481200212) (lf 16577650887) (lf 16577650887)) (node (lf 16712130745) (lf 7305649325995941199894) (lf 16712130745) (lf 16712130745))) (node (node (lf 7822122132367603810436) (lf 126452897726536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505339063) (lf 123157516910646) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926708973726) (lf 8781316786604770230280) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277077) (lf 936849888300892192) (lf 3277077) (lf 3277077))) (node (node (lf 6862900449933387776138) (lf 10470227992) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15369609411) (lf 125359358771296) (lf 15369609411) (lf 15369609411)) (node (lf 131407143526599) (lf 8191210127429340741640) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391821) (lf 1044957170749915178) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1368199) (lf 10470088715) (lf 1368199) (lf 1368199)) (node (lf 125355869642884) (lf 14362001448) (lf 125355869642884) (lf 125355869642884)) (node (lf 132505178579089) (lf 1117019163908309094) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 6125057704176870785044) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957261) (lf 14630469643) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 102266796605494) (lf 7449468967) (lf 7449468967)) (node (lf 16711950489) (lf 9372062999808240975958) (lf 16711950489) (lf 16711950489)) (node (lf 17114587327) (lf 1071957876451164182) (lf 17114587327) (lf 17114587327))) (node (node (lf 118209782161559) (lf 1035944471588290644) (lf 118209782161559) (lf 118209782161559)) (node (lf 136351858475160) (lf 16107651184) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843409) (lf 7305604282303086018568) (lf 1843409) (lf 1843409)) (node (lf 3211553) (lf 7305703376888051138596) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 119856968712216) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 139653681234026) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803301) (lf 5903624713299868942348) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490135) (lf 909831590682116158) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 7674737351848366751806) (lf 286739)) (node (lf 1318945) (lf 9372062965723380514840) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 9371864823832450269238) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857655943338) (lf 828750301761896460) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 352267) (lf 1143997877296545816) (lf 352267) (lf 352267)) (node (lf 26940786663461) (lf 1080976068271767592) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430134467) (lf 1144040757645852744) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 936849887495585812) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 102266796302390) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 1117004869317623884) (lf 132503030849709) (lf 132503030849709)) (node (lf 122060489244874) (lf 9372026978707803340900) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326211) (lf 855785094605422618) (lf 3326211) (lf 3326211))) (node (node (lf 10805780631) (lf 1080983764853276683) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866527) (lf 128656551526476) (lf 140200551866527) (lf 140200551866527)) (node (lf 23891583074) (lf 828753600028393480) (lf 23891583074) (lf 23891583074)) (node (lf 3211569) (lf 7674638259462424887334) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 1008894837821472912) (lf 13691486284) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082829) (lf 136351925076040) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735787) (lf 891813890684928012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112710479126669) (lf 116553870016519) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 1035951066443415592) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232641372183) (lf 8634085144969901506636) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 1071984264596013076) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 125356808634379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 1144039661221429348) (lf 34638307680279) (lf 34638307680279)) (node (lf 105785658228184424664121374) (lf 5682263782215928414216) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260685) (lf 7305658338692754096160) (lf 3260685) (lf 3260685))) (node (node (lf 1270064574955216906) (lf 1080989262411497483) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 5570617411) (lf 126458199326806) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219142) (lf 8191147077034557440008) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293511) (lf 1044949473899970598) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 1117015863360159840) (lf 15235113123) (lf 15235113123)) (node (lf 53331750395977) (lf 1080981570796257366) (lf 53331750395977) (lf 53331750395977)) (node (lf 202317723713584) (lf 7305586274501646270484) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302673) (lf 12214255627) (lf 1302673) (lf 1302673)) (node (lf 96768634470540) (lf 1409096) (lf 96768634470540) (lf 96768634470540)) (node (lf 122609976631447) (lf 8412697199984778100822) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712016057) (lf 7674593214670058078230) (lf 16712016057) (lf 16712016057))) (node (node (lf 954848893111279748) (lf 139647037456456) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 100617327796375) (lf 131953610063926) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 6124994647185017716744) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 7305766425083811184672) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539877081226) (lf 102264782258200) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369609349) (lf 136354475212896) (lf 15369609349) (lf 15369609349)) (node (lf 135805726941351) (lf 8191246156226359771144) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 936849889374634032) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40134925950981) (lf 123154362793995) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628540153895) (lf 15435874344) (lf 56628540153895) (lf 56628540153895)) (node (lf 1080987069898653840) (lf 981896874993221704) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974931) (lf 7674584206371291693076) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 15301927012) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 12483657800) (lf 12819243183) (lf 12819243183)) (node (lf 136353804877976) (lf 9371954915616207143002) (lf 136353804877976) (lf 136353804877976)) (node (lf 140203773386943) (lf 7674737329858134196246) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6715326495144419672198) (lf 1144030862041055243) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 14227767368) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 8781343808202534502408) (lf 1859683) (lf 1859683)) (node (lf 3178789) (lf 891813892295540772) (lf 3178789) (lf 3178789))) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 102266795786294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 7305577262904345001996) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473755) (lf 1071961177267748926) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 8191291226307494019142) (lf 1106053)) (node (lf 10625756950164884619280) (lf 116558702215208) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1053954476615417994) (lf 9371909859828724056118) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574827) (lf 7305649320498383061004) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1400971) (lf 1277963) (lf 1400971) (lf 1400971)) (node (lf 1333091880732508196) (lf 1117009263874179112) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043744303020015894674) (lf 1144046255204073544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 7305766418486741418004) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422740499) (lf 963870384875814966) (lf 3422740499) (lf 3422740499)) (node (lf 1080961229026328720) (lf 981902378054402134) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999919527894007962) (lf 5903588682303826657288) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 1071957876719599642) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349909) (lf 1026943869403299936) (lf 101715631349909) (lf 101715631349909)) (node (lf 1144019321196298414) (lf 117661971955796) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 23891583012) (lf 7674593206973476683784) (lf 23891583012) (lf 23891583012)) (node (lf 3359031) (lf 909828290939273254) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 15033663584) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 981896881435787340) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485287) (lf 7674701295563557027852) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 112711552835717) (lf 126452897726504) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167022243) (lf 1144037459110920232) (lf 129205167022243) (lf 129205167022243)) (node (lf 12618104422856248672278) (lf 9371972922318135263308) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 25233924214) (lf 7305604289999667413014) (lf 25233924214) (lf 25233924214))) (node (node (lf 86321931657363) (lf 112159246352456) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437260579116744491030) (lf 1117021361992040554) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202833862875) (lf 6493920521460625080328) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 7453250305681208459296) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 1117019160485757030) (lf 120407194837147) (lf 120407194837147)) (node (lf 1728707) (lf 139652339056726) (lf 1728707) (lf 1728707)) (node (lf 128108608643271) (lf 891813890416492552) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457353) (lf 127555698245674) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 10773348921001831055364) (lf 119858310889512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750363153) (lf 1035947773545726042) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194345) (lf 828747003763834900) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302663) (lf 1105992) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 14631141466) (lf 3288719403) (lf 3288719403)) (node (lf 16711868629) (lf 8486511197877514797142) (lf 16711868629) (lf 16711868629)) (node (lf 1720444884563640382) (lf 7674638250666331865110) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84022336846697872777953286) (lf 1008918475777507404) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 13691732044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457250336) (lf 7453160220494521352200) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424537) (lf 8191291205416773091360) (lf 3424537) (lf 3424537))) (node (node (lf 88521223348365) (lf 11543969816) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358017364100) (lf 136354743648356) (lf 125358017364100) (lf 125358017364100)) (node (lf 9076870068535266394278) (lf 8191264170624869285896) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 7674737344151785357360) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79790579942186610048679940) (lf 819738704125280280) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 17046683688) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107603027) (lf 981902372551442504) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 7674593213570546450452) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 15704342535) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 119859251085402) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905995) (lf 9150639022727563657306) (lf 52232909905995) (lf 52232909905995)) (node (lf 2089185) (lf 8191291199919214952470) (lf 2089185) (lf 2089185))) (node (node (lf 7896026205551422750854) (lf 1035945571099918422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466155454634) (lf 15301640264) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181492323) (lf 828750301493461000) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 1071957877390688292) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 837769596450029592) (lf 6375858207) (lf 6375858207)) (node (lf 126458200121478) (lf 981886985562701878) (lf 126458200121478) (lf 126458200121478)) (node (lf 61030076801099) (lf 5682272791614206427148) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244383) (lf 127556637884486) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1071984267951456326) (lf 1597573)) (node (lf 88521223381137) (lf 139648446742568) (lf 88521223381137) (lf 88521223381137)) (node (lf 1679437) (lf 9371972910223507357750) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 7674593209172499939340) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887797105876965343236) (lf 123155772399712) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1342097980609806346) (lf 1053959967663112232) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 186922681647124) (lf 8412679180088710447180) (lf 186922681647124) (lf 186922681647124)) (node (lf 17114800375) (lf 1044943975133790228) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 1053942375476805643) (lf 10403094675) (lf 10403094675)) (node (lf 1378131176212152338) (lf 1026940573351444570) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 69825498701915) (lf 828739306377019400) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 1044949473094664218) (lf 3211529) (lf 3211529))) (node (node (lf 12416393365) (lf 1053965465221333003) (lf 12416393365) (lf 12416393365)) (node (lf 9371806279240076607646) (lf 126458065109076) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15638241445) (lf 828755799051681800) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 16107405424) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 1117004870257147980) (lf 5302214727) (lf 5302214727)) (node (lf 1144046262788374758) (lf 8191264172823892541452) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 253969) (lf 1409159) (lf 253969) (lf 253969)) (node (lf 8633913990596238000266) (lf 1144040757645852712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430134423) (lf 9150666036628746534988) (lf 14430134423) (lf 14430134423)) (node (lf 16712130793) (lf 7305631311597431685142) (lf 16712130793) (lf 16712130793))) (node (node (lf 117108525703317) (lf 117656804573256) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091763) (lf 112162400469046) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245099679) (lf 7453151213295266594824) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326223) (lf 1044931881311010848) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776339) (lf 1117024658043895920) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235342531) (lf 128657491050586) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 127555697967112) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244363) (lf 1044943976610185258) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 125355869642914) (lf 12214255656) (lf 125355869642914) (lf 125355869642914)) (node (lf 101553901350691461298487312) (lf 1053965470590124128) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194289) (lf 6493974571253223391252) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187857) (lf 14227767307) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 15704883306) (lf 3154468903) (lf 3154468903)) (node (lf 16711868569) (lf 8634103164865969160278) (lf 16711868569) (lf 16711868569)) (node (lf 17114783967) (lf 909828289865531414) (lf 17114783967) (lf 17114783967))) (node (node (lf 100615582834835) (lf 1080976068271767563) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 15033909344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321377) (lf 8781325793804024987656) (lf 15101321377) (lf 15101321377)) (node (lf 3244315) (lf 7305658340891777351716) (lf 3244315) (lf 3244315))) (node (node (lf 86321998758028) (lf 10201137176) (lf 86321998758028) (lf 86321998758028)) (node (lf 47833655337027) (lf 136354877866086) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 1044949471886704648) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 1044946176036126768) (lf 3473749) (lf 3473749)))) (node (node (node (lf 684626317392527492) (lf 954846692946640920) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 100617059360931) (lf 1053942375476805672) (lf 100617059360931) (lf 100617059360931)) (node (lf 5839151171) (lf 1008926169741606984) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 828759098391920660) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 16107044875) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 136351925502072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1558297154224275482) (lf 9371972933313251541088) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 139654621692128) (lf 6125039693076896153626) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 18143619768329) (lf 1117010364392734806) (lf 18143619768329) (lf 18143619768329)) (node (lf 855786745484361882) (lf 16643981384) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789603) (lf 7674566185375712411656) (lf 15369789603) (lf 15369789603)) (node (lf 3408169) (lf 8191246171619522560036) (lf 3408169) (lf 3408169))) (node (node (lf 14966595743) (lf 1080947480969412632) (lf 14966595743) (lf 14966595743)) (node (lf 180324806475784) (lf 1053944579600760886) (lf 180324806475784) (lf 180324806475784)) (node (lf 1630363545428901930) (lf 6272586616372495335436) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375457) (lf 127556906319946) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p43211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c21fcc06907f11e763a7879ca30315242a5917f891a145276fcf9706663b7a8bec525162d1f0e3cf87c28eb7214c3ad426784ce09f23bec08b01ca010404e470b802a1c2c3be517b821a05ec0ab5175812a08148ba517983f603728bbc15f025d1e163c282a2a0a7012c829473b85ee191a040c0630101032639d80c8810313740405175820e03720c5c18b00ca05c400d807e8e8f20a43a351738c9611728b8c7a70e39441602d80910e2245aa40bc83d102d1cde06487bd0e6d2b1e3d487bd90aa1ef2560c09705d6037220cc09908311eae18880dc8e73032488281588e6b032439a873910a6210c38e87ab00f2001c1f44abd957a2b0430f8ac6a2df019c17680dc8ea70ccc3a940a1807202828b5c43700b60eb48b5516d80b645ae1fd83eaa2d3032439c872100f51cfe39f80c8a2cf12a40c484f2a2cb016c0bf8158a0c3154483051638e6a03228b0c26704f120f642b883d0cf1457e3338318a2bb016c148803d00ed1e463908790a2b710cc235515982fe03a414982d90ea544362a88460a1d3192418c475380b61d4c3fd877d04ee003c00290e88ea7016c39287532219455e3a7875ea1df005406490ef0e091e263fd8788a1e7025c879515580ca08242628170a2a7098c8a8c241059d1ec63cf87b0a29f196c18c47af8f5e03228a6c04f058e452e120825ca2931cdc06450f1819243c40d55061819211848308734a28f065c1b6514580b6038404e807922871c84396514188fa146c27f513f8a3633fa86ec06721b944f6177839aa27711dc24d429f811e0a7a89cc2970f02213289bc7d70f3e1cca398c7890ff61cc289ac0f905920c4a899c68b0a3e1e6a3d0c8490f411c3638687d68e171fec385513185da0a123c0c8370f011c5e38b87e0a1bb0bb486e512fa1221552896c85d0fd7215c3f5512b8aaa424435d48499096212239ec73d019144a63f3880910c51f6e42b87daa24f1a5429286d8a24b080c1cf485990b62164866407f81fa062c03f5123847e09723c2c0c921de1e123c1c8530f05448602480848ef7210c3bd511f8ed21c864218720a223017c149911082bb0174064910502b944760828569045d06560238194a22300ec03b472b90aa1caa3c6c78d06190a86047805f047244441508779223721543c2511983ca4406064809f0f5f1cd442987288eef011402381de8e231ec4386c0c90e221cfa381c7770efa1c0c386871d0f5e440288bc73901914406880807aa22b210c3d551138efa1fec3d75111847209e2887c3ad095e0fba886c0770006055a885c04920c91e3e39588550f1d442604c80dca20f44140645103a20603223a7c8430e9d44163a788430e71440e39d875102ad1e4e3868792a203001c1f5474b90a61d2a87fc17900fd43f602e803d01d205fc86fc0770192437c38e476190521d82873d0e70eed43ee0f68156a1f30be41ad50f790a61dda87ac06300fd1d7642a875ca1e7090416047a790a61e9a0d6c1ad019243c63ae90ef90aa1cda876c765042d072e04a81caa1d704740b750e982ae01dc3a590e790a61c72872c7670e8721543a1441d81321072871c70d0ef9438642e881f90ae207a133c77d01921c3439e425f84be007413341cf812a04940e7478d81921e3486fc8530e69437611f8284a1b712a40a550d980ce0be411f8286906b218432787158e2a20d2389c71310921af286bc01f0066097282ac04b20a9411604a81ce87331a2c82243978732036c1cb479b88aa425238cc7190f354356124824b0d0d434e3f086bb0e2f1c5c427471b8e362162868c16706b5433e34686b6a19b1a2c36c471b8e36211435d50cb88aa154a864c69907ce12d2863c20b0a9543161918034a1871a2c35d50c1a0ee00d285fc6970db11e5e42d8796a17b154c3ed8857100142e610f90b8a177083c85cc13f03b542de23e84fea16b11dc24e50b382aa0cea41fc83f0cf11f7642587dca1631f643f4c85b0fd142be3f4885b108942b60818312a1571c4c3cc833aa15319e43f6884b107d1f8e42d87e2a14f0de41bd832705754296057822303b9428e12782f70575428634e909f82aa12da84ec2f50571426e17982baa1331b54326909790b2216c41750958d6e424e2a990919092212c401508f8d2e0e0c19c508d88ea126a845c01b00620f52844c24304820df2843c37906fa025c12082f5057502160318084a10b0eec20a508381320eec20e50818df61bf42f9507f861a1ddc429878c87e701a41fa86ad07e5065603180fd032a020283ec7ad0ea320a43a8507b80d20fd483cc5b70b821a1a83bc243048a1a1a83ac06907e541ce36781a309e541c60918496a0df07fc2a3506d81fa018c0d080808fe70664279423190a61fca115c231019e08aa835c56308e141a618c906781b608b2041c06301fe020a832c0630105418e0818318a0c3214c3e7505f85e2191220ac09908294176238905b819e152282cc1ff044d414604c83b520a1415e03483b307e9415603181010105414e0318101010141462168414a09f091c15c504d8d721644825c847101b215c4065049880a140a823c68b0bbe184c822c6b90dae410e422904190b6216281fc68f0d7540f609681c8a0771a4435d50398912122c01a5037848e0bcc14650358a3640ce23e84fca05f113c817503184de0a5a659c45108aa32ca817c3e707f9) (q (ReplayFast.packedGroup 6 0x4a363e58428a517147c2aa528988224802943c7db101a163c339849aa50b14ac282528388ea4a063ed849aa4ff02e493ec1bd03bd49ee0b392798d62134a93bc6b106b14996932926aa4eb14942aa52738d02168402b83b707a949c628c90cca4df1ac40b38358a4db0abc1be526b8c2e17fa934c57b0c15499e208850ea4cb20543e252638fb61494930c8010aa5497e0de8510a4bb15fc01a525b8a3e140292cc84f0d75495e17a839aa4ab211c35d52538afe15f401a5251890e143a927c091011e17fa3d5c30f0f55086e111821b01b9493623e8504a4970abc3065249833e076a923c57b0b4149161578376a4871f2c3f7524184820aea91fc0910116109a91ec091011e48ba91dc6b724732124410442788a6109a91bc6ed06f148d68a092338fda48c642486baa45f15cc300522d88ee140a892c2f506e64492915c6a90de1002e88b800b04f148a604884430f75489e04980f701b9489600d825c9e370ecc83a4817902e16c2776c05101753ae602982629d6b3ad40f68eec9d6b3ae475a81f51e353ae60f981ef03ee3ae28ebc10523ad3bb60f881ef1dd9488e39587a8a4430fac90fd17100f5487601f805d01c6027441b921b8e961ca290cc5810c15485e8b88078a42b011405d521385e219843205211891a143a907c201024a071a906c5092079482e2c08642a38f02748e38216a41303fc903c04b20c948163439077006a15f4132520383e60ccc0ab5201891a14d4287511985be08e488c51ff838e072c096850e8e171c2c13c51fd83f608ba2b6c1d70ad946262c49188a3f7171c2e68686877f162c34343bd877e0ef43434785811e0b843c2873f00261ec41f450f1811e0b848784785811e0b843c24edf9dbe3f9a2b6c56d045547e688783d4a3ef20643f684fca15b0bbc85651f5a112098a8f9c51b042d47c60fd8226a1cf08d48ae90e704ed457e083915ea3df199418c51ed887a10e48008ff123d716f41fa51e988761eea8f3c3b3099241d28f2c065040e03728f1c2ef062547868a1809ea3bf19a418c50ed8e9643b28bcc06522f1477620f809ea3b71bf418c51d985c6445a8ebc563045947563338470a3a70e6c8e8c39d239f0c841be51c1841647023b9c23705461dcc12b51cd8c8a190c8e5c5810c21472610b809f238f1cac3b351c5a21e0f628e1c353069a1a1a8e0c2fd01b946fe2bd8610a37b04cc8ddc7450e5946e62c085daa23f447c10b51b78dde46828dac03901c244628d9c03304c546c60cf836ca35f41dc131470982b21d4438451ad8cc603dc8c151ab8a2a15328d4c71d2221469e1d983d4a34b00cc1eb51a38f7643b28d0c2fd0c89467e844825ca33b05648ab81b0a33704740b7519984ba0914308519785fa1b941cd51958f9e116a8bdc6ef05fa0e728b6c59f07b145963f38678a2c704540f291618e521d6c0d5515981f610cc05e514587660f6288cc09d0e620a8a887c3b9076e1a1a886c1f10f75441617e86e507391dce3b98786a203011c87a50fd900e154a87dc10508d50d760bf90fa86ab0d5433f835ca0d3022c880485b80be458242bc0e32231215621f91048e070184381485383ce43f2425c3bb20f5210e21d910c90831104887483f8116451241dc10320d120de0f3917a905b079c8b2482b83ce4562414c43922d9028604580a085430b7c150407b80b601ea03bc05b00ed01e602d807880fb016c03e41ab811a06aa13bc05f04ed029604580a4836302340d843eb80c20faa04ec08b01391026048840887d301841f443ef80c20fba1f6c06107d906be04681ae84fb017c13e427980be09e213dc05f04f5056602e815882b701740ad415780ba055a203c091080d027e045809e8147022c051482388a6108a151c08f0545102e048840a9033212c41f480f909620623f2c84b0fc91ed642587b48f33212c3cc475790961d5a404c84b101d1f1e42b87c68e0f210c383477390861dca3a2c8430e891eee42991628e03214c38047a590a61eea3d1c7a50f451d663d28758900f202440347f190121fc23f3c8090fcd1f8640487e08f9b20243e647b990121ee240ec8371045206e41b881a8f9720dc3e547b7906e1eda408c83710211c3e42d870e902b216c40e47fd90b620523cfc79f10591fee3cf87fc8faf1e7c3eb431f8ff60c7a3fcc7fb10551dd63fd87748f2b20a43fc476b90521daa382c8550e091dc642a87708cf3210433c470f907619e218fc795063d005638780148e131c2400a47078e0e0052382c70500291c063808014a1f7045402e90faa31707948c5519381ea011487a513180ce44c2851c0972145426e04b909aa13b025c84e5191820211c2835c10520d502f604980bc850b019c14244178132105a20dc09908350a36033828c8513019c144428780ce0a1a145c06705150b0604b82c08573025c15c42bb812e0aea15ec0970579413e04b904e857f025c15f43f580d20fd20b7c06502dd05d6032817482ef01940bb408780c6021a05dc093017505ce032817282e301940b8503d812a40f20e4c0950391071e04a81c6839b02540e643f780d20fda8c7c3bb20e9020e0248082a31b012c836503780ce40da03fc065008a01fa875c1fb00ca0614875518b811a043c0d551898b0e00d28c3c43308d944460759110a1ff011407a806321fd41be2b1906ea30b167c1eb51838ad2) (ReplayFast.packedGroup 6 0x23ce7d8901d0b5640b243bc6c90de601a4033887709ca137c4bb86c706c24f9c48a891711e617744918613130225c434b940c92471a7403480670bba184c484940d11d5245e03480671232245c491891d0d2a17742a9861312774ac43ff49158b4624ec137891492ef137c27286f32822482c4bb8915123925de379920b2822035c26f854b01b243f41ce8feb1372504c34d83e712ed504e1c1894e93730e0c4dc520b81b201a403386a10bb6177437c920a92ef035c2a58067130225c44bb85530ffe410436a85ab1f6143f60348ff490ef1bcc366941110ee2214379888f070643f485f541181b2035c033806506aa1a941ad83210735503e87e86d8a81b1b5487ed0fd10c5502e1478db0a81306f40ed540784262462a02c06502fe060472a54039286084c43d540182fe060472853ff842625c29fec06900ce18cc2ee53fb8fb612829fcc2c306254fde033806507160c841af53f580ce018c6ef8faf05223e129f9c06900ca018c76e8db702fe3d0a9f8c88910f60f9c44053ef9b0e0a3c6d353ed80ce018c6c78f8b052a3d729f2c29305223d929ebc06500c63b846dd817f1e8d24ee49d899b12ce4f944bb493b91c24fac4a1893b27ae154a9f5c06900ce0f9c7d353d788ea200c3f290c911ad24564888919122e4f5c48a53e980d2019c9f153e7916a22cc45893e58aa64a0c40053e38af2176a9f0c06900c636dc1488f6ea7bf01a40318db705263f2a9eec017004a098a9edd28724c14f6634c916521914f5e23a90c90aa61f8c3ff536f819a4dba9ead11b0bf20a8a9e9c7230f5a0fec1f4800700f14f4616c885a8e071c0c13c53cf8d021a1412853cd825604840ed53cb86420de29e4c23505ce09e29e3c04b01094f1679f82931e654f0e3778646a78310c49dfc3b508294ef6081855f04594eee16e80e5222d4ee62849044a76f435414253b5881218943fc87c0a76701740fa873ca7630f0c34353af819a032c1da8055006906160c28170a75b0b7c13e414f83aa053a8cec1ed022a05ec8ce53ab81ea4192185c0910bf208e418582a08f171e7c312430b85461e2c88d879f22920c2c31253a983ba078408f9044a74f180c9d2c3c3082d4e8e40e87eea743211c9cfc80d0b1d4e76242939b8d621a1a9ccc04701094e5e2b9858ea72b1234287929909a54e4e0fe92daa71f147c9c786730cde4e462fd90e10da94e3e28f92b927094e363e68812a717168402b928ea71315ec154860ca52f185c2b992970bf54e1e09d81e0a70b147c27e53838c2a15dc2fd538181720b3a8e5c099012e472a9bfc3010c9d4df67c38f970bf23e7a9bdc2530b214de64048832a6ef09bc7ce53718a364dc29bac4510c994dce04c80950a254dc60aa8ee2a6df1964238536d86561a1a9b5d0410dad19e633c93698fc2126a9b3c0930052006404a814b03bd4d963548546a6c7184c36b53618126006404b802b04c60b429afc093012e0b3a9aec093012a077a9adc44326b318a43fc873ca6af101427e5355813202549a850b38d3a42ca9a9c4050c014d462438514a69f024c04b82d0a69b0064015825ca69700e403b45b58b6a1a1a9a4c7150c994d1e00c802b04c542ae04c8095091a14f428b433b8d220cea38cd0ab10bd0cee19d86bb0e3221429a2c7e12687213c81d534188e210d299fc51f09fd4cf604c809522fd4cee04980950442077299cc093266f02540ee53358c2e402a40cc81910bd4cce1798247050d4cc61769326a65f014405e532d8cda19cc25a532b849a093c34353298d0e093c1be5327847e0a1a992c54b08df033c2375323887e0eb41f78ac708154c861db848507a94c7e2af854aa63b017c11a8700a637110c1d685ab07dd4c6608a8738a62f4a8420e5315812211043dd531385ca07dc88b531181ca03bc68b530f84060dcc0e3530d8d261b5a985c103261307f406e530782064c160ff80dca6070bac161930184820ae297fce33007e3a4a97ec04921e9216642c8844a5f711dc27f52f98b2e4bde82586b8a5eb123492f52f38ae61652978d2db01ba02541be52ef8c9e4bb638a884c8fbb1f744105217a42e0fa290fd12d09fd0cf621c83fb243e0fb219bc3370ce20cf273dc2d905ba39ea975c0390842027a974c4fb080d4b9e029814a8e631ca404e429f84720274398829ea5cb034411752e383da04540d552e1a286027296fc0e10072158c8ee846aa5bb03b421b8738a5b7025c17a80dca5b30be414252d78256411296ac7050e3d1ce602e8738a2af07b40d5915702b14b4e02b92d18b3e098a967c05700694b362c192cb8d5e1a1a964c0b1059d08de16b823705451e3e3c7830ca58f1324962c201024a05da729ce530982393a883c1e7220e056a961c20306e60bd41ca52c186e6427295fc5531002200c3ed8849093a19bc35b52bd8bfa4aee1c0829d06ed4ae63f888630fde207430b85fb0cda1b5295bc4d507a90c6e07c80bc862b0c6c0688314a56b0c841bb52b381720782958d0410da94abe2299098a55b15c42c852ab88ea1272951c47525454aa62929127254f1554952c80710c54a8e893849d0fba217a950c48d0a21053e08f81c68293053c00d8148a53f185c36b529d85ea0e7294dc0fb08dd4a661dd83f4a52f163c1edc80910410f4e1e9801f07b54a5638a8654a52703ec05e529180a210c4947c3b507a9))) (q (ReplayFast.packedGroup 6 0x4104403830b10d625a484684a109361554337847b08f211dc4c689b502f6247444549b592f621c4033806500c601646ad8d4f0a7a270436c86d503d20b942d5871107dd24760bc81e702b21d543d883ef0b4617c2435c30b08aa06b4227895d00260f2c2f9430b802611540d689bf0d7a213c40388470fb60fec226845700c640746df93eb122e3514086886b280e018c03383fb1b364fac43880d700d205e426c81a312f6152ca0883e703ce26d418586a70bba0b9448e486b889a113c22a801309e613a44b481790956126c4358477131906b61fd844d089e004c06b8063035a40746df93ef0956355c279817910d6357e37a85489aaf0fec0318013122e351480e93ef09564fac06b80cd09b21bd41178549282205ec435491d8dde3722435c3fb00c6004c48b8d4527d6407406b80cd10d621e4a084917833e231e25484f290d7079c27a810d233a05646b6874d0a161ef4a168dd88e6f1a9c9fe430b8da2018c0338d9b00b2440c39f83330f3e372431486ef1bc906b61fd844d089e115c22a801301ae019403180590dea195c332830b035a231c39b854b1b7a356c6d784f109d2128c0bc819f0346143c6a18d81021a079c43589171bc60b74881491781b2035c196839d122d21ae031808b10d610c4693473788ae113c22683fb0cae199422a86f5061606b439b88c789ea035c066806700ca018c02c8d8f1b32353c6ce8d8d0a160b746ca8091075a101c3e1873f03ce35cc43cc1a3045d1cde24684ab09ea019403188790a161cdc6af8d631aad21e606c80d700d201940318de309a616ac35886ad073a245c48e4737895613d42258013004e005c43c84d907aa0f6421a85e11ad6079c39b85ab118e02e4450473780c601646d98ddb05b202441d68737080d35ae0318d6b0b5637040d18d849ad726dc89786bc90f313d406b80cd00c608bc43c8d851afa358e1d6931b1a932b1c2034879842621cc0de8878835b115422b844d07f61bd432b86650616004c06b8d6b0a96460425584f501ae0334032806300b2368c25484d9045e358c6b782e71bae352c6968d49021e02340f281ac9baf018c6eb8d611a5e079c086817b116d375e02c808d022a07b40d64d6f80ca018c6af8d6f1a8e46746c24d6380ce01940318d4f1ac634d48ce8d729b47019c0328063004e005c1ec84f3252217842cf817905a6231c6d18d4f1ac636746c6808d03da0b7498c4da380c6505c2d58db31a5635bc16c808b285135ae28892a1094613a2185c01301ae019c032806300b2009c2a48dbd1b32356c6f18daf05ce16ac1858d6b011a07b48a4873f0eba1ec43cf86250bea10746eb931b095613c40cf81a31a86462c6c0430b80c6019c06b85491b32378c2d582e700ca356c0098059004607249d684f102f2067c0d181e11a8636049e0810d03ce375c048830b2206368c1969125122d4eb603180671b32378c2d5806900ca4eb448b93d509a61ac4356891ca7ab01a403380650cfa1a0434285df06be24729d6c02301ae411403180671b32378c2d582e701b201a4032802706e60e746d1832d0d6208e49d684d30ef21a049ea860d083a375aa16c3ad080d50ae2d58628a85307b498c542788ee126c3ec87e9231613faa12c74f02b5501ea0e817b0aa94ffe06b80cd02f208bc90553ef81ae488637a854aa377027c4a7d1bb026922e6031808b012221ac68f84311b7122de39c886d09b22192009c0d7019a21dc00986cf11ae22dc45c84d709ca08bc4a784a9241650742f293f0929f1394367806900ce3e549f9941d10ea179c9ee93e091730364066806900ce009c00b894f1f2a0f642f388b906324f7a4a7c0d9019a019c0318027002e0fec6c783d90bce22e42cf831927dd22de36780d7019a008c00b88b7045e221486d920a916f1b3c013801709ca22dc2f383d8916f22d406c80cd00d2018c4d083190612369c1fd8fca802721dc4a7801309ae22da491c0631b7d24560318d44916f035c0668179045e018c01180170296235c48a941127d605ec6a24013916e235a002c013000a488245bc0d7019a253c0bc822f10ee01a40338065203a248c2a5891528224ffc9f58155280e22dc2ed85dd0d061bbc1af53eb80ca018c6ae491580d201941fd8ef302fe3d4a45bc0d7019a05e4117806927d622cc45b891507ce3d4a9f5c0d7019a05e411780752822084c9ff93eb133550460318d82a7d701a403183e71ba14f9e4cd93e727d5253e43b894f203a035c37986f90a96137ca0e494f81b2035c36686f328220e744a7891110f60e0c26f854b1fd5508e2b8858ea4170194031920a82a705546a9415182a605448775421a446027a80ec06900c640741fd8de0a83f0fec7fa541d910a115444548b98bce22b422a88b8a837457438e82750f753e36034806700c6364c7afcf5f052a3e32a0cc06700c6365c7b082951f1d1e463c8830ca82b0334a0a492381ae1a8c491541780d201940318d551a9a357c6a885ab051e22daa0ac5e708e1504e1f388b6a7cf24644cd826f1169248e34f854a90ef248c43b520ba1fa482c69c806500c64ac60bd8d52a417019487e80631aed43f687e817f0302393287ece6102fa3af26e3c023002e052a491c6cd124526e60bf8f4892ef03343318470924705e406b80cd0df208bc23893d6922f01940318d5b0666371a48ac2131169) (q (ReplayFast.packedGroup 6 0x37042d588c70bc24f722abc5f70616004c42b80630aae200c4248757030626ac0cf81991aed26ae35e888c90af17dc066885708e219744d54d5f8af216824dbc06700c6245c6c749ab90ae033423886691196259a4c6d40b1b35259e033806500c6363c6a98dc11b4e08d40f384470b560a3c077886927a11ee63dc884e90af018c18588cb1b75054616c805922921cf49e8870521c616b42d38117023209dc3878151108a1adc4464725811a215a2fbc5f7002646c4392475385ca1d4a465c013122d231e46389b68bef0c2c00980cd00ce232c4c68ea91cf23ab4238846b085a192420f8ea5087e0eb46a4865d1d5e0b9c2d593b5136e17dc95f86bd12ce211c1e5880d0b1e26aa6adc059280a079c86f4d49875a10fc06b85a30e6e152c2a484ab09ea35241f7498d919617760348e9e8bb3177433d85d891970c2c4bb898d11964f7473748cb80ce39dc1488013119526d606b80cd10f126360338e770026167c7378291119722ec463d0930d791d1e0f38efe8e4b0c2c06687251d1e11c43318e928e4b1c940cc8013118d1c96009872502f2231a392c0130e8e1c944634747802612a427447258616019c03280270046005c01284ab09b21c948018f991dc23d1c80284c3097603a40f383d9114a16647b8868722ba1c743a5882d02b6045419683331e260cac1b88fe88e4b033423887250e8e199c3c988a5804e005c8b64793a7ca4fb23a3c0671f3a0a4c3348fd28e4b0c2c00988bb257e22c22d9c06900ce3e549ef86671fed0c363318ff68617004c034806700ca018c0138023002e009422b81ad061636dc7ca8edd1fea3fdc1868e8b095213cc27487f307b205e425584c309763d0c2cc859f03ce1a1c7b7915d0e3a1d2c416815b022a0cb41998f1106560dc47f2430d861601a40d680631b6e3fd40328edd089e115c22a801301ae04c40be803b021a1d1c38e871f0e4a1d2c39587430f262294717830d0b66069c9de81d31e2204d40f6849902b212ac27445b3835a018c034830b1b6e019476e817d002616cc278430d80d2019c7ca8fcb27be0b6418648a580c601a46db88938076027a3a3c06300d236dc0328edd02fa3fdc0338f9522ba3dbc313c59f27b90c2e0d6806900ca0c2c4528ef08617189c22b844f035a0c2c4da898d034605e422680d700d21d1c74e8e9f0a8e13d444980110006045472c850b1d32101c3df87c30e421ccc6ad809f1bdd224e0348e6303ce019c73a8059004e005c01288cb1bde357c8ae8d5b1cda01bc2cf8261230a4acc4494d5f89ea079c03380691cea035c02c871d0e961d6c901815703623a5c1968e5922f6142c7508e9905ce48a26adc06700d239d400b802500ee45741498e6d1d0225762cf82c904c1232e0458039013e1cb439487210e9e1eec03b826d02ad1d1e313801308ae113c0d6830b131a13a424c817900d200ec08688a5237638ec03380691f4a00ec06c81350e8e1c8c8ae91111efe44d47ec48a58c4e115422789b5131a068c06b854b12ba232c37a88a491974acc37a88ca92bb1bd44ae4d578d7a270638b908c936b067c4c6c6271117004c27846278026245c3138179061606b406b80cd00ca222c1178888911706040bf8e52911301a40328ebf02fa398a43ed3a10d79189e18581ad089a113c22b8027002e189c2d984d907b212ac034806700ca005c012887d1f4e3bcc74f81a3021a3d4c416874d0ea21cac391915d22223e047ed825d0592028471e487d8956004c06c80cd00d2019c032859f034621f47668f2f1cea00ec086882d0ea21c8c03b91ef1f1921f60d1859f0b3201a40328023004a21f47298ebf1de23b1c26184bb05224574343871d0eb62224774833f06560dc48c58eb6911301640f482e5110f21a43dd487d83461634255806900b221f4443915d1efe3c9c73684c309760434343882d0e9a1cac05088891c2e3de4948847901223dea444c33f06c9221e03480590e3a1c7c3a5877102b2056c0048003001e04343dd8e6d04da095a43ec1a300d2008c01280c503e607b40f38f4f1e4e3c0c7a88291098612ec8738687065a0dc419545b3835a113c22a8013111a21f435e8847109a2114406881b208216cc44383cb09e521fe2f086ad27d116ce44585b3111221fc3098633111e25a634586d48b671a342b885b30b262476148887490ff01a403386ad0bbe21c62b7858e90d7104430546278026067c44686bd108e1f6c09884a1095221fa23cc33305ca441a185c455089e06b403180691b9e11e40338d9300ca3554226845701ae0164013830b02f2067c0d18d3d1af604340f3886b0956151c2a584f50da221c4881911722921cfc19883330f7a1e7c6e186ef1ba6189c31485f50aee09cc9ec847f0e0e101c01f8dcb1a4210c420b487180ce01a40318d9305ce0b946e986ef1b8521ae031806900ca35540f3810d00ce364c06c80d70e720b9c16f82e51ba636846e186ef0a920e6c27a8373233a359a23cc06300d2035c048808d10e2372c6b3850b1abd0c2e03481ad00c6035c066830b045e35ea185c069035a018c6e88063035a01a40328d5503ce004c27884ab09e6019c6c9844d08ae0c2c2548d3d021a05ec45b82e705b2374c32d8da88617004c03481ad00c613cc0328d55283a05ec2548d3c835b113422b845500260fec0d689bf0d7a211c422884f0fb6) (ReplayFast.packedGroup 6 0x25fc4db89809adf018c4458d7700ca354c25781f5004e005c1ea841f1172111403180651aa6019c6c780590d9213cc4d28179066211e46e083991b6a1b944d345dd847601a47458ff311163d0c2a885dc9117066444545dd80c601a46db93f30bba3d0a6b6c6851acf19fc2694d498e2e126a6a1c291116534ee06c80d70dee0e72697c0eb05260b643dd87390e3a000c03b49b786620e624d8c0d9019a477a4cec551095e25c24cbc0a1228601da4b1c30105263e3242cc8592185155e16c823520d2027c1f2872d0ef609e211ec28f27a108ee2ab823b00c608f43198dbc923b03640668318847b157411e4915837a4f2a2fbc6ab27ed155e11e823b0aae15742fb45dd81d201a4033806507f63b747fb8f9503ce22942ee8f6e91971dac10b48c79e8e0fec7a145f78bee1c44445c4a91b8d1c460cf81991e9118ce25486328bef01a401180170bee3fd4387c4a9033e052a2fbc59307f6159c2fb4633833e371a2fbc0e900ce019477b8fad204e12a40f388a51f06177688f915c8b27008c00b817921b511fe7ab83fb1ea108f62ab8013134a08f44cd868d0d6e211c3ed823b095212844b1423d847a155c00989a510de08ec066806900ce01940318059004e005c23f8593122e12a44db8dbd1aa613a43f984f307b212ac3568d7702f217842cc84711342177c6dd84590c2610e423c8db507321bbc4d3459388fe004c03189171b7d11fe00980cd004e005c1fd847f11964014254847109d221fc1ec447f87f6004c0668067004e005c48b84a907b222942f08471116a3e641488f70876301a40338847109a20343db8d630802177c34386330c6e0c744d0899d107a11442b989570796265a1cfc5930d7908f62ab823b0952004c0348067122e3e547fb88a527c222d211dc55700d2019c0318027002e08ec73a8d3d1d3e177411e83d70b3e0e7a11ec5dd047601a40318d3d0aae0ec42ab823b00d2018c69e823d1d363a7c74586cf0bba269443780ed00ce39d402c81790bee13641e5897108fe265a2fbc06900c634f474f80671cea22941cfc39f1cd9177611d80690aba3a722c9d3fb108d11fe34786b7108e211440687e3265a12d42c9847f090200f411a92d522b90ebe03480631a7a3a7c0338e75004e005c1ea83d709c6167c48e8e6c847b01a411d8e9d0ab6155c11d85dd00c601a469e80671cea033423886670b5a3a0211dc557019a019c11d83fb047a3aa473c8ead0ab611c4235841f085a3a946a4899b0b561974757423d8476155c11e8977075d16b614988b4875f0fec1d743b1910a01d445a43af875e189c73743af80ce39dc1cfc291116908f611d83fb0479099e06b80cd004607240f08663230d08f62ae85671d4d08ee11d86fb002508ee0318d450aae018c6a1823b047a13744d2886f02f212ac0338d3500ca34b469c80d901ae0164013801704fa099c6a0843909b241cc1ec84bb098634c42cc868703ce03c423c910726320cc469d832d1a5e351c3778371073d099e0bc84ab00c6231c6b3423d895612ec261855d00c6019c69a80651a5a34e402c886f134a1c446a0891508720ebc13383311a8e08f42d183b11a6e018c0338d35116a17bc147859f1a650ec632d85f0847b21bc11e899a84cf035c066806301e2099a1d7c06500c634b406b80cd03ce099e1178d30847b018c13e80671a6a0194696805906620ebc6a3831d0b6908ee0318d4304ce222c03180671a6a01946968d3900b2157c69881e70ab6350448a843901e21b3c1d883e7095a12cc11d827d047a022c048808d1a2a34fc697850b278109f603180671a6a036406682e705b2351c8a78d36847b079c39e90e304f908ee0318d390d9e019c69a8235047a08ec699880b108a167c2c986b7136109f613e85a7865a0daa11dc23d04761c3a1d8c06300ce34d40328d2d00b221b44bf833107620b94199911702ba4454008811702320fbc2d685a71ad50ec603185f71a8d0ebe88b911507de00441d883af02ba0cd46b543318b560b9c88b911507de00441d883af02ba0cd41988d6b8d6e1c3c422426780c634e41338d67834634c2133c0631a86157413345f79a760e64377898084cf01940318d2d03ce019c69a8d430aae035c0348059002621bc4b8854b0a8e269427483e7095a12cc1f1848713361a9c2fb8d41122a03c435b8847101a358c34385df063a1bbc41e8d3b047a0b9419982669ac715bc2cc858f132d17de368806500c634b40f380671a6a033402c847108d61924319842d0866351c69f8d1505ce038c9ad455781ae0334034806700ca018c02c854f061617dc00985571a8234f469c8d2d1a8611c4235841f0e22068c69881e71ac6151c27a842d086634fc68a8091087e0eb448a840701c6199c9b787c31a6e39ec39f4d6382f2018c6a0854f09563514463c06500c634b40f380cd08e2019c69a80691a7a0164333936f1a6e351c73d80ef088e16ac42b83ef001a004439c48578f5a44543a8911700120562388c0cd08d611c403180671a6a019469680691a7a016427884ab136a34c4216843303ce34fc68a8091087e038c48a866726de34dc6a38e7b0e224c6a2abc54f002617dc03480630aae46c46db455790ae155c009836c90af0c2c2fb80cd00c636ec3abc4710cc636fa2abc013061617dc2ab80cd00ce018c0cf8dbb1b1e361c2388dbf26de)))) (q (q (ReplayFast.packedGroup 6 0x12a41eb823b061a1114066806700ca01640c1827307f609f42368e511cee07d4257886d12fe22044bd86bd00e22134198934884fb17849f88075282622ca139c2670d9e060c2788017004e01b403183d509520c3411d80651a5a12bc37e8953019a018c236897b08a235020c1c017004e01b413386cf07aa128c11d851900d2019426986b106d101b61338023002e1c3c036415180ce018c6cb80f11ae501b60c1815100da159c754406d84760c34133818302a209cc257854f088a018c367806d1a82169c200843308c615a43db8d151a62213407186bd137e25fc1d784d5114a34ca036c2670d9e08ec186818302a209cc25781f5088a019c429827d08b210cc2188e771d0a3a8c04883ad00d9116603380591be637a46f5842d0ad237c46f3809102fe34ba13ec445083e09cc0fa86cf10a609f421684630ad2038401c808b095e07d4222806700b217cc2f8859f0b46116438b807502fe39742ab8e5a8e2f019c02c8d2f1cce0a5445984dd10e9116603380591ce2397c7418e6902fe21048b8915c84fb1c5c742427380ca159c728415183060c3411d806502a212bc72889771ca905460c1823b061a1114133806700ca09f422c86cf12ee394473b81f50eb237cc2188ea3075a214c742809100db0b6414980eb00b234bc88b817900da44540a883ef001e09cc0ae48538cca24723acc977083e00e407087171d0a019c73b8059123a196c75582e720d11c5e070803900ce39dc386c05905b241a222cc27d083e1114066806700ca3aa473c8e55085a10cc2388ea51bea024401c80e108b24c6c75786611d0e0a4c16c8d5b136a399222cc0e10f521cac050427d80c611140328d411a5a169c216843303ea34fc68a8d45019a11c403180671a6a01649b786671a8e34dc98d91152775060e11d830d088a099c032806307f634b46a284af03060f2c13e854f0aa241cc698427d80c6169c2cf8d33079609f40328d2d03ea107c02c84590c6603c4698856b20e518ce386845e88b311641d745a78116024468a84311a7d0ebe324806300ce34d411a827d00ca34b40fa80590e7e1fec29883af10b60a3c48e8d36875f1b4432480d900c6168c30c86451a8d060e18683fb04ce018c6a286cf0476019469684af083e1114013801707b20ebc42980631a8a09f436780651a5a07d402c81831a6203c422f87cf04624c543dd852d1a7e022c27a93c11a29060e10781a3136a1354440897f03061d6442886bc875f099c186806307f608ec06b80cd0a9e154443c8d30861b099c11d80d7019a01a418686331d360ebc2a7855110f2398a1d7c06900c634f474f888b0d9e019472781f5087603b40338e7500b2009c00b83af0e2e445c39f87210ef61f5c2d383d7083e117c429c6490be5169e2cf8e6d052208d48ae827702f2169a1d7c06900c634f474f888b0876019472780671cea009c00b888f1cc605fc4b383d7075e167c4378e6d0522214a4b3c06900ca393c0318d3d02fe222c0fa80ed00ce39d428c8059083e259c6f784311d32143c98a84870e3a22948ae8e6c92cf01a40328e4f00c634f444581f5087603b402c803920d1223e27a806900c634f474f888b0d9e019472781f5087603b402c81a3111e1cfc3fd852d095622ee2b584f0916308d413b488f819a01a400b808b012202346f78e991cb2074c21880ba9117019c0348e7505b20b9c7408ea11107196c48e471780d2022c0488def27823a62319c63304cd177630c85ae8b271c5c35e447980d20194340867b09a50e7e30c838326190c362b3806904ce08ec28c80cd00ca11c4235842d0c66393c74c81f508820c34251850f0d9a0e7c26c847912e2261429586f5134d11e611d851904ce01a403280cd08d618cc72781f5085a3a64220830d08e2128c28786cd073e1364225847913221af43dc83fc88f3147c28d86f513010e7e03480651c9e018c69e8519136a13c473184d302fe1aa444188850a3e223a186c069019a11ac31984331bde022c03480651c9e019c73a80631a7a033423880590d9a19a427984e91d0205e42558d2e84cf0334034847904ce159c186847084cf11e42ee806304ce34e42b38063019a11c46df88a511164dbc3338d8712ce35da133c23b088a11e401380170bba0f54219842d019a019c032805904ce0e7c7ff8ee51f3a38cc04881f5095e03842b3847111623f4c2c98d2e9163019c7ce80651dca009c00b83d5085a3ffc02c8661201a371c173931b02f2215a1cfc479004e005c2ee83d9114a159c0668471282a199c3c988b1073e22ea133c479004e005c2ee83d5086610b420f806304760334033806500b239347398e8d1bda3a4c0fa84af007203844528e6b0522155c73f866708e215a40d3920b1102480413388831adf13ec72b45dd88f208ec034806509523a2c726844503ea12bc74985dd1cc226de2b489768bbb019c73980651c9a018c69c80cd00b2083c0bf81a710ca220469784d523aa39fa23cc06900c611e42548d391d160fec747447980c608ec033806500b2177422284791d1e36ec7708f9903ea12bc80288a511163dc49eb8f47007a0a4407480770e3a1e9c3a5815b105a0024008941b07dd11e611d85dd088a009c00b83d5083e018c033806500460fec4918d391b1e354c45c888b03ea12bc6bb80f10aa235bc36486f7029601640bc84dd08f2) (q (ReplayFast.packedGroup 6 0x9dc7ff842d08d611b41ea92b70cc2138c2ec93f084ef003c13e806d00ce3e748888fd322ba3dd40328ee5021a00ec03b8059012210fc1d683ff0e9a09dc7a5883703ce222c136911684ef03342b4827687ff019c7ce80d9019a01642d393f91f6d09f600783fb00da00ec066871f0e560ffc802827d0ad211ac20f8433013e38ca1ffc71f07fe16cc036800f07f60194770810d0e861cac01d8027002e21e420f8431013e38c22d9c06d001e0fec0328ee1021a019c7cc871f0e861c7401d8ffb01220eb498e8f7110ce22921ffc9b704fb0ffc031806d026201940d388650e3a1d2c38f800f07f600ec03380591e8e3b847cc883703ce04340ac83df07c609f438243ff80c601b40988065034e1c7c395800f07f600ec066856708d6221420f84330b660ffc28c8877212626aa2d9cebd096237e21ffc06300da04c403281a710ca1c743a5800f021a0ffc7a485ad83ea12bc0ac43ff80da043438e874b0e3e00ec007806700b220b441b81e707be12bc1f187051f3609f613887ba801f01a41ff8ff7001e15ac13e83ff00d201b401d800f00ca3b740be85b31fe603b40338f9500b216b47fa81f50876214c7e587e705b24444443871c8b5b0ffc034827d00da00ec00780651dba05f42d98ff300ce3e5428c8013061626942d687a107020ccc1aa89188f43083c1d487a10d7916b613e806d00ca01a41ff8edd02fa00ec00785b31fe6146418580670b5a3e522d9c06500d23b7406680590ad246b4235847126de38bc21685b30cce3fe404580e11fe201dc7e582dd08861c7438f87bb0e5607d496f8ff48eb3009c00b88788a47198c83543ff87fe003a14fc569136909de3348470801f01a40078277053e3cea19dc56708d50a7e4298f5284ef01b4007827d00d2019475f810d026222240338f2f22221c7c3b88743007604d424c806700d23cbc1498027002e3d4c45283d90eb23c9a007c06d04fa00ec034806700ca0604420829f0a4603140f381e91dba3b347778ed50e2e44441498ef30e3a1c7c36790f70e861dc44478499026a003c088827706762694271888c911f019403480671d9a009c00b88a507b23b1c3acc58d046a095a291c27d00da0604034806700ca1d647d18eef1fae444414982d910d2148a3acc27d00da0604074803b00d2019c0328717042e1da4390874500ee1d6444d91111d9a223c7d3489b80d201947ed8ed5111f2294441c10d10cf126409a47e780d2019c9ef8f94853f1f9c38b827d053e01b40c080e9007604c406c80cd004e005c433810d03ce085c3b483130e8a4acc43cc13510e712641ea47178a9e1c5a433c06900ca214c77947e7908201a44299018853f210413e806d00d2019414f87e71dde3c74971810d030200ec3af874502651f9e13e806d030221cc42d84e309ba139c44d889d1aae22a23dccd490d6d0a7e433827d00da06040748059053e21e43dc885b0a9e1f9c0f5843b234521e6034806710a63e9a3dcc02300d20b9416f8879261e1ee44418fbe90f301a44299010853f008c433806900ce3e8c14f82e505be403c9878fbc853f01940348eef00ce3e8c0c080e90076005c012852322ba3df412e82c9058638e414f8fbc8a47079c086818101d200ec02c871d0e3e1c8c3a587bb0e861dac4168135042e12ac24c854f0a46004c27447e790e6138c26e84e71136227445484750d1e12d43f3925890b71c5c44f48419082079c032806903d63bc42b0806500d2033423886631de5210613e806d019a159c23584711082216c43c488b8e9e043441b826b0e0d21e620f80690cc619a40c0803b1c7a3f6c258886da286444242dc0cd08e211ac21780690cc619a432e901f05ce0604074806900b240547ed922923512106066847100d2019c3318fa68f730b9c16f8fc08eb3258c0348f8d0e1f0a447b3430d81b20334189427d80d2018c0368db7061a0ffc6bd870f04fa153c031806900ca35540f3810d02f605643a7876901e2085a387c06300d201946aa806d1b6e0c341ff8d7b03ce04340bd81590e9e1da43a6870f1b9a03c410b87178aa20c2a387c06300d235ec066846b0e2e00fc3874717883e1cac031806909621c3e2198d208b4f023c11c87048aaf00fc258c0e3013d0ffe2b589b486631ac41af430d80c601a4198806d00ca35541ff817b06190ffe25883310956155c27083ff1119155e37d84ee896301b403180691b6e0cc425881a31b9a35ec07880651aaa079c2a7810d00ce364c02c82170ed21d3c41b9203065a34ec6e144b18ace0cc222cc0e323750cc6066833108e2198c03180691ba10cc603180691b6e0cc40d18d7b004e005c6e684590aa212c436786c709ca0d841ec93e927cd12c603180691b9a36dc19880651aaa068c6bd84590aa212c41d789a488b3004c18589a507ff1a3c1d7c6b70f720ffa198c4ab0d9a13c2186c56b1af509f62b38dcc84e701a403386ad0bb5099e976864c84770ccc415418382fe447c03b40718a5a1fec3aa406d847603340328027002e0c3403683d5095201c40c183fb1caa3aa4257846b256e138c2b4888102fe39920c1c063004e005c1ea84a91a8901c6013801700da0f5425483d7061a099c11d80cd00ca018c2cf807109c613640d1846b030634b4698899d1a81060e033806507f6394473b8e6f095e350a038c2670d9e009c00b806d07aa) (ReplayFast.packedGroup 6 0x18c01187671afe35d468b843901e61c340fa81ed1b02358428581e103911c3601f806300ce1c346b947678862107c382800b02f201b4086800f00ce018c02c81e70ece349468d8d1d01e21c5c16c83e187c2085a3b3c1e7001605e4036810d001e019c0318059007e038c2ab91c90e561c5c1368d9705b236b2382c42d0eb1189e0f380ef0e710f8e03380631b620b646cd426d8e9a09b48a4426b821a1ce43dd84ab0e8209aa1f0c7690eca1d3c3dd826d87c605620c1c0d9019a0c5a005c1830b66002c0c1806d007606b40d1817900ce09b47998e0b0c4e1d640708f21083e0ffc7958295132d09b60c189b10016060c0d681a3001e01b413680e101d63832136c759083e068c0bc810d019a0f84888871d0e9616b4382826d1c2619242ad84708eb30334013801708d6138c1ea4705a2221c7c395889287c300ec08680591c1a3cfc1f086271e4509b6888829305b21e42005c183001e01b40bc826d0ace16cc066846b083e11c402c800b01d200ec382874d0ea21cac39184b122ba19a471586271c291c16066846b083e11c402c800b021a035c2d6882d09560f7c1f187072442392c3338e2884db060c007806d02f2159c074803b021a0334033846b083e09b421689771c423eac186c4b1237610fc1d6872d0e521d3c3ad87a50b5a509c203427d8116024470e426d819a456a135c8670269060e00783fb00da00ec0d681a302f2019c0c1876701d209ac1368faf04fa01dc4298627283109f61fd80670076043406b871d0e3e1d2c3d287430b5a20b43ac8fad09560f7c1f1841f0862151c7d484f5080d09b607483fb00b2002c136827d061a45743d0430d84fa016400583fb0076043438e871f0e961d0c416875907be10c44298fdd1ed2024498e427d81d20fec01d810d00b24fd47c28077046a1c7438f827d0e9610c4416902307be0244382426d80b2002c1fd86271fc20b24186400b83ce03a4086911105260b6438e87210e9643dc41683e707c6002a135c3fb0fce09ac3138e4684d70fec033826b0c4e3eba135c08b01d200ec02c879300ee09ac3ba874c84d7079c074803b021a20dc416826d04d60f7c1f190ee8fcf03a41fd803b021a019c02c88410fce3ebc1f08f84908303a41fd80d700ce387c70c829122ba1c743a590f70b5a20b49018e4509560f9c71b854b27921bbc72447e78d9e03a41fd803b021a1f9c42080770e3a1c7c3a58743105a04d42558867893213a2420c85328311f9e07483fb0076043402c83e10f2644443d0c8531ed11e4e074803b25c11dd6395809c87c3022c1f0476787f600ec086806700b23cc47ac87671c22022c07086271e520f8611a83e122ba0f7c96a47678ece189c794476780ce3cc401d8059052208d413e843110a63d5479e8091075a4b5488843e1846a0a4404580e122ba1c743a590f7263a05641f080c504f11d2635e827788ee35220c1c4e30a9e0fec0d1817904ee1d241fd8027002e0f5420f88531eb2079c074803b01b2060c10b93f50ece44d439584b11c8d1d2601d80671e7a3f847c780e903ce22947b48291030509de27183fb04ee0c0403382931f5e2294a0c427782f2068c08680eb007601dc38e874b0b5a0fec03382770aba3eb213bc5ad07f6480c2ae827688ff125c343427780d211fc809882b065a34ea0d6c1ad00da04c4905856b27fd06b6007806d00ca018c00b802504ee354c08687491b7610e449181ad03ea12bc3ba8da70f2600fc0218d1f12ba361a3c9c7e7083e1e84031827700da01946a9810d0e9236ec00787930e9a1d0c395892300ce363c02c8841114a361c11a8705075a36e42188d1f10cb039c04f484180c601944418d528fcf018c13b806d00ca354c08687930e9a1d0c4918027002e0f541eb84990b3e361c02181348f431e4c3a6874304ee018c03680651aa6043400088b9083e1d623bac06300ca354c0338d8f004e005c16c80f30e7222dc45c8335883e0f520d6c77504ee018c00787491b76248c0338d8f00d201946de855f035a004c4d2833512320d541c08859134e1bbc3768dc106b616ac34185df13350cd600989a500c636f40328d5300ce363c0348333066a36d442c86b7134e211c37786ed101a37042d5899b1ac6177a3c9c77504ee018c00787491b76248c03680651aa604340338d8f00d2480c6da85ad1b7a157c0d68013134a21644d386ef0dda37042d5899b0bbe1a0c6b1835b1022246442683350d6d1dd613b80630e9236ec007843900da01946a9813100b2069c6bb886503ce03c438b87750e9e20dc8d1806300ce363c13688748eeb018c0328d5303ce1d5e3b482168e93018c13b80cd0e921d5a383c03f011604340f384b101c61cb4394874f0e0e1eec13881568e931dd420f806d00c609dc2d98d1f007e01946a9810d0ad235dc3a481e7096212ac396874f02b11dd60668027002e11ac1ea84d50ad21d26031806504ee354c007806d0262069c44084af0ab636f22d9c0cd0b4f10cc19d4277801e03341fd827701c203a42d390051c663d2c219856908d5169e13b80e901d6038400783fb10a63f3c71391ad1e7109f6013801707ae1d642c687490eea095a13bc00f07f6019c13e82771f3240148ae86271ee109de036803b04fa01dc13b83ff0c4e1e4a1ffc0d922bd09de13e800f00da03340348067004e005c7ce91111fa6))) (q (ReplayFast.packedGroup 6 0x11c4031806504ad09b6031800b00ca010c1368d5927d61c5c4298d5107be0ec444f43dfa7d6018c03280671a9e009c00b83d70b3e353414788b48763018c0058065008609b46ac871701722312136c06300ca033423882578cc63572021c567001609b40d6800f27d61b3c036836d27d601940318027002e138c26e83d9114a16346a6804310a63542021c06300ca019c6a7823505b20a3c1d8806300ca019c6a7828f046a010c3b78256876343dc13c83e7116509b6007800b00ca06b4036813100ce009c00b803b07f63be476786cf0ad63b04a0080e904da138c1ec88a50b1a0c2e7648291046a457438f877104ad09b61b681ac84d7074c05d423d900215620c1c71b0da9054601f91c8818f08d411e400b835a002c00ac6cd06d9002e007806d035a002c1ef80c70872112c0d1806700c600540a88d731b2a366c38b80910306214c6c6418380c6019c0d18d7303ce05e4086826b00c6019c0d18d7302f2035c25584af1b32060c16d82dd1b223674377855d0a95060e0f3810d01b2035c033806300b2440c19683a51b221b9c1ce401580da003c0d6800b07be031c0d18179021a018c02c818309c609b46be9411002a02441d688a510a60f9c6b88d75008608d414782d90e1509b60c1854f04da0e9c036800f035a002c1ef80c701e2079c0bc810d00b20c2c04883e08617018c6d588531bb109b6007806d021a05e40d6800b07be031c0c184e7004e005c27183d504da12cc07881e70a9e0b64173830b061b1db410b430b801e03c420f854f08721f5c22f827112da193c941883084e34bbc35b426d81e2079c2a7826a8307003c03681ad00160f7c06381a302f204340c184ab09b200540f380f10e2e09ae8768158802b009c00b83d5083e10e408680d900c601646be941101220eb445288531ae235d4021823501e60b6400a87390f621f0c0fa81f326360fbc2048d811af236142d185f52785060e007806d035a002c1ef80c70872068c0bc810d00c6060c6be9411012209ac185845703ea12bc39c82d910a635d2135c1ad0346002c00794110d9e13a4251806301ae25c44d283e7095e12cc25686b7133636042a586a70761060e036800f035a002c1ef80c701ae009c00b871712e20f9c25784b3095a266c00984e90306107c22883d71342178480e87370a95060e007806d035a002c1ef80c70e2e128c4cd886f02f2043402c818304d6004c4d286b700c60b9416c82e707c621646d989a70b760ec20c1c06d001e06b400583df018e1c5c4ab80f103ce10e40d181790262216c10b92b30eda060c3eb864908bd09ae07881e707c1031e0d1817900c6009c00b826b07b20f5c27184d9083e031c13883ff1baa35fc13680ef0e0909b608680630e0a079c1d6843f0122035c031805905b2189c13684af0f7a0c346ee43ff82f2068c1358027002e0f6427184d9018e09c41eb841f021a035c03180590b66348c68b8091087e0eb44d881e71a3a03bc16c862704da12bc3de8d27061b1c34203427180ce018c6cb85b31a35031e00b802707ae107c1ec8499021a019c031803f018e11646b940c7807e026c00b802707ae107c06b80cd00c601640638d7f1afa11c421f864904e20c346ba93110f2607d40f98d811af2152c3b386d10dde209ca158d84861b018c1ff8d8284e30b641738d750cc23612135c1a302f20434033806300b2009c00b8633011600fc1868dd51b2e35fc21f83ad03ce038c063841f07aa126427184e5026a09ac3a0874b0e0209c441b430d8c66068c0bc8759083e0f2c4d8803f021a019c03187a11ae63654071830c8f4300fc04d806300b2031c6ba8d7d26220b643c981f51b02156c00984e909561d9c3d4931b1b0a4dbc6c1479380b200fc045810d04da1d9e395809e818f00fc045810d03ce038c06384b08c67068c0bc810d01ae019c03180590c6616cc3ac8d231a2e346c20f8091087e0eb40f389b11a3a03bc16c862704da12ac25787bd1a4e101c2ad870d89ea151a319c1a300c635fc31987059b5a214c6ef463383ce018c6ea843f0122019c6cb8179021a016407782d90c4e440c25584af065a0ccc6ee8dc51a76035c373854a87bf002c0d681a302f201b4086800f026203340338063004e005c38283df07aa0f5c20a84170932138c26c870d1b2e35fc0f387671b5a18cc16c80ef1a4a02ec0ed850b1bba111425788b68ecf0f7c00b802707ae105c1ea84e309b21c342bd87050016036403187671a4a214c89a85a08e1b003c386895712a612bc185470d80d2019c3864767802e009c1ef83d7082e0f5426c84e309321054382800b035a068c0bc800f00da01a403380630c661e4c386c44f08a225c44d083e713361784383c62d0bb118ce01f84f5021a35fc0f381350e821d2c3ad85ad036237742858d6887bf1c1400581ad034605e4036810d001e019c0318059083e10c438687670c661e4c6cb8d7f03ce038c2ab80c78e5a1cac3a7826d02b2031c1ef87068f2701b401f800b035a068c0bc80e710a650440f38717239118ce00581ad0346003c033806300b2349468b8d1b087203c438b81e71a522474324865b0c660b9c695476780c6022c4298d288e1b10c4382800b035a068c03380630e1a022c6928d171a36347438b8d2910de138c4528d19051e21a2386c431083e1c1400581ad0346003c036813101ae) (q (ReplayFast.packedGroup 6 0x126a66bc52b19ad3556248816b24f126fe4df8a369aa328d4520922d1a9f1a2c9194d0580ae098a67bccf71a0935363f89034832f065c6a5c3b5083933de28f8cf69a83410445c4d2f88ee40ec85793849a4f147c42c4d2594e22f6c9bb8b4c9583069c278499b8fd21ffa470c01f04c50f6e3f4922c832f266c04c840d0172065c470850d03760f6c560824100ae34ea560c8cd0172026416982eb1a4e0b0410d92b302624cac3448ac109422d62560c7e1109e1adc5b448e183be0774288849511c20b4c12080531a75238646682eb02060b04560801d0432052a1edcd25032e10340dd850d07b6238417a92c305821aac99543db81722d9469783db05a534be69386fe87b70a7404c840304a6090469d825b16d62d9c5b0926b0ae60f6a693c2eb05821b0499548e18172349c47082d29a4f1bcc4db809904820b0469d82f704b61bc435586a706ca17ac5b18a6126ee2cea470c6f305d60b0468d932a919b009406c82c0832f02e42068099054e06f4155927f25ea077428881310246061433e868506f207f4693801700ce052c0cb835b073a1bcc46e890311c223349a292aa9a4f00d44a9805305a5349620680991a4a34bc05c81df03ba144409186fd1a820074693813d0582351e06d822e9a8334ec0a582191a81349604c840d1a5e02e40dd81b71a820b0469d82eb1a49350e2ac90910d79350601282410f560b4a697c0b9054e06f4155927f25ea07742888123030a19f43428d2f06f21bd437e939303fa08bc033839d032e0d6a507c3e706ba0eba4cdca0f133534fe86186b70d1e2eda4cdc99b1455031e2d580f3018d32463f0884f21851c5e38b8c909a770b0406c80349a6f185c1cc471b8d161c6c893499b8a221a141bc838105561254950840d053a100c69b8d3b13361bec51e8a43147e49ac30b881d10c21b5c34586951769266e2068d3b0702100c51e8a43146e266c519881d10c2449a69ed26b0c2e207443086d69a77026420186f3071628f444a8035079e28e45208a29130b15cc4c2903a9a6f1444342837907020aac15384952542103404c86fd0dea1be4697889501ba0e245218a37148228cc51491271a6b410c81d4d339d123a543698e909a6321248614c8b946228f464588471486430c52049b18d2e0e0c4d84d2f819a02c469380349a5b18649864d2b83f20372693c3111a4b015c16948d78016235a691d239219d0f6e1ed85909a434a1c68fc8470d79347636086869a371aa42744a0f941e28aa68cc2eb0631345e33285a09a2b43cc1694c8b8fb6207c24d86730c01283e15581c5081a026464583cf141d322e201829d191628f42b98a38991728f4300882110124e5c51c4a0f912a00d24dfc213138d26de12382f3058126d608f814c936309bc03649ab8482098a4d2cc5d0c3e318a4d0cbdd0c3e2faa4cec2f70c85266e51f926b1485265e81d8b529323430c2b98985a47218024bfc057230925ee07191c692f307bc878433981d20ce24bbc0ef0139054607181508bbb1a4c2ee497181da4f4a4b6c08b2775259e02f9312867b03b419e485581da21524b1c10323f92576020809e92af185c9c7495385de4c2a491c1ff263d247608a9156923300fc04e48c588fa4a12421c0f1108520fe01c883e86170814185418583f6061245cc383217d22de105917a916b07fc8eb483780ba20da459c0e1014118ce1028632915301149d548a5840a4832450c6052145227e179904e910b221444980bc913b0ed420b489b8832105c01983c124be0afa449c01f082d223e2bb8600911b19cc281488b837a144a444c1bd110f1444342837c910b034415d8033082d220e17b80dc9103130478d487988a6154a43bc09112f240d44c54875837a0ffa437c23f050921b6190835690d348cc81a48678f9a20e242dc2ed0515214e017801b04c51cd639a8001001a485a420c23f0511209e34185da8fcf195497686bc8f8703ac00247a98d0a0d6a381c2f70c0e1902002c0050e051e8610586ef0a911e4e29e92a08edf014c0a647599ffe40342fc8fb68e831a6434786951a211cde38b8c8f0c2a324a38bc6190c2e322a387c6af0af21752385c0ff06311c161be82c3210d0ec601c83b08ceb165c9bc864e8c6704b49dc44b38322464a258c0f5242912b615682d084c309041304459941e01d456443ff890e14421f1c687221e161401a41838d16060a1f0c24721350f7e2cf86c90be50ec607092e100ed0d767af82930e1d0ce60f6817f21da0d72185c50b0a910a7e2c3840f0c1509b608191db045d095e103839c835b0abc166406d8c321b5c42f8799101e0ce433a85b080b303fc0434043810a007c83a400f8d1a15c49d086b880170194031800b035a003c021805900da26d46a5406d80ca033403683fb00ca26d4760406d88e20a7c3318ec280b3010c032800b001e01b40988067041e095c01d83fb030209b420f805903c20c2c7678ef91bfa214c258886d1dad0c2e03280cd00d2019c23886630cba3b4477e85d90b56228202cc26d0b66107c0c080e907f6019406b806700b23b3c77c843110a63bd476b8091087e0eb416c91110e3a1e943dd840703d207ac27a8eeb1dee1b9c2a4426d830203a41fd803b00ca03340338027002e11ac7678ef907ae16342cf830a84af01b4005806500c609b41078043026203340f0885b1ab2) (ReplayFast.packedGroup 6 0x3af619086a50d0d3abe5cc8ba717363abc5cf4eb78cfe176a757c51f1d4d3ab684990c286ff0c841bf4eaba5ee4e5a754c25320993a9e73390e11d393a969cb936910253a8e14285de9d43015c1ec4197832e352a74fc38125693a7630f86930da9348e6918e668f9348c43e4842290131fb440492f29d370c741be4e4f8392393c1bd4e99853a48ba74bc5250da916be1f385ae832f1bd40cb45af8b5e1aea74ac7fd108916be426881b0b5d3a162b8868d20992d2e3468b4a9d0716841e7925c91df184c2fd90e11bb9224e3f0908c832f065c44988ef14423a0672b81bd11121444342837905ea10c41e782bb03ba375c01293929cf70c8473ac6af06b539c6286868691df1bf44774d5b81b6089a477c8ef032e356c37c8b369ab723bc0cb84031ab628840de92f511121be4288829d0d0a48bc1bc881d070221845e78bb5224e2fb26adc6f917ad23be0cb8adf1126065c20188ef0dfa2b945108acb1ce22b6497a8383108a356c56a48ef9cea23ba73bc0f90cd539d619088bf15ca28840de92f511120de456a829d05ea0e041c4922f25e220748528861224e2b62477c3211cae28e447781bd11120de417a838905764bc400e8dd7815e07746eb81de9ce340ec5654e6f97a2187c5e44e6d88524e342ca4e6b87824ec2734c5e11cb21764335870f21b9399e2bb861f0bf539961ad839c9cc306f42ef867d0a21224e449928e9cbb01942694d2f809e02ea0cbc6f9032d322e731839c832f1bd464581971a5e1bf451b4c8b832e34bc51e8c8b032e34bc2a78e611c9a3972731c0d1061e105c167801f017539765208a430d161aec42290411cba28a41c18ddd224e184c30f8a33147615e42f08e549cbb0c841be83770a1a0e0489386d71466187c72e8a3a9cc3065c6978a3d032e34bc52081971a5e28e45218e5f8ae6163c82590c29cbb1abc269816709e5396e30f86d69cb315e42f085a09caf12540e2851099171bd437c8403032e34bc14e8c8a9cab1ab42ea4e5386424b326e2cdc517cd39361dd84169c8b1a141bc4deb94de29dc538861f261934be0de85110782105a0cbc1971112065c72290830df21bf4697841d07823932697cd2f032e39146f480991ca60df41938329079e37aa729ce451bfa0722728c6fd09d1393672684e89c9f07248e84d2f8dfa34bc5184e4d9c9a080c1038d6706f939361bb837b0cfe08042694e498352140260ccc19207633ea6a8c32107120dda697ce451aa21bd437c8197080639241c48a371486290451a8d2f1451392637a86f908060ddc18e8321147a28dc7248573148228d4521868b08ee42a46b84e4997762f5c5ec8d2f169135460cb8e451aa20dec1be832706421bd41ce830f083a23841664d6b88ee35aa6a8c6f91c8a06a437a8a3108063542723c37d06ee080c0e44e3b8f5638ec12c82cc9c8b1bf404c8197081a221c37a8a3d0386071428686f9112a290c3d58e3b059a090c1bb838120ee29041cc861f147638f635684e89c771eac01a80b7059d38e635486869c5f26445154d3b8d5a177a4c8cd3b079a37a41558991017235d26d6c6f909e135d604c83b5095200d40dc81de93230f2c14e8403147a264437e86f70df636b26a6c52b09f9264651e89911a760a742018a37147248bc51a88251a9a28ca4c8c9910556026469d8de9079a40e41539083053a100c26b8e29065235546ba86a90d0e15bc51e8a410c02208442488090d6e4e5c3488b489c5302646f54e1f827245da6bacde9210613646fe814501320ed401a8329025e355412b837893230aac69d8de90132387c81c83cb13220a742018a3d1aea138437b8dac9bcb14ac0c14dad9482290c6d68de49aeb34ec4c8837306ea35d437f8e290de248ac3448e2e9c6f146c3cd4e2f946a28fc51b8a41145a1e6c28d8a329c531b749d8841c9aeb34ec51e899108061bcc6ba4991853a100c37a86f9079628f45208a43132228e2667c525199d387e00f841c9c27208440493969a77121c2888e13081a026470c81bb036e387c1e68d3a9c3f02e44668241054a0b4c06e81031c3b12a49594e19890e14447098a2a9c2f11542ac4e13881a02640de88951c253856005894c9293002c4a44e13838a384615583cd0069383635a86fe9c170bac1604dfd806210726fcc203073537d63f592609be700c400f814a9be3433c5f04def8b3e0b4a6f6c1a903b937ae1da80349bd3009c20e4de79a921af26e9c4771ba53796300857317b249ac5ea4de3902a20ba6eec69707061b5a6edc21901b9375e10f814a9bab19b435b4dd39922126a6e6c3c30839372e1c58dca9ad715dc3468d6a9b971aac3784dc98d4e177a127c24f048216826c6cb991b1a2e82698cd911a62217a6e3c201024a07226e2c3831699370e3cd8b7a9b6704142384d8d9b1a2e9a6d7d26b1b5b1a2c91d4dab8e2620823eec7dd0939368e1c081a906f136862f185791af1367640f8d99906219326cbc6cf1aed365622a864c9b231a4c30c86d49b1b2e8c4ab8b9a9b0b4ab4327828f0b61360612985969aff11545bd4d7d820e0c626baca371aea290a6bdc38906b135e635085d4991b185c30f8c8c9aeb28d44ab8a3e9ae7185c30f8bdc9ae311dc9c24d4f88ee353c9c24d69806a0ca46b1c4910d0d3586269816109e5356623b8d592459356e82091269aa335445214d59a162))))) (q (q (q (ReplayFast.packedGroup 6 0x168272ac59d04ba41dc23984bd0bb62b8c56987b90d161a345f0487f8d8e1bfc1e383cf012a0ac47d481b50bee065c72a887f1cba19fc3588377073a441417c8f849cab1bfc2fb81970d8e1bfc1e383cf012a0ac47d486850d02168433e85f709e612f425f8e65086a197472a825d047e0d6c7c2c7591a4939960ea81d31152069a158c2b1036a06f42a442b18dfe198c2cf8599036a02541e783c70bee065c21a80af1cca0d941908f1d0562235c7de4f1d868a3e12732c6ff0d8e17dc0cb859f0b320f3c1e38663086a02bc2f081b5012a39948278f851cba19fc78e4e5d812a3d9c1fa8e5d1f79413e0da809506e21a1c358839d01b20be41588fbc9ccb198c21a80af036a02543428e651f0a3c761bb82b11e8539960da80951cca019c17c8f1c9ccb0dcc342867d036a02549e78fbd00ca03647324f2381a63c8a740ce81111539be5e58bd1179e39bc0c1501d8126026406593409ab3100c6ac8ad6a0330e2c3558f8510d9008604a80211fb13ea61278f429f0b019c1f08f799f4a0dda158c02504a20ac406e4f43a0323ef279dd0750bb13c763318435184702bc06e4997812a00ac76149038d161a443468c228f9305c41aa46c789d217de2fb84d70bee1bcc1e585f70df211a47bc83d10792151478e8f4320463b3c00984a309524d747de8f670d8e400a2fbcf7907a20f241e589970dea1f2424286a909b23d9c79d8fbf1f7a17dc84889029e7723b44758fbc8f930f2c7bc89970dea1f2456890a31d9e3cec5f28bc31f062ed279dcf3b2086413a79dc4a31f511f265dc8bab17122f2c5e78bcd16ea101434784510f91265e4cb86fe9d9f114c22a8b6c932f0f441e483cb1f0a407424284d91f7e21fc56c8997159d21fe72c887f0d5a41dc7de499795a2113c4cb8be517da2f0c5ef851f1e75265e8548553100621244cb90cf1d9d42a6572851f15ad426e5f3851f177d40761e58ad9213606a4278813f21724cbc0ef4f8587a20f241908f85090a13643588e631f7e3d9c7618fbd036a40727c2c3cb15b2426c0d48f8509e1426e8118ad1159e113c84d8ba9176210144cd50a397662e445e08be316fa10142278f56a1372b5c6fad1410a3637d2849c405089e266a848cae115961a4435b884d109e1c544038ad120e7114c32a83a70ab1413e35b884715be1fac56a8ad7206a1014568504b8aee18542fe50438d221a3c5a1499b8aa6266c280502997662f044f89371169d3d0e81190291e861a848418efe9e872e445e08be316fa10147a15023a0462f1428d8bb6a0532ecc5c88bc117c62fac5ee851b1e75409e30b90292047149428f8ba884cf1144133501f81ae40762a484789e3b2ee45d58b8917962f445e684051e39406606c82baa02b0db4809c3550d65404669b8ae4a01f3e341bc8ff383fa076a18bc2eb01f20c5a6f8d0c31be13f763f58adf15a2412456b4fd986f20dec04b8fa49c6f1a3c71b4fd7812a025c1bd4fa99f523dfa7e0c4851c713efe06580d3045e4ce27decfa5006a3eb60dc8ec29f573bd40dc8ef51d9206d40b84fa99dea06d42a34fa5864e0ca401a4fa381224b727c7c57f04a12216853837b01a2221411781dc9f1b076c0ef80f7045d3e1609f81df1d8642e400e80bc9f0710147ab4f8185d60aea764c32107161aac764835e9eff0c846e5838b0d5622861bb88a10d0d3df609a90e5042d3dee342867d07160d627bcc487037a14547b8c3cb11393da630b89689ecf0c9c2bf86869ebf10144ab4f578a3637d481a4c8388a6113c6414f558d2a50327a8c5770c3e4af49864f4f8c2e19327a1c44f20413c8634586171e413cf6345851f21293cee2028ea69e73219c3264f31a46220ca797c52b12d13cae97790c29e5318643264f27a0ea176a791c0db0416429a77fc5790bc63bfa790c2670d753c7623e852b257213f2781c52b0da93bfe6d085db05f6190a6a6c47d1a993bae352832106ee0de41f081b503723baa77ec1311df3083c0ed4ef783523bd6190838b06f13bce190838b06ed3bc64448e8111353bbe01a832707c512d625a87e50fd9264637e89909bd31be45f2499193223bbc20c4d7582de134a4c8ceef11de065c5df8bcb15be264437a8be70a3e28f40cb88ef15be3bbc1e68de901724e04168865f062219946ba910b046608fc7258fb11f8e378481682e723693bbe0cb8875147a23be37c88ee999f147c6674eeb86be21b41b081709daf0e0c8934ed5827e13c2768c6af0b0a1a1a66cc52b0a3e3362767c68b17922ef44f6851f042644aa766d09121853b261f083769c771a0433e8e3a91df23bc6a54ec79d8619fc2ef8ea307c20be41bd4ec386fa0de417a82ba9d8315cc9cf4ea9889e154a731c321273938ee14085de9c5f14ac66a4e1990a6393a691c68306ed23be477889d032e21d45108197090e21d4288840d0386395c04c8e1911ae38ea4c2c6ad0d0d23be477819710ea2882477c8ef032e21d452048ef91de065c2438511038621d4717898499170c841c38376930b1bd404c88951472290c3d585730d163aa416648ef832e21d4520819710ea1bd452184870a223b0472686f50386100c51c85731a4628a451d89851cc6322c1bb867f0d060c9c4778ea2930b100c14e89849d83065c43a86f51486065c24388750806348c51d8e53082d3afe28f87ed10be496c6d1cda32199) (q (ReplayFast.packedGroup 6 0x4e56f91d50026147c25286a30ae6185c81384770fba21fc3f5881f10f617f40d4829d1dd60df4565831d0d2e20f243fc83110ba193c1d086da8fbb185c2b9851f10fe275c5658213064215543ee8801035224ea813c4d715a53bae351832106c243441f0837c8027004c56b4aed8612193a43fc4770932147c34b904f10ba1fac41e887b063a06a443f493b8fd64bea3eec997214e0df48eb8131053a11cc3ee91b0894b12940d486f9002647545708ef115ae2b5434a91410fe2218c45c91270daa0e0430b8eeb15d91f8649d8554894b453c3798013094a1f848ea4ef18a3e45f23f0c7e106421a942728ef08fc3408c37c8adf0ae62b5c5658ae115aa1a5c45c861708fa217440f883d0fc246c2252d1d5094a0c8481383831595409e3798013094a2b7c8ea8329064205cc7df86f920522b7c2a280db019e11c43218acf15c211548135029a046151480c902906c63faa814c2fd06c64cd481451d58de62b92853c1db1f1a036c0fe90a6894b129436091d6894b004c8078ec3006600bc2528496a36315cc2fe489b9ae618545f040138de606f4009889b0d46123428a91d7082e0ca400f8f4309ae137c0a5489b837a46ec342837d2362226a009c1bd0de64754351933d25ea123429f85190a2a004c20691d706423e9405a901923924b940ee51d7a6523b0a8eac1bd0de60ac48dd8685090e124c761801d07b1226e0de889b0a2547462068fa4a39304f405a81dea38f2b949518ad4a37706f492f91b19e46152a8d6d3790ca946a622a93daa33b03f40f05187a50e36628c2c5770d3618548bdc26f0b6145b60c3818d03b545764cb8ec306fa0de400e8025005e0bd4995838f01ba121c6eb487f90fe3b0a8abce6b0839453e1588adaa22306f49a849d984262762881c131094143de2278df49de33b0c1be802f1de13ef61de83f89de300cc24b932a9d0311442114d25a51a1fba389c1db03ba01340a545f785f64eda15dc05704b90ac638981bd0bee0ac437c82bb1d02146400986c91a490aee15887130de606f42fb8ef11e460aec7de50f188aa1f9a858c68f24691c4e8588712a1df0c243f350b9a172154a873c48f1c713ea637c8bc08fb3193c4188fa9105d1c4e3ec8712a1cb123c34350e38c2e3caa870c1a91cb93ea640f90411ea11f663648ad90bee2b4c7d48ad70df211dc24d87d90fd22b9428f887b002606a46924fa995a217dc7d450dba4c642327d4cad915ae2b4c7d48acea17b113c85e913aa1a714946c850b9900e20e2858c6f3056142be1848a56a1533d0c851c05103bd426e30b8ddca1270d141bb4fbd9f7a421a848c4052705421e1be929d06f10aee0de85f706420aea43fc01d005e21fa7eec1a324911ff63fe882e9a4b0f3c80e8d24856317dc38982b11fb9413e30b86970da940661ce90a69fbb06f415d8fbd8d0a227428a42bb86fa0de417a82ba9de306f477885129f0b12347934ef98a324bd274dc1a91df1356617d82848fc30a7474d4713856217dc3898f850fc22e4c5bf8ba5178636345f247e1856217dc3898f8520322b5c5688acf08ee356489d84050fc24d0c5a64fa988ee113c6ac913b080a1f6c84d92609f0b2d1c5e78b9b13362ee26c6c4771b1935662278d589d5f1f6c89d4d8d889e10146acc49b08461f2c3ef499b8d22434c89d4713856217dc3898ef51de606a437a8f850a32266c56c8ad708ee3f7440085531d9e2b824cdcb8316de2e645d0909317351c4e19082b113362b643898b9317da2dfc5e18be5080a113c6b8924308451c4e56b87130fda2b9456f8ad1080a35c24cdc5f717062e9c5b78b9917422e6c202851f089e36347578d5913353e166e582f705753d0e0ed81df01ee02f2777c167066135660d485e11ab1397623b90489cb7114c7a742bb8576395600e803307a935667c290870b4135262bc92ca91cb146474e487b88ee4cfa3dcc06527fe002c0d3887a8d8f14f497a42b195c6406415886c70f721e4c1e78f850dea40741e388e51bcd34967c285a1078e42247de47b985621bd480e86c7079e0f1c69287b891cb11cc23b8e3911ca3e92692c6a90d021a0c2bf85791cba3d0c37383768f732b8c0de86c705621bd480e83cf078e396c80c836503521aa43dc85a11f52097472a823f0dca175c6928d590eb11ee636382b10dea40741e783c703721aa42f888d71a9119c633b86710f71352677786bd08e6352280cc5f715a5396e764901902ce0db272ad14b04ba127e193837680db1a5c03644798b26127a158c6c70bee0f1c1e782b11cb611e47c285a1210e1a1433f8f1d079e0f1c72a84331cc93e16341857f1d8511e636386ff078e0f3c1588e5b0bee16643318f1d08f20d943588e5508e62b4c6a486bd15c53c762468515252239960ef87f303b9396e1bc837b00420c9c7a144798dfe178415886c70bee0e0423c867f0d121ac41be82f5073a07f40ed813115a612843ec87e12082213c35e8bed17be396c5f244798dfe178433186c70b320ac41e783c70bee11e472ac68706de107421a80931f4a035c06c91d288f312446eb847890ff052c80744798d0a3b0c012837d07c211cc1c084bf06b64e4c0ed813115a6127c3ec87e12082213c35e8bed17be2d445f286971cb50ac636383c7012a06e415883cf037a06d42a4847910fe17dc1b286b11e3a395223cce8308f2) (ReplayFast.packedGroup 6 0x41241da841523761abc31c93e923dd46ee37e83b5082a453c04c864501b200d40dd91baa09315ec30886fd0e16221c84f82a104b6096430990490c8a16f48eb520380ca035c1cd8354a3af1abc37e91d6a3df086c01a91ef037602b40ee51fd8436037405693a8a3df47bc06e51d78df62da446b809916ce1af49778301059e02b406e91d7082647be0db8539006a476e24a8510a3af026420a83c123ad34fe9778d3ea3af0c0416780ad01ba379429dc53b02da134a6f2c30914ce29a46f28a76a0931bf437d90488f930db43e451c78d1a338a8ddc55d0a21427e05c938108220bc418c80cf04464ea2385c2d1059a02b429ac2f106310a8644383970dfa1bec2bd86110bea096412d8365213e0ed420a914f0a6a0a8431c82851f3a3edc7f68fd304720b94164870b1c6646d46df514f813219f424a803501b24fa432242a186020b3c056857b0c22221c37d825904b6427c1da841506ca17d429a85a30c720a148328f9d1f6e36fc14982a0a13f026484f8413229e12548bec035124b002c492514f882602642bd85350c7216ec343832b279a008c10d45358dfa026432280d9006a06ec28885350aca1acc9e68686a13f1bf42bd841500620f0419586870b7617c2443c57b055e183484f81bd110e0dec17e86ef0416474a84fd09f0af644a615790bba77e1842853cb91089e2df2637c455190631ba852c383225942865f4830914e9427e2bd82af0c22026430680b9079e4e0420782d105e2197c12c8319019a040c01a81b903b9140e5db847d0a05413e1be8377036a4412824c6390be133e605682ce998f1bac3434cab99da334c6558cfb19f2149434a92ae982b185c84c411b80261bf408d4521998e4a7a08dcadf0a422b8408d8c14a0330e841cc4fad87060e627d5c6ad0bad230e00588c29eff06f428a400587f60012404c80920913d961fd87349e4b0db41aa4efd81a2033c1ce4ec59b0e3b147ae8f651eda08ec79248bd8a5622f2775c9030d6d3b1e177839c9b331bf40094cc7a57646c260acae51a6e265e1d090e2917f1abc2eb48bd88fa427a442c53525e920f64068d988fbb0e2406e45218a422b8a376c6950d2e3052012c38707120092290c6fb0025147634a852b08fa487c36a4025932e004c0de8ec3214a009406e44f788ee11f4663446588ca037208dc6f70027453c56c8adf110a45f400987dd0dda0c8408d8ad715ca2b2c1c18d2682371264255857306420c7456b88c1117a2b2c08d903b0d22084c423884f10a2207c41e88070f4615542ac85190a42147427b85fb0c2648ac1c086f507522b841848b168ddb004c44287dd0dda45f23eecf7f0fb92216009832122fa221445f8eeb15ad22fe442917d00261bb619086ec910b004c34291bb00261f7434281bd24be145477e813f0a8214649aa917d06420c9c341867f117e413c4428e4d0dde3b1c56e90cf109e201c2aa821313ad3dfe26c8fbf06420ca4193868510ea06f428a86c70a7e429c80c814301b2034401a822f081a02f40ee4efd83be10c444e4ec9837a0de272fc52b063d004e0098ad89baf1a540aa88b9225212da6d1c6ad07c52706345831f0d751f9623b831f908e21143f590411b4613fa08dcad515a613644eb401395be004c8be811b063e13644eb82130fca3b24572868b0a3e44aa3f2c4d913ae084c565903b109e201c2aa85590a3e2b94567845523b51d8e3488eaa863f45f472f89c08237004c8be8dd702363bd40d490b115a9046e196857309ea408c572868b15aa3bf423e8fad224e06a442e885f1d8620f43f28233023612dc18f876325c5375e009917d1dd6375a77ec38106f206a48584eeb95aa2b2c28d847d207642c4422884f03521f8c40390a10aaa42ec4eb4dd7802613d48be86eda3de2b4a009c0130dda375c24286b123ae06f456b4ec989b23b226ebc6ed00262b5c77581bd091a4bd41bc8ec30a2a14fc1c3801d004a00cc20b8dd725e11bb63768fab15ae1b440de837907022b5456992a91dfa471a009d1fd0da2004c56b8f23837a3dfc97a40138dda47f43688ad7002606f48438f230a26065c37f51fd93823eac56b8875037a1b1c7bf4fab93821bb656b81bd0dd93dfe29f90868ddb0de4243887523761bb48eb4ec99d923eac24284c51efd477e2028ebe9a6b34d445c49c193822b923eec1bd13821a1419083292376497c28a933d0a7e406406c80d10fba21fc20b801f1e8602f40cc81dca3a3123c966512d8a3e21ec89690be9383453c4e086c715a645f48fe86a915ae2b7c23b91d123be2b2a8e8c5730d2240ec423883d063a0de41bb81a9053a47428fec38b23df2b5c4cd8acaa3bf3bd477981a9053a474468f51db8dea2b828eac7a50e5147463f5881f09fe46c48e4c5190c261bc258bc0f30c960b743c649c195b22b4c8be89c1162e3bd40d486bd108e1fac56a914115ad2c5e82189c115ae2b2c56a903b0a362c5c423884f02621fac40391411d373a6c2aa49c1837a3bd45658ad5138240ea8bec01315c5457623a8ea4962f1aec42387db2556127423b8b16a09f06f4243915d0a2a0f348e85029a6d620ba813c0c90f2a14b27d6c69508fa14ac90f86d89dd700bc7d64c9d8a56327249dc0b503c121fe0de840d23923e923eec22f0e25004e0098ad8894b4a9c36c42b1a24e0e8c2aa401385622b6c00986f915c1))) (q (ReplayFast.packedGroup 6 0x1ed47758c991986116422784008fdb318c68887ed1006316c81a855918fa113c652450398c634443f685031789344642487b50d7a32646738cc3205e3442946d291015a024c9e088d7090e03740db84a9242a144292ec1b70432076a4c9c993134e496632f82cc934f0bdc1608657049d264e2bd86570b4126064d389930a362602924c2930f19487e6df8fd324170a4c7ce517d8d621244192868686730ce437c917ca19311f429590c897ef2fdc36a51d59e9636fc7728fed1fa608ec7ce517d867218b415086070552221c2bd917d0cae197c32e85a107920b1c1fa80970bea12a40f081df03f2411401180dd043e0db48ea517d86721bf415082a9110e15ec8be85a124e60b1c02b83d507664c0c84584e909e6487c6fc90450432081494283651fa63fb48fec3a51e9545f632b8338a1a314640c143318f4215242a2820906612fde6ee8bf90a3e2fda84fc6b121a13dce35e8bc504ee2e9a106c4e909e605941068c47072d3ce605c843499571a141ab4c4789e649ec2744bf587062fd25f9cbf31956217462387db22763162655cddd18012fce5f990c298931f6c62d913b189117364f3852b13c90ce62bd85cd0b421b2419c4c45861229aa492cf8b27ca369a19cc2a10c0e0ce479c833905420aa41568cab0c0e17342bd85a1124a221c2f88c450b763dcc243936c9ee701541ea8d3f8656443a19cc2a10552181c2e6857b0b42249419c85f1211616ec24586870dfe15ac9e64cab8542181c6558d3f1e7306ec24a85149a7f32ac15082a90c0e17342bd85a1124a0ab404b8613110e17c462285bf00aa34fc6f283c906da480c01a4de580aa052a69fc0550dfe480409f83d5076e143c28c8b6903064962655c2a10552181c2e6857b0b422494156809706720c9400d80230be2422c81c8d489887088437f492581720b4c8af8434867315ec2e68c4500aa1684150809705520ab42f885bb0b7a184c4438925006a0f1c1db83c906720b4c18c80cf23fa15248be814b24f6497469f8cab19b2427a19cc8870542025c15482ad0af617342d085f10b7a16fc2dd8925188a015401a83c9076e181c30980ad058a22a40ea81d701ba0ce48be47118706300219ecf731b7a3e6c7fa9003007a4f9419e43398dfe153c492832d2416052c0b18f39249208340cf8381208e310c19c8de5178613ec7e64339833e1c446de83391dc549262ae86fe9e7334fc5f64c45910e0a842e6809705520ab479c80b3015a181c49280dd006a0edc62281b70a29311644382a1012e0aa44928c4524921bfa942c16d24f1498e6238c59187e318485e8c2ea4c3325c2278cc0a493086c0ed4c45910e0a842e6809705520ab42bd85a10be23ce492485bb0b7e16f430986ff016606a4822820101ae080c1af80350d0a0f24905925d1887405435e88470fb6310c24d913b08ea312a621cc430a3a311292ecbed24b31af442387db18a642346244f398552025c1698319019a3ce2924c5cd0af616841508097055a17c42dd8887016645f25f9cfad108e1f6c5f9913b17ed45f6195910f22f948d6352908ea45f04840918686a44304ac68e46ed8d161bb279cc1e104361bfa361c56b0dfd173679c82a1058e15ec91785cd064a1a9491a86868b9b3ce42e682a1245e0b1c2bd86c306c604dc910812d03bd48861b1813724421a1a917cf3905420b1c2e6836d026e475e0d181e09a7f379469f8b669bcb42846f28b66a3ab3ffc8eb83ad1fed423e19283568b9b3ce401182a1058e221c98186070552025c2fa8645245e19f42dd85cd1ffe38cc7e98ff701ca10fc1d691d523ae107c847523ba0ca087c042522f85423ce4163922f246b04b4919c12303bd48c60ff854aa45f0a842bd82c71e721a1c09092218256077a6edc21f1bb547be0fe839a9e730a84443825b055a025c79c859f23de00d403380d727d2495c35086af06ca243a90fc1df241a4b9a8f7c5f50af6221c15080970552181c98182c71e72167c01383c7076e423c8f785cf276e443c1a083b30756475a90ac1ff03b548360ee819903bd41268248bc4a41714ec8fe51ef87660eac2ed86a10d5e0d948ebcfff1fee3f4c7199005087e039421091d4a11f423c23485610a1d475620491d50145453e46b8034a11f11a423680cf23f940565e1851d18a13ce615082a90c892e367fb8dbf200a38cc1fd883e91a72f845a9937714ed1c2e11781d88543221c2bd861101321c2c2d083b500ae0964150862d0c620a1c37c8b8d082a197c16788d3015a00d406e81bb092a144429f91c1041207fc9e681db0d0e04dc80a4b8d8cbe4e02487c0651fda3e747728333121d26c6137908e854315ec38585a104b2015c30883b5054202648eb914f0dfe26c42bd86a10c724fa4343803502424f3409581df0a2207fc91349b1854215ec308870b0b42015c12c91d70dfe0ed48a784110132100c30988870c8a417c06c80db059e00d404d81bb0a22152c3518687064a2d7c8f78b671e722cfc53289b1171947be5ca8f3917d5475e1da8099082a4f049c082f1063203340818035256646ee08f81dc8e17167c166865b0e15427e84f91bb03062dfc5d28b93217a2f0a8ddcb81178a2e5485e8ba6a13f2f3c0c18bd0a02f0f9c80b4f3988a63ce4213504997a22e045ca8ba7204642f2150c57b0c22026444386fd0e16096412d909f0542) (q (ReplayFast.packedGroup 6 0x2f41e586fd20ae167c15e80d105ea0bdc06d82bf119a0f8455184e8954b3bc456c4aa380a202f4219802f11522a8c9089045095613cc0bc8fdd067a1d4c0cc8c2915c91d4e0ed91671d6a3b143a980c70892312c52e4aa38a921234545c4c32655249632b92688f6b2cac5848b1d16222cd42279016818f1ed44924005800a0b1c2ce80c725223dc4150c2a10c19234e2a2848711a51cd61ea83b3188d16ce1928034818f001416391bf0b3a0b242cf8259015a02e40288093018e0f2439a903901b216cc540c6470cd51cd637e8c3f09e21bf4028846b0dfa234c1fc88a90c9219ac3098a0f0e6a20ae6df8ff71fa640248028f9d13260fec149838115120e645454735941e05e428788a906ca064c7ee81a3065a20ac1968a0f07f222a45518735150214ac2928aa48e6b1cd4295852517711cd655b8faf1f4e3ccc7c88d9b1f1210ec07683fb00c207ac16b8734956f017c55b82d9052636946ec8d5d1bbe360c047844101e6441a55bc05f1fbe3b6479f8db11fb63f847da844103ea03c41fd82df0e692a8e0d48a0f07f222a40498909154600d40d99197176e2adc6248293278a0e947d04c499aba12bc6e84ab79db212bc7ed4aa3956e2a8c56490b1155520ae6f08efb1eb63f8c4158fb0987f13641b68051115212a43dc846b06da22a404986490cd60fd4507900911ae264c01a8d55072d283e17d8286932736fc7ff8fb71fa63fb47ce805b01d6024422082d703ee49223dcc0930986116434381d3279a1ee401a40c7800a167c16486fd058e46fc12c80ad017249cc06348d38a8a14540db854a818f11ac063866a8dab4604281c0db0c8d031e309805107aa0ecc84580c70a06143c623839706ca0cac88786890daa1aec3b9c7111fd91b56422904117ed140e30985191cde060c28185938daa1a4c6334503987e0b8e43188070a05031e02883d50766031c1718c4705f60a32171c3b3018e311c1b288d2818f14645e88b9518da2e9c2c980c70cde126a063c6bb109e2e044038ea8800b315c0028f712521001637e80c7061e0b145078005132622a42c684a906da19942d0857f050e3edc7ce8dbf0eb240347498f7505c60a4401d877298831a2c35d8845109e410440388b913ee2fc45fc8bef1833084c5424459a42a3e32063c0b9132602b406382a588d619aa063cc57059a23349998a0f0792001402880b9132602b445480930b32031c06d82a505ea08bc1fa846b207200d425484f1279a3e349ce836d0d0e0494261823b1d8a11645f9843b1899031e33182cd183213c4160824d119a4ccc05688a901264e74242839706d64cac25584a9098e130c2658d33067a03745f981e30876310436980c701223f9a620c7531b8205f47734c19858213c41269333017222a49ce8485265611661b583970986132c2878c1908b2200c6188a8718822a14492844f074a3fa260ccc1d18323b7a542c44f0ab10cf67cd8ff5067a402a507c00513031bf427948eb8a4a334a002cc5700a202b40498005059a0c3c50783c9027e136433285a10d0215fc37e8a850a32143c61c89810016250428f88ea987300d406e82190366076a542ca851212269470a4a85806a2a142a281bb0a292a1680480dd03663f72507c005059a014405c83d50afa345a3f6c7ed134a31446178c67187e31741f3901b089e31823f6c7ed1a062adc6448d0b141e336a3f6cd1110063122281c553089e2d52002c00509c6001409f8093115202b462b83c909460fd426c9333058a02e44c987ed0a1e316409f84d90fda11ac46693330a06408c61481a9150a315462f8405187130a60bc81db1fba063c9c98eb517e61d4c21d8c2898b304fc26c8c590fda143c23583f5119a2694652925701ba0b5462d8c6a994b08640ed8c5b8352317480a49a5a186060c4278807134a32642aa47ed8a8a49742a54503827e136428181a903b6083c3f684fb1789140e28190231831316609f846b07ea136462d82c101b60b5417a854b0a1e3164635c1db1fba063c8058f9b1ffa3fd48018dbd1d6a16ac42a4c5b919a0a9406e821924ba076c62cc1a90a06306462c8d1319f610146614c199a0e32d42028cee800b4ccc1628c5700a202e405688a907aa422c01983b3076e0b0406d82d505ea1bf42358c19000a143c28c8c5a97ff430c42c8845070641045ff8e9d17f9316e62d8e6e934b269462f4c5b98b631ac2aa8c5d19330e8c42c4c6b900621248618c5d98d6187c6334c5b83062da2002d0450a92001462d4bf3a00e1b4c7f44005988e2fcc1b286d308923db47f28fe91f923e4c0028db498b713a46238fdd09562fcc7cd8ff5067b16ac19e40058b560a3c0024c1981723064287851918c631b462cc6bd109e201c624cb950aa6113c5c04c198a92306493d9048800b03ac0024c199892211c7758c191a2632646668cc31b1a342a62bc99324d24e249464c4d98963f547f783a51e99312e3698fe51fd23f247c98db51e8203c416e85ab051e001211dcee31f363f446de8feb04763d22615c1d3024a069a614c6d3018e023478747539f3e3ddc6e08ee71faa3fbc14780eb0ea5031e3698f6d1fca3fa47e480c71f252a166148a8518ba30ac62a8c4d07ce14ac1ae8dce985330a48618c2f18b2314487b8c3e9853211c42687eb0f6e496c6258c29186e40bc62b47b5852a0a3c6c744599092) (ReplayFast.packedGroup 6 0x167c33282cd26660aac15388ad00a21fb445480930952128c46986710069234e0dc812f03b6063c80748ad80a2024c1b684d9027e3f740d481bd187220ae0058943129a24fc85889408fdb22a404983211f4a0d94338c00b018e22b20b4c0050dfa4a440b48e590ce20b1c00987358c5a49a2338c5790bc2396494886fd00a246fc00980b9015a096416483d524e609cc1d98e530c6a413c1428eb682d3001437e816900264a449348051067b195c1a1416981721bf4056846b000a014405c83d50dfa0cf42be85a105920b1c3388033110e19243358613141e05a4887904f0d6213a20b4c05107aa0edc9488f7f063a0c8402883d507664a444548dbf200a3e747fb8fd310560a4c1fd851902d21fb4544467186ca0c84887834706ed0cf600288870b3e198c32b866500a202e41ea83b70766009c94886fd11520b3415393331efe1cd488780ad1152024c27484ab0d62130c1b2833d018e03740da8379070219c446990c3156a147c55448d3908a41046f5467195922a6433881688e6b3dfc999831d0cfe0c841ba8365018e1cd40b447ed90b2060c1c18a7d0c3e29fa39ac4e90e6a076c098916709a614643f690c30306211c3ed84a11526187c54a473589e613a4107818f09a6146439a87ed95122a5c55a8aa9217a2a4239ad0c30306213c4038555155e187c558416995922afc54c8aab1ad62b12002c6fd000a178472c805101261cd41e584a9094605a411d932f019a033c07c866b0c5a3dc47a1825d005e090c8228da311a649420b4c735094612a41e483cb000a15e472c8051015a0b1c16482a104e63dc40b447b98d5e1dce15e868684e7178415241699cb20b1c2bc82a104b202b42f088a9012618d41398e15006a30e406e836d09e205a40d987b90d5a134c28a812f03b6174419281fd0ee630946898cc319f6101476f42738bc2396416480ad0c6a184c163857904b2024c324827309e2235c61c42739152024c13986ad09b200d4343836d064a0e5c1428b6b1326060a39ac00509d21ab42bc85e104e6396402880930e6a09740178243047e481425e85da8e6b001472c84e90d5a15e42f0827300a2024c05c80ad04b20f5493983b30baa176c3098635050a037439a85190a7e498c0c18f728f6b03643234759807601e236ac38314f1031e0638d8727ca3d72319c35b08f304a4343433181a2033c1cd416591ae0af2002c051000a059407c80bd062610c41e583c701b20bac17882ed05de0cc437e91bf07ea11e412e82430b660d9431945938976164a319c7591fee3e7480685ab166116ce2748eef09e511e645480930b423a0c34086830cf611e41b284f3026e30ac0ed818f025d11e6847835f06da04948b643318cca059217fc6b11ac50596002823b02ca19ac37e8331252210c49d393c10b42121c99780d1019e0e6c07b805104ba00bc121823f20ee22a434482ff06ca1acc26c816f23a90bfe57f939d05fe1aea198c0051186059411d86fd0cd6184c02888a9012619241a188cd017a0f2c1e3833107ea11e412e914b108216cc1b2882a8b671b5410286330a96164e261907688f319ac1fa86fd0b423a0c340867b08f2358427444798daa08140dd8548868715ec308914b0b410cc6461861300a20cc42d0825d22964664121834309d24844358868708e62adc58043438daa0814319854b0d6241da198c05101261a04341857d0afe15ec1fa8035141e311c36a81bb0661059600285990b3e059494c9291076a10c47b893c1090e4cbc06880cf073603dc066805111520d0c14585930a221bf423c459386ca121c04981bb006a195c306932b0d66132c76280c714a511e62a586570c1a2a2c15c4343a65e033c066823b00a2024c15e939d0dfa152c23c8ae506862c6c2928b2888f31ed457f8343a1860bfe42687b705c72bbc57d8af915ea40bc57842bd864616ca124c06701b2480a0b2c6fd02c908ee028915882cb195c00282bd124a167c2cc823b07960f1c0b2420d86861a1a0b2c8c300a222a404984e909e60b8c908820d03a60754124847302ca0d943588687025643120b2caa3034e0594822424996022adc57d861f15f9083645483f509e63f7427481790866230c0288093041a308c23c803504920e5c17c8323213d092616a84ab05fe092457285930ea7132c25f86868b273ad42c98bf308761d4c3698fb91dce40046e08f17011e045496e47539f9236d47f280f300b63d922c9cf15123a3b8a23cc13702c212446b3812e841b13cc10c81db041a04c42398aff08f22bca171c093098612ec262868705c6074c0ea812b034e00d4191836485c73f748c085190432082c9e6803521aa0c8c7628ae5018e2ffc52d423b8cae0014492859f0b32415c17183c905c64cbc06880cf073603dc0289293115212a42518f430b26143c822802f279a049414386870d122b9411d836d09b22a943f6423b84763b140638a590a3e295a2c9c8c31152024c28c854b0a92130c26c84c503761a1c1b6803504920c8c76280c714b6310452e42e3a65e0344067839b01ee014494988a907aa422c01983b7050e164c28790451e86422c3898179122e1d4c17145938a320b8e57282e3134a2cdc30f8b3285c7060c587859305c62ca255bcaff0d16060c35b88470fb62be428f849b16252a8e0b081a6919b034432342bd924a001402882bd01a2)))) (q (q (ReplayFast.packedGroup 6 0x3d9c06c866917191cd617180051291065e4a3890880d326dc0b085d6804f0b8c00280271cb217842bc825913020f1c0cb8069059e0584335842d16261cd44db41618c5a18d41604069832e009c4c083c71cb20b8c0028b01165201a448888d280d33964187825904b6026448b8069231e05848414197804e26041e382e31cb2096412d85790bc2001437e8887134e0b3c04b82a70f6a065c21a84670cba2c4c03382850fba312a0cbc3c70bc2065c216841d0616141c33583791a9222da4d3c2e3110e260401383c70cd2245c4d3918f1e71260601385e10af24e2c39a82e31cb2096c1ea83b304b200144c086fd054a245c16749819cb2096c1ea83b30bc215e493982590dfa394c48b82cf054e0a1471e85da922f19a432f8e689223096412d830f058609b43348a7901ae07fc79c8e29078e2c7420e48eb81a2351a46ec1f92089009e013898091a707840ee811f25cd0ec666c88eb19d90a860fe81d881073e4c1488db4804f009c46988dd05c60964150800501060b3c16080d122164ccc37e81790b3e245c7ce8e331fa60ec46df4083800a0b8c01388d311ba199437e808302f2245c3348f3925322e32150c2e304b2096c2bd82a10552025c1e388d7006a04dc6ed92b291bb0b8c0028ab691a71bf427482e3000a1bf44a488d304b2096c44383c7134e0b3c04b82a72666237461f8c411896242400589111fd923761b288dd06422bca4d3c6fd0cd23ce40cb841d06163c72469c2d10b42025c15593330d0619ec2be8c49079e3a0c46980651e46245c1ad49498cca37ba013c0271ca10a9698182c101a20bdc15240278dfa0014171894918a2009c55b825904b605e41ea83b3134e0b3c0418669171a245e48b91d6934f4c0c16089a701a20a92013cab704b615ec15082a92716025c98183d5127e49a48bf80270cba06dc6ed80dd03c206740844c5185c600144a4859f156d058624680351bb606ec09b8161279a04ba55bc2d118a21684127857b156d314633282d292931bf44a484e887630a4c1d84c41a24a0e740fe81dc9293252462082e304b600142ce859f07aa4e2c1d98c51059e4ccc61f83d5076612ac0bc8ff71ffe3e747198fd3241a10fc04880e525860dd47f691f90996130c772900903ea0ccca12896698a305e4334808317193106171825b06ca0c8435891f895e70dcc777494985c605e400282d105a64ccc33285a10d0615f41ea813d0096077c1b98eef06ca31024a3c00b15e6251c4a44c4d9f4a00d40dc8704989700d40dc8fd898931a0c34081b9026e05840974c419f3a3dd46df8e3305220ec261fc321213d30ae35890e4985304dc8bb47418e82471a611cb9b15f344ec5dc4ab785a20b4c18782c0927f0ce493448c383fa421a2d9d0fd1aee4ac469c42e38dfa2b942d982e31cb215e41e8914b166a0cf6316860c85c72cd457185b3079600142d990c3109a1edc2bd83d1067a168415d914b156e183430981830732146444482e2867b0cf486142e3927e4e74171433d87a20f24461857b067a195c3068c230952213c40381e1041e2bc45778a8515f1308e04c82b71f4a40e43f68e2897ff1ab46b14bf783fa0cc41174bf3812a025c1be45b38b662b8a59bc54906162bf610583789503036c57d8a80927f0e0c57345b38b662cd2492c2bd163523760ee914703bd16ce57e857b11ba0d0c2d0938b05760f3c216841104ba452c335823f0c2624941c083771ee60e04861868b108a41042d98bf6924b0e6457248dd800a249446e92690cb210d246ec9250af6001432b860d079e2b94208840f01322374201893e9283066c1b648dd8d7a211c3ed88dd056e2cda46ec8dd001644ec4a04b37806a06e47324925924a007c1da833c924b24949df800507aa01540ef81bd15992bf657e8b3580262b32599c67d1f092cc62ec8fab231d2cae0d19009201a1b4c7f64b298cd210d258ec1bb23b52c6e246939a96273eac79d4b11a302144a587c2eb05e2183257ecafd0af6199432f85a10c1a0f3c8a54b018af6396431693030c192bf62bd86650cbe4e2c9344afb819e11aa57ac20102e10d0e2bd85a100ae0d0a579c9091c2a002c1cc89118706244255bd14b152d0aee12182ba95630804092816e955700bc9124aa58fd2496a54cc10d02b12a5e2bd90ba95170bd41604a7f8782105253ec35b06ae081c0b84a798af60a8252dc0c71511251e30f894694af033c2a649a586ae064c1af499382ce427c93b894d85f20a1a4a1c2fd0c8d06ce0d981db03f604ba49fcaf915ee353c579491d882649a2463c8c71aed036601a846b01b22a02469d01f006922b624a81bb0ce3105c28a427381ba08ee29f8169836e1442002c09300a2001437e816907960f2433885e10f6a09cc009823b265e18b473b42738bc2396437e80ad058e0b24139863506fa0ddc82781b525e21abc9f447b58cfe4fa47d2467182d20f241e580050dfa0144049867100264cbc2bd80cd019e3e943da841506791ed60de84870a22421c9ce854a867b0cf49344671800a221c056816907920f2c37e8051012619c445682c705920a943da8377209e0e1c32347b58f6a3e92456c671000a221c056816907920f2c37e80930b421a0c33d857f08d6234c166837d06ee0c3c0da91e5073a0a1c456835a91a70b141538a808fdb04ec4694671800a02b40b483c90dfa) (q (ReplayFast.packedGroup 6 0x10d42019296a2f745cc1558f78a2e700d40e28fd8a2e300c41578329237e0df40e28414a2db025c04c91bea2d30abc0d6915985a203e405d514783fe4472892c2fd0c19444e8a188b2a20f03f497e423da50e08f287ec10d03ea056287bd16f0bad43962188eeca18b015c8d983d8a17745c466c442f885e03ec236427985b209e2827c0b105a541262198eeca03f039c66c84212841406e08182d2a02f1abc1af501587ea134a807c5810c19401e34d917aa00316047fec6370c193f8e05682d2971b0c045c64fdf8982463a1e0c3c10a0e10727eec35706b6081c319939d02e13f5694392549fa30aac1be4fb98c6e17527dac01d23493ec6228865485ff0bfc01a4f91a35a165a7b5c41111152bf61028afc9ec71a9c31b85d69b17123453f498d9ec626346c54f639ec60a4c1488f6a9ec73d8c14a8f909f5f016c07582d70191387e2438321038a387a7bec51f12d139c6347851b21291cd608681e71ef9011602287348ef311f49ab47719ce20df219ec581067909563bc877104a93eae08f81230a213e9e3169218995719f46554f0d811e02347864fa181c201ea7c4c1e901e21cfa7c2c2f705813dce7ba8fd3051e3e7225cc67709713dc632191b90c893cc679886549c430a4c7104e9d807a3a727b2c03d00f13d6e17e86429e770a2c143834921a90f9603083e50f753cce08a81589e3b04540d84f178c720acc3064f0fa6560ae277dc50b277d3bc6101837323fd3bae27a81c89dbf0ee41eb4ec58b3e099275bd32b21393ad62dc86869d3b0a5403b4e77807201e2737c12902ed391600d8e449cd308140e34e65841205d2728c08f011a37fa722c03107ad34fe01980311a7d2c5e21e8b1686673e541998fe49c7b27a44f2852513e938562bc85e30b410bce12382f30509383e07f8def85da0c626f5cf8d1bc307ec0ed4af5824a2bd26efc0470295376607e822e9ba30eec1fc4dcf8c3234b441ac30910693696224843d0aa5367620885149b3704740b94d8785f60a2a6c2c20702e935ae075879100f5099602b826499230a0412e449d8b060fc42ed447588ea324424e4d678d024e9428a481990321b626b1c4511ac319349bc858e9abb104c2874b8d8ae6204440e8b8d0b2117ee6ce85fa9a9f015c7144d47885e4a6a699c53d242101960328fd9024a00d268bc5ab1fed1f0e16c87c29a270ad415380129a2303cc8b94d0780b645a2677c03b021e03a4676c1b1032e01e266dc09705e6037266cc43f075a0fa2669c10f03ca06c2666c557243620da661c1010ab611aa65ac607133932962bd860c8c5f18bc3064c6b88aa461a633c58124951c6634a8719224d31860de8e4498bf19fc33e81bd246e497a25bc1bd1fb912060868481096d26e677189b91b793176201860a98b7181c20b4c598c26060a62bc51f0fc9315612992ac98a3123429e84d2989b12bc7cd4c498d0619ec1ad4c419b1e16ac6db4c39864249125c6d1b104a60a741664b2b8ae2217442f8861101a203c38a8d849603492c1578d2295e7197c1694977807e25da4b8c43912e126060bd8980956f03944ae491981c624620c2c11d03091e160f78784934f10dc8f6485780ba215a13dc5ab2636444c13d498183ce2a624a4c17f12e20fec3a8882d0022000c90b49478092430249fc0552116051a49bc80d0b2d245e02a83d492230bc4983490f81a2190a415c0db0c851fb6306889f0bbd1f760b5835a85ff0af417f4773868e1a1a385c0950126032c069870a8043025404b80d301aa474c010473581ea02f22e7d06d03c10ce62d0857d07a90b8e0ec92c5034d0926341867b06b1065e3ae871e82c3173c34340d784160e6a013c50f0a2a081406e40238d5e176a005cfa501ad001601383cb0dfa008c171800b1cb2096401385e1000a065c25481df03c207e411790fb062219ac0b082ce832f0014171802700160f4472c825901b2065c01183c90af20ce412486af20721dca19cc8d7004e0b8c002813f03c2077c06c800b1cb209641e883c9006a06ec19c86351bb50ce601384d90a8a002c002813f03c21784011839716562daa011c2e30016396412c802707a20f242f086fd01b21ed401142a5890e122c82240cd827e475a005c6fd0016009c00280cd054a09240cbc36d027e065a152c2e3004e036400283c9129224241e8800b006a04ec0ef81e1037604940cb82a5061e43ec20a82cf0cd624fc39d42a59bf20a1c1aa4197a3ae0db2066c2e3004e036400289491212002c1b283970512243c06640d9a6ba04fc7df40cd85c600141e4894912120f4401a813b03be06ec06682cf05a60a9449f833920a219aa066c2e307920f440028949121200d409d81df03c207e4188830f187209b2011c8d701ad002e17187351212065c1908bf3110e1bf401383c907a2002c06b8023019a036206bd0390fda00d2005c02707a20f2417187351212065c1908bf3110e1bf40028311061e19a441587dd01ae002ca01836d045e3dc449b8f451c1e10847a349098afe09642d0482b86422fcc625838925e11f7609f84d903be07840d481bd1056376a0cbc2e3110e065c1b287350dfa009c00283c907a21f747df8911059e0a9c4844911910e0c3c48482d104b23132484c2ab1882312a3eec3d107920b8c44386fd000a05e409f84d926ba077c0f086b307f206e491d821f0946) (ReplayFast.packedGroup 6 0x440c5d08b7b07522f2c3cd84d717c94a561408250a2070ea45e58be323522dea595c8b906124a5443048518c322cac6c847a39b8e0de21d4c6fd17c64fe437e83a9171e1bec5f28be327762dea1d4c6fd17c629c418486fb0dee2f9c5f2868b0d722d948818b4d0642213438a86550896211c3f58f2b07520e04369837903522b7c51e8f39037a100c2808bbe87531bf45f18a7106121bec5f286f717ce1a2c35c88510f46211c3ed83a8a2071bf45f18a7106121bec5f286f717ce1a2c35c88510f46211c3ed838307530ea451e8adf041e4acc2548ba10ad6440c95950978dae194684b8650a7fb1c549fc8654a7f743bc53853f9861229c29f0d3e1206e0dda7a0cf411b6909d6070803900ee1c743a587a70116016c0fa84450b5a12bc86f801102b609d41f74255851e08d40208254a7ef1044308860f0d021b8c28753f58c6e486241ec617107a4e5a9f9c6110c164fc617b8644a05340a432653db89524f6a8d6c055235926162bc8984a7df040c11753ed856e09429f5c0550952422c0a553e986b20d6c17c932ca7cf3cb4765817f1b1d4f8617c828ca7bf094c742537f8a7a123493353638ade19b49b1860ca66f4d442eb5153a2a6097a7add1890c211b6e2628af483371b6c84b937e802f0bf410586ef03ba0e6c0de81b903c215343d0819b002e13540a582fd0dde082c1cd81dd037a1e8426e854c83370bf410586ef03ba0e6c0de87a103361bf48db419ba66e0bf410586ef03ba0e6c0de87a1116e15340f0837303720c8404a8f5b0b0218b49ce861127be103c23280551c520a0412893e125ce066c0848315110e0f624a4c43912914f960f38216a7c330fc0a553df882a13746f94f5b85fa082c37781dd073606f43d086fd1eb54cde99b91c099df06046774e65898a3992294c103044d113622685291d594f762df8d86a7b701546f983d8a7b3039c01c942122d54f5e1de90749ab703446ad53d5805e00cc72a8e8307b14f4e02a91c4a7a301448e253cf8c2e46c2974c44125d14f360ee804d03b54f26029804f03bd4f1606580d30459391e1579171110e391a9e1c73b12860dda9e0c11f039132a608f81f90391320e07b804d01751f8628f87e098df31bc6418ca8a77b18449e082d09a170ec468553bb88a21f9a29cc53902d14bde84192f706794ee615782d0a273114c3264d7b8d720c2489c416382c60c846bd53b58c5a319a9d8c63101b94d2637b868b17894c1622893488a87150c9424e8f81324c12675cee11d1e05f46dd4cd199a2149467553ad840a151a9d5c20520894e9633e868506b14e86507860c8f1b022c16b878ca573101495c85009ac315c46b04edfa4d23b7c305533980ce4ce29c6c6f500094db619093709cbf11f472f49c1a71a4db433e867f0d4e1ab45af9371177214ac23e89c0a73f185c9ba539b8826182a9c7c6a109d14e363568baaa6f3403c166861326fd4dde00286fea6e3497c9b7cafd0a954db63538bd0a6d70abc3085369868e1b841ce535b882218429abc3c500694d46341867b06ad4d1621d81f70f754c2617e930893f305e40a485b2899703bc26549f793ee0e0c4fc42a184060a828f4c0f123d14d0e0288e28a68310c4997533fa61e4a6c960533d81a20a1299cc23f257914c62a88530a1bb0bcc86e82d0a66b1fe4314465b87f64aa229ac65b0a694cb686a828689970b7488b420d832605c40b784bf099608328c1c1050cb2460a8f5c3b323d54ca60c78170a62b07ac98a531d820e4c7275ac6071f09170e2e18eb4a63f1ba434342c186f20b022e9c5cb0ba61a1a0b0c5c902c141860f590609c770c8c71d8ed0a63b0bc406e531b831e447242bc85707d14c663eb845aa62701e400383eaa62312ac78d46618cc211c2985d32b05814bde2c086070bad3a760758e9ca5df12bc1f652ed8b464cca972c0ed1a0d4b7e1038176a2f3040c8bc52dd80ce0d3c343910f025240e424b52d585f61902967c42d08d911e60938478a0c310ec83051ab84161bbc30391aaa5971abc1a585cb0d0d4afe0f482db0f754af688792cea56b04940c89154a56308240b852af85de07f4136418b83f6062a954c0ed00f54a9e0c89052a54710b444e529d834a44822dac5bb0b694a6e05681e0a52f121480a4bfb87062fea5fec38317f931b626384bd0d0d1c463888c6c983f40ec60f5293857a49da946c4490f7549ee02a814ca3e707b43a887610ed605648f981b0a4c744dc22e525d86da49da92ac3b507b1492639c8857247700441f452379eea3e741488dbea44b216c179833c9c430df410183769a5338ac7108d28a4234f146c149c5a422271290bc253035948561c18bf8a423084c50c4e798a92476c06e4d459d0e35141498e78a41b04ac0e34bef87062fba8b0c11522c1481627384df0a89480e9c583d284cb0f640198264a3ff007401983d8a3db12144c2493381aa032c049809706320b3a496c4530ab124a64968929080a24ca8f2c099012610d28edc0d30132025458851d783b228828e7c67f0d0617528e6d1cd0c1d3d067a0817f1db53a260be8e88904f19fc41351c781960064832437f812e02541c5837ea373025c04a91cea367026404b8610a35b12a41ec4fb98d4e16047dc51a5891a145a8ccc03300620caa734c5151cd2143a708c0b11c220b428cbc2c505de0df410180dca30f))) (q (q (ReplayFast.packedGroup 6 0x100c5218ddd10ba1fac37d8a371ae240d451884d714654d6651a840303521bcc5218ddd0a3a217451987eb24b6136c51b534ba67a492c15783771c42441299ed36b055e3af435283211aa21dc481e926ca6531aac343531b833e3aee2548148832f334c0cb80768dbf157406784c30dbe152a758c6f709e11d1e3a381e503da3aea3a3c7471d614bbe2c482ad0c194bb62ad84689d133a246da52df855e0b3a96ac1c5092a04ba441c09711054436046910ca32b10dc078931523294a4e101837124191f0e1fd87c2a4df033c238523997a214ac5d54e2f9c5e33fa63ec51f0a3631f28bbc5870b120502897d0cf2472412a895d33d20c9449e8068d171f39449617a9124a2070e5c7d290868ee70af43b94077807603a40c08076a1f3023c16b9116a1a7041c2384ac799322b1c66c50cb855e3292860c67f0d06175a85ec411243141ce9eb85dea0930c948bb5037855a162412850158be2491a7f7c6930a3e1b620e6c1cd1b8e04b40189014839708140e54c3188a619525f7cbef18613ebe07e910a9f432e3c1694f8985fa0e6a7b1c30914253cce154860e9e4705ac0974f178c72486217cd3a505f21942766c0d5057a3b3277fc0570b3e4512768d08b24f53b3635890f925253ab6070934a9d2f16dc82b4e7786320b2a728c68327d1385e7f48fc90c963fba170c2e505c23e1a146d037051a0bec6524c65a72a131490792a097f72fec6324de98cfe1a149854dd5824e4b7a612c4d920e9305e348868b182d1a76376869d1849371642c83a32255370e2958bd0896b11f425a877899f70ec467d4ca788aa114465341418272050401a48f983ca23e26d2c105261133be0f28cee9aff11149774d118d2a3a5a66dc08f1f5d2576071895c995310f46884b338d022cca64cc43f285919860838660862f0b1418b4c838ba24b5263fc19d220131de0fd931a97cb07ec9944be38b023d8a5edc5851e2d2f4e0708e76979700e47d0449d8d5a1272033c06719b5008601680208e831ad43a04bbf83ae320a5d8c1d119512e860458e50839f08040e74b8f81f641224a3c063128d1e160308784804f12340134633864a18ca43fc09910fd16be34785ae84f70b9c13d4b3389262cca45ec69511792dee3638f228043006401047418d161d0229dc6b10a752d961918ed091df17d44774a7198ee32142928c7e80e301c454c426b81ee09aa4f7c50b275923f602990c091f3038c10b4805a3261364948480383da3cca3d4c05d03e61cf23cfc051076a10c41eb478f8a161072329c0e50f1e0272328c67d0f5111360fb86d326b10ea617c828a847b3aa44008803101a21246ea858e82c708f45f186f502c62f941d48bcb17ce11343cf8be70ca20ea45e5855502c63b345f246518ca62e843288bd302c634845f24653847a2f8c37a816317ca0ea45e5821313de13645d88be70a4a3262328ca3d047a2f8c0b1938c874f0e9c6a144cd82c62f9435e884717a613349438ba0847b058c5f2823d27f513362668bb10ca213644f7465182c62f941d48bcb04261af442788071c2e2dea266c16317ca0ea45e5868f0d6e21344278715100e13348398b8e899b058c5f2868f147a058c5f286b7109e201c1d48bcb047a156456f820f04264acc09f89ee847b0ea46bf8bca82c7058c37c8be282c71bcc5b28a3d07522f2c5f3865117422dec22a8653177e06f411e8d6721b62ec497a848d0a32058c75e8a70847b0ea45e58455147a2b7c05c84cd03ba2f4c107823c8ca70ea456f8bcb0a3e46a485e8bd3099a2e3a328c3a9179635fc5f3865307522f2c32885528ca72d9451e83a91796146428f8875177d19469fe8804899b1bcc5f386f917c60ea45e58455099a2f6c31f86190d261b343298bb10a4a058c328902c8ca71be45f186f317ce186447c93f90ca523e65f383a9179620bc41c9041100e4c342ac8dc5042636944f744cd8df22f8c1d48bcb08aa1bcc5f388f911fa178c2bc8909079e0f2c1e380351742436c5d884910f721332595c525281d29c634b8b4c91ef44bc81f44cd899a2f9c1d48bcb0a321e7e292851f17622efc51e92f516c913365388b4d17ce0ea45e58b7b08aa2caa226c51917ce1a2c0b1c3a9099a12ac2a2816317c637a41d48bcb09562f9c81f871b109e224c5d08a3d090e1e7a0b1cb7b099a0ea45e58163089a1e6c5f2444d875227bc255854b16f60ea45e584550c92033c0ff8471089a3d643678f46889b0ea41098bca82c72dec2268be3075213345e5879b17ca058c431889309ca2e820b1cbe309562f9c1d48bcb21a6449c5b28bdb1b8a1a841b081630a95113637c8a3d16f62f945f38649000a11345e9479f96ca4db46e2444d87522f2c47b88fb001e1132266c4cd0df22f946e189ef099a19243cf8bb09b4b0e04937832116c91e7e1d48bcb17ce23dc47d90c30306216442782e9070237144038b650aaa154c6d283211f123bbc3cf837725da18926e1c4cd0df20ea45e5821322562f923c5d33306ed1136861884f100e21640c182e91d5a11342aa878b1f1113365d8910317a613345f28be30752370c5e547b586421a1a328c3a91796178c5388b7b17b60c2422a8d910c321942266cbe317ce13345ed8d9110c6201c1d48bcb21962dea266c6a311fa178c2bc8eff07e2133470a868700ae1ed45b253bb8506190a881cbb117c6) (ReplayFast.packedGroup 6 0x492269fcd3f07ad509620893f4a83b081c269541b859a0b44a0cc0f9063137ae57a8deaa82f2ac46f5524996fe3a145bc50738d021a148394ff384063fca46bc8d72491220e46b88829a57235c695489991ae226244ac8d711290bfe46b82fea2ef235c8bb512b91ae44aa47ec8d711f9050646b81408ee7235c3b94ecd91ae3b32881c8d7220509ce46b82729b4b235c6d24f5b91ae3d6a747c8d71d1d4f5646b93d49b47235c6d153b191ae4ec2884c8d722114d0e46b9342a57b235c95e4d4f91ae353a984c8d726114d5e46b9356a32f235c8cb517b91ae45ea3dcc8d70f7145ce46b9172a4a7235c9294e7991ae39e2708c8d71c2135a646b8d689ef3235c7bc491191ae2442625c8d71895376e46b8dda804f235c013400b91ae002a492c8d71249119646b846490ff235c43f4fa591ae3e927ecc8d71fb13a0e46b8e829c53235c71443e391ae0f8a9c9c8d727254c1e46b9306a5b7235c96d52f191ae4bc24a9c8d712a51eae46b87aaa44f235c913421b91ae086a8e0c8d7238145d646b917481bb235c06e503991ae40e2a08cb6f0de65042a0ac1bd1de9439e2c390e6a8272bd41ac5411945a2dfca068b550d8e1d245b9540fa312492a47bc51b11ed503637b84e88dcb1b94925540ba31e177a632c6a918c9501e2e384d28ce719cc2c747ed8b021fb2a02c0b905a12e3638a8b8d0c9d500e3418321116e1832055c8d71b3a0714933841106e63d6c30791c108ce02ac21a4d23855e348c9b54565890e1592630cc611efd159646b81bd1efe104c2b293cd1fb150063428f7ea7ff4ffc1b98d9ca7ff10449ad860f0b0246da9fed2671ed61a04208935b1de2144a6aec5f10b4100d646b88951aba00d29fdc6872313235c8c453f98c6e319a919c2ab01720edc46b8c4b006a0dcc91953df91ae222492f82ab1129237646e81e0a63b235c96f82af26d6183c3418e2126394eb646b80b91eee0c3c18892b31a56077a68cc1031a3122fe14088be84cf099c35b5359823a05c223cc47902e101b6137806ca69710e41f4533d8d1a18541384f7781720b4a05fc0bf00f13dbe0f582169dd312a46f245ab8b563dba199c3331dd116ae2d58f76a61b185432652dd8c6e372294ec86b0d02499a924c685112a48e615b837ca14701548514f0f855e49b41bd86830642082c882924a987b1a1c1ba8f0e8bef1a0c33f86850bb617dc8e74c2d85ea37a2613cc3d184e114c6164c3d889e115461e5217a66621b28cad18f24d11ff68c287fd0c9d44ae7b38d688aff15fc11f85a0a04310844594d2b812a34aa7d7d02324722ee2713cfaf1c6203cc7134faf81ca039c7e74d5f9b16463a419c43d0892110c81042bd9abe0f62031c063009208fc832912b0196034499388330b960ecc15e82ff20e920ce94e823f009241940689327106616fc031912b2242032c35785c9232a485c7d78f4b065a22a4772921d1c65485e024906501a24c9c41985bf224206747495195869e059c44c92dc90670124832823f01a24c9c89592d11065215e924800d10ad381604580911c09141e2838a7ea26f15448ca5007888e0fb260bc68f182d3d8e21b842108b644dc04f49b1811e022c0488e2485ff30ac17f454d8a9a151a44cc687112b125424980348a9b1bdc2a64833847e1c3c131480f887a192c23047998af618be78b93f2815302a43178581101e1bd451f462f8152288451582af249618bc31b92168153288451582af1486401c51483830d2e20cc92586130dae217c3cc80a91c420c7444a93b5147626c4509489594562884419924b261a28fc7b18644815328ac510883324964c34521900714521a5c1c186130dae217c3cc936b055e226444a839d01ba0ddc1bd831d06520c9c0e4841322e6284c05492df1362197c51d8f63147d4c3631c8631242f203c51f4833a00e288451582af0d0616041bb8e21101e0e7451f82fd1065401e5108a2b055e226444a83211aa20ddc1c3900714562884157832106ee0e04521921724964cf430993f8a42f28ac51082af1aa2226444a85890af616044078a3f0f564b7c872c04f04c520ce37c8a3b1482203c51f8a2114560abc44c8895194a492c51c86831c424f7c3d581ac901f28ec5108a2b055e226444a864921ca1a0c2bd83771c4228e44078a4110661864521838d1d0a094c803c1ad277203e406e483394822884515868d04e23a141809216901f28ac51082af0c9228ec872868306ee0e042b78a1306124d2c3278833105e203c8209007261a28a47798a42a69718643798a42a1cb28ac510936b2496184c51d82af147e226444a90e514724d2c32788311066203442492ad04a606b49dc8b0f20be03e477980dd14520e3c867837b1482070c9ac534b945628849b5889506024b7c0d6804f04a63a14520934b275a104c7d24f639456288463386371486184c9fd83211452377443087151ec6193a9fdca2b1442319c31b8a430c261604157837726960e049fcc399148143965108a2b055e28fc2bd90cb0c26284c184864f105e439482086371486377451483211aa21abc9368d490ee240f2872ca3f144228ac8728a130612432c309857b0132225451d93f908264eb4520868d04e143960d693b901f243929fcd0cb0af60abc12d82591f4a3de401a926d234204b466353ad944228ac99e924b0c264dac3798a351452)) (q (ReplayFast.packedGroup 6 0xc248c2864f0c261a4435b8a7706122114820884d0f0252ac2bc94c10d5a2e0403a829904d2177c1ee83ae866f52ec0a9948528961bdc34886b7108a1f8c3cb9041108e1f6c4d08ba317d615e445c8fad0a32184c19b8bb322762f044428b66866f0e0c0aa88bd09722d9c19b8bc107ba09a473048d38172234c7bb54c18d6a13ba5b7cb9b08aa2dbaa5dc153289152ce9598d859eee3464a024153a8965214a6094bb02a643bca5686f7170211441e594b282a752eca6086b506d65214a2586f717d60e0c1e88b7d010a01d426a8db5176636140a954bba9765306a4286910d6e213c40394c1298643bc1e58ecf16ea11445c454c394d6084c1e5892d14c95306a42944b0d221adc4278807179a084c1e590a70ab152fe2ae88749ecf3d9c1e883c91ad152f63b18a38a96f1bdc5215485a96e5214a2594b58dee52d2a5dd44b14e652b437b8a76a9730b4470582d2a96f512ca4286b506d608ac4df85f31e955216a2586b506d652dc26685f3290a01d46df919d810e464c9cc919ca96f1a4475589eaa90b1a447558a6ca8975214a2586fd0d6a13cc34886b7109e201c1e589c7145e28b460c8a36a90b1ad49c6944aa8cb06e47f99102a89f38a479c544b8ec628e43b186910d6e211482094450dea1bf45ec8bc7117251945b054458ec61a4435b884520822eb437a86fd17b23b5c5e34ec19d82211a986c6fd28952c2e22a8b0a934326846ee8bea9bc311549864d5b9ab6489a6cdd39717392cd60ba92c51b363782177cb3514410bb617682eea7bf19eca2253d98cfe513a95fd37327bd203e079880e8d3b1a3c34e48518d262142015c02b257d14c621d8530929303a44a444a7894e521245fc585117d22b601888ac9c0b02347024c2d86de30b26eac34d1ba9437e02d90de9c23032c708478d81ca1e328f9c11523e5465e0499196a2c307bc8b04273891a09ca9eac42127b14afe00e93d481df03bc95f51e983d647a2298c1eb0a6145ce7eb917280cb3f5c032517b9fae45ea7bccfd71ef152ce37b94b28aeb15d42c754b5947e52b452154b397222cfca568b948cdf3aac3378ea4a96319f483952f18436076a859c687221e129c48b44b982aa12e4859438d871e0e349785409a81249f410780b30aaa14649ef50958d222e744cd90951df22eeaa57c01316c152b630b8faca957058c84d8be0a95326ec91e89ae934326840b1431b85920c6a25ac51b0969441610191049c5f1a1433f93b72181333e6678e2ea8c7014c0ec41c38386518a96ac1c325aa144c3428afca5ab070c28a4cd78f560b0c7104c699322144a5fecbfd18d12d2e3488b4a99a3334428f8cd69aeb0ca496a423b8476123458e8d74889b11242264225844a0372a53c053229d52960dc8c4b03be0df40ed80ad272551c6a3882cca9473ddc16980b3067128960098a24a8df0b24a37549d8dea1ad4a4e520d890a143c28a945b0a7e4832a50c68b0dad527e89d8bc0a93b0014510549b912a070428a5499823a4ac2a4bc59d28e551de9999476a92b02c421a549382520d62a48c04f00a60782a47cddb03c152362bc93e307663c9aa45d14f24a630aa9cac53d272952061e49480a9132254287548786423d42a42c1231bc9520e1908e5ea8ef51dc14354818af20f44a2c547f921e11c210ec21d034d51f62bd917ca8f7082c2a453a1a6664e82a3cd14d03bd51de17682cc941f0a1c5079388a8eb4cc416746358d5e18d414185d6a8e7128c3434f8984063e22a38cd2f059d51be5c7866aa8cf1a0ca33546d87a2494aa35c68328d5519e33d94669d070f1c741546b8576168254ed0db1539519e1ad946706b151a623380dca8cf15fc4a654658a32147c97a8bbaa8c7225428b478b86421e2c7775461890a134a717ce2f19d108ee246823aa8bf033c2a5545d80a20782a2dc4870d0d516681c87b8a5074a0c42e5457893628c2a2ac1a3031e0d6aa28c38728a1514e1c48378a8a30e2406e544f8d0a0d3c269544d8a8a152c1028514a8971ad427854138642504a872c2cd21ca0b3a9e8d3d10869512635a84f2a88f132441354458d02172c26954438d02134401154418806494299bc20b01b91e8e3d1835e85df1abc17782f1266d504ea098378a87f0c841bc8af506bd50f614080228c7b18f406e543b85b64d1292ac15f229d29f63198a7ca033059417f4c0982ca1a1a602cf3900ae4952247c48f1b452c1628f8875160915962b2887495d3047c0a3473581660f5a266cc0315d22d545be90c3108a41046ee861307061a441cf929f099a2b3a0bdc17b0e6913365bc8c670999300e9248b8095d3301c9248b5518121a2c5748c03203209c2601c6130c32185c6018c67180931e6538851f0a5631e2a1cc0b903b91c660aa871896630bcc59854378c2e2e32a05c63901b941eea059218877b0ef483d52498dea4922a1ac4851b4549269248a2ca8671a9c1f15431825e50be1e6914e98cb14f4632506781a2419aa16c6a70c6e1bc2a14c4fb158d504616b8f8691bb23740ef52498de62b3c5be941116aa492437b813f09b250a405c927f03be06a45bf8b7516e242c45b9542996fe1bdc35e884d0e2a50a2a15c1bd10ea4444787889ca8532dd47679427874e1952924cacf16fa2d545bb86f716fe277c5ba82130d7a211c427880d100e24b45b680b9272e058c9dc93f904a6) (ReplayFast.packedGroup 6 0x161c20a41698a8205a232dca0113f500f601e865a88ff443c23f4fdd9bf2035c2884fd5a29e104c7ad4f59955e025c8c4939b229d3d4e9aa8f52874f42ac1d34cc589fa40cc23b8cc498bf317c0de88d70d0d318e90a8c62949f084c5274f53a312516a78bc41127e51f7e98287de9e2b184c9c84ee186ee38841ce4b4d89522d3454e4e65956239941ff4edd8b023c5c98086109d830e0c5f84605a312181404b8aae9d2b05dc0d34d03a6e6225428845cf837a124c2098514808b01142e74cfb81a21912302c63f2312181406a8d0298a7018c5194bf597ea314a668ccd119f53a2615a8cf29ce345641664cb388aa436a55fc611157e182a504ccb3141139862df860c99e344fc6784e31882639a26e2c1f51e29366e33f868504165072685d1b305fd340e3228aae99e7103c3084ce38a9614420bfcdbf1e9605fc7724cd199a233cc28d8ce299f7334468143b18762342c67d851b19cd365e7448eda997f103c8df47178c7e1c5c8064c9787e217da49fc4a9127d16de2db8c6c99273d641fd8f52991b10c416786091bf932262c0848e990f31b42ed448f97fe123c8a74c718b0247b2598c03107b12ace0ff8548951f2acc2278455151d2ace55984511519282664a8c7108a6321a501c62d1f4e2cc419e49ff8c5a1fb24fdc9ff13f6114c4fe4a01940628242288a0099030bcc9ee8ca498fb185c84b4b7b96f6363a39bc17d1db91c5e39b87169407113c22a8a0298f74b9468380e11c6131e66478c7b0a563202637c33d194a17ba5bdcf9507f63e625b7c6450c192d4e8c785bd24d12afe17b82b8955f1834307809923112a7602a83d895272abc5498a9d157d09962cf8264969b00c400f8146968717049eb4a71a8fe1762517cc7914e231f464447378e6e28ba4eac45513a917e68168fc70bf2409259dc3cb08d12be62578ff8946736fc80283fb1fed28be6468c969453113c65f49d5a17219524dfd41f200523be1408fdc91a325341ad47178e2e324a43fcee71dc2192c76947639b2e360a25cd25302ca4e72250ce950d7111ee24384b9076a14521eecf77280a0bac98543a79a661e4c20682158376453a0a9c215169a054c1d383dc82a7054c1ee82150dee305c35c88470fb62d0c8468b4082a7054c27183dd87ba11ec10a81530ce228a459d8b4110fe1d245a243dd88f60f2c10a83dc88f708545a38a29042a1af44278807108e1f6c17784a108f61ad43b18b3b11a22d04a04913b16891d8e0988b3b16824aac85a8b43284e2d12250c47b042a28a410a81530d6a13643b1938d09411d8e0098ae688f70854514821508f62d246908b4088f708540a984d9159611ec250cb43168e2cfc5a78b3b2856114c7388b4488f7054c26c82150dea305c5a18b4716a614946e24215842a058a1d3c4dd02a5085623d82ef042a23bc34886b9108a41043b186911d81085610a8153137e136447784a110fe13743488b6716be0e9c22a8b5489431a4435c8847108a41043ed89d504421bdc9598131094228bc84d90b5178928be85a8bc093ab1a4435c88470fb6275457c8691145e1d241d3845516e528be3a48bc093ab2dbc5d148ef93aa23bc35a938d145523be4ea949d0d6a054c4df89d5271a23ba4cdc8a91b1d23be51788ef133628d2517c4d9146127560a989bf042a52f43488eab16c2136443f8b9d0e922eea43fc48d1efe21fc5bd48ef891a1bd452189d503061464477850e93ab184c30f8a3b0d5a39642bc85e10bae41dca3782f322620b3a3b1ca3f213652da250cba321362e9a10ac21508f7054c26e89be842b1d8c81d884f100e211c3ed87c7137e054c0bc8a37145e28b42278a85042a136451884a10856126c01f809d08f646f23b1c9d51b361d8c81d88470fb626fc34886b51466509c89d8bb918de0e9c5e049d593aa1d8a6cdc76302a626fc26c86910d6a4e34730476382a626fc26c8d9b1faa1d8c5c54fd58d223f545b09095178d366e26c903b108e20346cd509596ee113c84a5445a52207827f1d34f0f563f8c06e54278d8e4dda8c2cc4b28ca453a6f7c0d1058126fe4df8def0dfa1a4435c88470fb61bdc8c294ad27832edc8468ba6a30b2ecc8468ba296df2e6c5b783a69cc32e6c5c18e61174537be4df867093a322a490482d2937f054c27189bf13a237ba760ca37147e0e9c22a8a2c9bdf0f2c3488def147e28dc5178e6188a60e9a6f7c69107921ad417780d9146639842bc83d100163e9412c82ab05a20b3412880ad1bdd398606c83d10016309e2f8890894672d9c5af8c27074d274651986910d72211482089d0946726fc4eac6b52719274e14e912e937f1d8c4df8bad1aae2e724dfc9bf288a1d8c5e38bd50d22133422a83a7874e3cc24e8ca3714663b5c37a8a42937f138c0a94797864e0aac1be8e21278119c635a84e88973121c338415382c612e40a98a28897312e40a987970dee297c5a78b5313430c24871479794be2d1c5a790ef08aa2cf225cc6b5271a054c1eecb49075f3b0435e4153875e054c4e343afa89652140a994b50d6a0daca24822b14260f440428337937e35dc03a8a2c853315e48f6415382a60a64a56833721de0ebc37b89f4875f27a422a89de866f52b434886b7109a1c544ea86f713a6509c22a89d08533054ca2589f082a70cdca5694bb02a6521434886b7109a1c5440d86f714ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x423c609902f1cee0f4445692531ab9309e01083d10792309c503502fa05e2b328acd41b28ed3d8e0738f62a11f423c35a84ef18261bf435a8221224a17c419c5125827a5172847d08f0dfa304c35a9125211613746f2827f11b9449690084dd0ad64faca22508fa05e011435886b50dfa304c0228321221e47e448b80b321460b4416981e1188606d4153826ca05f01141908f6115ca1af44229041108e207c56f8f5115b93d8637b924718261ad400285f09ca3126c5694c5da6ea3a0460ec61318b9304e5158c131ca23d840228a3d183a28ea4e9c9d31de53d866098e8f8d6a52b49234e518dea304a6c9d16d28fa12e26c4c16b06da2fe262fc179278d3086355838b242e3bca60ecef3053a44bc51f4c13808a45a435e8847108a207c8208a3d148628aca438a3a849306240cf8248980f182c28386f086bb0d746c98d8897f31a0472844b987a20f2425c4bf18036050c46e4ae7a45e49ea411c6af1caa0f541db83b31ca626dc7c285de8a9b0c8c94a4317891e453c34283f109a509fe2f88051067108ee84792b106a9088e13f8b6e808b054c5518317008a1ad48b6857b07920f4411194c1183a2b9c5f8823b224a502482b914f09521af42a6884d0f6e208c6068c1b180e30848178c1297e3088ca608e0c90471af45f8882317f130768b68887260a4b92111caa30d6a0c5c37e8223008a297a18bc31702a529965fa86bc862f299435a8aa3271a0c5c92386b5190217c4607c57b290a4b7218bc045062e1ad4551938d169e303c18b8a650d6a2a8c9c68bf52185299618b8aa30d6a29949c68f60981f307460788230d7929962bd916d037a173c9c690a31f4a317c37f4317808a2a8c35a86fd062e297a022c04502a5281e7d2914f095252922a6c4d90d523f04a0b94610256116211dc487271a45b437f8a0702d2415c11d8a650a9a3292532c48707920f448b682a9055a453c25484f1163a06ec8ac821f1d1e1452022caa3230a011434886b50d724e345324c23856e002a11dc53d0d52136411d4bf5908e1f6c61194bb10462fd2532ca7314ca208c53552e587a20f248a784a9037242a28c2d185154601140a9888714c146160a986f715464b9456683d1079245b498284a923094c162bd9426a5cb4b9434886b7108e1f6c56b913b15a54b96551916d159a235e0de85cf0dee428c7ec88d70a72440a8acc1db03c24a6c0dd81b70166485497791589ec315ec9238c810dfe422c2f88e55277a4b92022c04502a52fd6a4f8ba2808b1a4455186b5248e530402285f104461ae45fa86ff140e44925fac6b51546088c23492470be2320418a94b709b24b947b08ad88447491c1e883c90af632048b684e30dee52dc18a8b0f0632527411180ad270e453a022d4c10d22530ca5e86b9108e1f6c35a83650af6491c6408aa3093642342398045110e17c48458e5513a20cac9828687072e1ab45fa8082808b1ad40228aa2a9871ad4551831786ca15ec9238c81008a221c4e886f70be2422c72a832b018e29e45878d19062e0c640f090b3275e16ec90c404586ca491c6408315296e031c025819d0089530635a938d15453d864278807109a1edc42387c7248e1ad42f885a30bea53044118f6116d953065c88beb16fa113c75483fd1e7a108c2929322a97b2e8c5c18b9b0d72208e4268715108e1f1c41151a593224692a5dcb8322762e1aa5bc369278e031aa5ac0ff05a53d8622a84010fce0a541498f60a95711447678b74a8972e042288b94a77b0cac84a4aa38d6a054c51094ab06ca52d455194b70796491c944944b0dfd2a8e92389d1078e15ec1e783cb22da444c35486f7277a5024154914f0dea48bc2f893f508620b4c18c8103154613caa5ac153248e1ad4a5583c70af628841e7916d296a52dc208886b26b60ab48a788950a2a04ac44c85b50d6552de0a98a210af64c7c51554b599024b94a56c6f50be14c7e15793bca2271044435935b055a453c44a851524ce04ac98f4fe9a2263ab2718c2ad082a46fa5fed08b1caa0f5444a8e3097df2fd45f783e717f93f967f28fe907f636d2a55c15322d3288451590dba2d201449dc4c339866423461a4a07890e0f44503863721b64c1497282ad1eb204ac3c951258af64492a24c6ad1ad1509e19394269047208c89c84032891506e999827f283552761568a78a90b16f48429268a8cb02b4059940b1eb1512e32b866524d24a4416954498c2649a2a15d3c30f5619aa621cc4303c1509e9238c8127d9424e99990928107020c7b6407183ea01c2a0fd0451f1950766be850d1e71502615693bc88ff15ec23f5407a4a622629cdd39b0d0d153690a82cd01f20b4215fc54d057d39de04b80930196035473b539b84a240e2503c6371949151e0678546940b281c2028a049b531a0435494070de1364e1ae8d93051e36a29c8c58120f54c162c0863717c641e46e452e58af61a9c31b907a877f41dc1df52aba0024b0ca1652158c7603728acc035227f1b8c7ac4a018d5234cc29e8a008637013c18d5131880a17ea892c6a70c6e436c9fa90850bbd436e31b90b985e6403a855c9c51e9542762088d9d0a261a04371886aa12f18dc7ac446588ca10d284ac48d1c7140b606590f4a04b19ec33e91251fb93fe62c383d69403393411d49fb9f6a443c2c5454d8572427406d863b0a9a1bc22a0c60d0c1e) (q (ReplayFast.packedGroup 6 0x3226305860f1a26376c75991972311280e2c08a0280bf029437e8acd0d6a02a40a980a50b1a017c8f185ef0dea0084718833d056e008477e836f25864e4c9e68c8909e1478e02f86b506ca02a40a980a50dea2b34010918115b2478c718c4f3016b0f341e2906080bf163435a83650152054c05286f5159a00848c086bd109e201c20f92010bde401456c91e31fda38c4830801d006e02d409e9197051238cc619820f1f3a022c073809f05aa155402f93450e5138c614f8e310cbe376c8fe8fd2a3c7401477e947b23c64024335855126123d2a900c581067a18b49008d131bb524ee1ec8a9d1275029605492dd252a1634052856b01724c8a9c2c2ad28094db61549380a6474f6c0f040af886a182c30880af11054c860dc837ca60b103c8a7529582a602a435a858d014a4a547df92f110a6238427984f1090a1bfc1e686a920ee453a978c0b91b0a50147bb92b303ba0aa41568d7d023e0c649d78434a13b10441e692510dfe42749fb86e303760ab47ac52958d6a163405283670be60c5494a52e5a42e4602052c0a9083e1ad42c6817906ca4b7405c92e5093204fc26c81df258a17cc7728e331d264bfc086894f01494b9635e884701524b7405c81530b1a4a1c5ac90c527714b762c683150d6a0d942f992959fa6294c919c30915c148068cb8eb324013fa66df8fe91c65485e0de909c9dc72c7401a4eb3837204dc0ed4dfd9bfa41126e2cee31b8a3aca771c1ed03e23b8a6ddc0f301d636ea900c29f0c1a0adc8a75197827a24ea7bfc4111efd46062088f6b037a4b548c048e1806623828c2cfb51c8a4d0a830d061189545a680082f317c5434615793b9016e02c467980931f4a0e347bc4823855e06b49dc8cf3012602dc7d288231ef1423e51086130c32319c51d4f338822476c246917f24ce08148478435016239e49d88f32a11f19747999468a0f702dc1ec45af8ae216ba839c2af1dc1418615b8f78a0b7146494e4e9988063a62817d1db01554046a3494949ffb184c6334c1d9efa30749c240ab88224dac691868101553ac6243886b24ce184c8684e8f855e319c31c8ee0815302a40a94e89926e211a608c327182139de73b8045147139de0548e71875e28f272dc5810f71378e9e78de31cb539466908ba69c7700b41394c118b124fb23e1c01b18210a4e14987c28a9b16142a64e318b0e3a2234ec4ab0d3933ce2c38cf29c170f14a184d938af2519a619d35d291d1136174844c982703c483041c381a6070a608c0d329352ff6354939497eb025c9194b2b86de500a01ad373006902ae05593ff27f91f0e21c87c294cb1a5459548efa82a4db2411c0f9232d14ee20a936a8a731a446084535a8460b2a23fc61926e90b2e754844f272e147c292842326460ff210ed1991cd5011613f8e5911de39dc2bc8045043a0f441e484a30f7108962bc83d1079236247189480843b09fc2bc88ef1cb2168402286b51826087411285791caa422c72c86f70c6e3ff49fa9389076a4a4448b84e9277e123429e82d3285a144418c8d19267d0876609827f0af223bc2d08e59008a0874112ce550d5e52e4028882307aa39c416683b3015a0c6429a82830bbd087635a827f1cb2304c2bc88ef211639dc2d08045043a3794165822514ca13bca42908b11ba02cc94880ad264249a429d940a859709fc477908b043a379472a8e591cee1ad41128a7905521bfc16581b725e10b2ea3281e104da0b4a10ec27f1cb21af44268715108e1f6c60985790b42011410e948505961a1423f8b0f06324efc93486130a72059c93c84dd20b511fe022827f11de304c72c86bd043a0b2c34285790b4252144268715108e1f6c73b822505a64a4405692690c26502c23f853996aa2d9c9ba8c3288ff1af429d8bf48597422c3578e5908fe13745fa421d84fe396460988ef0af239548458e77043a2c3c18c8103044a449401a8f590a32184c0c18b6a844b304c515421d843a1ad413f8e590dfd0876609827f11de15e472a908b1cb239dc0228d930d0a087429c946505a5087635784dd0d0a422c5fe927b1cd2014402582cb0552181c83d8341069e087411281a69b2709fc47780450d5e47e46aec05105a5304e13f857911de01143578e59064235248fc90b300a20b441698d1908e61abc19091f900a2078435e88470fb6515a477c8ef04fe304c0228c27248e45b46c9863729022d4c71d48ef9aba382c566804504fe304c35a836d11de1abc72c941307022b7e56f901115c1382e13f8045182615e47318acc91df1abc2bc916d29020c8c4774d89a6aa121c3dc4d5d9826357427182ee9abb304c022827f0af245b4a40832305024fb4566490f921e41ca613c6f705dd304e13f80450d7a211c3ed8e5108e635241908acc8e8338a4a44427f8e82304c02286b5184e3a3c6ae827f01b20f441e481650d5617c48ac85a10d02494c09d81b31c1636247584e0b8d562694a2a83912536037263ccef30556281a13fcc131aba3a3c63c8c27008a1ad472a902f0be209fca518e0b05a140be35583211de6443c8fc891701660b4c7b0cd1903c13a3e37a8c269abb31e43a082ee98f33a3c613c6b50e824ddc60947418dee1ad46098f610dfa423c8178c2709aa35745b58b670e821ae44229041109a1c540b18f6921c6185c18082cd053a44bc63c93751875357635a86fd1ec2) (ReplayFast.packedGroup 6 0x468a57cd00b15f23b9a5fdc71100be2fea98fc59f07a53d562928f54a61b142c20a5245807e043c0468061088e0b7406491490ec21cac0d8809f09ea107c20a52118d021a0c097520393da084c5e451d989460f628d0c08f23b146563108408a0e713d42a2502d878e011264bc02d192e123a7bfc4030c2649a40b14f3b8dee0e2c77983cf1e4a0adc15580129e4b0f1c6254e8f85e6329265fc57b079e02ac157924b197e3de47d291a124da3884747903d1cb53b0647084149d6f15ec44382af263e4d6c86d49d393a6054a727d201198d36e6470853a99231abca40832123f10af63578579078e0f2c1e78f2719220af26c1d1951b41351606c93c49a5300648164367867e0d9a649c25b22f5273e1858990851f0abc72741c7876a10540e3828f0df219ac9d3938d076a316c2d080571ef228aa383cec117290d2612d8259229d0a3e1a4828f0a1a1bf437a830b076a015c383925f22f628824a7cc931b051c1e1a49303076a197c652841686930ed49238416851f0d242d0828f069315ec6b3428f8cbe0a3a0b8c171124a05ba147c3b500ae3f649818ca508f64e2a0e3c6fd2546491c02b83b5277e0a3c2bd80992406506c87d846b090e0ffc08082fb038e08fc6a7811f024a21bc922892506922b020e3d2a30e0e1bd40e392a30af6491c9df9203090e0a3c1ff82fb0d4a001402b83b5049e45cc51548b1a4223514694803f129e2462383c65d1949071e95183b50af6491c9df9203090e0a3c1ff82fb07e61c1c37a81c70d671be435941c7a54615ec92393bf2406121c14783ff05f619fc57d86f50d460014458802f04820ddc0e348b1a54615ec92393bf2406121c14783ff05f61a8c2358107020243ec6a784d9023e04940e28369243e16cc4e742fb8d0e41dc0958d4e851f491c02b8099076a15ec14786f50dfa152c37c80050986164c6b48a2a80fb03a403e428fa77e142c0ff865d01b6491c02b83b50af618347ec9301058e0774515416185f63cec0b085bf068217da13cc061012210fc88b425585b20a3c4584235846a095414782789acb07840ee811f1bbd27fe0438085019e006c0b749c180ae0144a5c489f8bbe19944db90e485c70b8c3f6c6bd108e2034207d39702c50b8e207858105c61abc1909472881f0b8c7d3858d076a103c357858123663e9c19e86b513822d943438e5b064a050c8c28d4f0fda0aa416981e121460c4469547ed8d5e18b419e889f13fe1fb475b84d909923c924e0c6af0b0246cc3168487090a27044ff440f8b0246cc3168fa7067a21ac20789c1113e3594578c3cd1cb527062c092ef1d665162171c4a90b1a017c7d393bf1f4e18b42c0833d05e635947228fb5230a36e434486b7109e201c3568e2900961ad41b291b324fa2d5498686fd05c627041078ddb150a0aa45784db98bbe1a1c842927d0655359633e8485272133c66dc8dbd09f63592667ccf1199e33827b5d26d0d064daa057c4111efe3dac96a86810ac202ba7b3c4851ecd331e055857b21960abc1e78cf31ef23e9417e926d1c4241cc81e8cc6a8af211c42287eb208230729d0c5bd07ed039607290f884474ccc11193a096270bcc589523b86e24b5a222c74b0f4e12bc222923b0b5933c66678cf0a88b036c0678318950f0aa416846d58daa2a1aa18c63727214ef60f093bd03bd418e9f780db20c5230e46183789663006c59854279cd61052a0dc0d108d5502602d80611b6d46ee22484471fe937668c98ddf032a46ea4dfc9bf1b792c360f081df03f23762585cb0b089e11445934b0b96162c324ecc9d9164509fe1e5827e94fb19f453e54039f2a11147cd53ff947e290c30c8a3aa7fb0aac7c74bf98cf62fe29fbc2ab0a9934661688d1905a54fb6999894d06ed40661e383cf0b3240629f5c909229e096c7414e3184b238c29e7c3d120714ef60fc93ee8fbb1ac43ee52258d56166491253afa9261a1a9d2c41106853c8e1928f22a72b15ec94a9246a72715ec5b75387a8d210d2991c3cb00894c2602b914ea5ef0594a4b52dd8af621aa952c5251b23154c9528d90a52b08fc9d052798b42015c17f4e618b02227c7305255878e0f3c0b252458d4a48961e884a318130f246044f578bde419491b4e99837a0df474c917e9bd74d646f547dd864a1f72688c16d03fe4e9493c441b9cd6106a53ec6810d0a29f2684c3cd001523be24388ee992b4a0c6884a2988063d5a172c6ab05c928265048d0914523252900c32107164912671c48719c502d605a801293ff3e9c8c789fea3fb502c3064d739ae6058a8f1d309155d46061568ee29e47124479150378d5e05944d28359050249527a1c2ab093d3ace0598bf09c6315341918247206d194e53f861088c70a7c8a742e5871621b2052c1371e85017e0a980a9014a017c05c82e525be0c3c32f86f520e61a0c92542e58152017c05c80a50c921ad42c686f5072e38c423386630cd23ddc9c0910b05e60d94231921f1c663fb47ce8fd3006e0b943294e318152054c052805f0b1a1ad46448665244a0c4479c840f08220d945aa920714660fd41f992f6991302e47bb805722a5118e05c91531eed017e0548153014a017c23186b508ce1bd456691810042112c71886690cba32241b580871b7e3f4c35a836b0b1a097c7ba8ad9052a29dc79e8a689913118c8c09051191138c6052866300bd))) (q (ReplayFast.packedGroup 6 0x3cb41ef8f9908760e5406f87cf000244340bc93e71d2e3c1271cc39507be3e6406f845b083e38e2000c05b0fa61f3c39091e9000201e271cd085072a0f7c7cc80df08c2203c3248f9f1f3a16f49d38dd1212a33ea03dc3df1f323e6c21d839501be022c03d8ecb00ba07d43dd873f0f9e1fec22d841f08423e5c2dbd08509ea4c44296407b87be3e647cd843b072a037c06880cb0b6e3cb407e91791b1e3e2c02d80391c7244347828edb00f61c9c3eb8feb901e3d8e7cf91eb1f393b6e6c78f8b072a0f7c7cc920b1db62f4c39387d7127b203c49e4edb82f23a5e2648af49c7300e41ca83df1f32037c38e87cf00f6203c905893da3d63e7a312cd8f00720f7c7cc83951ec516de9888f9b03d6022c1ef8f9908760e5406f86250f76409c3e784f508b6107c21085b68c4b0e54264893c872b0e547ce45b7a10a3e5a1cace3923d638e41ef8f9901be3e7c21e8edb1f36415c1d98f1b1d2e168c2db85c10956132425e8ecb00ba07d47f58d8f0c4a3e2c07c81031c363cb49f3808b0aa243b47398055072a3e4c1748ee6a1db43b44c04395819e03440658fa502ca0e52312c0cf01a2032c3128e1b00a203dc7d281651e5a0e543c6c3a51f2518961ef8f991f3e192c16e83011f3607d402e843d01be022c9d9844d0ff23e4c31285f5185a3e1c9be878d262e0bec0634feb87be3e6421e80df01fe03d407e8f8b1c363cb416e808b0f5e20da76dc8811c730f7c7cc80df16f63e5407f80f501fa018421c8f8b1c363cb404588370e521cac2238f9f05ba45248f481e503ce3e6c78292b51d9538b60c88eca9bdf0ed462d841707ae3e1c2fa859f046e3d7241bc04b106e107c2108f97076a25dc1ea84a91ce520de55b85571eba39cc0ce9120888f03d470d808b01fa3cb407f8f8b07be3e6421c8061278e05e40ce81911ce63b2c08689770e5a1ca43a780ef106e16b47c9832d116e3e6a1efc10701f604047c58e1b1b1e111c7cf8e2d1bde3a747568f5d241619641ef4def8202041479680fb1c36041c7c580df0e3e1cac71c8e731b1e00e42548f9d1bde477498f4e398e3e1cac48c4e2d8202363c0828f2d1b474f9c0bc81811ce6361608e8ee8889305e49f38181098a5264739444788923e5422381071f160b740808d8f00b603ec70d80390116041479680df019e36146d1896d22921c843958e2d1c72437c03b817927ce3a0e9ac8e729c7300e4905809f1232107c73984a9263d38b60458d8f00b645243958f8b1bdf1df47ae4da3820a3cb407d81eb03d207940f38f9b1f263c14765855b258a1b6ca2f8189071607849074d85820a3cb46c281eb03ce3e6c2628eca9b0b11247ca8447020e3e2c16e81011b1e016c07d8e1b0116037c8a4872b0202363c07d8e1b0072037c04e4449820e3e2c16e81011b1e03ec70d80390116041479680df01960ecc78d83f30956220426484bd1f363b2c9f3844903d6437c31380c7021641dc9844d599e5a363c9f38181233639ca2bfc57f1ab1310e21c80ed08b61f4c88a87212625300605c9187089620f20b4c5e302d12cce05c86bf082221ac977860f0d021a0c33d82a91b3a38e495e82d2911318fc806484b837a0abc44446bf837612546ce4333a5ca004a13ac25904b6501a110c2d3059a02cc8c042199cae15ec9ad82b7079e00d20b4c6a50af20f3c92a8687113215fc5994083843205a49599439023e025410a8dfd02d24acca1c811f012a3ddc04183cf078e453c1558d8481073ddc175816928724acc08f80831bfa08840de941d2615020e6fe8169256650e408f8221012a02e433e867f0cf60f3c10c8c431eee3a0c17586bf24120f1c8a782ab048e37bc0db8e390f1e212c2f894330f72368c961815302ee1c441b28c0101063d047f583331c5a3b6c6da82751f2538e679c91750a1d37be6fe821902d250e404a92b3023e0f3c62183c7229e0aac7bb8d85a88a4112621c169256650e408f8095042908660b492b32872047c04a9405042b0f1c1a44169842a05a42bd8221245e086409d86c10fe508861e383cf22da0d249c2914e842b0f1c05c81df03f205a48b683cb043237f42bd83cf110e085437f911311ba4b5c09686871c721b749c48ddb09d908660b4916d0dee29e4154821a842b02e40ef816922da37f42bd9465025a48820b4c0b902d2086411083cf086a47941e38c4303be361412c8349037208526c2d3ad1b09310e0b48221078e479409b93eb188634762f3938c988705a411083c723ca04dca324221988608842cf85e71b0908861e38169044237bc4848d1d27d537be9af8669203934760b48c43017204dc0ef81b9025a04aca5c859d1a39310e1e38def02d208849c6901d017224249f583cb026e077c0dc812b025a52e42ce84e91c72310a6f7d38d28cd05a62b58dfd01724074a2c945d078e10741e7946712124fac44a81bb163a05a40ef86e727de08bc0908def270151766fe86ff1bfa51641e3945ca8b33ce40829458a8bb37f480e946528ba1072a33c59f1b0951961a48d84a8bb02e40dd8495163a077c91881ff02421a8c9f786870b3a3dda6fec6f9271908566fe83c7042951662388f38997f221c65f53c5961e51c2444cf0f11111e863d08b370c1d4a6e429865f00ae503a80dc0ad20364a6a9c8c2a7059d3f560e28fd4a01704ac1954f038d2a185c7814ee781d2) (q (ReplayFast.packedGroup 6 0x2df2151c4c3098a1a1c765860303da25b47cf4231883e084470d83df1f3200042108f970a0e05c47ca8439072a037c0688461101e3e743248f9f274e16d434386e90c8906be70d8d8f00720f7c7cc8439072a037c107823107da0a8c396875f0ed21f4c0d7845b11f2107c21083bd9e0a3bec7cb41af87be3e642a7854709ea09942108f970a163c140f281ae84cb037c04f421182e23e54000839507be3e6406f80f501f203dc6c782a300a2084401e807900763e7473984a9263e02c4132421187be3e6400081711f2a10e41ca80df0e3a1c9c3eb83bd08ba118420f82111f390fb625584c512923b2a108c54f0f4e1e0c02880f71e5a03e47c580f5072a037c5be83a51f260fb47cf82111f2e1e7c2cf80450bce296a108c2dd00c2084491444078b3e031a1f6c3951bde1bbc7cb945f095633621dec7a7000205c407a80f71e5a03e47c58d8f07be3e647ca86490c963e7c7ce83a51f2646dc2d185b522d6128c9488f9685473cb42248d8e82e300047ce84c116860fda000c00101ca3e547ce817127420fdca58907882e3131c25e83bc81cb033c06883df1f323e6c2a88f2d244e386c07e8d8f0072040c7c5839502e23e5c151841f08a603947cf83b505ba35ac905897f018d0a8e06780d107be3e642a88f2d244e386c07e8d8f0072016c0818f8b08760e5406f88b30e5a1ccc88a87210fae409c5e5803d08ba192418290690a4e0fb42d182378b3e17b20b8c3df1f32154479680cf01a2489c70d80fd1b1e10ec1ca83ad084240843968729222a1e9466c851b080d00067cd85b71f2a000470d852f1e5a03f400686251f2d003607e8d8f001a0f7c7cc843b072a037c072845b0fa21cac45940e582063e2c07e8d8f011601841ef8f9908760e5406f80cf0196107c29893a71f0e0ed49df82d7082e17d4072878722361e24390914927662f4c01e81f11d9605e402b8f05024a05c2072c2d7076a0184151823704663d746a785bb01ca07c40fa8f05024a3b2a2ddc72112fe409a297c00d011601841ef8f9908760e5406f81eb0a5e47a488b91490f9e08c488d845b1b1e107c21080ff1f2e3e2c0258def1f3914be00683df1f3210ec1ca83ab1b1e03fc7c582db05ae3e4c7c3852f0fa61f4488a87bd0e5616ec7cb83ad084233649748407095e3c1427a8ecb06e6073a2ddc0df014614c620f83b518b514be1ca83df1f32037c22d8461083e10843248f9d0b763e5a1d5c0df007208c4396809c846301ac10783950e42368c5e9400d80c20f7c7cc843b072a037c7cf800d1f16040c07f8f2d1b1e08c47cb83ad0842116c89b87d30fa219043de919484633e7c0068f8b01fe363c0818f2d00c20e541ef8f99019e0eac29788430fa61f3c390864104622f4c311853102f24f9c0c084ab1d0514be0068f8b02063cb40f580ff1b1e0f7c7cc843b072a037c30d861d0c821f4c3fb845b0a5e107c27a93be8c830e5406791150e42401c6bf8bd309563b2c0bc81811d050eae6c78f2d01160f7c7cc843b072a037c8f4871d0f9e2f4c22d8181083e39cc02a84a9251d0036045806107be3e6421d839501be033c18082dd0c96203c60987d30fa21f3c79687210e561eec9a2910d01fa00f40fa8f931e0a363c3128ecb00722f4c7cb8125013e05e420f816f15ea0d4c6c590771a9d00062db8f9500c23e6c1ca83df1f3203e407b8f8b1e5a00047cb8091001a3e7c16e864b182500367cd8f97012203dc79681eb01f23e2c07a8d8f00c20f7c7cc839501a200347c382d710aa304c2d1864919f619048df9248801b01447cb80f71e5a03e47c580f507be3e64068800d007a0b1c92082610b3e0d0a01ecd8f018e00f47ae400d80c20f7c7cc843b072a037c38e8727262a1f5c1838460800303dc79681eb01f23e2c03083df1f3210ec1ca80df0002116c230880f083e19247ce8f9f0b763e1c16b90f9001a44541d545bb98b61c0c2dd8e6a801b03e47c5806101be00348a4911b00a237ba1d5c39507be3e6407c8f8b101e3e7c21d80df08b6107c9d384610c9203dc79681eb01ea363c06783e9105212ac25785a31d961c0c67d8f870da2336c3ca852f09ea29fc20a868700621aac0bb400181ee3cb407a8d8f00c20f7c7cc843b072a037c3e987cf222a0eac8f48001221a00340bc93e71e0a0fa42558af4875703e47c580f51b1e0f7c7cc82db05ba0b5c7c98f9f1f0e181c218841700660eac7358eb510521bac2d193c28b6f3e6c76d8f631f2e0eec2db8e1b01f23e2c16e82d71f3e3e1c2188c5a8b6f3e6c76d8f631f2e0f7c7cc843b072a16dc39687330e421f5c71c8f8b020603fc7968d8f17a63fac0c08e728b6f3e6c76d8f631f2e0eec06585b71b1e03fc07e8f8b1e5a0b7416b8f9f1f0e316c303841f21062adc2ab8f5d1ce63eac12094a68b6f3d8c7cb80c5072a037c84a8f8b02063cb42db8e730302447c5e9509587760b7416b8f9f1f0e316c20f88b28b6f3d8c7cb80c507be3e6421d839501be3fac38e872704621f5c22d841f0b6d3fae0358395019e42545e94f6387be3e6421d8395019e3fac3e987d10e421cac7b18f8b01f2040c07f8e1b1e5a363c210855717a639cc84ac17927ce13249ac5027a4162f2a7f5c39507be3e6406f845b0842386c07c8f8b1ec70b747b14edb87be3e647cd839500f6386c07a80f901ee3e2c7f58d8f00b6) (ReplayFast.packedGroup 6 0x403d8e1b01ea363c07c8f8b07be3e6401e8f9b0876003479681eb01461dac66d8f87049a032c09380cf01a205e40c08d591ce60c8402682b9015a0512051c07b1c36032c07c8f8b01ea00f47cd800d1e5a07ac1ef8f990aa2000406f80cf042e0e940bc8f93069a356203dc03d1f36003479683df1f32154421d839501be01ec22d87d10e56028a03dc07b07be3e6420f8421277e3e5a006c00d0e5a033c06892271c3603f46c7803900f60f7c7cc80df2042027c7cb841f277d00360628e73019e03449138e1b01fa363c01e8f9b00020e5488a872117a605f4765812717ca06c42558f9501ca336400640c581fa040c03d803d1f3600045d88f0503e201540628243029e4b4490f414f8002033c06892271c36022c07e8d8f0072040c7c583df1f3200f47cd843b072a2f2c63d871f05b60b7416b872b1f263e7c7c38c2d0c0e40847cb40c5819e03449138e1b011603f46c7803902063e2c1ef8f99007a3e6c21d839501be031c5e58c7b0e3e0b7416b872b1f3e3e1c810809f0a623e5a03dc4f507be3e6401e8f9b0002037c1088e1b0116053c79680fd0206363c7c5805b007201ec0728f95018a06c476582651e3a3c1410f809d1f2650ec394426580721d84397809c843f03f46c78001072a4a4c0e8883f02fa39ca0d8c12709922f92062c03d01ca3e547cd800103e207d40fb8f051d963e4c1a692c680f7053c79680fd0422386c01e8f9b0362031403d86251f2a00360068f968363037c1ef8f99007a3e6c21d82111c36053c79680fd1b1e040c7c5821f000214b425582651d9637547c982db0361087e01c87750fe9053e1ef8f99007a3e6c21d800101be033c107855103d6087c7c9814f1d96099429687f70ff61d3c3b68981042e39cc0d793e684cb00f47cd8231895612bc78d8f94843f084470d83a51f1603fc1d58d8e84230f7c7cc803d1f3610ec00080df019e03e407b8f8b1e5a1544065878d029f049c0f58dd5069a12ac0b7852d02f21fec18640cb87be3e6401e8f9b01ee3cb42a880f91f1603d41ca80df1d964f9c9f287690eca1db439084450fae084449e8f94807b0004065821f1e5a03bc1ef8f9901be00f46c780ff01ea3e2c70d808b11023e540308439029e06bc739803f013a1ca41d287bb1f260b7400b8f9e835f06749cc414f843e3cb401e8d8f01ea386c07f8f8b019600041ef8f99029e37549498ecb1e0a458c41b414f9f161e3479640ef83d2079c7c98dd51d9500f610f8f2d01de3b2c0f3806b0462016c00083df1f32037c4408f95087206bc07c80511f1600f439090f91f0e09340a78091011a3e5c782812b2685053e000806b043e3cb44408f95035e03e47c5805b01de3b2c0f383df1f3210e406f823100a200f439090f91f0e09340658685019e09947c984cb1f3e30b41b791ab0256053c99f403d80d600041ef8f99007a084412192d084cb01ac10f8f2d11023e540d780f9074a3e2a077c06b0462016c10f8f2d019600041ca83df1f32037c0678dd5024e05dc7c9832304ca39cc01d888100f23e5438e8439035e03e49a18f8b1f2e024407742658002032c0938189256108c610f80cb00021a0c33f80cf02f211e49f3421f81960004341867f019e03f46c7821f02f211e4765817d1246157c73984a90de613b210fc0d1019e489c70d80fd1b1e0e5441f40cb87be3e64065843911023e52108cd8f072a2f4c03e8e1b01f2487a065c4ab00020f7c7cc80cf019613042628f951d9608441188d8f02e225c479687510abe200c782929306e248ec10f853d17ed08c61088f9500020e5406f80cf01fe03f47c58f2d03ce215c16e82d71f3e3e1c377836f24ad08460bc93c702f200046c7817d1ce6048477441b19b1e00e47c5808b00020e5406f8d072416031c12192d281973e4c06580d104223cb49838f8b05b606c470d80fd1b1e00e402d808b095600041ca80df098213147ca8ecb03e6215c39f8d0702fa1ec40638e7319b2090c0908d4f1f2d08467c984ab072a037c0f482111b1e03fc7c582db098213147ca8ecb18be215a108c3df02e23e620d8c3df1f3203d407b8d8f1e5a05c626083ed1f29000e21b8f96800308c407e8f2d01fe3e2c1088e1b01160f7c7cc81711f2a10e4030800101be012c001841f08423e5c1da93bf261a0f5427a8f05095207947398cd3248a1d847cf80c90a625042001c23101fe3e2c1088e1b07be3e640b88f95072a000c7ae8ab70e661f5c65484471f3d000e11882111c3605c47ca8001072a033c06582a3000649242cf8f9c800703f479683df1f3210e41ca80df28be295c2a784f508b61f443ae87bd0e56099464c855700063e5c739850b033a5264782874703610a8e02584c3098a12ec2c9910f128e1a1c2ce9249238a0f5c8d684d51c1615240e28b548463084470d83df1f3205c47ca8001072a033c06880cb035e3cb42af930704623e7422482a30b3e3e5c92489230a9212ac27a8ac688933e2c7ae803d22862ada151c3b50abe015c2cf8ea1235a49248ec83d712460c2c26285931c1508c6065800101a205c47ca8211035e3cb49838f8b1b1e386c1ca83df1f32107c2108f97076a08c4390902712fe00f2118c41f0002084470d83df1f3210847cb83b5261a3c1444e8507019603440b88f95035e3cb49838f8b087201841ca87d30462114c15189230dea)))) (q (q (ReplayFast.packedGroup 6 0x4adc8c7414b8eb64b8a0a4cf9f05ba3e2a08ecbd301c24782008c7a70e960fa40088158823303c4006803917a61c7c391872b0ed6027c97588f9083e0ef2051d21b1005028689a9236800f12a400384e90d923e72003c0a101463e5425484ab035e363c00383d30232066426f81891e5a3b2c4a48f9908d21bd4002927a823312a40508de4822f196c7cc4007895602840518f950952363c0038f990292459c765803d0fe63cb201ecd8f001a10cc70d842d1f2e00f47ce843f075a038413e841f023a0fbc2d181231d5a079c38e83e50e961e94416815b0812045c08c869b0aee188440b414989be3792091c5f10bde199c203411d9b1e038401c841f2841001e25580a31f2a00341fd80071e5a05c44a48f9b1d9615440c489fc800f00340518f95095603b41fd8439014201542548199000e051c3d881d70e4e2f4c70d4007883e028c7ca84a9001a33641f48f97000e4a4403c91e11c35028608e8ecb023e3c1400681490956200c3a6872b0952422c20f8b3101463e5409184f30fe606747968d8f01d225247cc84330142386a091c6a3024505262548b3109d21b04091d22f0b323e72051c05509524514051927b0242415c2bc8bff271e48ba08ac12302420ecc2cc9079022a48ba051c4a900aa0ecc1ea9145014640741fa85e11f39028e2548055228a0ecc1ea808301462aac2548055228a05242bc9056829301548a283b3245e16842e08115898e0fe2051c4a900aa45141d9914f24a6052c2548055228a0ecc1ea808301463c140068001110231fc0c481991f3637146c78ecb1e5a03a48f981031dfe090c63683f709d21a84a4641038e461cbc074805b011a107c00680011eba00ac4ae8e9d23d6386c7c58f9f08664a44189883305aa0322051c4a900aa45140068001023e028c796888118fe3e6c6c781eb029605340ea8e1b1e3600e426f938d08e225ec2a88f988147047c0e8927a807b42ec5e940378cc63e72006c0371e5a00347cc85691b6600f470d80a31b1e00e4070805b011600347cc80371e5a05e47ce91830cce3e7c7c582dd013a1ca488e914703c64a347cd40e58df213ca01ec0371e5a00f40eb8e7321fe363c0be8ecb001a31dc7cc403d801a3e6401b8f2d02f2000401e8569045100f687f8d8f001a3e6401b8f2d02f207ec765817d0ada39ca006c1790002039401b8f2d0206089c0068179232600f47ca80371e5a07ec76581ff1f3612bc072844b02f2363c5bd817d1ce6052426a8b70820700dc79681790456039600680371e5a05e400081d71ce603946c7817d1d9607ec11780370ad63cb2072d0ff001900f600681792326363c00680371e5a05e401e8e7302fa3b2c0fd8102818b1be45be403d82f2075c75d400d82f2003476580a31b1e05f473984a9007a0ecc54e83f307ea15e49178ee8807b00340518d8f1d9605f473984a9006e3cb401e81f91e0a04540fe8f9303fe3e6c07280d3018a078c70d80e70116112c7ca8b7b095e06c47cb83b51f3a2a745b8859925424c5c2fa87851f0e181c7cf922b1a760ba43698c8f02ba321463a85a90b4a0cbc27c867883631084a14403d81ca00dc79681790ad64fba006c0e5006e3cb40bc800d11761bec4b1400d8992386c01b8f2d03f605e4006919b1ce600fc072816f0052031400d84ab01ce112c0008f9500c200f47cb901f21ea2dea01ec0371e5a07ec0bc919b1ce600fc5588f0502de042c018801b005e06c47c981ef12f23e1c7ec803c836307ec0b7802912a5003670d80e5001a06c4739803f0956039c045844b006e3cb40bc8001010e363c02d84c9097e13147ca8b7b1f36500c80f8f9703da4abc7c981f705c21eec39841ed9c3639cc01f86b1006e3cb40bc82eb2656077c0f6896306e61bdc8f741ed9f2621b40fb803c836300dc79681fb02f214a20a7cd8f007212ac22583b507663e5c7ca8b7b203d03960008179010e112c01b8f2d03da3b2c0fd80e516f6040e7ce83b3036213241fc817514fa41e2072ce1b000205e40438d8f00723e2c0728f5d018e1df48a192a881cb053c70d800102f2021c6c780391f16039c0728f97076a040c97090268207015c2cf825f07ae26ac9c040e59c3600040bc80871b1e00e47c580e7084210dc975810301ca1cb4324864b243e44547cf859f23d617b47ca85a322d507b60a7800102f2021c6c780371e5a05f473981d11e0a07b47ce84a91c36363c01c844b04c23e545bd821f0872084432483d3083e040a130cd8f00b63e2c04591eb1dfe3e7c0638b16843f363c70d844b1f2a2dec10891ad0bda0ed42d193d51f2d08462cf80c705a629520a7c00102f2021c7c5844b029e192c7cf8f9d23d62dec516414f9f3a00040bc80871b1e00dc796814f018e167c5a68e7302fa47c4765414f806e3cb4000817920b23e6c21d8f9d010e363c02d8f8b1c36022c225814f16f647ac7cf8b1703e207d47828e971d95053e01c80e725521c9c3eb84610a9e08aa081c0e724c6027a072c03925521c7c395886481972f9476540c5887a10ec7cf89111f3500de01b8d8f014705e403dc001010d00f60458eb51f3e027417487ae806f01ac1078da2801b04740bc8ee8800301ec70d80f91f1603d46c7803d1f36003479681eb07be3e6421d839501be028c3b4876b0e42336c7c38f9d00023d9403c8f5d006e167c16382608003) (q (ReplayFast.packedGroup 6 0x24427d819719a61d8439780c905aa0c0c7c5915f0142027470d4081821e3c1404a80810402032c9538d8e819700fc7cb8037000639cc006800100b600ec07480790e3a045c98a4081806e000c739800d1d9602046c7803b01d201e438e874b088a032a040c0010096414c08c8e1b171e10cc0a38b7109b2020426f83d3271a11a2087c037007e3e5c0018e73001a043c27d8cef19a6363c3af90530e9e064476581038b5a032e4c093111f2900de7cd8881019600dc077c01116f622a470d40379f36156c000803708e1032e7cd80031ce60034000814d1b1e00ec07480790e3e1cac065855b08d6107c2198102819700340018e731f3605346c7803b01d201e438e875b11023e540088e1b01963b2c0f3811d040a462c78240cb9f36004470d80510126032c5b888811f2a00fc7cb843f075a00340018e73029a363c01d80e900f21c743d383eb0d3201840488001041204740f280ef03d23c147c98125258a47041a98f9f221e16948a782330e020444089916509010476049803f1f2e10fc030809100021eec08bc2d501b9032e4408f95007e3e5c0018e730956131466c80cb1d95039e37c84e8819741f44c0403d807a01ea051c0031ce6042c08680ca807f00fc70d80a3002102ee0928be4807f0004218803f06763e6201fc00108624cbc02880bb076a0f543cf8499000639cc01f8d8f0076045c8c78f95013200341fd80ed00f21c7c3a1813502160434087914f1d963c14484820102ee2bd4364922509c64dda01fc051007d027e32c8f9e80e3363c0388f5d001a192433386591f16031c7cf80eb05ba1e4474e40718b3e420202ece290c1500460a68010807f000483240119b1e000c7398011021a3b2c006883f16f6056478d40119f32039c0018e73007e003402e8d8f00223e5c21092eb023a1cb45bd874f076622047cd813320e9004602e8d8f001a00448c78b7b107d01767cc80e7000639cc006804b231a4f1c79681911d96053c7ca843902b63e5c1da807100220172038c1e7007e05440bd841f10e5017604c80711f32039c2a785511f3627bc782805d089e114c5be405d80ba000c739803f0002027c392916105aa4cdc7c9415b81ce00fc21091bd013d053e8c68f2d278e064476581e71f32000c739800d1102053c7cd918f0aa23e5c2108150829f039c0018e73007e003426084c91f363b2c099810d0e9a1cac3a1809f026a107c24c804b234d01c6038814d8002481a038c00d1b1e20fc7cc8d8f0c92039c5bd8071076622047ce8f97134e3e6c97584210e5a1ccc3a787d708be153c09983f70bca0ecc2748c2509e104ce0018e73001a12ac26490fd1d95045e000843100a23bb41da800d256e4a448c284d909ae4e34217811680230ed425580031ce6003400880711fbe13247cd8ecb03ea2a643a687510e561c8c5e98d8f009646349e38f2d09b20cd42ab401180223e64051c42d022900460518d8f002213649e340a38146003441f4011a522386c05183b51f2a10e42558001009643d41ea841f000639cc006918d03223cb4765855703ce004439440a3876a112c25580031ce62dec0258805231a4f1c26c83d51c363cb40c8841f0aae3b2c396874f130101c67ef80011f3601c490380a280e30ed41f99299231e00040a690851c9a357c27a858105f601c47cc92cf08d6396426a83d280e312ac0018e73001a000421d84c91d9601c422b8551089e04cc7968e1b03a63bb20a6d18f0956000420f842d08623e6470d80e7087604cc765920702b104ce04580031ce60034000810d03ea1ce454c82d50e9a34ac39585571e59028e6c78fdf231e12ac0018e73007600347828133083e10b42188f9902b2386c0738ecb0146027a099d18f2542421208cc0031ce600fc0068ecb021a079c08c84ab02661d1409a8499029a107c0a8854f09d21be48c8414d9d9604640a3c4ab1d963c6c7ca8cc3189904ce0018e7301c60034000872d0ed2155c9f2841f0a9e11aa08cc0031ce6043401f800d13021d343a18132822b000419d41038aae386a03ececb021a16b201ec4af1c5900e620f842107aa014470d4003800600e47ce8055095249ec08a9144807300040038c7f1b1e153c0068f9500723e645bd843901da12a401e841f1886116c2d187d30e423e747b28f5d0b3e1bec2f7403d81da000c003854f001a000477689171c360ed45e98f970e4e108498c40399f2a0004003800318fe15a42ad8f2d1f3612a401c818909ce3b2c257803d1da100e600184a900aa001c2ad8f9b001a24fc5748147085a3c147d58f9709f62722001c0070ace00e470d81d71e5a075478281e5011a001c2a7800d1f3203c410b87690eda1c843eb81031f2a018421c91a3035e363c5bd807d1eca000c23083051eba0c6c7c541038002040c9038d8e8007107c218800308b5040e1d980391c36075c79681d51e0a0794003854f001a3e6407882170ed601340498f9d095215748d689171dfe0454a1c8103229d00e6003854f035e363c01c8f2d029a3c1408f814f1f3204645bd8ee909ba3c6a08cc0e1001a2f4c08c87231f361dac7b7414f8ace001a0a6c039013637b201cc1af1b1e00e402a8007001a0744782814d1d9606142b48f99029e056408e841f256d05662648b7a829b15a40a58f991b1e00e4070800d0e521c74975809f17a63e5c20f8b7b076a) (ReplayFast.packedGroup 6 0xffc28c81831ae62d9c2b28a3e81db121c0768d4882231bdc5f590c3108a4104423881f01c203bc02280e917822f740888613030614645b38875147d0446088926924a223940b1411180ae2404201850b1cce04440b141138dee2fac0748bc101c203bc022805712020e6442c86130a3249440898d730223104c0888ca4822703a45e0848701de040c4808b652901040e08180e917820384077804500ae2d3c48081531f5a0e0c2bd861310b2183448e8519022309048a78e5716cd03be0748bc1090e03bc5a780a92076211482086f717d622e428c810fa4be2d9a077cbd50d7a211c40680ee82071bdc5f540ef81d22f042c7856f0ae22f74357945b01db0c845b340e98dee2fac86184e313e203a426a8bb281c302fc5f58e0d09aa240451f80e101de2f0486188450fc641041e580ec81df1afc75883cd231103b65d98b7d0d6a3cbc8648b670c262f74633805a81c302fc0708bea81d321143f188bd16ce520c5a740e18d16058c1e58eab17a902fe51f80bf1a3e2e8c0708eaf1781038651f80e102a6485c5b340e1947e50545b340cba296329205fc6f317d20f344808b6715c2020c5ea83c518f2017a05ec04d023e07540a240bb8df227ca051c9f307323eb41c089db18722772050c6f513e9020618489cc80ff1a3425085b08023004455e407d81660b3a03dcc411b8101e630a83090ff901de74486bc80e31af4423928715a5016e570805b0612294a02dc31500b62b5403b807115b101de26e85f306da3f4a038cae315c21f9c22a8ace80b72b8c570868f1e620c542f98acf1fa6114422a836d06ca2b6419684e3033e064c0d181a51d0e3b6479f8db1199a0fec7158fdb00a2451201bc03717bd00fe18a921e8077197c39d82cc80731ee49db40379a2e4032008c6190c2e2aea006c0d3040a48448a7400381a20bc487b400180220ecc00084ab20e900060018e73029a363c02d8011007e3e5c00680011f3a47ac7cf8443006e3e640768039110213247cd8ecb026604340fa874d0e9e3e8c8d0872b05aa0b747c38f8b06260b148108e1a80733c6c00840379f3a0534000803708d601c423640378022107c01b91e71d9500de00085a71c363e7401b80791f3500de0a68d8f01c2000c739803b001a07d454c87670e99004600880371e5a31dc01c401181de00dc79680111c363e6401c807701da01ea03bc03f1f2e01dc7ca8cd90f621c9c01b8f2d0022386c01c80031ce600343ac807b80fe363a03bc4ab006e3cb401c81fb007e3e5c0018e73001a01dc6c7803b031e028c05d8f0500f6157c2b48f9b1f322dec0f884fb01da33b203dc0371e5a00041174077895600dc796818b007300dc7968039034201ea01ec373151500e67658f95007e3e5c0018e73001a363c01d803d007201dc66c4039807a000c7398d8f007600e4765810d007e3e5c7ca83ad087e018401b8f2d012200345bd8f9d23063e7c03c8f9b03ea16b4384874d0eaa08cc3de87b108120fbc2fa937d0c421ce407580e11f16386c1628f8080f300dc2918f2c807b363c01c8ecb007e3e5c7ca843f006e3cb425584af1f3607fc2af803d16f60f9c835906f0a963e7432484f50da2460c0408c991f3e4cd43e0403d806e3cb42af81ff000639cc01d803f1f2e3e54006803d1f3203b403c871d0f4a1c3464c403d9f2a00dc796803f1f2e0034837803d09ea10cc64c8e1b0f7e1c845e9403d806e3cb4000803c80ef1eb43d887510e4e02fc54c403d8ac611aa01ccecb00723e6420f81148073107c01f8f97006e3cb42108e1b00a209ac782803901da46346c740398896000c73980371e5a00348c68d8f16f600ec03c814b0e3900de0018e73001a00dc0f580771f3203c42a882170ed21d3c01c8f95007a01f201cc03700ee3e642a880f10022386c00080a1083e3bb402880bd01261464107803f1f2e000c73983b300720f5c24c925103b6032c765817b0076266a065c1cf024a3e94503834927f9028603b80111c36028402d899a814300dc03b8f990aa203c401f8f97088207ac048800d2346028476580cb23ce00f603b80111c363e5401e84b316f500f601f8f97075a1c8488a80771f3203c40018e73001a4d2c01e87591b1d032e03b80371f32154407881eb001a1d5a050c2d5000202847c590e900ee00dc7cc855101e200fc7cb844103d6003422f88cb0fa902860018e73021a00dc03b8f990aa203c401f8f9708820034183845f0fa61d3c081409f8ace039c238403d807a00da040c6670cb2052203bc037000639cc0408ecb046226043a88723013e0b5482a8d8f00ee0c0c7c586691af9027e01b80811d9608c40018e73021a00fc7cb844103d6024400687390c4e03a47c592091b1d020601f8f97006e11040f58091000639cc00690551b1e016c01d80e901423c141008f9d23ce02047ca83ad0196437c77382790a3644541f785a30d92048a040c08120aa363c7ce80a11e0a03a402d803f1f2e00dc22081eb012200348f38f95013e0f9c0878ee722921cf42a785250f7a1fe464c841f08d2192432c86291f3d027e82a80a11e0a043c01f8f97075a41546c78f9d01d2016c01b844103d602440068ee704f2452439f854f222a1ef43fd83ef1932102c299841f0c3e027c234410f8402032e04a8001022d02866c780e9000639cc01d805b007e3e5c01b844103d6))) (q (q (ReplayFast.packedGroup 6 0x433c10b42198ae21144a118d631026203430986150f9a20c40b18655055e0c0430792df0806026c21241f783ee085e3798bce842b274c5e7421195b208260418a3683f7020c72741f78d1a2b645358309267a09c40b18613219507d6379888883e318dc14f41ef971207bc30b8bd10de615cc43e8bce83df15cc6b18b7483db15fca4641eb861e4e420f2c6a9252e078e8cc90e683a3040c75b41cf8af64d6c1208ec5274906c62b48db2835f0adc2a64199878e4faa0c9cda70d9e36c20c7c6191e5505ee44d864e82e30db4468415b83a6356a05dcbc301762ed20acd215281d02ee0b88b92814700dc20e40a1a6c64132040c0a101021bcc05140a1814227c437a80a28143028c0ad80a08147028c4f981af0102028e05184d702b1028e05180bb13e2277c22a818e814727d44f280bb13e2028c4f586fb02f627a495289ec814727340ac80bb13e227d40c98163014627b442884e11c79064e05d89f113ea279434a81590c2e15cc60a85fb0a3251042e640a3814602ec4f889f513ca1a5437d89e91c7a426430990bd243228a44f340a393be05644fa86fb014505664ef89cd02b227d40cc89e9017627c44ee8309138e064c4ea41598df605644f981af8176056c4f841598102278c0ac89eb13be063c05d89f113ea31ac8d486130c2e146428f8163253a279a040c9f3010227ac0acc159138d02ee05d89eb138e1be400241998332278c4f28893109e1be486189f28333279434a86d11c7a27a44f8819913d6277c22a879b1b2227cc0bd89ec833327c43688e3d13c627a48d489de8327146428f92f513cd028e4f489e1010227cc368844f017627c426b8e3d01460e844ea40bb810202ea0bdc6fb032605ea0cbd0d720e9064e4f289e9032627844ef844f032e1bcc4fa41979eaa184c30b8d8302c5064e4ef89e50796278c37d89e90df21bcc4f88cb313e9063e37d89e8814729944f240a18de627ca040c6b5031e275c04089f101421ad40514081832627d404089d724022772040c6b502a6017c04089e083271ad40c94081810227d40c9c9d70147028c4ee408193e6064c4f686f70d1a27a422980811e61064e4f9819313ce27744e389d7037a3bd4425815283271bdc4f4845313e6064c3f689dd18ce275a0c9c6130c6e058c2b99130831f1fb44f940a38146063c4f640a3855e403c30980a2831f003c4f9418b961e50620c2c25f1ced05ee37c89f082b7056c4ef41718ef2058a0adc6bd109a1c544f08451010219520acc08313ad05462439272829f51440a9414d96b242345ad414b895e43b20a4ca051419051e02b85a08267484c7e9412386421e8a08ec0051481046606a8646813f1ac404f411797be2a841f38a88806f1bf401b8333144102de0c48d84813f0d5c777836c806f00dc96a86f50dfa476c08b80b70232071408e87ab059a085437e86f5023a00dc8ed811725aa027c3d582cd017202dc08c88a5289a164c131411d806e1bd437e91db022e4b5405882a701b9046628a86851fa2225201bc09f0a16104404c86f90232197c18787ab0cca082c57e853f27960dec717836505e6054c6e880370001046608c840d013e142c04c811d2112353a08ec2d3059a02dc155914e82330464208809f0782103428580990df200bc00d832922e62bf41be92db0f5602c423382d30dea1bf4881811d218e2494358816b1e4604242ce83bf1282018c73d411d86522bf437a801b005e45cc88186fd045641241948afd003600bc8b986f5220608ac9188e1f124a1ac42ce93d28233027c2858099010602e4a1c81ff0f563ddc9e49152813f4dcc05589911cae4dcc28792510926045c05b914f013e1994164802a813f222c289850f09264dcc08b80b722f63bc472b914f24a21a1433e82cd04b24f442879373022e02c42469251013d045e96a843516524e44a344115a8020df2089cc6702c504469418ed6821f1ad480a40ed96ce02fe07680bf02c62b844438a3e817f2b84070810f0bea1af442387eb02a60c845e680bf178203b45d18a3f18ae020c5f58b9121c23bd2087c0bf178203b457086f717d617d40a983212186397c5d988452082211c40f89011ea228fc5ee80830af22ffc8e88349008902fe51f8b67021e2f340708ba3017e03b402281bd110a42249e48d031766146429b8beb08ea2164098838124fa45341bd410f81c22e8c35e88470fb6043c8468bb2821f2d9c51f8ef90d7a213c40380bf17223aa45be41038af64dac12c825b22e2104c8a740bf817e03840878bcd0206104407692dd0c2615ec9ad8ba312022fac1e783c7192a2ecc24689251e2e45fc356912b0d0e4cac805410f8dee040c9448bb3207e211482080ed25ba184c5f58b6712d2146410c410381da2d9c51f80258106054c1908025122903b60708ba31a422f52074c47728ad038651f8ae101c203b45ea804501d21ad4480825904b64f3c0818b670642002c37f857d2651040e0768bd502a603be4438b6681db03845c880e9179a03b45d984d913e21af4427880718322df2076c0e9179a40fc427880701da27c410988f70aaa2f0428c8487021d03b609f80e9179a40fc4278807109a1edc42387c7101a1a3c0708b91001e03b45ee8b7d05963aa45428beb0a322d9c570820f24024aac0ed40ed9d56058a074c0e9178203bc08186f717d6044c1c080ed0222) (ReplayFast.packedGroup 6 0x12e42cf836d07d90fe61918321004e27020e5c02706420c8c4e081ca84d7209c9dd91ce83af17a438b41cb89aa072c6a2816483970c8c01684d908420c941908683004e08ac21781cb03ae0fe406d816d03fe07f46f4835504ca51d20e5c4d9045610841908027090a0f141d981cb05aa09ac1fcc22f27de03441fc442f864613641158321004e1ac424294b907ba2efc0ad83b30395108626c82d989ae0db2013c4a9004d09ce32e8468807302649824027804e015c01c4139882a184201cc027079a00e419080471cee135c5244047803202cc5f8805720362a1c139402789aa00e419283230d061214023934f229e38a41d9861109b20aa409c901b004e06cc0e5c459250a3e320d9c32506424eac9429044827300e41918325008e4d3c8a783b309ae13643418e290c160f1426a83211cee08ac617842f027239dc07588c7129e1b3c52441398cc23e82075d193296a43d2023c0390d0646cc01c8323064a12e413140398d624e7463885890af6161c26a8039008e2fcc9008c3907ea015c8a784211aa9011e01c84d709b2011c26a939d0b0e15ec2c48c710d62015c0e6805301d6072c7919361229d03ae24284d501721c2c9599357036644749f78c8d086900e626b84d918e21ac4242934f007205c49fd4053a6fe3ccc37f403989b2011c9ce8c710071013607582d920fe095201cd34f09ae13542bd805100964ee454382d10c1200e480d802717e1011e9ce8c710272136426a84d70b0e15ec2c4843b00a6011c026814305a200e611585ef007110ee8a78fbf028904e609c8c7109ae05c20a0c48517e649b41578141023e02f447e82d0884312142108bf324da0abc3d081bd038a40bc9fd805721b510861059257227a4392205c6650be500e61b69333246e42aa014c4d7003600a401884d909aa08ac429816b064a1214358817106da108476687dd24ee355401c85b9081639dc2178f4a8817082c429802f081510de50e8859143d05c60b58325005e1ac40b8925c885f293c4e54425a00a36fc7728f4b12923fda204c4091d75108624883250ba61f72204c031005200bc0a08b3126361244192802f0811102e16990e501624b6a204c9851325101e92a859d05fd0fe66f482ce87db02644948ffe87d70e2c51543e98ea649da1f2c08314550f7e0f08a2a87b33d0c00943c18dda1a7467343bf81a211c21decd5d07b10eb63888fe4875717cc2f7862d18dd0e361c6837686a708ac1a98a62872b09bc6054353938a253a1a6ca15089e286219dc57b0c1a4e4c67d93c4822b06f408a4335878e2382197c1b919e646247bc91050c190c6e9348397038d0c5e1848c3083f707ec65f431388225134933430d8b3248ba158c52505610c16243911124be06f418283b5082e3c3c85443079a320782182d27f06650c0e19086ab07162694887933921aa50bc73b41d1a2da07420adc1f902b5028e0518416804b02bc01242f1a7ba15fa170c19113fd0b5e347886885ab07f468842cb864a30a2090c1210edd0a8e2c2943c815f02bc972427d805e1f0a13cc0ed17d1080e101923a84cb1ab418b4261812e308a112c3cb044908ce33e8c06839b15ec7fc41cb83960732118d3730e8108a66078be2843f0d0484942198b02181210ac7190cee375a0f8c5791212051ca24848f0642325a081c3210206391a0f7c57b22da4dac4438d4f198e45c20bdc7150f9620442c7856f18b9000e0018bc7042a058c0fb8bcd03e207ba001c17b179207dc5e6821502c629ac184821917a2438c5e785e30d4215e430b81f1171223b4a5584691fc240aca2280030c85086637981f7179a07c45c48bcf0d7a29ac42683090e2a52ac32a4215946e2b6410c8215178d086656c81f7179a07c45c494ab0432087c7c8825327722d7a10cc1f1171207dc5e694ab02f62f2404d8219179e1bfc9fa86bd0806211c3e3842484332b64056858d11da1bcc10c8b5f044f514461c421997a207c40fb8bcd171252ac0bd8bc9168e1a5c1c190290c26461490c4217a1363774108cffd02c507c610c82170432089c35e88470fb607c45cd8a3716be44eca0a8bb883e3089c10c8211178e05ec5e48ad911da28dc35e8847101a103ca12863703e24fe457892ef1d6640e2113c211178e089c02f8bce844f1bcc10ccbd103ee2f3456c821902c628dc0418c01178d087e0fb8c451799086610c861303ee2f3456c8a3701064bc45e38a6b04a60c2433a421982f62f2456c8c6716bd08262f08a0283ef2b640bd8bc903ee4ed45af41f782c61be45e781f7173619bc10441f78df207dc104cbc70dea001451b41f78df22f3c0bd8bc905c628da0bdc5a303ee2f440bd8bcf1be221148208209168e377445c86130a322d7c56c8153055e432c9258bc70d0202a402f925f0a8108262d1817b03ee2f3c6f88847103e2f44104816304320e643098b5f15b223b419082af2196492c9368bc70d0219ec742825305a228dc0dc80b327f508262bb861f0bfa0e6414e8e9f16bd05ee0fb8bd10b461be45e68209073e34b45a38b5f04320c840b18f51103e20c41d0817a8413218438a86f9179a07dc5e88ad9043e2f1c5ba847f04122e2210fc85d101a508a10ccad9070230e45af41f783ee1bd45e64215910e2d7a0fbcb5f16ea2b640fb8bc704322e2410f81630de6085210fcad921a2094c9568811109a)) (q (ReplayFast.packedGroup 6 0x73482b836b02821bfc7c68e450f3e2bec07a860b16aa195c51940f5a312052400a404789ae011a075c15316d1011e26a8047004e1bfa023c04703aa04ec0a1809509b2009c00680eb06220c3c86e91010df24e3432f866501ea054c8c48aaf055a017207ac36314ea48dc161826304863b841cb87111fd903ae02381d505a6050c09d809500ce453c37c84d902662382029d18d21ea03d40f0404789aa13640068095004e011c0298107028203ac26a84d9017234249de8066820f136426a8141020e02e495993bd11d634549c0414189ae13540139376820f136426a80eb87ae1cd402b93bd05a5014e26b815309b20dac26a8ab1003e0f141d9805303c223ac87d81f920da0e7407583ad16a903ae26c8ab109aa135c1b58153078a0f2402981e103f243ec00f906d07720ecc0188033012a06f42a48d6d04ca2f7c5eb942310162dfc5f69041102a26fc7a88cf680a7074c8c985b30101011e26b84d9001a0dac26a80270dfe00140298047003e0ed41d983b91dbe4dac139865716aa28cc07592fd01ea2c32023c3d70e6a011c02b93b880a7009c26b84d50dfe001426c800d06d6014c05c92b3277a2c3447581f9223a4b7c1ce92d7086a2fec5aa8c7125323f92013c00d0dee041c0a081e3039613640eb8027156207949de804701720b140e6900117fa04e20f2c0270396136437b81071f7e00340a081e30d5212140a1813b017a10ec47e84ac804f072c26c86f7020e3efc006814103c61aa424290a30f26079409d843b11fa4e1401341e589b21bdc0f241d78396136437b81071f7e00340a081e303ae092c8518793009a453c09d81e5a82e3e3422c8ff3285a0792125c10703961364006814103c61bdc1258143027602f4033843a8497075c0e584d90dee041c7df800d0282078c3548047039a34fc7e0812b06560d2415682cc83af072c35484851eee020c1e691ae839728ac0a0c107055e4fe437986f70d520034242814100a6434467986f520ee015c7bc83f5203a136400586e703ae51820a0c107055e0504936837b0d061b920a0c10703961b1c0a08683225105060e581b9020e1b1c02684d90dee3efc37a86a9090a439c9fd81410166015c18341cb820e0abc9fc800d21b6072c125826b1c42391c72281c884d71aa42429077020e1a0c1948d4f26d5092e006810709b24fe40e581d7055e1aa49368f6b06f64214595946083af0abc6e3926d06f60ca41c7816e839713647328bfc82930ed49b541078de601a207ccd0104de306a034c00d02a61aa40068485148213640348a010d8e0f341ee9077074d01a652086f509b21bdc006836b01f236cc0838a09083201a42549417231a33aa083c0b9086a0f1420e40f994821bd437b80f91c3a11a207cca410dea136437b800d1c3a282420c836b1e8e01a41098bce80cf4544169405181522902026c033004f1624013403b812e04e2014c263048a009e1568138802b453c7d28fd0801b1ac4006848520ee0514682400d89b24d3c0e5803b028a1ac4242800d05a6014496683e307ae3ddc014400da69e009c0e582c50a9a051402880f92326052401d804d09aa135c3588485273a4b341f183d702d610cc05c8067002a0034260916f0bb1005601d939d27be0052033c5c70b92075a013c485009a4d3c0a481cb007613540a284d7004e1ac416882eb273a4b34985806701461bfc77a838b0f1e36a46e5816b02da4e9c708863c80cf1ac4175930b16ca092c00a85d306da4f1c08383190cd228cc4ef826b24ee05b4033426b86a24abc2d941078622041c37f8a33249100562ec84c90029092e2e385c915e6092c37f85430c7a3bd4699901b039105260a482cd028a135c2054149a69e072c01d939d0b7212145b284d7009a009c1259435079a09ac01e90a3029109ae358836d06ad092e358816b1e4600f41af41cb828a135c2f784d5028a135c01d80270d6212140e583cd078a03ac9ce858b2656092c168940508660fd40ebc36d246e0d4a0e5c1450076009c35889fb2739013602a804d269e051426b803b004e1ac424280eb09aa4e740e581d721aa453c2c5813b27be09ac92e86e70dfd09ae358848500764e74013814521aa162c2e985b9229e135426b84ab06da08ac01486690849075e01d939d009a135c1b68c48839700ec9ce804d0396005600a8c48839700ec9ce8583006651da026d34f028a00ec358848502d6015488783d7229e4caca02804c829339dc520414589b20b64358803b090a26149f4816b273a16749a784b882674e3402a814480d334cc0a48ffa809b10240a2403b89ae01341fc8323064a072c049914f0972238426a83b309b2464c1e283210d06009c358836d02661bd4135806928ee2f7c01d912680d301a492c85d4809b0fe419183250396024c8a784b911c213541d984d923260f141908683004e1ac435a8e7706da02b4099804d16ee075c135c5ef0cae227a0ebc3b3078a28cca0d8afb095238eca0f413388d217cc519924904d6075a026c1cb07f20c8c1928093229e0f1425c88e11cee02b435a83b309b2464c7148027065a12ac32482e328ee17bc7ab80011eea36fc7fb8fff14c6013413d900d026628ca0e5c32307f20c8401394b903960f2c1e2934702c9072e1fc84d909ae072c25481e106460c9471483210d061ac490680272972098c1928321004e) (ReplayFast.packedGroup 6 0x6dc0f186f30df20794046808b011e08846ff8e072872077c15782a7196a420c02a8e091c062fd411e839d210e43ac7008d6d1bee1b4c2578982847b373475e422181ae022c047822106e61b3471142219e8606e406b81b703c61be4110944f00ae015418342218de61be421681e581060224048808b011e10d47128e05263a0aac153803d0c8638d4721905d1c7e1b4c4de89b31c2648f20f1c6f3044207940db80d7047a0a840f18ba104061064a1392df0d4a3b1a11ec0d7036e088420c93b9110e2c049d38db884431bcc06b808b012238140478e2506e638d40da82af036e1be411041e5836e035c048808b011e07947128e0506e60abc0da8e350df21bcc110c08b0122023c712899d0a92390c71f86d30442270a0f2c1b701ae10649dc804d110e3ae20f1c2af083106de06b88d5037a212c0f186f3036d078e0de8e0503c6022493e81bd1c0a0774046808f011637fc1538ddb1be6105a0f1c1bd24fa1bcc041840d153a06de26b81dd07fe07fc67140d78de6035a0d6d26d055e0ca41bd838f02b1035e37c81b70172035c0d6822103c62d7c048808b03ca1f141394221811a02444d4899512c209ac91f84d70f8a0f6c4b741e3836e035c0d680ad016602e40018089011a023c0f1926d1ed60abc1948d47155e3c241bd91e323823c042a88f0a83c7024418c895512ae256a0d6c08d0122268c4e1898f126a496c28f87ef0fe2207443188b912420c849e5837d24da0e0416394a91fde385447a40d7836e02e40f1824b035a257c4e18b7d089e035c1c0838312424f2c49a40d78172092c05680b3011a023c7848f19058e0b1417a80d7257e082c73c40d7847a035c11041ad816602e40d680b904ca114c4934265811a3c4c3658f1e8497351c2378b10835b022442592bf115a359c28c801509263af44858091011e06b44ad89130d2e0e0c69e41ada47e06b43e28d41123d078e0db80b30172024404789a31352078c5af884b257e359c4cf85070c2e49ac75e881d123621846ee41e38112145424a8493002a2d7a0dbc6f30df209940f181bd16be06dc0dd82d7037a02e412542d7815a02cc10c860b110618420f1c6f90de602e4048808b03c62d7c0f287c5126a09ce213892683cb24ac3f4808d0122496c48541e384ca1be437980b3017206e413d82730a32151426b82d703ca0b6418c89bb131e25ac6c681e286330234048808b084e06b43e28aa513150b6604680910116270c4ca896f084e490c97d42d7811a25644cf89a313524ae44c3427b84324daa139c2650df21bcc0468091011e09cc4cf89a31352261c9358617104a14743f88973245a135c5cd427381720234048808b03ca09cc35184d704f6270c4ca896f084e490c916427b84f6262c0d6898e84f702cc0448091011e147c7e1837506e60aac8878c4a84e709ac13988fe84d70234048808b138626544c1842724864502132c6f90de602e4135826484e702440458427035a1f143f4887684d709ac379830b016609cc2868ee30d8241da139c6f304d60b1c53c80b904f624bc163827311ea1a842c0865305f509ce1298273124d09ee05c804d03724d0a139c091011615c4736426b84d61e7c364924684d71bcc37c80b904cb09940f2823d037a1062132c091011e267c4d189a924d62074430909b16be246c0de86a50642106a125c1e5047b24d449881ad12150796048895f12c2256c4ab8955037a249a0f1c94512a224e44a581ad16f907563258a72835b0244045808f24ca109a0bdc58d0152054c02f804103aa05ec7228fb5001e078c5aa81e5089e1af4423884f0f8e201c21584230ab2026c201820f03c206b409f920283cb16340a9817b00be3ed472281e316bd05ee054804100be05ec5758b070d221ae4007884d164a1c541718b27161619541848a5882f707540208acb0b1a1a440bd823d249234d4584417b8a3202a40a9817b03ca2d545828b0883cb1ae4423884d109e20343e387b7100e14d4572417b8b1a492437a86bd109a05ec57041d580be2b4402f81530b1a39147da81e303aa2d520f1c1d70f3e353c9dc41d7855e348c7b591050c1d075605481530082036435a805303aa02cc0a18057150e07846ed84f083ab02a435a804100be1634029815301b23ed47228e292312182c3098c350b5e30ec0d6c0410152054c35a82e327ea1bfa071c6810916121c244804d0a763acc8a7404183aa3484020409d96ae2b444258b868083017c5c1804102a616342668b551606003c9da8c72808308f422786bd001e06b4423884d109e12ac40687c70f6e201c2ba8597084610ac1fe8a850882038c020809d24460fba0eacd211735073685881cd206906b602f81530152000c03881ad16ae2e144258b8721620b5c0e6c1a908063daa0d6d0430d72211482081531a422e5c5ac8b411dae2e9c9fc86f50359072e11094911dc506b60a986b5169609e42298d211e622e7c1808e8504a606b45ac417d890e173c0de937121463e920a4c64d2392154a0a0ce7f1da605f46d34107812e026406a91cc81eb01341314053801a0144023c00d090a136402384a909aa077c05c80530d5a505c22c84d302820ecc39a405380a612a402381df0172136426a84d7001a054ca0b8f8d08b23fcc0a08735076635b41bc8b6880a7011c25481df01721364851805326ba135426b8027001a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c132c4ef0ad6069a124c2490479092e0b18d37278109262bc86af028e52341a591f8847b1bdc11e8ae5047a092451089151599092637e80ed0d7a211482088470fd62b5c1248ad4847b1af442387db0dee08f49e086fd01da211482087eb04962e5c89d8ba8849709248468b98849314ac7978f031efe40ca11ec57903ce1abc11e86bd108e1f6c0a6423d864246e48bd8033113108d610e852b14ce26840b18c3916b5087653489a102c630e45ae420d8d6a016a0f3c25b03cb0f3c0224009801211320f1c0090f51065e004896681930024064415d80120572025c3211cea35242bc86af009616849f19443032d012e56786af062a0c841ab83810af218cc73a8d490b3e012c06381e309a23c6a0f1ca73062a411c0e68fcb1b4e0fec3f3404ba38e012a0e6cb3906122972084c6af064207348dc85f315c601141e785b9205a0c8435786870b7e0a048a7812d275e48bc08488a9231a475a084c04503c60c5414083211d8649a4216843128a21b0c08441cda69a07320f1c3211a920e2c7bd83211b963bcc37b84cf07c249a44f7837880970b9419086af221e481c02593c7229e427c2a682b7121d07365559338836f13c400684f2831b0f3481c418799f618fc32292cf0c5d059e17e865d0c89057e76790a682b7403c5ef41578da204d20a5c6fb000504d63798bc481ff0d7c0c3818d03c103f637b817a81bf114c87740c3843a1052042c201024a0832030c061033a481c030817901fa3d2c07f8fd301be22a471992ff1d262464396872f0e8a1d3c3b583a51fda0644772810d243a4f944c08135065a153c25584991dfa1bcc274406180c2481c07e8f4b01fe3f4c06888a91c66021489093990086007400f8f751d2612ac1fa89770b461cb411a874f000226041428ee5069e13442e940619fee4f1c004920702f20404802843900c203f47a580ff1fa6037c4548e33032206747728e9303ce030c804921d12320e9419687291fda1eec45b82dd2019030e0f385510295030635693e2817b06e47914091855e3f54936408f9a4a3972046c08327024a6ca024055a7464d4a012c3b111e62f7a004c0551a3e06dc46088d5004a211482087eb001201540468003112e011c42588e3039a239a046c009055e015435a84d50dfa1bdc471827912161a3c11e8381070630e4467408b834615ac115408983a2391a012c02511821fac46d81e50012022405588d4804b1f1c1324009801201540b18dab247900260b180551b56002401281e31215009600480bd11ea009447f88f100aa054c35780910116023c2bc8e590bc218d40608321011a106c7e28e41058e4902060c091011e43cc7e28f0d1bf2071a046c5790bc2051c72c805502a61abc0448091011e0c848878899082e09047e2402580aa054c00480bd11ea023404880c1135e270c86188470fd624d41908025131e48b4462896b053225f2012c055004a229a060c05502a6002405e88f50122023c061856f0cda1ae442387eb02ae030430985fe82af023404889b3125e00dc4c4922d118a25947318974818702440478600818301540a980890af239642f08147117e1c3c2038f1a817b0244047888e801302f400488f5036e211c40f87c700aa023c060912f11921bdc4cf923f1146020c4ad40c18dea0244047888f137502f600488f500aa023c4d6912f0dea26ba004c1b7108e0024478805502a6030405e8ef500aa054c1908d4908e61fac046809101861464284850511cd035e15593ce818701540a9881f1b96184c92788fa817b01540a986b513ba030c6a4836d00aa054c65589b70179030e2bc805502a61aac35a809106460c9406189b71bd23e1437b80db05d623ac6e486f106da1f2406b853d2105030e02a86b506da02f6046808b011e3c1c711815b017a3cd473e91930302367a060c57900aa054c35586b5011a022c047838b072227740608d492616470c1b38e231e0e056c05e91930b65030602a815307220e4c1c580c1049612340ab40c180aa1ad4046808f26460a94879836d1e0d002602a81530112059c004838b125e030c6a481572646122c06041578dee19c402a40c380aa059c35a826b2819002602a81b7108e054c004832104d6030c4974009836e211c00488f101871fac37a88ff00aa079445586f721de000c44b88d5004a3b3a004c05502a60224004815f11e2352499180c189120d24460400980aa054c37a81670d5602241ac901705060024243945b1a92092449784b71aea0c0a004c05502a61aac1ac91570122023c00489b11f76068ca0c8f37074a3eca004c1790da201540a9832d001203040618091011609cc71a8dfb070a1e740ab427380aa02348a686f7264626644c490b112e909ae02a815301120c841919481125d059e0db884700aa054c355816704d60c841c58eef0dea1364125853d18a2320c6e5426b80aa054c0b381b7108e24bc26c805502a615e404486ab0116023c125848d0a7a314458d83f102ca051c2de922b067e30b428792911c450996048808b0851092e3f581e5811a02440f2423d8dae34b4309900f11e9088615781fb0675079646f922d11cd078e02a8091011e36ba0dbc6bd00ab225c48286fb00a9035e7f38f45074a3f3202ac8c111aa06dc06b81e30de607942a4805483cb1bcc37c81e5011a022c04781b51bfe0abc6a5405581ae) (q (ReplayFast.packedGroup 6 0x15e4643408b89ca4e2a042d16d25ed00f600c80ea805b4e34012ca2b0033001c48486fd0dea009400c802d007a021433f86831ece0392042c02515fa00f401686fd0dea02148a38549091a4a8c28a86f9038a0db409993c701021b6c2d94085800e242437e86f5004a006401e81f115fa50aa01ec02d0dfa36b2016c6f5004a034c042802d007a1a0c118403d8dfa4dba016c6fd000e242400c802d0d0615e49f6402d921216840f89333050e322c4204019812e006401680d5237200f404540d380421be4069938d1169034e37c80d303fe001c37e938d0f5608b433581f11199034e0ff86fd28be37f4116408b81a6152a042c6fd000e1bd401280850a8a00dc37e854502a22274a264085804a1bd404280070df213040d280c1187e054c5ef91270232140c46680dd115207aa042c0070df2009437a80850982131426c80c1000a022c1b2832104a1022e91b921f034e096c09089b50e09021600386f9004a1bd426184c509b200140428ae7033e364c0a98a1c810b009426281a7000e009426080c10dea1be400280250a320d943c58381086d00960038909004a02148dc832124f2167437a808b079e011437c811c8117009404280072372242419092790af2003437a833901061be41284085804a001c484808525b20a247eb81f0810b054c37a80851cb21be41b2800504aa0002032c25700c9021600380250dea054c042935f03e21be41b2800102a6001412a408584b6001c484830f05863b84342867f0d06022c01e83b309a6095c1bd80851562137c5ef8273000100f677086830cfe00f46b4408b800e12740f8803d9ef2034c1ce40258dea001c37e80250b4208c401e948d0cfe1a843578f1b06ca054c5f985a30bb2184c66b800100c23f4c7fb921f1b7e0a4c55a8ac91eaa2a8201ec0250dea1bf401e80e701163f5c00381470b423f647d28349025a1acc34340e7807a001c1fb8025028e264437a89090dfa3bf44a180e7029e0e7476381eb22b619aa073c6fd01170f24073403d804a264437a86fd011600f41e483b71d7a13a201ec3212372001c0a385a10dfa0d2401e837d037204b4092811f1d7a1dcc085920705422b02085c311119a51bc167403d800e16848dc8349070e0e241908909058e00f49c3908b279e470c254812e81170c848dc8007004a08c40a385a113221bd448486fd27961be41bb8005054e0b0c16381c31b8e048c1aa868903920d2408f81bf270e042c1b681790386422c24c808b034a22c408b81970d710726018833515020722118c007121208c4144832127d908c60038147121208c496c82f306ee3de41d985f68463001c48486fd2372520407341c39cae08c20a7c0d303863e9437c814e804b19ec2be80251bfa15e4340868306ee0a9c99682910df22902148c153024600dc6498044804b1a0c5f985790cf61a044c886f5000e242437e93c31f7a1be4287814f0f5619ac012945101f61674169402582a600920a7d3c317e6033c1c4814f004b4f8401240078b3e001a139cb5104de29d2135c037014626447358afd26ca2cda12ac2551439094652086bd032f21148208847103e28ec5218f511479001e0cb8273269e3adc01b80830bce178437e83c707960f3c4e88fa50dea09443cb927b136a4fb4003840904d5001e0a98365210e2f7c003850320ae16ac03d8291143909460cb83cb0bce1bf427986fd032e020c1398299269e0f3c1e38fa5054227442cc80370bce17841528dc7034e09ac1b290190556087c12842a58dfa065c041827305324d3c1e783c71f4a0a844e885e706fa0de415582a7054a0d9412b81a6854b406413542a1a0ce34ac116945311850a66188904e84e70f940cb426b879613a212acbdf04de29120cbc5e7008a34745204119a2da04620a6c57b055e4e2c8df40f3829a15e419091b901b2079c17f407f8c3215c419686bd00fe34c40c78e850732213412a881b0e2a1dec2ee8f29087203cc0cb42658af23a3c2eb411795522b0c5508a91022e12d455a424b828e452a11ac6fd00b508965698d5715a907de86b8aab092d04260a693ce80971ad4084804a829b09649fb40d9829a0f2c0fb80ed01b20894a2590ef14ed08961258235044a058a125c1f701da2b44567845121de294a112d16d044a053211ac68b029a07dc07693230d7a2114820884d0e2a3da494f83810496096411a93552901092e568939f159d07de06c8579029a4c8c35786fd0bc207dc1e48147291a3624811854520120d04a4b40d981b21bd407640d98496053499186af0d7a213438a86f700063b3c13280d90d7a213c403884d0e2a0fac0a4426595a20c5c52940d984b20364a40424b87960532124c3e5159905360a68670847b2d5c18b8a60846718dc2bc8321071608cc6a4414d8af21abc35e88470fb61ad437e86f7047a0e04124824b16a605341358345021239820a6c6bd108e1f6c37e86f7047a0e041328045049645b4081814c8497092c07642658dfa1bdc11e80ed07020994041827302c634dc5214273810645b40fd8a2a84cb1bdc11e83810dfa092413285790d5e2b7c5a9826ba08e2b92132c23d068a1bf437b824901da1ad41c085790d5e09940848e6102c634dc5b54265868a0d4437e86b501062b9c13280631152383c1694249847a15e435786b50b42092415e833501063c9c5738351068a) (ReplayFast.packedGroup 6 0x17cc01081f704a628d49788bc30d7a2f040268933109a1c540ff86ff194e03fc3268e451d66184c8c4805c83ff0084271836d0ace40142288b8680ff2f0c03f82530d7a213438a8bbd26f20abc5ae41f780ee2f0a07ac0ad2772015c07a41df864251441bb8379056a06d406e415b8c2618640ad41db88a200820dfc4551a8506ce8578b2083372f143458bc111d2432c65f8613170e099c01041859cee094c35e8847101a061451c8e8525e628ec9da8a3c82370cb4054411987960c8408e8d67038a51b206bc3210d563bcc06b8686818b300408d40978b020a7c589860c80db0aa458782ce80ab015443d402180421bec04b8b7116ea031401086a50de62e0434a852500da277c1098b550d9a504c1c084a480db0084272806c812f0314036800d159d01b65ba806d24922e045678119037e031401088d916e6147c5aa8a2d012e1be42c0924b055e02b461c82cf16fa184c1c0819a812f28b401086f902c606fc5b98acf00da2ddc5be8f5f18022db2036c06d16f200840df80c50bc61bcc04b836109be48145179008812f03140108e15012e06cc55580211c2a1a942f186f914c64f1c18a934d05764ce490f41b3804238540628579012e13ac8be92e713be1bcc02b85e30df206fc12c8933278e49e42038685234e03ac9ec81b3069e2acc0ed89f8812f008470a80c500ae178c37c86a509d6025ca35834101d624cc92a409780ae15e404b828104ba24cc93c41bf80421bcc01081bf018a046470a805723b605a472a8c9116a906fe5bb80c500422e040018a2d0df22df45aa8321037a0df414e8acf1096058c6008de316d906b628f81be818b06b45318b3d0d2e0e0c08c8021159e2d5451681df16ee031410b88610e2a50dc1088aec83bf008437c8083110e2df40af8163061231f208ccb7900db077c0368acf035a2df408c8a6280db2cf40ef8b7d00da06b60d68b8083e3041c443822083df041c11041df8df200820dfc477103106b63798020823318646e7830907022d5461c83210fb2058a036c38300da298a010cb7f0d7a21148208847101a2b3c0df86d1145a06b45aa8021055e221c5bb8119039330e4056838127724d8c9bd4119945a06b45678b55110e2dfc08c84cc815b02b411341bf945a06b45aa8acf110e300a0d6cb7f0fda058c5168b5516fe06b40df8b770032054c49981cb03922e020e5c083008a096c12c80c3029215f400541c996fe06b40df8b7700322df404190c3109a1c547a7815f82be000a0dfca2515dd06b65bf81630dfa2df437b8a6313422e02097c617025d067e157808c832f0c3c9b64159827e30ca0a4c1e701861aac991825920723022097c82110be148201ec007121200f40f78eb682434a24799411996ee034e37e817a818700a40618e7102421bdc06182ef00520464061815301a628ac1c5832106fe308477a8377043e0aac09181c504ea501c1e78e76824300a451c40c380521ad406140ff8d6a480437a805a81bf15ec35a810f0be2092a069c02901a6037c31b8a21219628aa06fc0d300521bdc0a982ef01e628aa069c029147200a46908a3081870144049c121144100e619392388053037c37a8039002a054c35a811900b645b40498029079e0cbc15b83731e4900a60a986b500b600a41e786b500b6054c640916d0af6467c608902d1ad2034a049c0df02a61bd401c80150d6a016c8b6804521ae2aac04981bd21124f248a7409381be1bd401c80150d6a016c1b28153023200a4640800104522b2c56e826f14a500a68b6857b248e051ca35834322960df43b8832f277d00560a985f50d6a221c42582af27f2010496f82d1266217ac1b2893311c2214c7db8e3300020b7c11c91b51b7e0124014832f0029010604980ad016606b40dc81b502b100e637b80df00822d8401c80df02321bdc566815322da15ec04181e7008a096477188990dc614f41958ca524d227bc91794788073030c06f8153159a020c0268039050a08a437b86f50d6a03fc34886bb109a1c54001823d04f103fe5a586bb109a2d3c5ab8a610e2a0c5c00140c38dee037c0208b608073037c0a9811901a218ec07f812f0af6329493482b3057e030c1e78039245e1244343812b2682077a097c0df02a618ec07f86f5041903fe97782a927121504682940481bf1bd406f86b501fe480402d80df1de61bdc689941524023bd4190838b0d6a04642bd8c3d025e01141199327013e07da097c37f1e7503fe07f8249026503fe5ab8b590dee03fc00180df023234845b086bd109e201c426871516ce114c43c892d227230c40a48519041e184c1808391072632949808241058e072c9d440ff808a04ca06fc6f5032e309c04180ff0dee000c5b38b5701be298207fc38b032e309c041804504b204bc37b81191de60c840798c211a260b1c14380fe832f1bdc37a8133282a0e2c35e884f100e213438a88472492067c0cb8ba30fb6203489d939719e9065e08c9287032e2e6a0cfc6f70dea04cc924941507161af44278807109a1c54423811901ce03b40cbc4550291053e6908b58825f1bdc09782ee82672d646908b60825f1ad437b81b6825b4cec9b34121a40228aa08fc1a500c104760fd808882331bdc34f8d1a822f2a3c531410b8b362b9a075d1a70181039e6748eaf1735039675083bc81ab018451940d3990217c43539430812f))) (q (ReplayFast.packedGroup 6 0x4440a88113023a02142bd814722da38a401a8f59237e14549f98205000a4ec4734930f26d60dd436f88a0823b15ec0a3811d227e00d208ed247049e41dc36e8ca4822704440a8857b20ae008492381470bea00bc089850f0a222c740e182fb024a047436886f50dee1b7463286ab0dc211a4306828d260600048938a33175e12c457c8e2723760b9c3158b670ff221fc0f18e16823b04440a881130a2204942bd850f248e0bec0178147038600c40429395023a4adc8129012823b04440a8857b0226143c2888147005e070c042811d0dfe071c7c4831a823b044401781510226143c2bd81470386491c28882fb272a049481283548227491c55590570222044c01086f50dee11a406a41138222422c0178a0f02a2044c08e92ed20ae04ae06a8020823b055c2bd81c7204a18cc1cb4113a2da15ec93491bf0a2a1b8c9f8812b03824ec436f945a822315ec0a3924722da0f1c20892dd26b60bdc1208895229e3674933827d038a1b8c4418abf20224fca060c57b028e491c8b68029026a242444a811d078e104496e935b284a06649338e5b1f4e1e6413e8113229a044423280c12899047609a916d0af6051c4848895248e0474018814b1102143c28883f305f5052e8b6857b028e04d44848895248e021408e908b0062396c501916902d21bfc0a5802082d3159c234411d8042425c8a78e29006a0ecc7d3811d0046018c9768a32823b3e9c1d98021192e047406a4157a2da02ac0e84135a48e15ec0a3916d274a04d41e48d8922d22aac0ab914f229651ac5ed8ee082af491c9d28aab02a23b746a781570d5a41da0abd2471dba15ec9d281350792051c6c4916914060084042918f0dfe159c0a5c4e3278e28ca09ac57b22da05449c593f51f4e1e6493491bf0a1e14541028c3d0dbe502a08ec5612649044e30391fb02561452088c2f12171022e04086d51e81021637986f90df600840458179278e021482b811314650216379857b028e491c3508135023a104c9c5808509ae07b4132408b8de615ec0a3924722da0444350811d02a241dc34381350826022c17d938b010a3e944fb8d0304ca22dc7f641358af61bcc08e81510df2051c923850f289a135c069411d8d421be4923916d0822073c96e81690f3206641788f71092a220493341118de61be42bd808109ca3c5c2bd8110822715ec234818725b904469c593f281a700840758469234e314a02ed19d1aa5010e7fa80431b7900a608980d3175200a402e8b4509ce13940018b99022204d2089c0290296034c02e8b45010200a42a786f30225034e01481350052137c01480810df6008401480030426034c5dd86f91782115402e8b450da215643ff8ad720822d746ee821703e235ca02ec0290df22f040698bbb14d20c24014805d079600845c38fb11072201c37d802100063064272808080bb04745e0805d178a185c0698bbb02ae2ef42bc8029173229a4184864f10621f6c5ae8ebd08e6126a0abcbc1023a29a418481570c2a193c418881f20960a740c98bc51de62d720c9c3090c2a1f645ae411d823a055e1908b5c823b034c5dd8a3502ae2f040698bbb005229a41848163023a0d842bd86a5221e008437d800308aa28d4859846902723f3c17594191ec104760b180d3177615ec01486a50d0e00844748a35221e129c0cd85e30b3e4f1c5348bbd20ae04749ce848b07960f445d4914f0272038c1f38247062a0d7208ec081004229a403a8bc10612034c5dd857b11d200a451a8193062a5114587941904da020c08e81d9211641120cdc16301a62eec2bd80290d4a1a1c2d0819b0d4a525a0cdc0d3177628d4939815781062b5a069c0291f5229a40698b4511d200a40ab8bc5146a066c5768831105e20348208b5d081e2b5c15781c8833700a40ab8bc50c322ef430b81630c262d746338ad681a7034c56b4159855e0ddc77082fd0a81044e5e2838317523ebc10a40ff8c2e058a069c0d3178229a40148157178a0e0c6e780ff0c26185c5de811316b903fe41a8ddc81a71be401440a1815a4ee202ec6d1026a00a602e8bc50dea00a202ec0ff01a62f0c0508153146a01745dd40ff81a61b440148a35000a2c7a069cbc30142034c01440a196ba00a407f80a10bea00640ac4197817207ac19091b916524e1c9c08067036a0e24160418f874649d20accbbb01420ebc5e140ff814217d40148a351b322bda050c0a115ad03be05c819702b21bf40db40a181de2eec5ae8163146a4d845e186bd108a410434582af015a30e4168838104a60282077c6d10052001451a404d910e0062014c02902c601340778bc0809b01345e18a3515ae020c02289330052054c5e2859d029103be5e186bd108a4104345929f07022f0c56b8029043a054a026cbc300521af4423880d02c64e5c5dd402994d203bc5e180ff009a28d40c78bc500524c8c1298b450d2235ec56b826904de020c1148bbc831f2f0c36880ff15ae066c5ae40ef81fe2c840778a3481ff2f045dd80ff03662f0c026817b26921bdc35c8bc5108a41041848a7b1bba0e7c309818e81ff01345dd80ff00b5063e5418c67154d03fe5e1817b0dee2f140c7934904e2184c07f8c67177903fe5e1817b26921ae4426871500be30dc03fcfb1004101360268bbb146a2b5c02ec88716b901362c6805b03ee2f0c5e0804d018601fc5e2404d8b1a) (q (ReplayFast.packedGroup 6 0x327209dc321237204ec04880571ced066e651871b196105a628c86fd09c6328c2b5852b005205a4526415982f6053e37e80ec8197066c054807102a605ec37e80c300be053c42581590d06492c3098d2101962134422871520822e8c3278ba7074252820d9c05f16ad04be345812e817f02fc5ab419b9a42066c5188b590fda0c8403891b901861af442387eb101a49b4050884b035205441298029080622342c8419b8d7a211c4068d810dfa01c402f8e77269e1af4424858d02660c84050819b0006058c0d98d21036e477c01441b786421af4423881f122a3a641c0871b172d06ce4278807108a4104423881f1706315c15880291d322e120cdc0c31ca104761e2811c8333094c49b4121a0f610d2077d1b9044d017e02f80710b1a1fb4077812100be1fb4077819900e21bd40c9c0031486064c1c08c391455066637e80ef0fda017c038858d02434d840cc8a2a81df1fb435e8847101a01c407786fd1b024bc2077c0710fda017c35e88470d6a000c0cd86d103261bfc1c08c3901de2d646f38eaf08e600a4090831281df01c435a80ee833701c43f6805f0d7a211c35a819b00523abc0d986ff01de2e9a0d9c00300e202e43f6805f0b1a030c90086f51d6603b4978802104c643c4180806683371ad40cd80c30dea42720cdc411017210d448686ff0cba2cca0ccc0ed0d7a213438a8847101a01c41578321191635441be80ab240233cc147903d0036396c5b7856f0b22094c16683010c9e423c52141938d7a21148208399219a349c309819282fb143c014414387fe00a200fc01d003e0ae409c413b86420c14a0a817d0276050c3588f5280e301c4566858d00a21af4423880d0332066c4388e628333288456694bf00521bdc0cc419b82f628845668ad5033623bc014419b95b205ec56681991dee42c20cccae521860664566817b15b21af4190851f108e0c7c406867283332b342c684d515aa397c19080508327416c0144169837a2c7443a871282cf09ac0cb415183720abc13d936b0c1e01f42c0905e82973c3c1578f6b24da0dec84283210652366c26e816f1ad9010602093b8826b114c77a81a91bea00a4a0a8a38824b46e4190910f023b0f3450340d78b3a035a08cd1b90232035c37f411b8642096415591591f1d04268dc832102123522058cc3925be02c4a2841158df211a2089c29d0229044674d84fe81fb1b8434340e985da35f206ac5670b3e28ca057c0e9005100d604580c300a2054c05786bd006a21148208a5f14ee377430990cb14c100d606a8021006a014404e80af02a645b435a808b01860dac35e884d0e2a03f403a89dd197e432c309937513c103f6890859f1b7d035635a803504f102be01a86bd109a027412987810042275c529807524660a6a045c0510116027405781530af62884515825b04b24dac8b88e288117014404e859f01160f24057803509c611a426c86b5004241d41b280d48117022c0288153015e027401a86b501fa11a41b5857b00420f241e8859f022200bc1208243224204e47a983f3146504461e8825c81fb022c0288153015e02741e483d104ba014404e859f0d6a0dac2bd916d006a090411f9121062a329409c921f1fa6184c37b88d70daa0e640e6408b80a2054c04e86b5110e46741b480fd0dee29e416182f3072e011c59a859f243e15ac04540fd808e13c2057c3cb00a102760a980af005201440229323013a020c3a48ad28197030c86185390d7102be028857b2646030c9238045013a020c01a80af08224d6c55f824d019611cc2468c170d72211c9408ad2819721ac2da8f16813b2a8c028403582a6014401a80c30d6a02740658007007a08241b2839720ae01847f68ff7022604845f740cb80a200d406585e10d6a030c0028b4b0d6e211c3ed80fd005244ec51340fd80a2027435a80350186001401b8a2281c3038401440cb80a20824028809d006a032c30980c312061bf408886bb0052211c42287db20820382065c57b028e032c92340e1818644ec5cd8f7d1629027602886b5006a030c0228057263e0f5486b8005029a28aa01ac051006a167c991403580a200d41048152806b014435a809d04fe054c2bd83cb028e452c54b83650069027602886b5271a00f45154051802a014400a817b09c6005402f80e115a2038400a80fd0236430c42287e300be02a40a98047167e02045c288bd01390386010801501fa046c8618847101a213438a87c702f6163c2b781530dfa317407040fd81fa005208dc01500be008408d86bd108e21343e3871502f6054c5b58ae50dfa05645ca80e10d06317208dc015015205eca5f8b6a80a3017c1e940159692049408d811d00a2008437a8015008e13645918b2d13b206fa00ac1250236047435a805100423b5408d86f516c200541828b2316322cb471b8028824b1bdc08ecadb14722d240288047182e054c08e838317b1047635c884520822d845d6884b17b200a429590be80a31ad40618153173a014456d8b611096047413b8028823b430c60f41138af6008482b8a3320a249a432e93f2818300a40608034810b45b42bd8147112a1bf47ee81c3038a3e9457e908728fa152a01ac1110af6491c010905702a2044c08e8035049e24241a18ca5024a071c04241258222054401a824f194a044c08e90570042059c06a4085830e33ec8858a32806b) (ReplayFast.packedGroup 6 0x45b4012803501b21abca3e80610dee0214022809d23da30ac3438b1b069249cc09c94852296025c00f804b09ba0db204ec085006a0364008806122da02740b283f109ba011401086b5278e0db406a409d8642079c5664085879e021204bc5810c720a0c69d40858d6a004401a80d900c2025c8b6947d0b02021405a902d24aa027472d40b58b3e025a04ec4dd0ea60db432840978d5e45b42c09247028e0272030c01122da00d406c947d0d5e00942c08061248e051c25c8097013b101c92a8281190d025e35780d323f20d04075406180c2167c0224061802200d406c80611c6245b480c40858b7e0a0423140618b3e00d4008802501962b3202fd0d7205900d604e859f004200d435a83650006009413c845500be11a4802405f802200d404586bd108a410442387db013a025c309805f039e038202fc011012e184c01a80210d7a213438a802522da07ec5af8d9516cd00d604e80350d6a0d942cf802100c2137478d80d4804b00442c08e590bc20cf40a3914b0b0217840a3916d1f4e0ed472c833d0482453c31686f505520b0c335842d20a202140e3401180221ad402f938d002202d402f802505dd00460088e0d016b02fc05e80b500be00440418a42817b02d402f801102a602fc05e80f316d502f600880bd016a1bf435e8847103e2f9c5f58be12706412c5218b6b0806044a05ec15300be00a405a86fd0022003435a86bd108e207c05e80d9019209e40b1909117c1032665e8cc119760c2499e40bd80be011405f825b04b202d405e8011148502f605a801100be051435a812d16d60c84079948b02e204dc05e40bf816a004457240b58dfa02d4006405f80ee00440078bd9001a017c05ac0ed1342058a02fc6fd00bd02be0078ada80bf054c00880b500be02bc05f86bd0642211482080cd019200a448a81bd070249c463440cd801e2f62064c849001e147c72f8ebf0fca03240238c9f080a337a064ccc9080a326a05fc1530642059a05ac00f295d02be0078bc68023004437b80028023054c35e884d0e2a030c00880af0dea0f2c02280b5047a2d9a05ac37f01ad02be00886f500ee030c013854f02a61aac0078b61175a03b41c5813507b204945c54077801e28e202fc00f16c100462a782ee801b294c0088a6100be221c0068a1f00e3030c900808a8023017c530800d017e153c35a80190022022c19091b90212046c9f68071158a1aac1c581cb0232048a038c01101161af4426871514c2017c0848021003229cc05f8de114dd004600680c314ed003605f80110a4a01c4530805f015e055c00c8a7300ee008422a8f21152a2a7c006808a8023298402f8071015e055c86188452082006453980770da2060c7b48011152a042404540af80be01c43458a61017e00a428f80af003229cc3cd8020815f00a428f8c59219501de02f807114c202fc86180770af6055c057407782c61a2c8618845208201c4530805f003201dc539407194c202fc2a78071016a00a41998a10816b374c05f851f00e2017c530854f21863cf442c8183108e213c21e83810c260ba43f58807251603c40f480cd0806026427e8501090606ac3b080c9115e02d444840cd879649a40098a1680e3017c0228a61142601c401480cd004101c60de8070819b02fc02f854f0d6a44cc79e8a73271a0d3205fc0bf1425032e2bd916d021e40b40f280d9035e512205fc00f14da29ac37e8a7314a61bdc53088870d7a21148208a7702c61a2c03bc997253d01c69e4919e80bf29b4007c07100be032c00786810912121c03b80f50fd901de038807704a64d3c0078071019602fc33e805f090e1a1401d841b019a121434082cd05a202cc81c939b0a9a456437a86fd0cca197c2a281631f5e17e205fc29d017e1af4065800f090e00a4038805f0076211c40f80e30ae6058a071d35302c500ee24384890d0200ea066c0cb001e121c244868100be01c40a980a9007700ec071400f8b1a003c0284023859a062c168400f8fda032c02f81071cee01c435e8847101a163435a934f001e163c2b7812f02560db40d281a3019a3ed4722879f224a453c308860b07660b140b0898d004629ba095c05f020e39dc038800f269e02845b180cb00be39dc0978071001a1ad41718f1b1f721bfc2b3812a825f163435a85f305c617ba083c6bd0332211a07ac53b145502fe0d9805f01961ad40388053017e03d40a986bd0642211c4268849101a1fac08392f3025e094c73b8b951dea50540d48029171a184c6e58519216e2e12083c16301eb017c06586b500e2014c05f8b850b1a1a3c09d80510c9201c437b810700be16340ac884b01e9056602f8e7704a64be209dc0710c921ad40bd92010dfd02fe09d805f0dea02fa09dc13b00be2e520a7c48726e104ee0d9814f00be032c35a807100a604ec861884f100e05646518cb1031e066a0acc153218621148208847103e1b4402f80cb0b1a1ad4038805302d206dc42c81590a32521c928818505c633420dbc05f01961ad4038805302a605a419090c3108a4104423881f0fd620341c093cb06ee06a414e81b725e6521c8d882530da639dc17181bd175e42dc01441b7994232bc8a080292222292a0b4c6d102d20e044e793ca82d3216428c899082b3328438d8cae8277017c06586b500e2014c0ac8c39070221641cc861325de05a409d80291a4e)))) (q (q (ReplayFast.packedGroup 6 0x1f437a8ec680fb07f4037830f0622009c8dc80dc80df009c008806f05ea0e1c0f582cd00fa00f4046406f80de1bf40fe8097045e03dc37a92df059e0dbc9af804d0125025e9af8dda81270214016c02d07a502160cf826b1e7101be0fe86fd020a08b4037804d010a0bd40f582cd00fa02360e991f4810b07f437e8105045a01bc37a804d26be3694a34910907a600b4157860e80df07f437e8105045a1bd492b938121f5019e008802d805a011c9b0806f0172009c01b854513222ca4033811c80ef06ec014406f804e00d4023807700e2058c01680050ae6021401d81630052016c23e840523ee0c74037408b805202160de847a80ef009c0168163000a15cc03b80470642053c02d806f8052058c0378015006a1fbc3f88695080a207443186d92576180203bc047007500160028bd680e700140ad4071800a0f02037c005017501b60028bde80c3001457f405f800a287202dc0050761015e00284f680a30014850404b800a2b8a022c005120d00ee0028bb4806b00145c94027800a2da2012c00516a1008e0028ba4802b00145f64011800a2902007c00514e900360028bed01fe09e2005c4870051001600286bd109a1c540078011004a020c006800b002a2d5c5b1803516d500160078025001a1ad40028278801f003c0058b608023002c566400d80162b34061808b004a004437b80c30dea24cc01386b5008a13c400691770b0e162468292f10e6a0c1a006c6b5004a004437b80c3004e13c4006813d016601b4619400d8022009406186f51266011400a86b50be21aac37b8027001a13c408f813f004646bc94a8685007651549594023804645644c682c5060d01162bd81488017004400580c30dea005435a80710116016c06f8ef2803f0bcc14483a9093d002e01280150022003400786b5004201142f780510d7a0c848dc884d0f02002c42582af014202b461c8c8b04a6214c47092df07ea0c0414b829b00e601bc02586fd011a1e8400f853b00a61a04623404b96de015c10c401f8bea1e846678fc72232392a005c04500a20c8400886b5002a007c33d858927da002c04f89a5287d002e0228051064200540128011003e16249f685870d021ad402d86fd04be46e42f7800d00964b0402f918900160b2c0b884ee8097012c008801f0b12161c3408025008a014435a805b0dfa46e419080150c1e0fd41be81bd0616311c68484148097007c33d8681008a0144190861311420e04025401f804a004402280510d6a016c8dc8321002a007c00e801b27da018430986310096077c1c080cf014e027c3e4813d18650186022805106420054012801f003a4fb400886b500b61bf412f86bd108e1fac2f7800d001e182c30684032532017c7648379013e00a459b8ccf035223cc9268cdc80bf007496093cd0eee42b44c6401f804a004402280510d6a016c37e86bd108e1fac8dc8321001e017c305860d08060adc6858061258201dc130914f09de007c0524077808a014419086b5002a17bc0128011001e173c735947b199e0d1c80440619d920de40148ccf1c91017e0128011008a014435a805b0dfa46e4190800f0c26012c1c08ec920c230ac667818315c9012e0078399165d0116012801500221ad42bd8887000a017c06f85f1272632940a382fd1ef100960078025147100d623f8020804b0044510916d004a02a401a86fd000e491c5158193020500d60128011144200540f78a2a804b02a40498010803f100c2088029199e331200ac01f001e005401283210095009600f8035041a00d4012801f00221bf435785810d0e3e9c37a840308e61af442387eb001e0894a2d8045005100d601280110b021abc343801f0d6a472c01a80850dfa01842f993d705460632030c011006a021437e806123960094357801f0d6a17cc27793d7054601dc978821b232e098a042c0110b021abc025868726d6027453f404b801e007c5b040358022007c01a804b010a025c001409da6d60abc3b84097804a007c00780970a4a2eb204bc0c3003e0332042c011006a007c35e85810d5e1a1c23980250096030c0078097010a14349368b60810b213c40388452082003c0424097909e201c4229041108e1fac0078029199e13f420180859f4e4864309896919fe32dc43c8d0e809716043578687001e516c244803b0a76291a022cccf09f900d600891cb004a16043578687003e1ad401a93d7031a0ab41d582a2806b1604357868708e61af44278807108e1fac00780c3006a443c0228029199e039c8388110808b443c2088fa70242434c0724035801e472c2c086af0d0e11cc35e80350156291a01ac035005100960088025008a01842c091b3163600a48f680c322fa1abc34384730d7a211c3ed801f001e012c04280cf044e00d405c88dd0262000c85a945719950216008804500c2012c2c091b3163600a48f6917d0d5e1a1c23986bd003e021415782ad208a0bfc85180358186211482088470fd6003c01a40858022030c35a833d0dfd01862c091b301a2036c15491fc80970044012858123da30ac00f85812366003c51c821b127501160088581003e47b458d86af0d0e11cc35a8045046a003c59140458022160401480c30d7a007c0079457165d0096012801f015d00960088581163647b46158024806b294460e8002804b00442c0853b0266007e00885810d6a) (q (ReplayFast.packedGroup 6 0x4012029c03524c1012e01c8dbe8023290c57280270952002c02580890d9a014c04183c907a22424060801080a7009c36086f90016138401b83070f3e014a044c6c9004d02163498695175d01e603c89b880ff34e401d8e8a8043008494387b280fb1bcc013407995ca147c56c4077804e0a2c9db86811af101d601a81db151901ce01386a10bc65232038c28b0512036c017817680db009c43782851c2a47fa034c0391b6d019e6da8f6d052a3f22030d26f1b663a5201ec03d1fed017e7fb921f21a600f202dc6f9004d015e08a802680ab1bec013404b812a012a029c00b000a5134028c00b02f9013e06d854a803b00743084011802201dc8a7404d80761cdc745404789d620ec0d34045808a33c401d8ff51e2213ec7f8402586c21bec35281790de6139426f86f91b7e011c7fb803d007611a420f901d086600948698fd3009e3dd402692550b3a061c0289127243e2a4a028d33921b20032027c04f1b7d00961b08dbf008e3fdc01e86fb0df211a4219841f09ca05e4012804d1eea03a47e9804f852a3fa2026c3351d41009615186f90df611a480e86a51c2a15e40a38da127c6495495e8aab05060092023c4df1e3500f601e8dbe804b1be449983610de61bec937846901d2190c1e38433085a0b3c9b59257206d004620b8024800b135c00884d7008e018426b8004804f0014013404b81320092002c005009501160228ffa802b00540be4045a00613ec78940419dfa11c201ec03b20090086200802080770fec010403980ea008201ac455004100b61f38020805313d424b40258a2a00a2011c517005100762088028803306f40144015891a00a2007c93b07a5003619293ae800f4eb4a5940058022001c006800f003a008c01c816301061b1c002915d0075003e0088029001e008c23b800d0072058c0418ea50009003e00683cb000e1bd413c86f70006008422a803900d200ec28d8553100220340b1939700090036006800f0005003600386f504f200d401c816308a60034034803b00223e0c045400d800e00e40b18023002a1f6c00680110d8e00a46c68020802b001c37a827900a220c403f400f8dee001a006c03b211a008a003c00704f2009c00c8039004d001e013800d002a001c0028027007200b40b1400d806a19240038005007200340278020800f00540208035004e001c13c800f0af200e40b1800d007a00941908109004601140148b1b007600843ef908c808b1014010937510ce3a0201ec69704f200d40108451070640a2003c027008201140038019007a040c923400f80da009c00a864903e2058c00786190c92014403c87d906420092020c083002100b606280108033004437a8015005a1bf4001806700460104630802900320dec1bb81a9064242940124019805a010463080290dea1bf4033802307b2000c0b18019000a15cc00a829d1a2601340128697070606b4896831d03520b02026c02d0082318401486f50dfa019c011800302c600640028573002a4f2c0cb81a900aa00d2020c02d0dfa0f640b18019000a15cc37a80150806028c4c883c3077614641858ea706f20dec9e5806d0cfe344c0128ea30d2e3c5201cc045055e00e413c802d0022348c580837b033e4e9c0da87ab19f2013201cc0110c920104406803900ae100c0a88f6a808319243bf8053002a4fe4900804100da009412980512062003a029c831055e01cc576800e8073221c0298029101a1fac02b80151a9a00ec0238023245a35c40d480030072052c682882280af221c00293f900823154036405390960042027c451002a4dd44179041107a058c02783811bba009c61c8024809f11446b1866d205100761e28487009e00740178327055645ec1c680fd048a3842027c3cd03861b9c8b9404da3664ec201bd0771a0900b637a8037005a1bf4033402d806e014c02b91b9071200b43d592de805b00b401b804d00ae0c841be8387071246e405690db09620b24027805b038a02447a98aaf047e4da432b921f00bd016e37a802d009a015c8dc80ad21b60c8404483870712386202bc6fd005a1bd40268efd218e015c02d884b277e075a02dcd2f21b5015e01b86f5005a01340f593b91dc21a0c1b8861107fe00f4760404d809a03bc0eb8099033e0042026c311259100de37a805b0022212c016805b067a01b402b8eb7000a15c4166830f05a24d3c01b86fd070201c405080b31eb63b8476390851b36013202dc02d00ae0b34168809b061e0c449a7803702c61bd402d807d0052004405980850712474c0d48023006a101404740859dc23b1c6cd83b31f4901f6a288ee11d8e0dc410591a480b71bd40168057059a0c3c188934f0dfa016ca288ee1218e1a141b889910a2d016e37e86f500b600b401b816300ae0b342a284190cbe19942fc404d863a0c84026801480af1bd402b406f889e008202bc037005a1bf41c0805700de001c0a6406f802a0cf4036800504a615c400185950022202c42590411fde00a202bc0190022015c0de90892792098a02bc03704a6058c00c80050052015c0d48023006a11dc4044057802200b4037837d00ae02cca31407186524c8202bc019064e098a026c02900b6015c0388818806f00dc01686fd00de0044026943927024d841018669010900b6037837300fa004415780190dfa1bd4016407da8720042037c1fd00de) (ReplayFast.packedGroup 6 0x28c2005c001014215e404e80af028e018c0398093190e00746949254800f022c02d80148007001c002809300b6000c005919325fa441c080808b1aca00560608a3e8017002c00f40038016007c00a8089000e024c8c980050122016c51d93ff000615ec059400380b628fc51c800327fe00d46b04015800e024c02c80070126464c002800105a645f46ef8b0d1441002e82b8007003600ec0458025004e0604005800100ae10cc216802b098a05b40b580b7005200547468e911dd635ba015c06b012616cc047817e805302dc0f04027801602247a54025800e024c040401b81123fda005c09300020b5488e40078002001c008800b000e026c00080a10322006c190835b06b22534044802a8037001c454819d231a0f7a005c0070002028400d8025032241940318bf900160d543da8330804b001c008800080370004003804900230224012400b80020be49938650800f016c1fb800b000e16349e385ed0079002e27580070b1a000405083f7036211a41df864527b610cc25185ed21a600dc9968f73224e078450d40078022016c00184eb000e00d459d808a800f13ac008805b00160f2c003400b8036000c005805b0a4a084c0148a72803713ac0138010801700445d58bb700b62ebc275802d042600bc0008a730072006c00586130c3e33942bd83f7278e088c03d400b810a00043f0800b0286313c0558af517f100be01a8619011606c41df86451e9900b6275802780b60f2c0514011810200bc0168ce117a2084c2758a770072006c01880270021006e28c8923003500b62758001014200b4839804f00164cb4863823a805b13ac0178001014200c40168a9b19aa026401c82130016050c9e380b51b7e00dc0fc822b11d617b47f18ad4805b00b4013852500a24f1c556929900d100c60188f4904262ab466a8039005a010a018c08d1b7a0fdc01c8ff5005a2a6a017cbaf19fa343450582130a4a2ae4014c039003602344918dbc80373d246bb945f010d000602d80010036024c052803124de05bc017919b077e2ac42648029050a022402f8f8d142500c6000801b099200a4067401b8112000400d803307ee00c401480a700be00fc9378177024e01f402092c5210e1b547f6403f80660fdc014803c806700c400d809b0002027c039803300fa3c6c2ec85db0b0220ac59881768067006c0538001006605dc937808b0052511404d8031012e031c05c40338036026c0188073166100c600d809b000200c404f80330b7200fc73780db00d900fe9db868701b6049c0bb40338002006c0c480a7005200cc0308f1b007900ce000801b0062027c04d812702521a1c2bc8b30806301c40004023808a008a00dc00102e600c40ba8b35003600bc06d807d00ca28aa014c2e100010076002805b01a5001e5e8846900a6022a000c0550006000402d804700aa007401980050126001c18480350116434c014400780b6017400390d31b66234c570400780b60174003809d01060324061803e80bb11a40af808a80670074000805b008e015403a84eb006611a4051808b007201bc01a8ca3181a055402e4033808e0154000801d00ea016c9e380331e3602fa019c00100b6007402a804700ea13ac1e5803315c20bcca02823f1a0900ce01a8033011501d602d809b00ea01dc1df806c80ef01d404d805b011600d405d80c9000f01dc0038ae0819302bc04183cf224502ee02d815e80eb016c03980750116057c04d8077000e0c5406280c6800f001c79c83b5153901de602825e80eb434c0628089243d00ce02a805b21a60074184802981123f4a00ec00100b6027c02a8a7300ea00d404583bf0176026c049808900fa3c6c00e8f710bb1007604f82f3050a4edc03b802f00661614014801d0c85030e8c980908177016c02a808114e600d404590531b66019e044817e803f02246df400180aa030c066805b08d2022c064800100fa0ea442d8d871082007c0658a7300ce02ec63140cd80aa016c06880cd14d5034602a807d019a29cc01a808b00820efc145808900aa434c06181b123a90336023805501860334145828901a200cc23883f5019f022401e40cd819a020c044923700be23841fa40cd862a487c11b80c68187030c02380c5833a068406240cb811600d46318e16819303240658075006a0e5465640cb94e632e41378c0c819301bc0ed80f914e5031645481e081874674023c0470136015411580bd018612a42d940c38136020205fc08900bd02f604d93c68147026c234865b0115011e02d8a3f017a01540238a1300b6030c06280bf033a032404590d301460efc14540a3a43e031c051810a819300d451b40c5813e15e404e8ae71d25030e09880bf80aa02fc04580c1806a000a05fc055017a016c6d99055034d02f602a80bc808f284c02a805b017a024c044811f1b7e2cc4862927b1eea011c14a8fd2817b08ac9e389f9010101d603a8469011502ee0378706817329cc01a8a6a804f146c6e14025804a009a05ac763004d02ce0fa8026815f385401340ada46a009a055cebd004d02a66bc8026814f139c01340a589b6009a051c6c5004d02863528026813f1a84013409d8bc6009a04dc4e5004d0266670851f19a9025e2cf90c4812b1b34013409389be009a048cdd91619023e77493db004e1b14186408b8116009a046c19523262c34115408b8d92))) (q (q (ReplayFast.packedGroup 4 0xd542d1832d002e1714a04808f00fe05046cb804d1b760b6c6e08d53087a192c08681f3001205746de84ab1245005e0d890630116012c7e981d5201900560338080801b005400180010022004c02d80a128fe11c40d8858101f6003477481e0802b004c00880070002028400b801506aa0d5c65580ad22aa0c8c00c84c90046428c71440198002004c050801506ae0c8c0568cab26a20d5400b80111f7e022c003800300b611e4a2284eb00e600dc85180c7229e0f1408b40158006001c00a4017800600040038013002e08041aa80158b7e005200bc089002600440018017000202841aa835726a2511c23c40178006001c00ac5d10079004e008800300b6000400d8469077e49bc0d8839b01123efc00a828121a6004c3408017015212f478d40178036016c000801521a60d440088fbf077e49bc1cd84690362001ca3f81df016203ec0ee8017003201e44eb4013800202ac72985811a12234c00940158006016c00d8089077e49bc1cd80110002005473d80ab003a1604538401b802200040038003011200f400d92cb003a39d473d832521822fdc7c48713000a3c6a00ec4c9040e37aa00dc0010112001c01e80a10d0a12f49eb4015800229f425f865080230004005c011000f001c062919c800f000c0058a39000e112c05e806b0042) (ReplayFast.packedGroup 2 0x640b6801b26a23c6c2ef401b89d60004050834f27ae00f425185c28033000400a834f002e16e42e5803c802f000405083e908f1005600080a126a2177c26484788013004c00880070006016c0008355002a06c4831808b0012196c0648c8913ad0026001805b0022001c009800d002a06c404590630002)) (q (ReplayFast.packedGroup 1 0x154000800b0102000c1158007066e284c001c01300220004003800300b60034004801924de06c400a834f002e160c2bc8deb000a003a00cc0010142) (ReplayFast.packedGroup 0 0x9500fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43211 : (runProg 6 (evenMask 217) (s43211,get4 s43211 0) p43211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h84 h90 h96 h98 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s43211 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z7758 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z4852,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z5429 u29 29),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6923,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z189 u100 100),Z4014,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z958,(R (R Z5106 u29 29) u84 84),Z958,Z958⟩,⟨(R u57 Z2099 57),(R Z5682 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),Z7121,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4304 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R (R Z5234 u22 22) u29 29),Z1182,Z1182⟩,⟨(R (R Z2319 u46 46) u61 61),Z5844,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,Z7295,Z3317,Z3317⟩⟩,⟨⟨Z557,Z4618,Z557,Z557⟩,⟨Z1553,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1553,Z1553⟩,⟨(R u121 Z2544 121),Z6790,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3512,(R Z7550 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3805,Z7834,(R u65 Z24 65)⟩,⟨Z797,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),Z797,Z797⟩,⟨Z1928,Z5500,Z1928,Z1928⟩,⟨Z2838,(R Z6969 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R Z270 u22 22),(R Z4102 u14 14),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1046 u22 22),(R Z5163 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z5721,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7157,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4359,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R Z5289 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2405,Z6724,Z2405,Z2405⟩,⟨Z3353,Z7398,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z590 108),Z4662,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5378 u26 26) u90 90),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6822,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3616,(R Z7603 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4950 u14 14) u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R Z5541 u29 29),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2874 u103 103),(R Z7025 u52 52),(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4191 u22 22) u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1075,(R Z5187 u84 84),Z1075,Z1075⟩,⟨(R u108 Z2220 108),Z5751,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u128 (R u108 Z3103 108) 128),Z7197,(R u128 (R u108 Z3103 108) 128),(R u128 (R u108 Z3103 108) 128)⟩⟩,⟨⟨Z481,(R Z4482 u100 100),Z481,Z481⟩,⟨Z1369,(R (R Z5317 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2443,Z6743,Z2443,Z2443⟩,⟨Z3412,(R Z7444 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z638,Z4726,Z638,Z638⟩,⟨(R u65 Z1703 65),(R (R Z5394 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R Z6847 u28 28),Z2647,Z2647⟩,⟨Z3668,Z7672,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2055,(R Z5570 u29 29),Z2055,Z2055⟩,⟨Z2914,(R Z7072 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4278 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5205 u22 22) u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2280 108),Z5806,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u128 Z3244 128),(R Z7252 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z523,Z4551,Z523,Z523⟩,⟨Z1430,(R (R (R Z5334 u26 26) u29 29) u90 90),Z1430,Z1430⟩,⟨(R u128 Z2488 128),Z6764,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3446,Z7496,Z3446,Z3446⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4788 u26 26) u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1768,(R (R Z5411 u26 26) u90 90),Z1768,Z1768⟩,⟨Z2693,(R Z6881 u52 52),Z2693,Z2693⟩,⟨Z3713,(R Z7725 u52 52),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R (R Z7766 u28 28) u52 52),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),Z4886,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,(R Z5453 u100 100),Z1894,Z1894⟩,⟨Z2764,Z6931,Z2764,Z2764⟩⟩,⟨⟨Z194,Z4030,Z194,Z194⟩,⟨(R Z967 u84 84),(R (R Z5136 u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5692 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,(R Z7128 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z386,(R (R Z4310 u26 26) u90 90),Z386,Z386⟩,⟨(R u32 Z1200 32),(R (R Z5257 u22 22) u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2334,Z5850,Z2334,Z2334⟩,⟨Z3323,Z7338,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z576 108),Z4627,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1591,(R (R Z5366 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u121 Z2551 121),Z6799,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,(R Z7576 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7847,(R u65 Z28 65)⟩,⟨Z806,(R (R (R Z4937 u14 14) u26 26) u90 90),Z806,Z806⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z5524 u29 29) u100 100),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2850,Z6989,Z2850,Z2850⟩⟩,⟨⟨Z285,(R Z4114 u14 14),Z285,Z285⟩,⟨Z1053,(R Z5170 u84 84),Z1053,Z1053⟩,⟨(R u108 (R u98 Z2177 98) 108),Z5729,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u121 Z3056 121),(R Z7165 u52 52),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4380 u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5296 u22 22),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2409,(R Z6729 u52 52),Z2409,Z2409⟩,⟨Z3372,Z7406,Z3372,Z3372⟩⟩,⟨⟨Z599,Z4671,Z599,Z599⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z5382 u26 26) u90 90),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2630,Z6832,Z2630,Z2630⟩,⟨Z3644,Z7618,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R (R Z4977 u14 14) u29 29),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R Z5550 u29 29),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z7030,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z317 7),(R Z4239 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R Z5192 u84 84),Z1114,Z1114⟩,⟨(R u108 Z2224 108),Z5775,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u128 (R u108 Z3114 108) 128),Z7210,(R u128 (R u108 Z3114 108) 128),(R u128 (R u108 Z3114 108) 128)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4498 u100 100),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1376,(R (R Z5321 u26 26) u90 90),Z1376,Z1376⟩,⟨(R Z2451 u103 103),Z6748,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3418,(R Z7450 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z647,(R Z4743 u14 14),Z647,Z647⟩,⟨(R u98 Z1746 98),(R (R Z5398 u26 26) u90 90),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2652,(R Z6854 u52 52),Z2652,Z2652⟩,⟨Z3674,(R Z7688 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R (R Z5080 u26 26) u84 84) u90 90),Z917,Z917⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5580 u29 29),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u128 Z2924 128),Z7084,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4284 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R (R Z5210 u22 22) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5817,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3254,Z7258,Z3254,Z3254⟩⟩,⟨⟨Z532,Z4578,Z532,Z532⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5338 u26 26) u29 29) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2498 108),Z6774,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3471,Z7517,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4792 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R (R Z5415 u26 26) u90 90),Z1787,Z1787⟩,⟨(R Z2713 u100 100),Z6888,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3733,(R Z7736 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R Z7780 u52 52),(R u1 Z16 1)⟩,⟨(R u32 Z768 32),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1905,Z5472,Z1905,Z1905⟩,⟨(R (R Z2770 u118 118) u125 125),Z6941,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4049 u14 14) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z973,(R Z5146 u84 84),Z973,Z973⟩,⟨(R u121 Z2125 121),(R Z5702 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),(R Z7134 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4322 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1224,(R Z5267 u22 22),Z1224,Z1224⟩,⟨(R (R Z2344 u110 110) u125 125),Z5868,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3328,(R Z7355 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u108 Z581 108),Z4642,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1597,(R (R Z5370 u26 26) u90 90),Z1597,Z1597⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6809,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3547,(R Z7586 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z810 u96 96),(R (R (R Z4942 u14 14) u26 26) u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u98 Z1957 98),(R (R Z5531 u29 29) u100 100),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2855,(R Z6996 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z289,(R Z4150 u84 84),Z289,Z289⟩,⟨Z1060,(R Z5174 u84 84),Z1060,Z1060⟩,⟨Z2208,Z5735,Z2208,Z2208⟩,⟨(R u121 Z3060 121),Z7175,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z440,(R Z4407 u29 29),Z440,Z440⟩,⟨Z1355,(R Z5303 u22 22),Z1355,Z1355⟩,⟨Z2426,Z6733,Z2426,Z2426⟩,⟨Z3378,Z7418,Z3378,Z3378⟩⟩,⟨⟨(R Z625 u29 29),Z4686,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1675 1),(R (R Z5386 u26 26) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),(R Z6837 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3651,(R Z7630 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3864,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z859,(R Z5046 u14 14),Z859,Z859⟩,⟨Z2042,(R Z5557 u29 29),Z2042,Z2042⟩,⟨(R (R Z2902 u54 54) u64 64),Z7048,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4256 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5197 u22 22) u26 26) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2230,Z5791,Z2230,Z2230⟩,⟨Z3211,(R Z7225 u52 52),Z3211,Z3211⟩⟩,⟨⟨Z496,(R Z4511 u100 100),Z496,Z496⟩,⟨Z1384,(R (R Z5325 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2463,Z6753,Z2463,Z2463⟩,⟨Z3427,Z7471,Z3427,Z3427⟩⟩,⟨⟨Z679,(R (R Z4756 u84 84) u100 100),Z679,Z679⟩,⟨(R u98 Z1758 98),(R (R Z5402 u26 26) u90 90),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2658,(R Z6867 u52 52),Z2658,Z2658⟩,⟨Z3690,(R Z7694 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z159,Z3963,Z159,Z159⟩,⟨Z928,(R (R (R Z5084 u26 26) u84 84) u90 90),Z928,Z928⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5661 u100 100),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u57 Z2941 57),Z7096,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4291 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R (R Z5224 u22 22) u29 29),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5827,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3263 u125 125),Z7275,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z541,Z4594,Z541,Z541⟩,⟨Z1485,(R (R (R Z5354 u26 26) u90 90) u100 100),Z1485,Z1485⟩,⟨(R u57 Z2509 57),Z6779,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3489,(R Z7526 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4796 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R Z5420 u29 29),Z1805,Z1805⟩,⟨(R (R Z2717 u84 84) u100 100),Z6895,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3739,(R Z7748 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R Z7825 u52 52),(R u65 Z20 65)⟩,⟨Z785,(R (R Z4914 u14 14) u84 84),Z785,Z785⟩,⟨(R Z1921 u103 103),Z5487,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2830,Z6954,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4060 u14 14) u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5156 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2136,(R Z5707 u100 100),Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z7152,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4342,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5279 u22 22),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2401,Z6717,Z2401,Z2401⟩,⟨Z3339,Z7365,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z585 108),Z4651,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1602 u96 96),(R (R Z5374 u26 26) u90 90),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u98 Z2589 98),Z6815,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3575,(R Z7592 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4946 u14 14) u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),(R Z5535 u29 29),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2864,Z7017,Z2864,Z2864⟩⟩,⟨⟨Z293,(R Z4178 u84 84),Z293,Z293⟩,⟨Z1070,(R Z5178 u84 84),Z1070,Z1070⟩,⟨(R Z2213 u44 44),Z5744,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7185,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z470,(R Z4471 u100 100),Z470,Z470⟩,⟨(R Z1363 u28 28),(R Z5311 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2431,(R Z6738 u28 28),Z2431,Z2431⟩,⟨Z3385,(R Z7434 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z631,Z4706,Z631,Z631⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5390 u26 26) u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2643,(R Z6842 u28 28),Z2643,Z2643⟩,⟨Z3658,(R Z7651 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z897,(R (R Z5066 u22 22) u84 84),Z897,Z897⟩,⟨Z2049,(R Z5564 u29 29),Z2049,Z2049⟩,⟨Z2910,Z7061,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5201 u22 22) u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2272 108),Z5800,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7246 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z515,Z4527,Z515,Z515⟩,⟨Z1390,(R (R (R Z5330 u26 26) u29 29) u90 90),Z1390,Z1390⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6759,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3439,(R Z7481 u52 52),Z3439,Z3439⟩⟩,⟨⟨(R Z699 u94 94),(R Z4778 u22 22),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R Z5407 u26 26) u90 90),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2662,(R Z6872 u52 52),Z2662,Z2662⟩,⟨Z3707,Z7715,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z163,(R Z3994 u29 29),Z163,Z163⟩,⟨Z940,(R (R Z5088 u29 29) u84 84),Z940,Z940⟩,⟨(R u57 Z2091 57),(R Z5673 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7105 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4298 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R Z5228 u22 22) u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2308,Z5835,Z2308,Z2308⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7285 u52 52),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z546,Z4607,Z546,Z546⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5358 u26 26) u90 90) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z6784,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,Z7532,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R Z4825 u29 29),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u103 103),(R Z5424 u29 29),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2735,(R Z6907 u28 28),Z2735,Z2735⟩,⟨Z3754,(R Z7753 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R Z7760 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z4856,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R Z5449 u100 100),Z1871,Z1871⟩,⟨Z2757,Z6925,Z2757,Z2757⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4018,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z961,(R (R Z5107 u29 29) u84 84),Z961,Z961⟩,⟨(R u57 Z2102 57),(R Z5684 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),Z7122,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4306 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z1187 32),(R (R Z5248 u22 22) u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5846,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,Z7300,Z3318,Z3318⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4619,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u32 Z1560 32),(R (R Z5363 u26 26) u90 90),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2547 121),(R Z6791 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,Z7558,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,(R Z7835 u52 52),(R u65 Z25 65)⟩,⟨Z799,(R (R (R Z4923 u14 14) u22 22) u29 29),Z799,Z799⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5502,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2843,(R Z6972 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4107 u14 14),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1049 u29 29),(R Z5164 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u108 (R u98 Z2164 98) 108),Z5722,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R u121 Z3047 121),Z7158,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4366,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5292 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2406,Z6725,Z2406,Z2406⟩,⟨Z3355,Z7400,Z3355,Z3355⟩⟩,⟨⟨(R u108 Z591 108),Z4663,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5379 u26 26) u90 90),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2613,Z6826,Z2613,Z2613⟩,⟨Z3619,Z7613,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4951 u14 14) u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),(R Z5542 u29 29),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2875 u103 103),Z7026,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4206 u22 22) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,(R Z5188 u84 84),Z1103,Z1103⟩,⟨(R u108 Z2221 108),Z5752,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u128 Z3104 128),(R Z7200 u52 52),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z484,(R Z4486 u100 100),Z484,Z484⟩,⟨Z1370,(R (R Z5318 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2446,Z6745,Z2446,Z2446⟩,⟨Z3413,(R Z7446 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z641,Z4727,Z641,Z641⟩,⟨(R u65 Z1704 65),(R (R Z5395 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2648,Z6849,Z2648,Z2648⟩,⟨Z3670,Z7675,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2070,(R Z5571 u29 29),Z2070,Z2070⟩,⟨(R u128 Z2921 128),Z7075,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4279 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5206 u22 22) u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2281 108),Z5810,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u128 Z3245 128),(R Z7254 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z525,Z4562,Z525,Z525⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z5335 u26 26) u29 29) u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2489,Z6766,Z2489,Z2489⟩,⟨Z3447,(R Z7499 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z705,(R (R Z4789 u26 26) u90 90),Z705,Z705⟩,⟨Z1770,(R (R Z5412 u26 26) u90 90),Z1770,Z1770⟩,⟨Z2694,Z6882,Z2694,Z2694⟩,⟨Z3716,(R Z7730 u52 52),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R Z7767 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),Z4889,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1897,Z5457,Z1897,Z1897⟩,⟨(R (R Z2766 u118 118) u125 125),Z6933,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4038,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5137 u84 84) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2119 121),(R Z5698 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),(R Z7130 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R (R Z4311 u26 26) u90 90),Z387,Z387⟩,⟨Z1201,(R Z5261 u22 22),Z1201,Z1201⟩,⟨Z2336,Z5852,Z2336,Z2336⟩,⟨Z3325,Z7340,Z3325,Z3325⟩⟩,⟨⟨Z577,Z4635,Z577,Z577⟩,⟨Z1592,(R (R Z5367 u26 26) u90 90),Z1592,Z1592⟩,⟨Z2556,(R Z6804 u52 52),Z2556,Z2556⟩,⟨Z3525,(R Z7578 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R Z7848 u52 52),(R u65 Z29 65)⟩,⟨(R Z807 u96 96),(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R Z5525 u29 29) u100 100),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2851,(R Z6990 u52 52),Z2851,Z2851⟩⟩,⟨⟨Z286,(R (R (R Z4127 u26 26) u84 84) u90 90),Z286,Z286⟩,⟨Z1054,(R Z5171 u84 84),Z1054,Z1054⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨(R u121 Z3057 121),Z7166,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4391 u29 29),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u90 90),(R Z5297 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2413,Z6730,Z2413,Z2413⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4674,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1659,(R (R Z5383 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2632,Z6833,Z2632,Z2632⟩,⟨Z3645,(R Z7621 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3861,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u65 Z853 65),(R Z5008 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,(R Z5551 u29 29),Z2030,Z2030⟩,⟨Z2888,(R Z7034 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),(R Z4242 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5193 u22 22) u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u108 Z2225 108),Z5778,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u128 Z3115 128),(R Z7217 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4499 u100 100),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1378,(R (R Z5322 u26 26) u90 90),Z1378,Z1378⟩,⟨(R Z2452 u103 103),Z6749,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3422,(R (R Z7451 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨Z649,(R Z4749 u14 14),Z649,Z649⟩,⟨(R u98 Z1755 98),(R (R Z5399 u26 26) u90 90),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2655,Z6863,Z2655,Z2655⟩,⟨Z3675,(R Z7690 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z3931,Z141,Z141⟩,⟨Z919,(R (R (R Z5081 u26 26) u84 84) u90 90),Z919,Z919⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5582 u29 29),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R Z2927 u118 118),(R Z7085 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4286 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5215 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5818,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3255,Z7260,Z3255,Z3255⟩⟩,⟨⟨Z535,Z4579,Z535,Z535⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5339 u26 26) u29 29) u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u128 (R u108 Z2499 108) 128),Z6776,(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,⟨Z3472,(R Z7520 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4793 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z5416 u26 26) u90 90),Z1788,Z1788⟩,⟨(R Z2714 u84 84),Z6890,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3735,(R Z7738 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,Z7788,(R u1 Z17 1)⟩,⟨(R u32 Z777 32),(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1914,Z5478,Z1914,Z1914⟩,⟨Z2825,Z6943,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4050 u14 14) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R Z5152 u84 84),Z976,Z976⟩,⟨(R u121 Z2126 121),(R Z5704 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R (R Z7135 u28 28) u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4327,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5269 u22 22),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5871,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3333,(R Z7357 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u108 Z582 108),Z4646,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1598,(R (R Z5371 u26 26) u90 90),Z1598,Z1598⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),Z6811,(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,⟨Z3550,(R Z7588 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R (R (R Z4943 u14 14) u26 26) u90 90),Z811,Z811⟩,⟨(R u98 Z1963 98),(R Z5532 u29 29),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2856,(R (R Z6999 u28 28) u52 52),Z2856,Z2856⟩⟩,⟨⟨Z290,(R Z4154 u84 84),Z290,Z290⟩,⟨Z1062,(R Z5175 u84 84),Z1062,Z1062⟩,⟨Z2209,Z5736,Z2209,Z2209⟩,⟨Z3069,(R Z7178 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4408 u29 29),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1358,(R Z5305 u22 22),Z1358,Z1358⟩,⟨Z2427,Z6734,Z2427,Z2427⟩,⟨Z3380,(R Z7421 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z626,Z4691,Z626,Z626⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5387 u26 26) u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2637 u52 52),Z6838,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3653,Z7637,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),Z864,Z864⟩,⟨Z2044,(R Z5558 u29 29),Z2044,Z2044⟩,⟨(R (R Z2903 u52 52) u64 64),Z7050,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4258 u26 26) u29 29) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5198 u22 22) u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2241,Z5794,Z2241,Z2241⟩,⟨Z3231,(R Z7238 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z499,Z4518,Z499,Z499⟩,⟨Z1386,(R (R Z5326 u26 26) u90 90),Z1386,Z1386⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6754 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3428,(R Z7472 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z680,(R Z4761 u84 84),Z680,Z680⟩,⟨(R (R u98 Z1759 98) u100 100),(R (R Z5404 u26 26) u90 90),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨Z2659,Z6868,Z2659,Z2659⟩,⟨Z3691,(R (R Z7695 u28 28) u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z160,(R Z3974 u14 14),Z160,Z160⟩,⟨Z932,(R (R (R Z5085 u26 26) u84 84) u90 90),Z932,Z932⟩,⟨Z2083,(R Z5667 u100 100),Z2083,Z2083⟩,⟨(R u57 Z2945 57),(R Z7097 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4294 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R Z5225 u22 22) u29 29),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5831,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7276 u52 52),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z543,Z4595,Z543,Z543⟩,⟨Z1487,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1487,Z1487⟩,⟨(R u57 Z2512 57),Z6780,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3491,(R Z7528 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4797 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5421 u29 29),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6896,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3750,(R Z7749 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7826,(R u65 Z21 65)⟩,⟨Z788,(R (R Z4916 u14 14) u84 84),Z788,Z788⟩,⟨Z1922,Z5491,Z1922,Z1922⟩,⟨Z2832,(R Z6961 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z247,(R Z4082 u14 14),Z247,Z247⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5159 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z5711,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z7153,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4343,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5283 u22 22),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2402,Z6718,Z2402,Z2402⟩,⟨Z3341,Z7367,Z3341,Z3341⟩⟩,⟨⟨Z586,Z4654,Z586,Z586⟩,⟨(R Z1603 u96 96),(R (R Z5375 u26 26) u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2590,(R Z6816 u52 52),Z2590,Z2590⟩,⟨Z3579,(R Z7594 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4947 u14 14) u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1986 7),(R Z5537 u29 29),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2866,Z7019,Z2866,Z2866⟩⟩,⟨⟨Z295,(R Z4182 u84 84),Z295,Z295⟩,⟨Z1072,(R Z5183 u84 84),Z1072,Z1072⟩,⟨(R u108 Z2216 108),Z5746,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7189,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z473,(R Z4474 u100 100),Z473,Z473⟩,⟨(R Z1364 u28 28),(R (R (R Z5313 u26 26) u29 29) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2434,Z6739,Z2434,Z2434⟩,⟨Z3386,Z7437,Z3386,Z3386⟩⟩,⟨⟨Z632,Z4711,Z632,Z632⟩,⟨(R u65 Z1698 65),(R (R Z5391 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,(R Z6843 u28 28),Z2644,Z2644⟩,⟨Z3661,Z7654,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R (R Z5071 u22 22) u84 84),Z909,Z909⟩,⟨Z2052,(R Z5565 u29 29),Z2052,Z2052⟩,⟨Z2911,Z7068,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4271 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5202 u22 22) u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2274 108),Z5801,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7248 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z518,Z4539,Z518,Z518⟩,⟨Z1391,(R (R (R Z5331 u26 26) u29 29) u90 90),Z1391,Z1391⟩,⟨(R u108 Z2485 108),Z6761,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3441,(R Z7486 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4784 u26 26) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R u98 Z1764 98) u100 100),(R (R Z5408 u26 26) u90 90),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2663,Z6873,Z2663,Z2663⟩,⟨Z3708,(R Z7716 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z164,(R Z4002 u100 100),Z164,Z164⟩,⟨Z942,(R Z5094 u84 84),Z942,Z942⟩,⟨(R u57 Z2093 57),(R Z5675 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),Z7106,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4299 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R Z5230 u22 22) u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z5837,Z2310,Z2310⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7290 u52 52),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z547,Z4610,Z547,Z547⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5359 u26 26) u90 90) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z6786,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3501,Z7546,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),(R Z4838 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,(R Z5425 u29 29),Z1825,Z1825⟩,⟨(R (R Z2740 u54 54) u61 61),Z6911,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3756,(R Z7754 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R (R Z7761 u28 28) u52 52),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),Z4857,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R Z5450 u100 100),Z1879,Z1879⟩,⟨Z2758,Z6926,Z2758,Z2758⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4022,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z964 u84 84),(R (R Z5108 u29 29) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5686 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2963 121),Z7123,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4307 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1189,(R (R Z5250 u22 22) u100 100),Z1189,Z1189⟩,⟨(R Z2321 u61 61),Z5848,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,(R Z7322 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z573,Z4622,Z573,Z573⟩,⟨(R Z1579 u29 29),(R (R Z5364 u26 26) u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2548 121),Z6792,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,(R Z7559 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R Z7840 u52 52),(R u65 Z26 65)⟩,⟨Z802,(R (R (R Z4925 u14 14) u22 22) u100 100),Z802,Z802⟩,⟨(R (R Z1947 u34 34) u54 54),Z5508,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨Z2848,Z6976,Z2848,Z2848⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4110 u14 14),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1050,(R Z5165 u84 84),Z1050,Z1050⟩,⟨(R u108 Z2166 108),Z5724,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3048 121),(R Z7161 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4374 u29 29) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5293 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,Z6726,Z2407,Z2407⟩,⟨Z3357,(R Z7401 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z592 108),Z4666,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u32 Z1614 32),(R (R Z5380 u26 26) u90 90),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2625,(R Z6827 u52 52),Z2625,Z2625⟩,⟨Z3620,Z7615,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),(R Z4964 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R Z5543 u29 29),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2876 u103 103),Z7028,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4226 u22 22),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5189 u84 84),Z1105,Z1105⟩,⟨(R u108 Z2222 108),Z5755,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u108 Z3105 108),(R Z7205 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4487 u100 100),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1372,(R (R Z5319 u26 26) u90 90),Z1372,Z1372⟩,⟨(R Z2448 u103 103),(R Z6746 u52 52),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3415,(R Z7447 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z644,(R (R Z4733 u14 14) u84 84),Z644,Z644⟩,⟨(R u98 Z1743 98),(R (R Z5396 u26 26) u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2649,Z6851,Z2649,Z2649⟩,⟨Z3671,(R Z7676 u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3895,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u90 90),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2071,(R Z5576 u29 29),Z2071,Z2071⟩,⟨(R u128 Z2922 128),(R Z7080 u52 52),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4282 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5207 u22 22) u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2284 108),Z5811,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u128 Z3246 128),(R (R Z7255 u28 28) u52 52),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z526,Z4567,Z526,Z526⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5336 u26 26) u29 29) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u128 Z2490 128),(R Z6769 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3469,(R Z7512 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4790 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R (R Z5413 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2697,(R Z6883 u52 52),Z2697,Z2697⟩,⟨Z3719,(R Z7734 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R (R Z7768 u28 28) u52 52),(R u1 Z14 1)⟩,⟨Z754,Z4899,Z754,Z754⟩,⟨Z1902,Z5461,Z1902,Z1902⟩,⟨(R (R Z2767 u118 118) u125 125),Z6935,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4042,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R Z5141 u84 84),Z969,Z969⟩,⟨(R u121 Z2121 121),(R Z5699 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),(R Z7131 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4312 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u22 22),(R Z5265 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2339,Z5856,Z2339,Z2339⟩,⟨Z3326,(R Z7341 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z578,Z4638,Z578,Z578⟩,⟨Z1594,(R (R Z5368 u26 26) u90 90),Z1594,Z1594⟩,⟨Z2560,Z6807,Z2560,Z2560⟩,⟨Z3545,Z7581,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R Z7852 u52 52),(R u65 Z30 65)⟩,⟨(R Z808 u96 96),(R (R (R (R Z4940 u14 14) u26 26) u90 90) u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u98 Z1951 98),(R (R Z5529 u29 29) u100 100),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2852,(R Z6992 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z287,(R (R Z4142 u84 84) u100 100),Z287,Z287⟩,⟨Z1056,(R Z5172 u84 84),Z1056,Z1056⟩,⟨Z2204,Z5733,Z2204,Z2204⟩,⟨(R u121 Z3058 121),(R Z7170 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4392 u29 29),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5300 u22 22),Z1341,Z1341⟩,⟨Z2423,Z6731,Z2423,Z2423⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z621 u14 14),Z4679,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u1 Z1672 1),(R (R Z5384 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,Z6834,Z2633,Z2633⟩,⟨Z3647,Z7624,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R Z5009 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2035,(R Z5552 u29 29),Z2035,Z2035⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7043 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4254 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2226,Z5788,Z2226,Z2226⟩,⟨(R u128 (R u108 Z3116 108) 128),Z7220,(R u128 (R u108 Z3116 108) 128),(R u128 (R u108 Z3116 108) 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4506 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1379,(R (R Z5323 u26 26) u90 90),Z1379,Z1379⟩,⟨(R Z2453 u103 103),Z6750,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3424,(R Z7452 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z650,(R (R (R Z4752 u26 26) u84 84) u90 90),Z650,Z650⟩,⟨(R u98 Z1756 98),(R (R Z5400 u26 26) u90 90),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2656,Z6864,Z2656,Z2656⟩,⟨Z3677,(R Z7691 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z156,Z3939,Z156,Z156⟩,⟨Z922,(R (R (R Z5082 u26 26) u84 84) u90 90),Z922,Z922⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5586 u29 29),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z2939 57),Z7088,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4288 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z5218 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2291 108),Z5821,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3256,Z7262,Z3256,Z3256⟩⟩,⟨⟨Z538,Z4582,Z538,Z538⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z5352 u26 26) u90 90) u100 100),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u128 Z2500 128),(R Z6777 u52 52),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3475,(R Z7522 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4794 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R (R Z5417 u26 26) u90 90),Z1790,Z1790⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z6891 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3737,(R (R Z7739 u28 28) u52 52),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R Z7821 u52 52),(R u1 Z18 1)⟩,⟨(R u32 Z778 32),(R (R Z4910 u14 14) u84 84),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1919 u103 103),Z5479,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2826,Z6948,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4058 u14 14) u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,(R Z5153 u84 84),Z982,Z982⟩,⟨(R u121 Z2128 121),(R Z5705 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),(R Z7136 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4330,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5276 u22 22),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6713,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3335,(R Z7359 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z583,Z4647,Z583,Z583⟩,⟨(R Z1600 u96 96),(R (R Z5372 u26 26) u90 90),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z6812,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3560,(R Z7590 u28 28),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4944 u14 14) u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5533 u29 29),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2858,Z7003,Z2858,Z2858⟩⟩,⟨⟨Z291,(R Z4162 u84 84),Z291,Z291⟩,⟨Z1064,(R Z5176 u84 84),Z1064,Z1064⟩,⟨(R Z2210 u44 44),Z5737,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3071,Z7179,Z3071,Z3071⟩⟩,⟨⟨(R Z462 u14 14),(R Z4411 u29 29),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1361,(R Z5306 u22 22),Z1361,Z1361⟩,⟨Z2428,Z6735,Z2428,Z2428⟩,⟨Z3382,(R Z7424 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z628,Z4698,Z628,Z628⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5388 u26 26) u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2640,(R Z6839 u28 28),Z2640,Z2640⟩,⟨Z3654,(R Z7641 u52 52),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3868,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5061 u22 22) u84 84) u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2047,(R Z5559 u29 29),Z2047,Z2047⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7051 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4259 u26 26) u29 29) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R (R (R Z5199 u22 22) u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 Z2269 108),Z5796,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7241,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z503,Z4523,Z503,Z503⟩,⟨Z1388,(R (R (R (R Z5328 u26 26) u29 29) u90 90) u100 100),Z1388,Z1388⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6757,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3430,Z7474,Z3430,Z3430⟩⟩,⟨⟨Z683,(R Z4767 u84 84),Z683,Z683⟩,⟨(R (R u98 Z1760 98) u100 100),(R (R Z5405 u26 26) u90 90),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2660,Z6869,Z2660,Z2660⟩,⟨Z3692,(R Z7696 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z161,(R Z3978 u84 84),Z161,Z161⟩,⟨Z935,(R (R (R Z5086 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨(R u57 Z2086 57),(R Z5671 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z7100,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4295 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R (R Z5226 u22 22) u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z5832,Z2295,Z2295⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7278,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z544,Z4599,Z544,Z544⟩,⟨Z1490,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1490,Z1490⟩,⟨(R u57 Z2515 57),Z6782,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3495,(R (R Z7529 u28 28) u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4798 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5422 u29 29),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2719,(R Z6899 u52 52),Z2719,Z2719⟩,⟨Z3752,(R Z7751 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7830 u52 52),(R u65 Z22 65)⟩,⟨Z791,(R (R Z4919 u14 14) u84 84),Z791,Z791⟩,⟨(R Z1923 u103 103),Z5493,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2834,Z6965,Z2834,Z2834⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4086 u14 14),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1023,(R Z5160 u84 84),Z1023,Z1023⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5718,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z7155,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4350,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5284 u22 22),Z1235,Z1235⟩,⟨Z2403,Z6720,Z2403,Z2403⟩,⟨Z3351,Z7378,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z587 108),Z4658,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1604 u96 96),(R (R Z5376 u26 26) u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u98 Z2596 98),Z6817,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3609,(R (R Z7595 u28 28) u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1987 7),(R Z5539 u29 29),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,(R Z7020 u52 52),Z2869,Z2869⟩⟩,⟨⟨Z296,(R (R (R Z4189 u22 22) u26 26) u90 90),Z296,Z296⟩,⟨Z1073,(R Z5184 u84 84),Z1073,Z1073⟩,⟨(R u108 Z2217 108),Z5749,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7192 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z477,(R Z4477 u100 100),Z477,Z477⟩,⟨(R Z1366 u28 28),(R (R (R Z5315 u26 26) u90 90) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2439,Z6741,Z2439,Z2439⟩,⟨Z3388,Z7439,Z3388,Z3388⟩⟩,⟨⟨Z635,Z4719,Z635,Z635⟩,⟨(R u65 Z1700 65),(R (R Z5392 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6845 u28 28),Z2645,Z2645⟩,⟨Z3663,Z7668,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5072 u22 22) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2053,(R Z5567 u29 29),Z2053,Z2053⟩,⟨(R u128 Z2912 128),Z7069,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4274 u26 26) u90 90),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1139 7),(R (R (R Z5203 u22 22) u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2275 108),Z5802,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u128 Z3242 128),(R Z7250 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z519,Z4542,Z519,Z519⟩,⟨Z1392,(R (R (R Z5332 u26 26) u29 29) u90 90),Z1392,Z1392⟩,⟨(R u128 (R u108 Z2486 108) 128),(R Z6762 u52 52),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,⟨Z3443,(R Z7491 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4785 u26 26) u29 29) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1765,(R (R Z5409 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2664,Z6875,Z2664,Z2664⟩,⟨Z3710,Z7718,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z166,Z4006,Z166,Z166⟩,⟨Z943,(R Z5097 u84 84),Z943,Z943⟩,⟨(R u57 Z2095 57),(R Z5679 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R Z7108 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4300 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R Z5231 u22 22) u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5838,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7292 u52 52),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z548,Z4611,Z548,Z548⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5360 u26 26) u90 90) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z6787,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,Z7547,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),(R Z4842 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z5426 u29 29),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6912,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3757,(R Z7756 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7762 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),Z4881,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1893,(R Z5451 u100 100),Z1893,Z1893⟩,⟨Z2761,Z6929,Z2761,Z2761⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4026,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z966 u84 84),(R (R Z5114 u29 29) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2115 121),(R Z5691 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7126 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4308 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1191 32),(R (R Z5251 u22 22) u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2332,Z5849,Z2332,Z2332⟩,⟨Z3321,(R Z7333 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z575,Z4623,Z575,Z575⟩,⟨Z1590,(R (R Z5365 u26 26) u90 90),Z1590,Z1590⟩,⟨(R u121 Z2550 121),(R Z6796 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3521,(R Z7568 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3820,(R Z7846 u52 52),(R u65 Z27 65)⟩,⟨(R Z805 u96 96),(R (R Z4927 u14 14) u22 22),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5521 u29 29) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2849,(R Z6982 u28 28),Z2849,Z2849⟩⟩,⟨⟨Z284,(R Z4111 u14 14),Z284,Z284⟩,⟨Z1051,(R Z5167 u84 84),Z1051,Z1051⟩,⟨(R u98 Z2171 98),Z5725,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z3055 121),Z7164,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4379 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5295 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2408,Z6728,Z2408,Z2408⟩,⟨Z3359,Z7404,Z3359,Z3359⟩⟩,⟨⟨Z593,Z4670,Z593,Z593⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z5381 u26 26) u90 90),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2629,(R Z6829 u28 28),Z2629,Z2629⟩,⟨Z3642,(R Z7616 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R (R Z4973 u14 14) u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R Z5549 u29 29),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2877 u103 103),(R Z7029 u52 52),(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4234 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z5191 u84 84),Z1108,Z1108⟩,⟨(R u108 Z2223 108),Z5759,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3107 108),Z7208,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z488,(R Z4494 u100 100),Z488,Z488⟩,⟨Z1374,(R (R Z5320 u26 26) u90 90),Z1374,Z1374⟩,⟨(R Z2449 u103 103),Z6747,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3417,(R Z7448 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z646,(R (R (R Z4735 u14 14) u26 26) u90 90),Z646,Z646⟩,⟨(R u98 Z1744 98),(R (R Z5397 u26 26) u90 90),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2651,Z6853,Z2651,Z2651⟩,⟨Z3672,(R Z7685 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3899 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5079 u26 26) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2072,(R Z5579 u29 29),Z2072,Z2072⟩,⟨Z2923,Z7082,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4283 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z5208 u22 22) u29 29),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2287 108),Z5816,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u128 Z3247 128),(R Z7256 u28 28),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z529,Z4570,Z529,Z529⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5337 u26 26) u29 29) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u128 (R u108 Z2497 108) 128),Z6772,(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,⟨Z3470,Z7515,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4791 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R (R Z5414 u26 26) u90 90),Z1773,Z1773⟩,⟨Z2703,Z6886,Z2703,Z2703⟩,⟨Z3722,(R Z7735 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7777,(R u1 Z15 1)⟩,⟨Z758,Z4903,Z758,Z758⟩,⟨Z1903,Z5463,Z1903,Z1903⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6936 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4046,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,(R Z5145 u84 84),Z971,Z971⟩,⟨(R u121 Z2123 121),(R Z5701 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),(R Z7132 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u29 29),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5266 u22 22),Z1212,Z1212⟩,⟨(R (R Z2342 u110 110) u125 125),Z5861,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3327,(R Z7353 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u108 Z579 108),Z4639,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1595,(R (R Z5369 u26 26) u90 90),Z1595,Z1595⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z6808 u28 28),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3546,Z7583,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z809 u96 96),(R (R (R Z4941 u14 14) u26 26) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1954,(R (R Z5530 u29 29) u100 100),Z1954,Z1954⟩,⟨Z2853,(R Z6994 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z288,(R Z4149 u84 84),Z288,Z288⟩,⟨Z1058,(R Z5173 u84 84),Z1058,Z1058⟩,⟨Z2207,Z5734,Z2207,Z2207⟩,⟨(R u121 Z3059 121),(R Z7172 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,(R Z4399 u29 29),Z436,Z436⟩,⟨Z1353,(R Z5302 u22 22),Z1353,Z1353⟩,⟨Z2425,Z6732,Z2425,Z2425⟩,⟨Z3376,Z7416,Z3376,Z3376⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z4683,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u1 Z1674 1),(R (R Z5385 u26 26) u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2634 u52 52),Z6836,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3649,(R Z7625 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),(R Z5040 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2041,(R Z5556 u29 29),Z2041,Z2041⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7046,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4255 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R (R Z5196 u22 22) u26 26) u90 90) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2228,Z5790,Z2228,Z2228⟩,⟨(R u108 Z3117 108),Z7222,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4510 u100 100),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1381,(R (R Z5324 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2454,Z6751,Z2454,Z2454⟩,⟨Z3425,Z7454,Z3425,Z3425⟩⟩,⟨⟨Z651,(R (R Z4754 u29 29) u84 84),Z651,Z651⟩,⟨(R u98 Z1757 98),(R (R Z5401 u26 26) u90 90),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2657,Z6866,Z2657,Z2657⟩,⟨Z3689,(R Z7692 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z157,Z3947,Z157,Z157⟩,⟨Z926,(R (R (R Z5083 u26 26) u84 84) u90 90),Z926,Z926⟩,⟨(R Z2080 u103 103),(R Z5655 u100 100),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2940 57),Z7090,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4290 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5223 u22 22) u29 29) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5822,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3257,Z7273,Z3257,Z3257⟩⟩,⟨⟨Z540,Z4587,Z540,Z540⟩,⟨Z1484,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1484,Z1484⟩,⟨Z2507,Z6778,Z2507,Z2507⟩,⟨Z3488,(R Z7524 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4795 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R (R Z5419 u29 29) u100 100),Z1791,Z1791⟩,⟨(R (R Z2716 u84 84) u100 100),Z6894,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3738,(R Z7740 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,Z7824,(R u65 Z19 65)⟩,⟨(R Z780 u14 14),(R (R Z4911 u14 14) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1920 u103 103),Z5480,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2827,Z6952,Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4059 u14 14) u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5155 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2131,(R Z5706 u100 100),Z2131,Z2131⟩,⟨(R u57 Z3031 57),Z7138,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4334,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1231 u84 84),(R Z5277 u22 22),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2347 u125 125),Z6716,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,(R Z7361 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z584,Z4650,Z584,Z584⟩,⟨(R Z1601 u96 96),(R (R Z5373 u26 26) u90 90),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z6813,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3572,(R Z7591 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R u1 Z817 1),(R (R (R Z4945 u14 14) u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),(R Z5534 u29 29),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2862,Z7004,Z2862,Z2862⟩⟩,⟨⟨Z292,(R Z4170 u84 84),Z292,Z292⟩,⟨Z1067,(R Z5177 u84 84),Z1067,Z1067⟩,⟨(R Z2212 u44 44),Z5742,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7181,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z467,(R Z4470 u100 100),Z467,Z467⟩,⟨(R Z1362 u28 28),(R Z5308 u22 22),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2430,Z6737,Z2430,Z2430⟩,⟨Z3384,Z7428,Z3384,Z3384⟩⟩,⟨⟨Z629,Z4702,Z629,Z629⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5389 u26 26) u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2642,(R Z6841 u28 28),Z2642,Z2642⟩,⟨Z3656,(R (R Z7650 u28 28) u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3875,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z887 u22 22),(R (R Z5065 u22 22) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2048,(R Z5561 u29 29),Z2048,Z2048⟩,⟨(R u128 Z2909 128),(R Z7058 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5200 u22 22) u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2271 108),Z5797,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7243,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4526,Z514,Z514⟩,⟨Z1389,(R (R (R Z5329 u26 26) u29 29) u90 90),Z1389,Z1389⟩,⟨(R (R Z2479 u44 44) u64 64),Z6758,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3434,Z7480,Z3434,Z3434⟩⟩,⟨⟨Z689,(R (R (R Z4768 u22 22) u26 26) u90 90),Z689,Z689⟩,⟨(R (R u98 Z1761 98) u100 100),(R (R Z5406 u26 26) u90 90),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2661,Z6871,Z2661,Z2661⟩,⟨Z3696,Z7713,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z162,Z3990,Z162,Z162⟩,⟨Z938,(R (R (R Z5087 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨(R u57 Z2089 57),(R Z5672 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z7102,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4297 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R Z5227 u22 22) u29 29),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2306,Z5833,Z2306,Z2306⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7284,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z545,Z4602,Z545,Z545⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5357 u26 26) u90 90) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z6783 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,(R Z7530 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R Z4799 u29 29),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5423 u29 29),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2731,Z6901,Z2731,Z2731⟩,⟨Z3753,(R (R Z7752 u28 28) u52 52),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R Z7832 u52 52),(R u65 Z23 65)⟩,⟨Z795,(R (R Z4920 u14 14) u84 84),Z795,Z795⟩,⟨Z1924,Z5498,Z1924,Z1924⟩,⟨Z2836,Z6966,Z2836,Z2836⟩⟩,⟨⟨(R Z269 u14 14),(R Z4094 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5161 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),Z5719,(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,⟨(R u121 Z3045 121),(R Z7156 u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4355,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5286 u22 22),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2404,(R Z6721 u28 28),Z2404,Z2404⟩,⟨Z3352,(R Z7390 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z588 108),Z4659,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1605,(R (R Z5377 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u98 Z2602 98),(R Z6819 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3613,(R Z7596 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4949 u14 14) u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R Z5540 u29 29),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2872 u103 103),Z7024,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4190 u22 22) u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1074,(R Z5186 u84 84),Z1074,Z1074⟩,⟨(R u108 Z2219 108),Z5750,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u128 Z3102 128),Z7195,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z479,(R Z4478 u100 100),Z479,Z479⟩,⟨Z1368,(R (R Z5316 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2440,Z6742,Z2440,Z2440⟩,⟨Z3390,(R Z7442 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z637,Z4722,Z637,Z637⟩,⟨(R u65 Z1701 65),(R (R Z5393 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,(R (R Z6846 u28 28) u52 52),Z2646,Z2646⟩,⟨Z3665,(R Z7671 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2054,(R Z5568 u29 29),Z2054,Z2054⟩,⟨(R u128 Z2913 128),Z7071,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z334,(R (R Z4275 u26 26) u90 90),Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R (R Z5204 u22 22) u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2278 108),Z5803,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u128 Z3243 128),(R Z7251 u28 28),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z522,Z4543,Z522,Z522⟩,⟨Z1393,(R (R (R Z5333 u26 26) u29 29) u90 90),Z1393,Z1393⟩,⟨(R u108 Z2487 108),Z6763,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3445,Z7494,Z3445,Z3445⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4787 u26 26) u90 90) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1767,(R (R Z5410 u26 26) u90 90),Z1767,Z1767⟩,⟨Z2665,(R Z6876 u52 52),Z2665,Z2665⟩,⟨Z3712,(R Z7721 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4010,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z954,(R Z5098 u84 84),Z954,Z954⟩,⟨(R u57 Z2097 57),(R Z5680 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2957 121),(R Z7118 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4303 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,(R (R Z5233 u22 22) u29 29),Z1177,Z1177⟩,⟨(R (R Z2318 u46 46) u61 61),Z5842,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z7294,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨Z551,Z4614,Z551,Z551⟩,⟨(R Z1499 u125 125),(R (R (R Z5361 u26 26) u90 90) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2542 121),Z6788,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3509,Z7549,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z740 71),(R Z4846 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),(R Z5427 u29 29),(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6920,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3758,(R (R Z7757 u28 28) u52 52),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43211 ok43211)
