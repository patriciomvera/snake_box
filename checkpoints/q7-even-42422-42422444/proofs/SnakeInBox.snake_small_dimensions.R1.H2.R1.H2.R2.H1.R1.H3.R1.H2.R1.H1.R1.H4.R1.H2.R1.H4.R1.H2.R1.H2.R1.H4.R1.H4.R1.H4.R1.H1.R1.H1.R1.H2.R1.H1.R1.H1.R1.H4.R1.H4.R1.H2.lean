import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s16305 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136347495530568) (lf 155653) (lf 155653)) (node (lf 30239992635415) (lf 8191246189211708604484) (lf 30239992635415) (lf 30239992635415)) (lf 128108608643239) (lf 622603)) (node (node (lf 85771370446980) (lf 999906877268279364) (lf 85771370446980) (lf 85771370446980)) (lf 46734412161093) (lf 1941681) (lf 1026940568519524376)) (node (node (lf 990879889489084556) (lf 8560262102494514708488) (lf 990879889489084556) (lf 990879889489084556)) (lf 14698569923) (lf 3326221) (lf 963864884028997672)) (node (node (lf 57727649128487) (lf 8560181050895361425440) (lf 57727649128487) (lf 57727649128487)) (lf 999920078253867210) (lf 3490139) (lf 1026915279751970860))) (node (node (node (lf 872488965) (lf 1117021358502264904) (lf 872488965) (lf 872488965)) (lf 16711622839) (lf 66527500755045) (lf 16643981323)) (node (node (lf 1812127763) (lf 7969669054559328321544) (lf 1812127763) (lf 1812127763)) (lf 98531217821732469624815622) (lf 991349) (lf 6715389547731715719196)) (node (node (lf 12819095703) (lf 7453250294686092181516) (lf 12819095703) (lf 12819095703)) (lf 1761367) (lf 3391773) (lf 128649974579240)) (node (node (lf 26941055131685) (lf 8560181053094384680996) (lf 26941055131685) (lf 26941055131685)) (lf 12913148743045081579550) (lf 3342703) (lf 128654404042796))) (node (node (node (lf 319495) (lf 1117021358502264908) (lf 319495) (lf 319495)) (lf 106115691372703) (lf 109412288167125515646877738) (lf 327704)) (node (node (lf 84023517546408279781031942) (lf 6494001586253917896712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 57730333745161) (lf 1693419988264583272) (lf 9150449837458353291292)) (node (node (lf 11476967587) (lf 828753600967917590) (lf 11476967587) (lf 11476967587)) (lf 122609976533143) (lf 3178801) (lf 14362001448)) (node (node (lf 1062946280693907596) (lf 8191237165519779430438) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15504023779) (lf 3441021) (lf 8634058111277509328950))) (node (node (node (lf 1122438) (lf 126458199326806) (lf 1122438) (lf 1122438)) (lf 106115221553312) (lf 1941739) (lf 116553870278680)) (node (node (lf 10537361555) (lf 1044936277747367944) (lf 10537361555) (lf 10537361555)) (lf 5302214727) (lf 761917) (lf 8634031075386093895708)) (node (node (lf 56628540153895) (lf 828753601236353050) (lf 56628540153895) (lf 56628540153895)) (lf 66526426865689) (lf 3244363) (lf 100067101294636)) (node (node (lf 16040452267) (lf 8781695110963702595632) (lf 16040452267) (lf 16040452267)) (lf 128108474425509) (lf 327691) (lf 116561118134336)))) (node (node (node (node (lf 1204357) (lf 1117009263874179144) (lf 1204357) (lf 1204357)) (node (lf 135802505339063) (lf 8560262135479863541828) (lf 135802505339063) (lf 135802505339063)) (lf 128108608413863) (lf 1035945571099918422)) (node (node (lf 81605370723245044590002182) (lf 6493884492663606050824) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 125908377182403) (lf 958547) (lf 15435874328)) (node (node (lf 6375612447) (lf 6125012663782550487052) (lf 6375612447) (lf 6375612447)) (lf 102762974726248130400632900) (lf 3260687) (lf 1116987273641295912)) (node (node (lf 57727112224777) (lf 828753601907441700) (lf 57727112224777) (lf 57727112224777)) (lf 6241869909) (lf 3375461) (lf 8412670155297269645356))) (node (node (node (lf 1122437) (lf 1035944469373550668) (lf 1122437) (lf 1122437)) (lf 1556650) (lf 66527500754985) (lf 864776894657298456)) (node (node (lf 1728659) (lf 6493974564656153624584) (lf 1728659) (lf 1728659)) (lf 126457193447558) (lf 8121147479) (lf 8633850931400998748188)) (node (node (lf 35736342732825) (lf 7453277316283856453644) (lf 35736342732825) (lf 35736342732825)) (lf 47834326425623) (lf 3211553) (lf 117653516156968)) (node (node (lf 90673421238059478307651620) (lf 828759099599880230) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 122610177982622) (lf 3375481) (lf 7822284278442500816950))) (node (node (node (lf 1368199) (lf 117661971955796) (lf 1368199) (lf 1368199)) (lf 1581121) (lf 131407411765419) (lf 954857684640038936)) (node (node (lf 963857191810515078) (lf 7969741112153366380552) (lf 963857191810515078) (lf 963857191810515078)) (lf 58829979623499) (lf 136905775456441) (lf 963856087936204828)) (node (node (lf 15235113123) (lf 882806692101259286) (lf 15235113123) (lf 15235113123)) (lf 9076770979996205891734) (lf 3440961) (lf 1035953265466703912)) (node (node (lf 3288719403) (lf 8560262118987189125158) (lf 3288719403) (lf 3288719403)) (lf 15772475619) (lf 3383707) (lf 126456051843126))) (node (node (node (lf 352267) (lf 9150639022727563657306) (lf 352267) (lf 352267)) (lf 5570617411) (lf 1941677) (lf 136347495497752)) (node (node (lf 18143888236557) (lf 8560145008904202862600) (lf 18143888236557) (lf 18143888236557)) (lf 7449862223) (lf 3318163) (lf 8412697168098940895260)) (node (node (lf 88859811120685952352403462) (lf 7969732118148251156512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14564384981) (lf 3490125) (lf 8412580083304722071596)) (node (node (lf 1450033) (lf 1071964475802632260) (lf 1450033) (lf 1450033)) (lf 130307497435301) (lf 105557948629003) (lf 119859653066816)))) (node (node (node (node (lf 1335431) (lf 14630469704) (lf 1335431) (lf 1335431)) (node (lf 135802505322647) (lf 8560262136579375169606) (lf 135802505322647) (lf 135802505322647)) (lf 135805189808295) (lf 1026940571136852058)) (node (node (lf 95668115947654) (lf 7453115184498247565320) (lf 95668115947654) (lf 95668115947654)) (lf 125357547602052) (lf 1007715) (lf 85766739132444)) (node (node (lf 6375596055) (lf 7305604284502109274124) (lf 6375596055) (lf 6375596055)) (lf 12544308438262711230532) (lf 3211543) (lf 1035927976698888232)) (node (node (lf 1400875) (lf 7969786163542802956324) (lf 1400875) (lf 1400875)) (lf 6241820701) (lf 3506533) (lf 8412697176895033917484))) (node (node (node (lf 11074117765) (lf 1026940568519524428) (lf 11074117765) (lf 11074117765)) (lf 4362575917) (lf 57731139051561) (lf 981870486713761816)) (node (node (lf 1286291) (lf 8560009900915381501960) (lf 1286291) (lf 1286291)) (lf 57729259987013) (lf 16712130775) (lf 819740899189112860)) (node (node (lf 12953329823) (lf 7969876222341210996748) (lf 12953329823) (lf 12953329823)) (lf 119311441748119) (lf 3309863) (lf 622632)) (node (node (lf 97318390292645) (lf 882806693175001126) (lf 97318390292645) (lf 97318390292645)) (lf 1810649) (lf 3473785) (lf 1035927976699035702))) (node (node (node (lf 40133852209157) (lf 9150611997831264501844) (lf 40133852209157) (lf 40133852209157)) (lf 1441187618913386528) (lf 1062978719843958954) (lf 100060390408216)) (node (node (lf 48930482233367) (lf 7305703361494888349704) (lf 48930482233367) (lf 48930482233367)) (lf 119860392116362) (lf 136905708339384) (lf 10469572636)) (node (node (lf 11611185315) (lf 7305793441184017317910) (lf 11611185315) (lf 11611185315)) (lf 48934106603593) (lf 3547567) (lf 1053968763756265512)) (node (node (lf 7449468967) (lf 891813893100847152) (lf 7449468967) (lf 7449468967)) (lf 15772442787) (lf 105557411430411) (lf 1116998268757803072))) (node (node (node (lf 1400971) (lf 126459138850916) (lf 1400971) (lf 1400971)) (lf 14161584323) (lf 16040943847) (lf 136347495530520)) (node (node (lf 10478164998020038606860) (lf 8191237149027105013768) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 6107619411) (lf 3211529) (lf 125354795368476)) (node (node (lf 819750800901554310) (lf 882806692772347936) (lf 819750800901554310) (lf 819750800901554310)) (lf 136354006221012) (lf 3473749) (lf 94563100852268)) (node (node (lf 11215841098488869093392) (lf 1044943977549987910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1062975421309026468) (lf 116553870278667) (lf 128655746220096)))) (node (node (node (node (lf 1335443) (lf 15301640264) (lf 1335443) (lf 1335443)) (lf 1107989974287310998) (lf 9076843046387410583718) (lf 1117019160485757030)) (node (node (lf 2214731785) (lf 6493929528659879837704) (lf 2214731785) (lf 2214731785)) (lf 1630279) (lf 2023651) (lf 1035913683047612444)) (node (node (lf 14966595743) (lf 7969732107153134878732) (lf 14966595743) (lf 14966595743)) (lf 14832836821) (lf 3522841) (lf 116553870278696)) (node (node (lf 15772016811) (lf 7453367401470543560740) (lf 15772016811) (lf 15772016811)) (lf 14832853149) (lf 3457387) (lf 9150611975841031946284))) (node (node (node (lf 13221798021) (lf 1053967664244621388) (lf 13221798021) (lf 13221798021)) (lf 11732417495893667069982) (lf 16712016101) (lf 4832165912)) (node (node (lf 1745029) (lf 7231862342004387381256) (lf 1745029) (lf 1745029)) (lf 57729259986953) (lf 16577650871) (lf 7822284264148849655836)) (node (node (lf 2886000675) (lf 828750302432985110) (lf 2886000675) (lf 2886000675)) (lf 119311441649815) (lf 3326251) (lf 14227767336)) (node (node (lf 97318390243469) (lf 999900283486847014) (lf 97318390243469) (lf 97318390243469)) (lf 1859683) (lf 3219847) (lf 12214435894))) (node (node (node (lf 79791760533807327459983364) (lf 128657088397396) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106115288670369) (lf 7315742765) (lf 954868679756480536)) (node (node (lf 1261056276323049480) (lf 882806691161735176) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 42336231399437) (lf 1007707) (lf 1116978477548535836)) (node (node (lf 15369347237) (lf 8191246163922941165590) (lf 15369347237) (lf 15369347237)) (lf 48934106505241) (lf 3342663) (lf 16643981352)) (node (node (lf 12819243183) (lf 8191237171017337569328) (lf 12819243183) (lf 12819243183)) (lf 107598678076773038304280644) (lf 196619) (lf 12885524544))) (node (node (node (lf 80999653353768227677749252) (lf 136355146301546) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 15235342531) (lf 1958121) (lf 1117009263874179096)) (node (node (lf 14832345243) (lf 8191246156226359771144) (lf 14832345243) (lf 14832345243)) (lf 14295916691) (lf 3178765) (lf 136349911810076)) (node (node (lf 26940786663461) (lf 7305793446681575456800) (lf 26940786663461) (lf 26940786663461)) (lf 122610379350171) (lf 3277145) (lf 1035922479140896812)) (node (node (lf 105564995961004) (lf 8560172060188781084734) (lf 105564995961004) (lf 105564995961004)) (lf 61029942616103) (lf 1138760) (lf 119852807848008))))) (node (node (node (node (node (lf 548883) (lf 622664) (lf 548883) (lf 548883)) (node (lf 65424633159703) (lf 8560181070686570725444) (lf 65424633159703) (lf 65424633159703)) (lf 131407277777095) (lf 963886877550231636)) (node (node (lf 94567463469188) (lf 999906877670932548) (lf 94567463469188) (lf 94567463469188)) (lf 55530505183301) (lf 1908913) (lf 1117012562409111576)) (node (node (lf 2214846491) (lf 8560289124092278980616) (lf 2214846491) (lf 2214846491)) (lf 14698569875) (lf 3162383) (lf 1026915279751708712)) (node (node (lf 57727112241161) (lf 7969903254934091546656) (lf 57727112241161) (lf 57727112241161)) (lf 999920078253867162) (lf 3277151) (lf 1053936877918847020))) (node (node (node (lf 2483101701) (lf 15704342600) (lf 2483101701) (lf 2483101701)) (lf 16711688377) (lf 57731273498697) (lf 16644137080)) (node (node (lf 5570224147) (lf 8559964864919107715080) (lf 5570224147) (lf 5570224147)) (lf 98531217821735768226848774) (lf 958565) (lf 774704902646890524)) (node (node (lf 14966579351) (lf 7969759128750899150860) (lf 14966579351) (lf 14966579351)) (lf 52232775721031) (lf 3473693) (lf 136347495497768)) (node (node (lf 26941055131661) (lf 8560262117887677497380) (lf 26941055131661) (lf 26941055131661)) (lf 1576312102153994270) (lf 3482023) (lf 136350985551916))) (node (node (node (lf 581639) (lf 15704342604) (lf 581639) (lf 581639)) (lf 12819292335) (lf 131407546245323) (lf 864785690750451736)) (node (node (lf 118209782145171) (lf 828753600028393480) (lf 118209782145171) (lf 118209782145171)) (lf 12101532535098123534404) (lf 1693419988264583256) (lf 105563585773596)) (node (node (lf 15235063971) (lf 7305658333195195957270) (lf 15235063971) (lf 15235063971)) (lf 9076798002144061571270) (lf 3277119) (lf 1035947767908483112)) (node (node (lf 1062944631225090188) (lf 8560172046994641551398) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15772459235) (lf 3473789) (lf 119858981978166))) (node (node (node (lf 1138699) (lf 128657222615126) (lf 1138699) (lf 1138699)) (lf 4765294659) (lf 15906726117) (lf 117653516124184)) (node (node (lf 14698127515) (lf 1071957875511640072) (lf 14698127515) (lf 14698127515)) (lf 6375989323) (lf 14020074998952721350716) (lf 9150539909450900865052)) (node (node (lf 88858040197222780681601030) (lf 999900282681540634) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 66526426767385) (lf 3342667) (lf 864785691287486508)) (node (node (lf 12819226791) (lf 891820490707484740) (lf 12819226791) (lf 12819226791)) (lf 130307766132933) (lf 94562832187403) (lf 117660629778496)))) (node (node (node (node (lf 1335429) (lf 14227767368) (lf 1335429) (lf 1335429)) (node (lf 101717107859607) (lf 8560289157077627813956) (lf 101717107859607) (lf 101717107859607)) (lf 131407143526599) (lf 1117010364392734806)) (node (node (lf 1433739) (lf 828739306377019400) (lf 1433739) (lf 1433739)) (lf 125908377182341) (lf 1007735) (lf 15704342552)) (node (node (lf 2080595991) (lf 6272586616372495335436) (lf 2080595991) (lf 2080595991)) (lf 12544308438262711230546) (lf 3293455) (lf 11543085096)) (node (node (lf 57727649128457) (lf 7969741127546529169444) (lf 57727649128457) (lf 57727649128457)) (lf 6241869901) (lf 3391845) (lf 9150539918246993887276))) (node (node (node (lf 11074084997) (lf 1117009263874179148) (lf 11074084997) (lf 11074084997)) (lf 1556634) (lf 57731273269289) (lf 85766739034136)) (node (node (lf 10403111059) (lf 828750301493461000) (lf 10403111059) (lf 10403111059)) (lf 1035945575395639430) (lf 8121147447) (lf 9150359765465805717532)) (node (node (lf 10625473221738958618640) (lf 7969786150348663422988) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 52232641372183) (lf 3244321) (lf 125351037075496)) (node (node (lf 90673421238059478307651596) (lf 7969786164642314584102) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1827037) (lf 3408249) (lf 8412580088802280210486))) (node (node (node (lf 1630343) (lf 8412697198885266473044) (lf 1630343) (lf 1630343)) (lf 35738356162593) (lf 129207851638955) (lf 1026915279751708696)) (node (node (lf 963870385950048390) (lf 8560036922513145774088) (lf 963870385950048390) (lf 963870385950048390)) (lf 99739700883462732043010058) (lf 136905775325369) (lf 981870486714122268)) (node (node (lf 1017906985415508131) (lf 891813891356016662) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 9076798002144061472918) (lf 3473729) (lf 1053967664244621352)) (node (node (lf 3288719399) (lf 7969786166841337839658) (lf 3288719399) (lf 3288719399)) (lf 15504007363) (lf 9059893259) (lf 128655075131446))) (node (node (node (lf 614411) (lf 128657491050586) (lf 614411) (lf 614411)) (lf 6644359235) (lf 15906676909) (lf 589848)) (node (node (lf 10478020867438799962124) (lf 7305793433487435923464) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1728595) (lf 3350935) (lf 9150566931048665137180)) (node (node (lf 100617059360931) (lf 6494001599448057430048) (lf 100617059360931) (lf 100617059360931)) (lf 136903762043093) (lf 3375445) (lf 8633941012189639344172)) (node (node (lf 26941189365801) (lf 909835988728627270) (lf 26941189365801) (lf 26941189365801)) (lf 1062977070778040516) (lf 12885426187) (lf 125357211287616)))) (node (node (node (node (lf 1597575) (lf 1035953265466703944) (lf 1597575) (lf 1597575)) (node (lf 135801968320663) (lf 8560289158177139441734) (lf 135801968320663) (lf 135801968320663)) (lf 9076870068535266394310) (lf 14630469643)) (node (node (lf 1140957193) (lf 7969624018563054534664) (lf 1140957193) (lf 1140957193)) (lf 1026937276495052932) (lf 1007699) (lf 954848888546983964)) (node (node (lf 10805829787) (lf 7453178237092054122508) (lf 10805829787) (lf 10805829787)) (lf 121510599237843) (lf 3227927) (lf 12214255656)) (node (node (lf 90068884478223274941366282) (lf 8560081973902582349860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6241755165) (lf 3539301) (lf 9150566939844758159404))) (node (node (node (lf 13221601413) (lf 1053962166686400588) (lf 13221601413) (lf 13221601413)) (lf 4362575901) (lf 66527500509225) (lf 1116978477548142616)) (node (node (lf 1745043) (lf 6125057697579801018376) (lf 1745043) (lf 1745043)) (lf 40136939708425) (lf 16712130743) (lf 7822239228152575868956)) (node (node (lf 12953329821) (lf 7969885229540465754124) (lf 12953329821) (lf 12953329821)) (lf 122610110881991) (lf 3326247) (lf 1026937269984591912)) (node (node (lf 97318390292621) (lf 891813892429758502) (lf 97318390292621) (lf 97318390292621)) (lf 1810593) (lf 3506553) (lf 12214403126))) (node (node (node (lf 40133852274697) (lf 125358553464916) (lf 40133852274697) (lf 40133852274697)) (lf 106115691389105) (lf 1941613) (lf 12214255640)) (node (node (lf 48929945346057) (lf 7969786148149640167432) (lf 48929945346057) (lf 48929945346057)) (lf 128656485138570) (lf 136905708208312) (lf 1026906483658948636)) (node (node (lf 125905692565667) (lf 7969876227838769135638) (lf 125905692565667) (lf 125905692565667)) (lf 66526426882133) (lf 3162439) (lf 1117019159478976552)) (node (node (lf 7449600047) (lf 972878686393663536) (lf 7449600047) (lf 7449600047)) (lf 8634112179769926238370) (lf 117656804573208) (lf 12885491776))) (node (node (node (lf 1663115) (lf 128658162139236) (lf 1663115) (lf 1663115)) (lf 15235326147) (lf 131407344877742) (lf 622616)) (node (node (lf 10478164998020239958028) (lf 8560172030501967134728) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 14430150867) (lf 3227913) (lf 126454307012636)) (node (node (lf 1035923583015338118) (lf 891813892027105312) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1794139) (lf 3490133) (lf 954857684640268332)) (node (node (lf 11879702701) (lf 1071965575314260038) (lf 11879702701) (lf 11879702701)) (lf 1062977070777794724) (lf 125353386082376) (lf 136352327729216)))) (node (node (node (node (lf 1597587) (lf 1053968763756265544) (lf 1597587) (lf 1597587)) (lf 1107986675685179542) (lf 9076870068535266164902) (lf 15435874315)) (node (node (lf 3288473609) (lf 828744803935240200) (lf 3288473609) (lf 3288473609)) (lf 47834058006599) (lf 2023635) (lf 1053928081825529884)) (node (node (lf 10671579287) (lf 828753600296828940) (lf 10671579287) (lf 10671579287)) (lf 14564368581) (lf 3162395) (lf 117653516124200)) (node (node (lf 15771984035) (lf 7969876235535350530084) (lf 15771984035) (lf 15771984035)) (lf 1810645) (lf 3506539) (lf 125355869110316))) (node (node (node (lf 1105927) (lf 1117018059967332428) (lf 1105927) (lf 1105927)) (lf 12953575607) (lf 136355080093924) (lf 5100601368)) (node (node (lf 116558702723204) (lf 7969732104954111623176) (lf 116558702723204) (lf 116558702723204)) (lf 57730333745221) (lf 1117028512710705334) (lf 7896071240443822080028)) (node (node (lf 3422871587) (lf 7231844335302459260950) (lf 3422871587) (lf 3422871587)) (lf 135804250415255) (lf 3391789) (lf 1035945568885194792)) (node (node (lf 130303739076749) (lf 1044936279760633894) (lf 130303739076749) (lf 130303739076749)) (lf 6913040483) (lf 3375485) (lf 8412670160794827784246))) (node (node (node (lf 79791760605869319544422404) (lf 136353669906516) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 869299194036617376) (lf 7315693645) (lf 963875879145439256)) (node (node (lf 1269787) (lf 891813890416492552) (lf 1269787) (lf 1269787)) (lf 12249124504285601153092) (lf 1007725) (lf 10469605404)) (node (node (lf 15369281669) (lf 8560181045397803286550) (lf 15369281669) (lf 15369281669)) (lf 66526426882073) (lf 3457353) (lf 819749695282135084)) (node (node (lf 16040468655) (lf 8560172052492199690288) (lf 16040468655) (lf 16040468655)) (lf 107598678076773038304280612) (lf 1026906486276390940) (lf 7896161332227578953792))) (node (node (node (lf 81000833945388945089052676) (lf 720650715021967368) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 14161633475) (lf 16040927409) (lf 14227767320)) (node (node (lf 10805813389) (lf 8560181037701221892104) (lf 10805813389) (lf 10805813389)) (lf 14698602707) (lf 3195149) (lf 819749693805658152)) (node (node (lf 22542605918217) (lf 7969876233336327274528) (lf 22542605918217) (lf 22542605918217)) (lf 122610245066907) (lf 3359067) (lf 1053936877918814252)) (node (node (lf 1515685) (lf 8560181067388035842110) (lf 1515685) (lf 1515685)) (lf 57731273252903) (lf 116557292929100) (lf 125351037075528))))) (node (node (node (node (node (lf 1106053) (lf 1026937269984591944) (lf 1106053) (lf 1106053)) (node (lf 105015777091751) (lf 8560199085085080240196) (lf 105015777091751) (lf 105015777091751)) (lf 131407277777063) (lf 1026937272333533268)) (node (node (lf 94568470126730) (lf 5534653800828964536328) (lf 94568470126730) (lf 94568470126730)) (lf 55531042054213) (lf 130857723297968) (lf 14630469656)) (node (node (lf 2214846487) (lf 8781695088973470040072) (lf 2214846487) (lf 2214846487)) (lf 8043744303020015894674) (lf 3211535) (lf 1035922479140667432)) (node (node (lf 26940786647049) (lf 8560262115688654241824) (lf 26940786647049) (lf 26940786647049)) (lf 990912328639266970) (lf 3318163) (lf 1116987273641558060))) (node (node (node (lf 4630585349) (lf 16643981384) (lf 4630585349) (lf 4630585349)) (lf 136352328261814) (lf 57731273498665) (lf 85764591550488)) (node (node (lf 1237139) (lf 6051252706886319079432) (lf 1237139) (lf 1237139)) (lf 98531217821735768159698950) (lf 958549) (lf 7822194192156302082076)) (node (node (lf 14966841503) (lf 7231916387398939181068) (lf 14966841503) (lf 14966841503)) (lf 52232775720983) (lf 3490077) (lf 589864)) (node (node (lf 24741897609229) (lf 8781695104366632828964) (lf 24741897609229) (lf 24741897609229)) (lf 14967070935) (lf 3359091) (lf 864791188845625398))) (node (node (node (lf 1122439) (lf 16643981388) (lf 1122439) (lf 1122439)) (lf 12819292319) (lf 130307900137643) (lf 94562832187416)) (node (node (lf 118209782210711) (lf 7231871349203642138632) (lf 118209782210711) (lf 118209782210711)) (lf 12101532535098123517960) (lf 1693419988130267224) (lf 85767007830044)) (node (node (lf 11476983971) (lf 7969786155846221561878) (lf 11476983971) (lf 11476983971)) (lf 8191327264458147414166) (lf 3350935) (lf 1053962166686400552)) (node (node (lf 1062946280693858444) (lf 8191246172719034187814) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15369789635) (lf 3506557) (lf 8634103147273783115830))) (node (node (node (lf 106507) (lf 125358956118106) (lf 106507) (lf 106507)) (lf 5033730115) (lf 15906726061) (lf 125351037042712)) (node (node (lf 8043492070650799079562) (lf 7231979435594699227144) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 6375989319) (lf 1941725) (lf 116558702215196)) (node (node (lf 88859811084653856798556166) (lf 6125057710773940551712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12691760790363645214744) (lf 3391821) (lf 7822284272944942678060)) (node (node (lf 16040452263) (lf 972885284000301124) (lf 16040452263) (lf 16040452263)) (lf 130307766132901) (lf 11543085067) (lf 8412697187890150195264)))) (node (node (node (node (lf 1597573) (lf 14362001480) (lf 1597573) (lf 1597573)) (node (lf 135802102669479) (lf 8781695121958818873412) (lf 135802102669479) (lf 135802102669479)) (lf 127008828350631) (lf 14362402902)) (node (node (lf 1433735) (lf 7231754255613330292744) (lf 1433735) (lf 1433735)) (lf 125358554259650) (lf 974947) (lf 16643981336)) (node (node (lf 6375596059) (lf 6493947545257412608012) (lf 6375596059) (lf 6375596059)) (lf 12544308436063486623812) (lf 3326223) (lf 100060390408232)) (node (node (lf 10920940892388331929636) (lf 8560036937906308562980) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 6241869853) (lf 3424613) (lf 116559775957036))) (node (node (node (lf 13221568645) (lf 14227767372) (lf 13221568645) (lf 13221568645)) (lf 12752076954) (lf 66527500738633) (lf 85767007469592)) (node (node (lf 14161207443) (lf 7231844327605877866504) (lf 14161207443) (lf 14161207443)) (lf 126458200121478) (lf 7986798679) (lf 94568469331996)) (node (node (lf 10625612834976808763408) (lf 882806691430170636) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 122610110882003) (lf 3277089) (lf 126450682921000)) (node (node (lf 90673421238057828838834188) (lf 8560081975002093977638) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1827033) (lf 3424633) (lf 105565330604086))) (node (node (node (lf 1122313) (lf 9150566961834990714964) (lf 1122313) (lf 1122313)) (lf 1441187619047702576) (lf 1071986469458690250) (lf 1116987273641295896)) (node (node (lf 963870386419851398) (lf 7305676339897124077576) (lf 963870386419851398) (lf 963870386419851398)) (lf 99740291179273090748661770) (lf 136904835801273) (lf 1035913683047874588)) (node (node (lf 1351717) (lf 972878684648833046) (lf 1351717) (lf 1351717)) (lf 9076798001593970114710) (lf 3506497) (lf 1117018059967332392)) (node (node (lf 7449485359) (lf 891813892698193962) (lf 7449485359) (lf 7449485359)) (lf 15504007331) (lf 9060024344) (lf 954868679756546112))) (node (node (node (lf 1155211) (lf 136354072559706) (lf 1155211) (lf 1155211)) (lf 13356277955) (lf 1957999) (lf 117653516156952)) (node (node (lf 10478164998020239958042) (lf 7453367386077380771848) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 5839167571) (lf 3514795) (lf 119857237147676)) (node (node (lf 127005875298467) (lf 828753601639006240) (lf 127005875298467) (lf 127005875298467)) (lf 16711885015) (lf 3391829) (lf 9150449846254446313516)) (node (node (lf 35737416605737) (lf 972886383511928902) (lf 35737416605737) (lf 35737416605737)) (lf 1062977070778040484) (lf 9060319304) (lf 126456722931776)))) (node (node (node (node (lf 1204363) (lf 1053967664244621384) (lf 1204363) (lf 1204363)) (node (lf 855785096552431766) (lf 8781695123058330501190) (lf 855785096552431766) (lf 855785096552431766)) (lf 9076870068535266394278) (lf 1035953267681312868)) (node (node (lf 2214731789) (lf 8559919828922833928200) (lf 2214731789) (lf 2214731789)) (lf 1026937276495052932) (lf 811091) (lf 963856087935942684)) (node (node (lf 10805829783) (lf 7453205258689818394636) (lf 10805829783) (lf 10805829783)) (lf 14564368595) (lf 3277079) (lf 12885426216)) (node (node (lf 11611234467) (lf 8781442902787499622436) (lf 11611234467) (lf 11611234467)) (lf 1810651) (lf 3359083) (lf 119858310889516))) (node (node (node (lf 1351813) (lf 1117012562409111628) (lf 1351813) (lf 1351813)) (lf 4094009373) (lf 15638257893) (lf 10469212184)) (node (node (lf 1286277) (lf 6493992579054663139336) (lf 1286277) (lf 1286277)) (lf 57730333745223) (lf 16577781975) (lf 8412535038512355262492)) (node (node (lf 105563922088092) (lf 8560181039900245147660) (lf 105563922088092) (lf 105563922088092)) (lf 122610110881943) (lf 3457321) (lf 1035944469373550632)) (node (node (lf 95119232770189) (lf 909828290939273254) (lf 95119232770189) (lf 95119232770189)) (lf 1777825) (lf 3539321) (lf 954863182198439990))) (node (node (node (lf 40134926082057) (lf 126458065109076) (lf 40134926082057) (lf 40134926082057)) (lf 106115691389089) (lf 7315742821) (lf 105557948629016)) (node (node (lf 48930482233353) (lf 8560081958509419560968) (lf 48930482233353) (lf 48930482233353)) (lf 128657491845258) (lf 136904768684216) (lf 1035913683047907356)) (node (node (lf 15369281699) (lf 8191237156723686408214) (lf 15369281699) (lf 15369281699)) (lf 48934106603545) (lf 3227975) (lf 15435874344)) (node (node (lf 11879702699) (lf 1044936280431722544) (lf 11879702699) (lf 11879702699)) (lf 1876069) (lf 119856096296984) (lf 1026926274868248640))) (node (node (node (lf 1155085) (lf 136354743648356) (lf 1155085) (lf 1155085)) (lf 13624729795) (lf 1958125) (lf 963886874261880856)) (node (node (lf 10805813403) (lf 7453376393276635529224) (lf 10805813403) (lf 10805813403)) (lf 14698586323) (lf 3260681) (lf 9150638988642703196188)) (node (node (lf 1035927981061849222) (lf 972878685319921696) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 52232909840411) (lf 3539285) (lf 963864884029227052)) (node (node (lf 12953460911) (lf 1071984267011932264) (lf 12953460911) (lf 12953460911)) (lf 1892455) (lf 1105992) (lf 116553870311496)))) (node (node (node (node (lf 1597603) (lf 1117019159478976584) (lf 1597603) (lf 1597603)) (lf 1107989974220062870) (lf 9076870067985174806694) (lf 1117021359509012586)) (node (node (lf 3288604689) (lf 7231799291609604079624) (lf 3288604689) (lf 3288604689)) (lf 56630687899719) (lf 1859795) (lf 1116978477548240924)) (node (node (lf 12819095707) (lf 7453232280287582666764) (lf 12819095707) (lf 12819095707)) (lf 14832804037) (lf 3195163) (lf 125351037042728)) (node (node (lf 8633859947400709554314) (lf 8560172045895129923620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1810589) (lf 3285391) (lf 126455380754476))) (node (node (node (lf 73735) (lf 15301640268) (lf 73735) (lf 73735)) (lf 12953575599) (lf 61030076604459) (lf 117653515862040)) (node (node (lf 47832447000599) (lf 8560027915313891016712) (lf 47832447000599) (lf 47832447000599)) (lf 48933166948361) (lf 2039929) (lf 8412580074508629049372)) (node (node (lf 6644097059) (lf 8560009908611962896406) (lf 6644097059) (lf 6644097059)) (lf 118211661586583) (lf 3457325) (lf 1053959967663112232)) (node (node (lf 792728653582860428) (lf 1071957877524906022) (lf 792728653582860428) (lf 792728653582860428)) (lf 7181475939) (lf 3391869) (lf 116560447045686))) (node (node (node (lf 9195012228) (lf 119861129461846) (lf 9195012228) (lf 9195012228)) (lf 106115624272032) (lf 7315693613) (lf 12885426200)) (node (node (lf 85232590831888008332066826) (lf 909828288926007304) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 100344827939107644646129676) (lf 893021) (lf 8412670146501176623132)) (node (node (lf 1026915284114751620) (lf 8781541974282720559126) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 66526426865737) (lf 3490121) (lf 8412535047308448284716)) (node (node (lf 11745452199) (lf 8560181059691454447664) (lf 11745452199) (lf 11745452199)) (lf 107598678076771388835266596) (lf 10469212171) (lf 8412670166292385923136))) (node (node (node (lf 81000834017446539126980612) (lf 1044909888193232904) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 15235375299) (lf 1958065) (lf 1117010363385823256)) (node (node (lf 14832378013) (lf 8781541966586139164680) (lf 14832378013) (lf 14832378013)) (lf 14430134467) (lf 3244301) (lf 94562832187432)) (node (node (lf 57727112241189) (lf 8191237162221244547104) (lf 57727112241189) (lf 57727112241189)) (lf 122610245001371) (lf 3440987) (lf 1116987273641525292)) (node (node (lf 1507492) (lf 8560262132181328658494) (lf 1507492) (lf 1507492)) (lf 61029808136231) (lf 117656804573260) (lf 126450682921032))))) (node (node (node (node (node (lf 1138821) (lf 1035944469373550664) (lf 1138821) (lf 1138821)) (node (lf 105015777091735) (lf 8191327254005001420868) (lf 105015777091735) (lf 105015777091735)) (lf 135805324288199) (lf 14227767307)) (node (node (lf 647199) (lf 5682227753418909384712) (lf 647199) (lf 647199)) (lf 55531042086981) (lf 958563) (lf 15301640216)) (node (node (lf 4228128799) (lf 7969669056758351577100) (lf 4228128799) (lf 4228128799)) (lf 1744981) (lf 3244303) (lf 1053936877918584872)) (node (node (lf 57727649128485) (lf 6494001601647080685604) (lf 57727649128485) (lf 57727649128485)) (lf 1810525) (lf 3514795) (lf 11543347244))) (node (node (node (lf 4630618117) (lf 1026937269984591948) (lf 4630618117) (lf 4630618117)) (lf 12819194011) (lf 66527500755017) (lf 774704900767711256)) (node (node (lf 1269907) (lf 6125039683181291503624) (lf 1269907) (lf 1269907)) (lf 117661100425350) (lf 8121147495) (lf 8412490002516081475612)) (node (node (lf 1318945) (lf 7305703363693911605260) (lf 1318945) (lf 1318945)) (lf 48934106488855) (lf 3178785) (lf 116553870311464)) (node (node (lf 26941055082509) (lf 828755801064947750) (lf 26941055082509) (lf 26941055082509)) (lf 14967038111) (lf 3252619) (lf 864791189114060854))) (node (node (node (lf 1237127) (lf 9150548947436481200212) (lf 1237127) (lf 1237127)) (lf 864796144030826654) (lf 131407411962027) (lf 94563100622872)) (node (node (lf 819742003734659206) (lf 7305658325498614562824) (lf 819742003734659206) (lf 819742003734659206)) (lf 1663051) (lf 136905775456473) (lf 954848888547246108)) (node (node (lf 15235080355) (lf 8560081966206000955414) (lf 15235080355) (lf 15235080355)) (lf 9076798002144061571222) (lf 3408193) (lf 14630469672)) (node (node (lf 1433647) (lf 8560181054193896308774) (lf 1433647) (lf 1433647)) (lf 15369789603) (lf 3539325) (lf 125356540198966))) (node (node (node (lf 221195) (lf 126458467762266) (lf 221195) (lf 221195)) (lf 5033746499) (lf 1941733) (lf 126450682888216)) (node (node (lf 1286173) (lf 7305766411889671651336) (lf 1286173) (lf 1286173)) (lf 7449731143) (lf 1933532) (lf 117658213859356)) (node (node (lf 88859811120685952419553286) (lf 6493992592248802672672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 12691900403601495359512) (lf 3457357) (lf 7896071249239915102252)) (node (node (lf 16040583343) (lf 999906881764573252) (lf 16040583343) (lf 16040583343)) (lf 128108474179749) (lf 12214255627) (lf 9150566950839874437184)))) (node (node (node (node (lf 1204359) (lf 1117012562409111624) (lf 1204359) (lf 1204359)) (node (lf 105015642742935) (lf 8191327255104513048646) (lf 105015642742935) (lf 105015642742935)) (lf 135805726941383) (lf 14362001419)) (node (node (lf 1433759) (lf 7305541231908302716936) (lf 1433759) (lf 1433759)) (lf 116561454579844) (lf 974931) (lf 774704900767809564)) (node (node (lf 4228112407) (lf 7231817308207136849932) (lf 4228112407) (lf 4228112407)) (lf 12544308438262509879364) (lf 3162391) (lf 1026920777309929512)) (node (node (lf 10920940892388331913224) (lf 7969759141945038684196) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 6241820749) (lf 3457381) (lf 117659287601196))) (node (node (node (lf 1155205) (lf 14362001484) (lf 1155205) (lf 1155205)) (lf 1392794) (lf 66527500738601) (lf 963856087935844376)) (node (node (lf 14161240211) (lf 7305631303900850290696) (lf 14161240211) (lf 14161240211)) (lf 48933166964805) (lf 16712130791) (lf 819740898920677404)) (node (node (lf 10805829789) (lf 891813890684928012) (lf 10805829789) (lf 10805829789)) (lf 119311441748167) (lf 3227943) (lf 136347495530536)) (node (node (lf 90673421238059478307602444) (lf 855785095410728998) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1826977) (lf 3449251) (lf 954863182198407222))) (node (node (node (lf 22541666164741) (lf 119860995244116) (lf 22541666164741) (lf 22541666164741)) (lf 1441187619047702560) (lf 1071986469458690218) (lf 11543085080)) (node (node (lf 18143619768329) (lf 828759097586614280) (lf 18143619768329) (lf 18143619768329)) (lf 129207314768067) (lf 136905708339416) (lf 1116978477548503068)) (node (node (lf 55528357437477) (lf 1044936278686892054) (lf 55528357437477) (lf 55528357437477)) (lf 1777753) (lf 3522881) (lf 15301640232)) (node (node (lf 4228243495) (lf 882806693846089776) (lf 4228243495) (lf 4228243495)) (lf 15772442819) (lf 94560952975371) (lf 963875879145504832))) (node (node (node (lf 1269899) (lf 9150621013826612281444) (lf 1269899) (lf 1269899)) (lf 13624713411) (lf 13503516619794991923246) (lf 119852807847960)) (node (node (lf 85837127663781805736280076) (lf 7969876220142187741192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6107603027) (lf 3178761) (lf 8634103132980131954716)) (node (node (lf 127005875364007) (lf 7969786161343779700768) (lf 127005875364007) (lf 127005875364007)) (lf 16711885013) (lf 3424597) (lf 105564659515436)) (node (node (lf 26941055115281) (lf 999907981276201030) (lf 26941055115281) (lf 26941055115281)) (lf 1044961022799544484) (lf 5100863499) (lf 9150639008433912496192)))) (node (node (node (node (lf 1597579) (lf 1117018059967332424) (lf 1597579) (lf 1597579)) (node (lf 1107989974287311014) (lf 8560262138778398425162) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8781695141208057757862) (lf 15301640203)) (node (node (lf 3288473613) (lf 6051207670890045292552) (lf 3288473613) (lf 3288473613)) (lf 125358554259588) (lf 111830139851395718072385586) (lf 1026906483658653724)) (node (node (lf 12819112095) (lf 7969714092754625363980) (lf 12819112095) (lf 12819112095)) (lf 14295916741) (lf 3490073) (lf 5100863528)) (node (node (lf 15772000427) (lf 1044936279626416164) (lf 15772000427) (lf 15772000427)) (lf 14832853205) (lf 3441003) (lf 8634103141776224976940))) (node (node (node (lf 1613957) (lf 14630469708) (lf 1613957) (lf 1613957)) (lf 1564735) (lf 16712016103) (lf 94560953106456)) (node (node (lf 1745053) (lf 828752500516749320) (lf 1745053) (lf 1745053)) (lf 48933166964745) (lf 16577781943) (lf 864776895194464284)) (node (node (lf 2617548835) (lf 8560262104693537964044) (lf 2617548835) (lf 2617548835)) (lf 135804250415303) (lf 3522857) (lf 1117009263874179112)) (node (node (lf 130303739125925) (lf 972878685722574886) (lf 130303739125925) (lf 130303739125925)) (lf 122060556402848) (lf 3187075) (lf 1026920777310109750))) (node (node (node (lf 79790579942186610048679940) (lf 9150639019429028773972) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106115691323553) (lf 7315742797) (lf 105558217064472)) (node (node (lf 1261056276323049494) (lf 8781442887394336833544) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 1053962173196812426) (lf 1007723) (lf 1053928081825824796)) (node (node (lf 11611185285) (lf 8560172038198548529174) (lf 11611185285) (lf 11611185285)) (lf 66526426882121) (lf 3260743) (lf 15704342568)) (node (node (lf 11879702695) (lf 7969876242132420296752) (lf 11879702695) (lf 11879702695)) (lf 55531981545509) (lf 136348502523928) (lf 1116998268757835840))) (node (node (node (lf 42334217805837) (lf 136354877866086) (lf 42334217805837) (lf 42334217805837)) (lf 14161600707) (lf 16040960177) (lf 1026937269984591896)) (node (node (lf 10537361549) (lf 7969885227341442498568) (lf 10537361549) (lf 10537361549)) (lf 14295916739) (lf 3326217) (lf 128653330300956)) (node (node (lf 1035927981531652230) (lf 1044936279357980704) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 104576584816600607743361050) (lf 3178841) (lf 1026915279751938092)) (node (node (lf 12953460909) (lf 7305793463174249873470) (lf 12953460909) (lf 12953460909)) (lf 61029942616135) (lf 589835) (lf 117653516157000)))) (node (node (node (node (lf 7158066364012550996100) (lf 15435874376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12953526455) (lf 1908841) (lf 15704342539)) (node (node (lf 1204243) (lf 7305586267904576503816) (lf 1204243) (lf 1204243)) (lf 98530627489893313900199942) (lf 16510632146) (lf 10469310492)) (node (node (lf 14966579355) (lf 6494019602851450667020) (lf 14966579355) (lf 14966579355)) (lf 990910679573217476) (lf 3375389) (lf 126450682888232)) (node (node (lf 1417261) (lf 8191246171619522560036) (lf 1417261) (lf 1417261)) (lf 1826911) (lf 3309935) (lf 9150638997438796218412))) (node (node (node (lf 188423) (lf 15435874380) (lf 188423) (lf 188423)) (lf 12953575583) (lf 109412288176133265261609002) (lf 136347495235608)) (node (node (lf 84023517438318590189256710) (lf 8781388844198808289288) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 57729259970569) (lf 13872496543863466164312) (lf 8633941003393546321948)) (node (node (lf 11208532131) (lf 7969732112650693017622) (lf 11208532131) (lf 11208532131)) (lf 135804653068487) (lf 3522861) (lf 1117010363385823272)) (node (node (lf 1062946280693907620) (lf 7305793449980110340134) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 7181492323) (lf 3416479) (lf 117659958689846))) (node (node (node (lf 9195012228) (lf 125358687682646) (lf 9195012228) (lf 9195012228)) (lf 106115624206496) (lf 7315497005) (lf 5100863512)) (node (node (lf 10671595675) (lf 972878683709308936) (lf 10671595675) (lf 10671595675)) (lf 12249124504285601103884) (lf 892989) (lf 8486457122796149047324)) (node (node (lf 1368103) (lf 8560262110191096102934) (lf 1368103) (lf 1368103)) (lf 48933972287513) (lf 3162443) (lf 8633895976193365557292)) (node (node (lf 12819226795) (lf 8560262124484747264048) (lf 12819226795) (lf 12819226795)) (lf 107598678076773038304034852) (lf 117656804573224) (lf 9150539929242110165056))) (node (node (node (lf 774704907278172292) (lf 1044909888595886088) (lf 774704907278172292) (lf 774704907278172292)) (lf 1613893) (lf 1941737) (lf 14362001432)) (node (node (lf 14832345229) (lf 8191327221019652587528) (lf 14832345229) (lf 14832345229)) (lf 14430134419) (lf 3260685) (lf 954857684640038952)) (node (node (lf 26940786663433) (lf 8560172043696106668064) (lf 26940786663433) (lf 26940786663433)) (lf 120410684874907) (lf 3473755) (lf 11543314476)) (node (node (lf 1499191) (lf 7969885260326791331908) (lf 1499191) (lf 1499191)) (lf 128108608643271) (lf 125353386082380) (lf 128649974612040))))))
set_option maxRecDepth 524288 in
private def p16305 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9bc1474afb899e12641f64af98ae6170a568c45515a12bde071822e95eb15b42c583d9092a0c22579c38f050e0b72578c4b904312bbe2e0859908812bb624e83ed07d600e4138828e95d7065c1174ae987861132573c13304b92b9611b822a95c7038c1c14ae18ade0c2a56fc3c7078a007a56ec1f301212b2e1c48aca95b72a041274ad9825e024256bc197089d2b560cb822895a705040ce4ad180d601a45664acf8b5a15ea566c3bd08812b2e17783768a47159c2914ac980660202563c50f09f12b161e4844c9587025c16c802700f9168604b82d9004e16821bdc37b143d2a9603c8aa502552b061988380957f046c0634a9985f60e541d28380951f118c547440f87a22a62205c40b081e127a1d4c37307512af61e9849e957709e413b849e957316dc1474ab780b213f627e807a956b048c0634ab387860faa0edc1db03f12ac60478134955f12042734aad890228e2555c23f01212aa60ec812501212a760928a9c954f098c14f4aa589f614a2551c5b705252a861c784e28423084424f4a8f87861142546c5a7025529d623f84e6837706ec2734a6d81fe02022e4c01d0521171e0a1815c8b8b140c53645bf8a9e138a2dec26d052116de1398271093d16be0f382468b47032425c82168b43019453a459f80822a320b3c04102cd167613a8a428b1b01945474057807a015a02dc03d00b5016601e80588883135c220443f89ae10fa1eec4a307b9058e020816280fb019403e419380d2064a06ec06701b90a8602182a080f3019403c42cd80d60b3214fc043053d0a9602182a48547010c1514169808205a20b2c04102c9030601f80c0817f00fc05f42cb80d60b2a03dc06500f50c36252830c86231294188430f894a0c3a185c4a50615130625084c086ef13641bb44c589421312184c4a506110f7e25183de87b3128c1ec43db89460f6a2c3c5af0b1915962df85bc8abf16fc2b2453b8b7e14ea290c5bf0a41140e2db85028aa316dc2af454f8aa2153a29fc5510a7d14de2a885368a33154428c45818b0e16022b9c5870ae515a62c385688abb161c2ae45258b0e14922ccc5a30b31159e2d185668ab7168c2ad458f8b46163a24bc5c9092d16562e485948a8b15142d045858b0a167a2c1c59d0b0515e62ce85788a5b167429644e38b8e138a2e1c5c509c516f62de84e28b7716ec27145c18b86138a2d2c5c109c5125e2d2849694ff012453f4a638962298a528c07114a1293e0388a4e810701b40414171809205c2169c07305a50b5e03982d682eb01240ba4173809205ca0bbc04902ed0676038819c8553012c15440c7808e031a066c047019902060368080810b01b404240cb808e032a064c0470191287e0378a1e81cb01bc07242ab80960aaa156c04b0559295e2578a56953f09d451e4a9d83ce024254dc0d502552a661e7801e8a7b168c29e411982320ea22b1c5450ac5146e2db851a952f01bc08f80908a1304fc0ae40898a12022253aca7500f90186025806080bb011c02e4a958aa613ba0b3c16701112a4e03881d501210b5603982d4952301543424a71811229c405f4a8f804201f2286c50d0111140e2818088951b29a40b24023807a05ec01180568a5f00f401282bf00b1059e29781668a8716742a14531808e04542984a8b814a2a260238123066a03222acc5450ab129d653a80888a0b141404444fd89e613f2543c5350b612a1611881ed04a12a0e0fd81c280ff01b40dc807e950316b42a44a7f83ae05c253ec4c114f7138c2d585bf0b7914d62d185348987128417783610712130a276c4ed0ae516b62d785ac8a17142c044456d8b7e15b253cc13304bd29be2108a2894d7011c0908a6a8b4f14ac279c5a709e516e602385308a8300fc0448a710181017e014805e89f716e427d41f18a8207c203fc03100fd14be537852e94ef04cc1304a758a0616dc27c44eb8ab20224275850c8a0f141c04445558b4e1552015c02b00bd0176014805c94e701cc04845138b4e144a538c51314df169c283450f8b6e143a28ec5b90a39154e2db855294db149c0954531814a031a274c4e90a6129ae10380c694d314c404484e90a15150604485410b6e140a533c04903c604fc0b84a658092078c09f8172805b00b402f4a6386d6134a530c147093d130e1858573098613b627685b294bf12cc11084d294bb050c00f4a5b828200c40ae457b8942130a2b7c5af0add147e2bd85c90a3d145e27685168ad715ac52cc5c90af5295e21b84ce94ab07d40484a538032006c1e94a51829207840ce4a4f83ba0672526c36f099d292e004801b051d275e49881a713ad29260a0822e948f08ac11780710282077c0ce4a4584ea0b42153c04b055212d415345158b3a1452521c04b0552101e1ff8407093d290625183df147f138c2c685af0b81050e0a1849e947b012c1534a3b81520c121a5c0a501750b4603982d0868b0d2c24d834494730ecc2734a378756139a51ac347068a12d45184a3380e609bc1684a31809609b4154405f808a017a517c2fd05fe28ac0fe4a2d89c609342de85bf0a8d28ae0ad8155003d28a625084c107b6289e2d5858b8b7e162a512c4e30a7a168c2e14a2389b20e2c164837694431284254835b0985287e05780e4943b127424d8419082607940b84a1b894212ac26142f985ee0be400f4a1982c2063225fc4a1097d) (ReplayFast.packedGroup 6 0x4f420f83fb0562227445c832b02fa07441b8849707de18540258049096a10620e8c36d0bbd04f604d801300020ec42738045027a11fc479413d81360ec4273846702790016032809b00260004011832b0b520b94161834f008a00ec43e887f000a139c2e583690c16074423a89048b970114479839f06e2125c0fd83ef027916a602284cd06da0dbc4798603050217f22adc047008a2274158850311450b0e00080130136012c0248045118e231415885031195000604d804b0092000416182bf0ab6271c0028a748ab7026c2ad80578762139a007c0cf151a015a002c00f000a0c641ce80ba8ab70b0c15f80010136012c023847f12b60ed44c080cf009617340bf848113b90b0e02580130002026c02489bf008e25441da8979019e0b0c0c185cc8587004c000804b008e254404d83b512f2033c4f1834f14060b0c266855b0bae15062d884c480030004285c09b0a070ec453a400185720acc01182e50026026c02480470076255c4e1811106560ed41d8897f019e172c0008aaf13b5058e09b816289d313b426244978096011c24e84990699004e0098005051e0c6c04d42b5856a236c15e89e2856b0adc15788d88137026c0078005073a0ad2194c4a90af50ad61cd80ba8137011c15a809b05720adc1948a7512bd0ca6011809b06560e7c194409b856a012c2738b7708fe080a000c09b02fe072c2818a7109de000402b42b580460e7c0258047008a0ad447b88a106560ca64ae860c856b29d4274804b008a125c14dc2b5057623aa101c20313fe0b045014203857a0afc508420185660ae415b8a088047008c100829b05660adc19482030756281a194c2010536008c15b82b90566139c5bb8a7514110a6e01182010536012c1d5850b0652284415f84e913fd142e10082c1057a008c14d83ab00960ca450184e996ee139a194c20100460ca414dc04b141e0af41608a011426080c53a4201804608040258045053613a415a82bb0a1623aa274c29b09d2142e5bb8a3683e3069c0f844e98652125e025804508df23ec15788f286530eac53a429b8756011402588f714ea139c4808b77056223ba135c005168a020a134c17908dd0806025804511fe23e415788f10402080e0098005063a0a3a100c045009623e447f82b514ea240a011c04b008a004c0028023075a0ec447c8a7512060ac410188f0827b17b42fd82830c0904ee1c48b3e8047008c15982bf00960eb41d88a751425008e1d68013000a008c10183b512f9008e100804b0092011c0078005013204ec50089ef138a256418d8105017607ec0738023133d04ee04c8201069e0124023803b05720ec4134836906de0c6c2e985cb0bae282c4aa88811106279c4e0829d053612a419484bf0b5204ec09e81cb09062762134c26914ea282a134c013000a0a3a011ca8d0045080600980050402080e18d828e8403011c1d683b512aa033c4be416991c20ac446c413d820a0224285852d09d204140b481ff017a0894124812c827704f409d849683a30ff40e885070aaa0a94001826b04d215041018201097e125c2d446158c2a18625bec3bd08aa0f6a5bdc3c107d91856213842d0c29151624e84990691106e2a288ca882f106c24c841696f32524067897096ef004c002846705212dd60098b7096e7099c1654b7188c20b4a23dc1d10396238c23d88ce96a311745a84b6f83ee09825b6c46b09cd2dae176830896d305e40bd88d292d324fc45d80cf12d1167e17983488b0b237c068889a8a8b05e446a4539836207e2299c15903f9112e224844b082511be0e5859e887b098c157829e84ab29840b841ef84aa08a20c9c27d093d05961be8a448183043c060413980d610f409c819302ca11bc299419383de064c29c846f8a8a11ba0f7c1ef0b0a11ba56dcadb098915fe2cc857e96cf032410e451f8a3e03ba5b2c2f316c712e424f4b61850a2d7e1de83d885bf08d416f4afd89ca040401780828acf0fb41f5803915f90b7e22f80770b82159c16f4b5d89720d0a5adc45d0462053c0f681ae96b327a447182b313e52d5e46189b1056626ca5aac9a7136a10f44de4b5382c226ea5a8c14f07bd2d3e1b68b30969b15cc1844b4b88ce139a5a4c461168f11c42424a8380da01c45414b3580da01c42358b34968b11a42734b4180da01bc5a045858b0a142a567cacf0b492d0e1de83da96830e740998100967f0bbc1854b3b80e601bc1cb8b3a967b0bb41aa830a96770bd41c24b398042015a59bc5c10b1e0f6259ac15903852cce276830a966312c42694ae195c21692597caf906112cb60ee814502e51cce399872705061c620a4c149093d2cae24f8149045d2ca609f8172964f01ac1718502964b045c0484b2380362c4c17c80ba9643289c260433f85fa0cfc13c849e92bb011c4ae4ae385f62b8a58fc3bd07b917fe01c8aa28be72c64048806f045d17b62f985ed050a17fa2f9c287050217ca53dc4a1143608c453d495d80960d124a1c95b12ba0fe44a14b1d86ea0b2a58dc1a30b412c6603881df01212c5e0f1817094e300fc5384b158072007a589c3cb162312dc24f4523872608d403b82df0a4603c2587c23b04512c36554826096170eec1ed4b098736139a583c39b063d2c16259843909a10e0e17d83829607077c1234b0185ea0c7a57fc46109cd0a5e13a82a8851b0a34006829695fb)) (q (ReplayFast.packedGroup 6 0x7f410d8437165115c63c6882d175e288c2be85870ba60a0c4054203906e21743ca884f050e0bb44df83090ae2163c5d8820297130e742738a47171208aa5e1c55d035d2f061ce84e6977f2efc1c4838b10552efe426838f1069270614288009083215c3f7884104622702478c8f10b312cf6429886509861a1a510cb3d14412ef652a8260977712d424f81d1879607425dccabf003d2ede071822a976b00e4148801d02b92cf62d5856d16792e7e22a814f173d25761de845512b915062a083da9767114c2734b4388aa2d0a5d8c14f0e8d2ebe0a7873892bb10bc4ae4bad848e079c0f1841696bb2d345ae4bab85fa0f2c52c4ba9850e23ac1014b9b85fa2c4a5aecb0f0476087c09c8b9b09722d725d3c55109f115062c78540974b05345ce4ba3850e0c425d0c14f144f289c2624b9f885e2d0a0d4c19103512d0e25f8a27944e2d0a5cec22503f915d62578574874302242c183a097372a9410b4b4d80322d325a8c43100aa0b145a84b8b84462e2c07c80f5155e09825ccc4b3044215d2595c0350a11256605b884e887f0ef421f459996562a6a2c8c4d7147e2d7a2aec53f0b25121e11081fc861f0c3c2438b5e85b70b2416d42c58b22157416243df829e0f7a2b5c2c9050e00ec2b5857101b616644ac822e972f16dc1484b958f021e0a450c4a311410f7e143803b090e0f7a4ecc28713b12e2e1118b8a92b7135c22c895a971f08c4516c1ed09c628b429f8237171e06a25c9c1ed14312e4617e8a2a971f064411448ff91fe138a5c6c2fd093d2e2e52381fc971307f41108b80970f0a044cf4b8582722e0e102822897032c0c08b8afc960708bc581822a96ff135c43c4acf891e2b3a5bbc141165d234623388d096eb119c1f94b67801600741474ae987822c4239ac4d715d113a6274842708521c62274c80708661cd2186c4e9061928d62988a3496c307b4126456b871215aa3e4c4ab094e1f225aec8390476037c064821496a71284567422d80de01c41164b4d81c22a6a59fc4d909ae21a2597c1d50339111e1148447093d2c8613782d2963f11643c34b0b9616115c22c878496171e7c22f884095f328f420c4af5824a08aa577c4b3045208ac09c80df01c22d9a574c4d910d52b964e2887295c713644cf4acd84fa0faa55fc4b7079a127a552c1390451231646280a7045d2a6e117822b03be0672546ca27097d2a06217873094e300dc1484a6f88ce0f0421a83ea94db129c41f4a59896a127a528c2430451008e04e8022949f10bc38a4a0f81b62b92504c84f071620b2503c45708aa209a500c42f13ff11545908b5e93b327645af49e7850a17b44eccb4d0b2120c61c4838f1061271614382850ffd270614388f8937f0e241c78836933f0bbc47c497d850e2bd24aec14f1451256e11885c2918b08bc46280e492b3064424448eb91d616422e0c38f0b8125561dd84a714dd254625b821a91ff153c54248fd85f62d7247cc4a5165d23d611e85f28aeb10dc26845198aea146406c419384f6064a479c4d1086e204a3c0c4550f0120e611d822a8f0720e422e845b0f0520e63cb845f10711e0622c84570f0123c6175830a85bb01dc2e1856905b900c6018808091d715cc18848e389521f8a468c3c1086a0fb2466caf90621231e13a82d2918b091411448a189ae0ef422a8749947e0f6a2fac433084e1d222ddc4b50839000600085f48aff036c080449585fa007a244c4551599121e2b98590888312542438489088215fc1bb44958b76182452c84949107046c05580e49103159443fc5ab098921f625784128c33007c30ac2ff093d15ae1778acb0ad60c22306caf50b55182e54084c08c13135c57746058b5612fa301c4a309ae11541de8aee801f026400742df87260b7a2fec0951549012e172804a8bf710a45a9452381322a6a23dc45f0a45080e22a847a811b119404642018402080a2f6c45516c1177e08f80128baf045406445d388aa2c7a2d7c1250b5d0e661cc8ae28b9b02ac55f458d812616322e5c46315d10dee08f837a8b5300bc5364447888e294224ac49506ed156e2d684c08a1710940a7845d161513ae0eb8176895b04fc0ba44978786118c1f6447b850e2c7a201c4ad095221da1cfc4b9096e0aaa161c22f0362291a152c287050a1c5a014c029069509ae0a0815c84d31a3402a875883a30f3400f416984da28f209ec403055104e60a28a4e826f04d40fc8111873a2d1204dc121048d02360cb81be8097019c0218323021a13ac21e404988b60f62022c45b145100ee1c482ef0611008e09b826880270df4072401182220cac05f400589720872000c0010026026c0258045000a00441da88ae8023011400883b51159004602283b50562140c458400585860004009809b0046012c0228109000a236c46c82e502d2098c1d88011007609ac445403b808a00ec032809508f61432008c0450096236c023889b06560b942ac82a507fa11e447140058586000404d8023009601141d88005002229d447d40118212139c046804b008a00ec008848108c211a423a8b7511a2067447e88f50396233417483f90271001604d801300020ec401182c300960124273813d06d200142ad841f07f60cac3048475082d001604d80010762008c1358109008e011428588a3112a0254002413d85860004009809b00460e7c023804503f6) (ReplayFast.packedGroup 6 0x7ec268441b80be060620d88b3130e060420d88b3130e22d2459c41b030e06240be88c0830306044594bc988be06b25e3c45b0ee11a8e11882330d45159e2b3828c90530e441c98828978b0bcc52c45c38a7a06aa076c4a10252170c29280ec97670b243014bb188ce2c225d7c39509cd261e0c1818b0312261a57bc4b315ed2ea6074812a951f135c22b83930ac92a3621684a9151a2b8a0d9c1b303b208bc08e809080e701c40398a8e9747065c5cfc081038515760fe803517010f7622e81af0aba0f725c8c5530aed2a5654a8266971b04cc1db4b8b832e2c3a2c8c4550b212e2625b821c9703065c0cd815c89d72c042758484960b08845824b61814e177a5afc217043604843e08b6501912bd60a681fc8b93002c2e449ad88d605645bd499388d60fb24c6c615003d22f608f8af4913f0bec478441b913e106c45e489f913e05fc0bd8992913f26340c289ac807f00f401f8043113d2d761ca839d01c92d461cd8369129b00dc18f4919879224624a2c471158924fe14180488b0b161406a80cf1299234e0fd82609133226406a80cf128922664698898912f225c06a893e91a7034446948979176034444b4b4d802e0a4203cc02100f12d1e05080be967f028406e4b3386e603924e9c32706c90776010805882e305140ee8170815702ac4e9444f88c6113a591c0a501952c060f2817689db0d841c88b52865313b41944af78442134228cc51906212bbe10f81fc910312841c982331101011e023822b0156007a4f8c3fd07f227c221ec2e50879099e1708267053d2ade15e82d9156d148e084852295cb02ac2ef444f8786113a49fc0cf127d0c2e1e48ad68147028c1854a3f947e012256bc46515ad293e2588a4e9233118448c443f88aa10fa571c45516bd0e0e1ca838282a711ac0a94ad3872e2c022ebc0a50bad2b3e00e8b22956b0e2c2d24aab806e292c05d4a4f86da133a3edc20111de1f6c4804a238186086a504c3c505120faa147c3f307da0f141474a0187122b8a331c36106ba198a4e5c4b70831054e1e3815307d9263e25c8b8c9257268c480817b1391248e115811716050e0e1d28382923311c422741a580de01c411741a18342272c49581a51321068648c81a1034e248a48cc9190346263a4ecc08b03f1105620b8415153d275e21984270ea9275617d8b6293a7046c06449c5841208aa4e0c467086a2d1a4cdc1ed031d256e04781f892af119c5e04947850220da4a1c3ed07e60f1447bc037051d23d60fb81c491e309ec16848e38436085c09080c890d72d8c30a8b9090d308c45b0484991be274c0bf89b6908f078c0b947bd800202d43de4833894222022d1c5a304291f8e000801e8fb70ac447b47cf903e10a439247c1843602b6056849e8f7b02c400f433b86760cc424f47a1928e0cac4ee479f91c227540bf89ba8c2b12e430a478f806e2ae23c1c0a9093d19f633e89a90306233a3a2c4a9094e218233ec1810316230a33ac19715ee0f0c232819708a20b44137815907e1196e11e8aaa8c931a141af88108c3b192430e835f06a2196a324c7db0f9a0d6432c461d8caa0d543e746098c120d741b086448c131dcc1b186488ba7174c1ae83610cd5174e40583630cf515ce2b985d306ba0d8c33a45d38ae6202c1b086628ae70d4c1ab880a8ad71a341af8824882b12d420a43df8ad615cc1ef456f8ade15cc33583510cfd15ce1af8355101915be405884906b219ea2b5c8470cf20d6440443df8cd20d4433e430d95a608a2175c349156a0d0a101c0b705d615ac101839d16ba2ecc18688590ade1e844218757085e0f7a2b7c8330f821d14143838f085e183450d456b85d6080c5ae830d0ade15cc3ca856b07120bbc43445738ae615ac3dc84ab173e1cc22b9c7c309562e7c3a3456f8f1a2d743de84ab173e1ce2186c2eb073a04cc0718a9b0202002c04142eb840615bc42c839d09ce1e0c3d087f104620bac4df886b15ca2b8a175c0e3148e08ac54d822f03fa2e04104814905d62b943ab842f061915be10185d3073a139c30485730f3e1154118856f0c3a0e2457182851005187611888370adf115426b84a3071e15ba2b9c0e30732291c11581fd170208242b987870f1e1c2c14384a914011826304861d0fd1182622a83990fc61f64176838f149e27622e9c2030fc2174c427878d141208c41de845509ae128c4ad8581105a0b243048191045e036c567837690d31d6c5998a1a908312dc20a482f89ae21623cfc7950ad61e1a30ec56b0fb115ce2518573071e20bc39884a9173d15ce47885730b66256c471857a8ba70e64424878d0e7212a44ae458f850e2702101c203172a174c1cc89430b1e1e7c30e886905de23d41cc8b3f177e210247ac133073a139c5578afd14f2037c47a458f8406174c4a183990b1d15be2d2856f1745250e10185d310b50e661d283988ba70e741b684b114ea133a1ffc9d713350cfe1a4833f07fe0aa22c7c86d0ad62112101c5d30406250c2c7887892870e3c422458f8f46163c42245d38406216a2c7cba90afb053c3ac42039716080a2b8c0bd053a250a101c2031712037c5a680c9051a15f442c89c510c61a2c3e58823017a25244a984cd0eae10c44ab42039712038c1018571109215ac41745719712036c17885710ad619cc3c38803050a2d44398457d89662bbc121822109a2))) (q (q (ReplayFast.packedGroup 6 0x23f61d288fc835f117c0d74a5981661f8a4e5c16d139521ce26b8872931f029410d47c18f82238a24ac49514b11fe605380ba8feb240449588c114fe277a365c7f9131e1b2a3cccb530f321fd23bcc6cd046a1de235bc0b515d6038435b42eb85e60e6c1754bf386d22ea2175c36905d510560b8841495cf04cc5a08ae71719107620e8ac497e3220c10e4813914e291a28fc42910250dde28f837697770bcc5dd47f9871a0e4c3fc496f862a02cc4b74a2795ea289a4c7c38b0d8925be0e8849e8b2722644b74545895227d229bc07707b5142e0a7850b03da164c29b898e800300042a2401f8002007a450c001114129760008a5c962b000458a493f800224fa573c00115cd2de60008b78915300044544495800212520e8c00103a12eee0008bba963b000458e49678002259a539c00114e511260008448836700040d94adf80022b7a30cc0010c3121ae000886a8cb7000432d45f3800217ca5dec00117792a4e0008a92959f00045674add80022b7256cc00115b12a760008a9c955300045544a9780022a5a52ac00114a928ae0008a2a945f000451740918002024217cc00105f128760008a1c95af0e740888aff04050946119812904a11d8e0558218849f08cc12746b7881e2b5a351c6a30d6e08d43b1441d953e10725e3c45d178d2fbe22d84550ffd2d4e1c8838f0d8925f647c848f16a518164be860490ff0d8443f4bed88ba11543bd471f895627d2210c42f08421c7a43fc97d10fd03c603b80f097ab11845844b9389b220441ca84d715fe208a40bc4291725163e404858f102d2e0624f840f8002103a589c2870f99044e08980f50269095e1028170822f095c08b484182da2102056c0ad01912b865578180956b0d840244a3f85de2b8250fc39313e928661ca8afe91931194273435389b22ad2194c35306520e4446448cb88b60eec51f48c986a62daa437c185119120760cd822e8e9b0bd450f44318e9a232c43784311039232e2158425102d1d36391874d08461d4a275c4eb02c2232a4c7c42514310fbe267849907dd26362318b809227019403589128b4304142d045458a8a22823dfc4a90f7d22864c7898c860708cc450401f893e0c0c180801e84f709ec5894b4d872a0bec25883a517aa0d1a53ec3171475290622d8a4093eb128453e49f1864a07c23ccc393071e1b1a283c9f513e226ea0e4c0690392141a1edc23108ba07b40a783da80930e3c14388eb00911e163c2883b08be1e623c2c45d08b61e122c8c4a30b21001e0038b4c97d7129c21484c097d30f045924be78d9a10a434841bd82e62cb40eb81bc97cb064448c4be3855215125eac3b7022a2dca289c5130a550e86033837505c60e82289c51303e12ce60498b3897530bcc5834b73826a0eda03ec09500f92d4622a88428f7f12ac3df4b1989522172559c103163125f622d897c8b4f00942d3420387aa080a52dc2e116e506d60da8a5a83bb024c0ee443d864610f247ac46911e903ee07d8080914b03d4452446388c62aca4a2c46112892d1e1798b50959f005c567444189b21102331c3530cc50f7e2b983de8beb10b42fa4a5d806a297258cc095175107c60858b4680f3068c03c4097812e07c249fc11d16310de608f80a701f20de2306c60d09890dae1b58bd4858b24fc14182c497c30dec1a4414b82da052a586c0a501912b9e5868ae692fb0e3c4be4ae1894a2b825c6c39d17190bae1758b0694430e445104a2585ea00d42e340c78b46031a0d7c23500ee0e4c51281ae900b128c2528804946b2c8454c42eb946a0eda0f1c349014a0baa0bbc17703c608a2530c2190436078c5304bdf88ce0fb25eec96d1282033c4614bdb82e208a411781e3023a091a5ecc22303f92f5e1b784d497ab0bcc18f80370522006c139826d06860d240918b65018d286e2318a1a97a70cd40554bb9819e034444948cd820a04aa399c4a511990a9615287330e552e4600580190175003e082800e8e671ccc15282810e392c7605a80b103a12a8e01b8aa2854b0a94399496b85ca0c8c14f8b9106c9169e15e85230b4e01622d2c2e316390f662d2849107b10c3e143830e892b02a424a496796262ee24b2c45b08ae21ca454cadf02b22c92453c0a701c92296053811301c90206017808082f71c94217881882f322940bc88a902f625aa0bcc18502f2229a452c967114a05fc4b24afd88d22bf25e1c019001205721edcbc307b52f4623281970385112e230894512322914225430b88e20c2a024c28700912f3e2488a28849f04a4127854f0726138a56dc12915b52f36247848b15c1035e26280d70a2e16ca5e5c42f029e11740f683db0a82164c2a78537150a03540c74b79878221ac4684ae187222b8245bc08f02e516162c288b685bb08d422f82dc964b11ac1f8445188ca065c2284b1583ce2c921bcc37901c914e60ea853894c329840b94297852e0aa413c847f0899286e1e183f0932f1034208849e80b3026406a8058859b09941664473957628f2224c5b7162904de09180c8822f045c09b41e183c21124239498783fa25d601a80ba9273117422d87869183062c0c289a2866f0cdc197849e916f25d445580d3127122d650d87c683072de446c400380060a7a0bec17d132e26ec0bd88e082fb22d40c1817d116d22d64c4818911851e7e117811d045119f633e879e9167) (ReplayFast.packedGroup 6 0x8c4101879681831fc4051c0f10ca603cc07880a3058e12f411285f502a613142da854f0852030407581ed01ae094435a40eb8ede13142da854f0b56148425086a10eba04a41288adb151e0ef42a0823701d50b1e05180f101e60b1c38941a983fa08a40a681a8858f0b1c22c84570eb50b1e4ab84d702a602dc3b0823101ae20cc3dd838f0f6d03ce07887ac81af11645d040a3897a089429980a28183289c38740a382a612f411280f10222192c33b84c50b66145c2d5856d0a42067c26b875f058e20cc22a84570d6a1eec0948adb1442035c06c80f301460304563858c8cef137c1198a270d69192e0788153097a089423485330f560ef458487a9156a1e9a0bdc0bd0e0103c625e822501e205ec29985f588ce2c240fe8a4702b61fe20bdc95701e312f411286ef0bea19dc3318153095612fc2da854f0b56148426b81fd148e00d43c080db04d608a411b80f10e3e192c434869681e3198c35e876902f603c43ea46778bea054c25584bd0dde12fc2d5856d044a11a43bd8b09094207f45a28157072a02ec053822b046e19dc09d86e90d021b761198ada8cef135c33b86dd140e093c413477b88d212ac25f85ab0ada2c243ee813b0fca1de61ca8b448beb1bbc26b8779022202dc0a984ab097a12fc2d5856d173a2f04523845301c617d453d878902761e423bcc7eb0ddf054c25e84ab097e16ac2c58ba516f9181630286ee8d4b08cc11886a48edf08cc11886a081d708ac075875a8cb302cc05c86588dc3024c37046b78782275a218c1a50d6d0d3624c834c88431084218476b86da2d3203cc09300f1136e24584da8ecf0f34420427184e229f23b2c06712250f6625183d881db08cc076436b89620daa187c45b061d06ce03681b28dc3009c55b44db89b62f3a36bc465174508b61ab8a8c808f08b40234659966a22a232ac65906c20d7432a46598cb20d8c3e646c38c5208d432146bb8ece08d435d46b98eca08d435c449389261b0c11a876e8d7f1b5c3b582350d7d1b5e11882330d5118160a986d70c0a1b823afc46916111d4637882330fd51d0e5068a150566241239eca0b14260acc481473b93f623a415989f88d4f02e45cb409780ca025a075c1a701b603aa325c64b15b61a9a396c31f05ee2962395c65b14f113b62508ba909d91c8641e83930de11a662e686988e2f007413b8a1c8dbf0f1452c46978d2e0e4c395424784521e7c12346d5844a14ca2fac831104e0e2c42544e989d217d2369c85306c21a1a359c85506c21a222fac5f50db9198e5fd86630d791ac640981fc8d5b006c00680ba8d33231c1a24693824a04841a2457b8af61b941c786da8af70e441c9882c89d30e441c786d2892708cc11886ac885310a43ae84550ebd10a622c845d0f890ca619481fc884f023c0ce82dc86532f0c4ba42dd847e08a2163c2c70f6a0e4c35942c787220e3c358428f89261a4a0bdc7d507261af20a9c17b0f620b74214828f02f6054c38a877b08ce1f3c19482c685bb0a3c390817b0ef61cf45f3871702a61de41c984ab0af6119c3338361058f2c24274428f82f6054c3d882c682a7069420f8469084205640a9899316ea0f1401b8a59051d0b1e163839b16961dea163c42702f60b1c41486d50dbd0b1e213843302f6128427487050d321cb43df87510ffe0a0426b845f05ba280447c82c70e860bb454c873a8fff1c1411a869885d70e94175472182f61c84214881a8f7f0aec21384330ea2135c5ff457b894215ec58f85aa8f63255c21041bf97c606fa3bdc17b08411dc632d825e8e7b1f3c38684290f611c5638a877108ae1dea38ac45908be1ffa34fc6d10726200a348c20310310c265f6877708b220520bdc30902f6107c2338a0911a206945744663846a1da2194cb930dfa1c34348863909563012184c17b083e26b418487390866202a184c17b180e198c0bd8c0b12ae0c2435184330e290c263e7817b180e29bc13f8957061210cc19443098f7e15ec2d5856d0612124e1c8869e86131cf424983088e7b25f45b5870108b21cf2194c80d06521b42605c17b083e26b40bd88d114de255c0aa8a9b1816292c072830d811e08fc1864c0b82f630262338bae980f234453784b500720f040d281550b6e1862018c469037e07040888030980b08d42764c0386c60d7433b4c01814a04da47ec78301751c9e54c88c711f91a4e39383930d252bb61e28aec9457069451547178e2e10a43fe4b1f89ae2c7a414c799084e20a258fc565151e2c7a5ffc4a10866109c382869905be1cb25fec3c30c291c5634f82330e292f8e01881c095d302cc51547cf95d21f3a1f9c02b005a0fca588ca2b078a21aa576c3c714b1275e1e28be28f9f275c3e74ae982f6119c0d2841f096e29bc46883c100722ff4588817b08ce107c5768ae897fb05ec46883c1034a21aa588ca0915f205b45884bfb846208cc35346d5871e1b524c1c2c913052fe600e800d02b917d61c988268a3f175c10a44218bea10842fa851f0e392fde10f8aef1656085a5faca3d0fb52fbe17a849e96230be45884243848609140484acf801a2b3a31ec35706c618f2552cb451549296605c8a58968f2d1c5f788148ec71d8c115417b82f610cc216874e979b02d44c34ba984662f321a6c49d081a0d325a3cbef08ae1fea242c4e509090a465a3836905222ea25a9c3631019)) (q (ReplayFast.packedGroup 6 0xe74238412581e20694099839d14f20edc092823d0121075618d8aaa81e303c42fa81d5053603c410f8015155e13940fd83ed16f6078a0eac0f103aa0a3418e8aae83ab0a6c0788253043e00540ea8bf303ee12042738b910d5a0e5415482a7089618d20eac229045607542e68a9706890da61d38a548537120c078c1fb01e108063ed820105361162175c46714710b7619b841884bf1cdc1af863e81e303c416e801504be0da45558b7485bb140c12fc015043e03c4468846703c60fc45d88aaa81e303c41da82eb04bd03c616e8b91043e005430882eb04be03c451c42f78c120bda078c46101e2109a17bc78b06be1932175c23d047e17ca16ec39b15fe00545f9821f05d61724308842683c7127424c83c50552078a12cc01b0525089e23383f0802b017c00a4223920e2ee448b417b816e0a3200ac015016e00544ab828d02f6005411382230bea29da113c015016e0dc20bdc01515ce07ec00a82dd0b1a02dc1ef825915fe255c10f8b4509ce1a443ed80b5164604cc1568aaf010611cc57e8a7902f6104411381530c5e068438442dd94ea09661ce801580be005416e825907362bfc23781a50446087c0b483f71612296423a85b70976196c29042dd84b207ec2378259034a088c00a83c7083a0d3c1cd8b0715fe126c24e82f709ce2d142c582dd02722b84392458b869e11d451e841308421162290caa5082d11c60d28520883b11c40d2841d0a430ed4557877088e3096400a841d15fe06941e3846f04460c7c5a2849b093a0bdc5fa82dd02722be4210892b0e4910562388945082a2462213ca9b084e229a16ec22f05ba1d3220ec39b00290f1e1e3841c87ef0fdc2e443c788ce0f1c1f8446f802a10a623f8b08883b119c36f83f082f724dc4ef89a31202257c0d388c102f50ffe41c823b07f302ac10a43a588c211c420e4259802a2f5412c430d84d6246212cc1fd04b2069400a830d074a2ed2186c01504b20fe4569830d0d610fe62fa846e87ef0c745a543a582aa0a261448a58856b18f421442598ebe0052120c9b701a625020f7c2b5074902ee05d83f907f627ca05dc9b307ee26f200ac05f03de2bfc05d801515de2f6424b837107be0904242847116020ab40c086270fb61c92120c0bb002a2f640f7849715de2e4453f83df06e217b412084210fea1c9205dc1ef04b202ea1c8c3c30c5a286a05dc1ef01762e440fe848304460dc41ef8aef0c6218bc57f83df06e216a447a870b1556286c15283fe817702ec0f7825988c228e205dc1fb16de2e4401a815d017610e421a83e1014e1e0c41c84ba83df017c3028b910a422f641b883df072207f40f782590c2204e40c084bf0b161c920bdc6fb02f618da1c8c6050a422f641b883df17222bbc31881fd0c222a6c31a8647014e097c0c080bb044e00bc0d086fd0e12054c1c846478c0a119c4a14643930a2404067895e8bdb0a342c545218a4217b231ac1f504a60674114463194fe2c5c12f462f8c5e2da445d817f132118be4d5886f131518b601b88fc8c4f00dc35682928bdb2e44241825f08fe189c54d80a70bd918a601b829287231c0c383868f07221bfa313c6050c2323d42d48b448c0b00ac00ac1fb0c0a00542338328802b28e400a4605802a17ee2348a388a4311fc51c424188fa148420b401583f600d4469834b16de097405d8329002a006c241824114ce17d426a858507be2aac53782ab0fb617ea120c25d04822ef22fdc6390cce19a42fd86508beb120402b45ed823a2d7427345db93a2273c15988ce8b1b088c26a458b8fb614863568a3c897f2a6c01b87f8836306c45bb446f876a0982096c09902591166100846e885318fc1ac873e874b0e944f2439187220a1447585ec869707f401a834a87b30a0416f43a591be0acc4f64399817225ba1c4cadf16c90b1e51a8bf2849b2cec2ed838d0c21070e26085ab0b5a162c1ec41a980e201b40e140f187062a641d2869881d70a0c58940d7890602040e240a381ae1a2c05183631046035e06b865301460d8c3d980d789ae054c25580d701e206a4075824d06a6193c22c89f50cf60e4431a40eb835203c406b84d702a60934075867b0c9e08c422c871f07120e64342424d8cba06a6051836106c603c440540eb81d603c606b84ab09ae028c1a781530942093405b842906a613042d585ad01e20bcc0d4871f070e0b1c51a831e8353116422b864681e312ac0a984c10b560d4c25080f1151e06a2214c0b7049a035c25584d702a6190c31486c308b2287c32b4353846608c431342c7858e2a3c1c6866e858f18c41a9862c849b035c25584d70146054c1b1824d17e61c5405b86a3146a1b2c4fa424d8146035c1ad8363049a054c25584c10b5612843ba8231016e1b2454787f6849b028c1b187d281af12f436a824d01ae1a1a126c75f01460d841b1880a835319b41ab865e81e318bc1ab862a81d715cc05140d782a612ac22a83bd14520534060c4bd1739028e05187cb01461a2c0518153095612fc2da854f01ae03ac35f80c101e208dc25e82250bea12f411281fd045203ce01a826a81e3054c36e824d0d3607b435440eb8182035c25580a3097a08940a981fd02b2055c3af80bb014e08ac11b86dd0c09035e4ab8153097a089405184ab097e16ac2da854f0182044406b853b172a080c3a5879703da21a411b81a881af) (ReplayFast.packedGroup 6 0x6540a543c5965a211c11443b7893a0f1425c83b70fc50f5e25c8a2287a312cc26843cf8cf2015440443518166130a0e0c4b703810c361a8830d02a207f2163c7410eaa0b1c3ab4351871a0d421d0c8e314ca2ca410c808f01910e360fe80b501621424471435197220c361868847061f263c471430d8432085c45b8b0c84230cc410842ed89460e3c28f42c788460bb41a889e6850b2114143885a8383254405288e280e301c403681c08507119413d8ac4849f09ec4a2424d94ca086a116c23b042d078e21083c9082904ee22e8520824b065c123403b87aa00ea022c7ed04661bca01dc0451502049400a80450146119458487790f7220dc41684ab098216ac2b68803050a00ea092c015008a03ac0a680a31272255441f8035061903b61c38afe808b0114216842f0e49011600a81250ef2028c075814d027603b4022413b81460c2c3e440ed877203b2092c0150146118458480150af6124c1eb40ed832e2bac20c879f00360392075c0c101d620f40768015018203ac3a840ed818203ac39080eb018203b443980150276028a076c0c101d61c842fa87cf018203ac09280ed10be12a44fa81b389b22864432413b8f9e04942a280ed01d6030442f412588a603b407580c104b6217c254877916122cf2076c0ed0276005409280a2827703ac06084e902760054076887302a61d44116413b81da03044b240ed81da03ac00a80c1036617d41278b65049a078c09d424d96ca0f3c12683d0849f03ac06084e90bea0054213813a845b1b4c419413b8f9e198c09d86f10e9e1e6c0f682510d0d078e05c80b3081d06ce22f80eb0182109c3cd40ed802a03043f580eb81da005407587d904661b6a075c0ed0bea1f3c00a81b301d608cc24986e7071a12a44ff82830da103ae07680eb036600540f1875f0d7e1a8c11686ba83c703b400a8427092506ce2fa81b3024b12e40608124838708cc36841b381da06cc11985f50f9e00540e184270dee078c372423d817202cc17984b9034a2e020f1c287061e123c4ff41c383c621fc11e41b38bea12e4060812501d717d407684e109be1f3c00a80eb0caa18343f040ed836617d407687cf002a0e6c3ec86db0e6219cc2fd81c3168a1e1a0e1cbcb150a1234305413b8942151c2a4813b0ac906ce076801503662d4436d87d9105a210c33984d709d906ce07685f50f9e06cc21387310af60e820d9c0c1084e096a046cbd115aa06cc04640ed8bea03b400a848b03860e4c1c586ed058e0a0c34f41c388b61f3c0e1827f05062fcc24b824f0e6a23144fa819109522c645d98862892f1bdc37384d70a89122e5ea80ec88a301dc5ad424f95a60d3c5c988810fa503b622885f50f9e00542bd845b0942070c14386e50fc220bc33d824f141e03b2228c5f50f9e0054213857b07af116c1fc81c307ae0a1c37287e10e7214dc3c642c78f9e0b1c37b89ff09521b9a1d0c4510f0d070e25081c3091a122c59b438d884e1bda0a5c3cd02950dde1c68376821b04341d0411783b2045a187c38f061d11460a783f888330b44228422d850608b21fcc4db083227d21dbc0c314c10e262eb8137076d0d6e14e8932844f01cc50d8bfd044d0d5e1c4835b06ae19aa1c4cb530cfd0c460b6821c851712e41fc422785160e22019c6d700662f42103c4b50c3104ee245855a8183255c1138015018212f409d834f097e23440fe860515560f7c59284b90d6e1de410383908277089c2358baf092e234411381fd002a13142d5856d097e15ec3048b250932109c060860509421cd41c8813b046e1f8442c882d0dca19ec22b824e82770c4409d8947102118261138aab097f11ac59a80b90cb20a240ca8b9e87232fc4115422792ae17d4113839114363024237439183fa2e441c884be8c0b2cb45c144ed86c213b21c8c03707221fe44e24227834a02cc05c8adf044e02e40d280b315be2f7c1f18b088bf71f6409486728beb0054060403b86ba00ea24bc41f092e054a2f6c82b00ee1e2a2c6c5b70b190f465b283d114b117161c981f4881f11942078071173d164e34e872f00ee1c222c7c7d70fde0b243f3458d82862af20f9c2c910ad06fe23481f303be06fa2c5c58b0dd60e2c36c458b87260e3441a4521829e07d2256c4ad03f9147e14388ca8a07017c49544c381722eea238c23f0b1d1106164844088df2e442084459855a0802213c6d7005e2f421fcc3f90455096e49c825a883b02cc05c87e30b6e1cb220cc48d03e9008e1fe802284b720f422f879a846b08d412d876c88232a6c0ce88a684b708d412d43f787362c1c4a685bc833b023c0ce879e87db208440082c9101d0f1e2e68b03074f04841154379917a0de458143538636189a111c22312d2069c2c9429b8e760a6c47282b913ed0a6e15f82b111cd07de45581f712e1098608285c484bb130c42a425b84661aaa129cbc70ff6117c3bb423f847e21441408285107508fe1418285105508f635286b8846b08d411886c083ef0acc4b941f589461d220f1c3530d8504ce28f825a81bf037c09940cf91c225dc067894e826708fc115413195760d22078c3310435005600a80f1026629da092c6a717e50056078813104c20bac2fd80f1024a00545da8bf3065104c60d281e3026229520f1c0f104ba07d42f980f1047e0972092c1fd01e303c40928133873a2aba092c0f1024a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b840ee89b509ea14b4559896d075e14c42eb84b9113e0e0c522834280f702844a0827f01ce012c08d80f512da01ec4d982af00fe0b644da8a7300ba230c2d381dd137213bc27a8a3706fa154c29682d502560664221808714a20a2c19080cc80ff009c025807f01bb0174461407b81ea25b4037802701ce012c09b807b09f213fc2a8852d0256021c0848107137226bc0b2893f153a26d45aa82cc8143009c073804b022e0c841938325136626e405080f512da233429484fb00f60b640b289b481432584050810b004e039c025813500f613e427f851b0a5a03744668373023225b209ac2d9153e26d208bc34f15ce009c07381350aae13fc08b807b136604de16c89b5118e2864522413581ce012c28a852d03e223344b080f512d9045e13182af004e012c21e82a1053e099c4dc83f5010e0b9c4da83af137a25b42fe819f03b626a40d181e1134d01fe0ee809309f9016e461804b00b6077433e817d00fe246a089c32102250136279852f009904561908a3c82270c8c19389b91802250207dc1371371032615b80c7952a0772026ca751375012e026896d00be230c07d8241022a26dc0528531022625842eb84b90192246c0108093075e26e41c180c701ce04d40fe85a3022e06944d48b11162a17fc4de89b1039a0a8c02589b5148a26ca09ac3b3075e0bcc1a18b4b07ed044e116811281f701341da896c81e7067c0d181a7134e03cc4c440cb955e26a2064c04d01f625b2063c01502690136026806d80be230a026c127009a03545ee89b7014a01b419c80cb03820ab2036c04d024e2f7406383a7018e013409380d5136e087c1db89b902122f740528099007a06c406484b906420cc419d8403123601b40178adf00da26cc0fe8143036a171c0dc8449134e26a44d88b5707fa0722201c0a501920cec19884b912c226e404c802101d225840fe81a502862974224827d13620a8c4da40c7809a049c5ee80a50236173406383ff80de090a1fec555154d0cbe0748373114e258213ac275147a0cbc2ce401381ce03a44b080a700250fe62ef8960847700dc3f1421f95162f720d8c5b917b9066e0ac89428267066c11d8b0f07f212e410f8aef165a06c409943f9961e08ec10f8b2d042d079e0928ad503ce10c21f3c3e7051906860d087a283cb10140f28b2887df213441a8281101d0a8e13282d90b4a2e9c03d428b954e0a8c4f483fd1361066e587819b034a0fe41e2821f07de1572116c23b051608b21fcc3c9096e2e2c0d2823b043e2fdc24f8a2f0ec50fbe1e1821f15de21ac1ff40338cea00cc50d43d382b203021ccc80d080610ec210881f1032208c392882507761154514895d029a1dfc1ab84690732140c5848370873318140fe435584420232195c4af173210dc04684d08623126c18842e58982129c40f42c78f9e2092155c2d316422b32065c33901950a3e0d2896684ab005405142478f9e0fe2111c0d101a622c2079c95701e505d611182b1057e22ba008c4a50b81000e287855306560b94001801082e32eb42238416811b0054112808d02ea05c426684af048e09545e0847308ea21f212ac49d163a022c12a4247848e069458e4247893e1c5c57c4175834a0054112808d095e05c4266839902e9088e4bc82b9115905d63568b91095e28f41d683b100ae287406b846907022bfc2084171802a089452b808d834a07ec04640d783260b4450c82d2811b035c05b805f07de023406b8015044a0dbc15681710b9205d413f839b168a02145918b0915fe29d4557847503022a6c06d81130846091c1ac82230df615c438242478c6e18ec23d862482e30e6c53a820081af0fbc06b8015044a0a3402f808d1782091c266834f09022b5c3a781710835091e5e0847f08b1035e00a8225011a0fbc5c8817500be035c26683b100ae120457f8181051e1d3c163873881af02341f7862701ae02145c881750d5a0aac02f8b230402120c53a83b3048e15bc32082230e15035e35682ab00be2d141d8846901ae08020bbc483038902360bb81110e4a0d540bb808d1722017c5a283ef076220642b7881f084a1fd2046c35502ee005411283ef09922e4435687791476127c04683d286ab1d7c0bbc17707de05ec0bb83ef002a08941a98627063a17240ba841d09921c940168ae082ef00541128177099613341a783ef06aa2b5c40c4355949a1c945c88175002a017c0c0895b1606229c50c8b2f03b1091e2b7862e82ef091c05b83ef164605dc38c86390e1a1c6c15280bd06aa254a0bbc41902e305c40bb4419848e09641ce805f15c1096623f8bc0848f1c9400a822500be091c12c8b9102ea06044ad8aaf072a229c5814259899e126c58342478efe2c8c1f78429172205d402f80850e4a094c3cc8805083e00543518b9304b2120c4028b93048e199433086670a3e197a12cc127156207e431788ff0c39091e0bc841904450026004825883b308a40ec824687df119c5e083ef03aa0054112843908ce07ec57d44238d2a1ca423d870087df07ec00a822507de13345ba43ef802a08940fd843907dd106606a80d1112e22640d38884882b24bc44582b31259010e01e804311b5103e17482e713dd0ede4d982e513710e8601a8155076e21aa1adc7d10742200215ac7230ea61cfc2c982b506b50e86367877d03da06ba186c4b3061a02cc1d081fc8297) (ReplayFast.packedGroup 6 0x1cca04dcb0b046a026c33486790502280204dcb0b046a026c3ef88090f161cdc0f6812900aa094443d85be81372c2c11a8a3e812720d451f882a810f1cd41558085010e026c04f80930ce220041af882a813f1a0c426835f101d026e31986cf06be1b8a049c09304be0bdc03b809b0cf212941ec409b80aa0d7c0f98890812719a43be88210fa204a403b82c91229021e58582350b161cd403f80870cd2203c41088010fa204a44c1408796161cd40438093147e20d2049c4a50e6a0a044cf82df0f25021e33c85ed0e6e0154449407f8b161b3c37586d9170e1b8a03dcaf7011901e657f807f00f6270403c83c3073a0e54043844f0b9623c4049843900f6270403c8073048612ec06b409388ce28cc1f88b2d087208ac441849f097607ec10a408788f201fe2338aff07860fac1ce807d87362aaa03dc48300f6119c1e183eb1612159a03dc47d0b9501e62338bc10786139c1cd801500f22aac1f8407982aa01cc1e1815b092a21ac23384e700f201ec03f822b045e077c03e407f82b6119c273839b17821fe203ec09b07620d1423c829680f3055403983c302b61254435846707d601e4518822b1606015c349407b80e60f0c435801508ce0de4273407988ce139c1ca8bc111060f0c1cd83eb149628c4072811f00ae0d12036c0bb0a0d018643b873f053a1c8a02ec0ab17a62b0202dc1fd148e029c4c3405992b62a4a026c53903b1012e2568002805308cc2c84027873a03aa012c025004e24140c289a4804f062c0c388be804b278446b81891329004e1cd828c8007000c4d9805d00420094009839b17e60c7c24d84728027004c4a0805d136200844db80270052230c15e8078804b000c4d980131282029402e89b1004226dc013804b09ea15e40128a3d054e0c845f9833d0052230c15e8367009a26ec0d287cf02a6297401d846302fa1c72026c0131282000c4d98a3d067a290a012c00313660174010802704ee2c1c3564013800626cc02e89b1004e012c009801b0152029c4b0804d00be230c0128a4300b613bc287811503e10136054801b000626cc02e89b1004226dc15d804c802701744d88021136e004c15e806c802701644b0807b00da25b402e89b1004226dc013804b002613d42968ab300c101ee03d83af137101ee02c8961004226dc02589f10a2a13d40368079804e012c0ee80618102246a02cc05d0042009c02c88a515a6261a02cc059137200844db8325000626cc02e89b1004e012c4b680611186004c27a857906ca0c1c4c3405980ba0084013837b160e261a009c02500b1000e02e89b1004226dc013804b055e004c183839b063e02a403c8941064e274c2bb85530a1e000c13381f113720fe44da407980260e6c02e8021063e02a45f983071362098c4db82af009625ac07d4013804226dc02e89b1055e009c02580811236004c4da82d900f2250401488c30dc2077406484ef06420c8c2a885d71372296c4b68123065d01e600989b5004e020448d805d136200844db82af00960c9c063806c8027009c040891b053200844db804b002625041938079076e0ebc4b6807b16c2258203dc5131565004e01089b700ba26c41578027009600a446181dd09de154c21e89b9075e048c572896d002601fa03cc0270102246c01089b700ba26c4157804b064e2a9c2ab85590af213dc1b381dd01d600ac461405d80f60e5403c89b300fa017203cc07b063a00dc1368079052a28ac0fe407d80da009c03d8ac9123600844db804b01920c8c1d589b880f700844db8027009601ec4d98ac9123601f44da802d1186044c064407d80f626cc01089b7005a230c15b802d118609bc0138ac9123601ec4d9804b03ba13d4296857900fa0c1c47b407d804226dc013804b13a60d944a08321064602942eb89b90bbe2584559896c80f700dc5a585bc80f3009c03c8ac9123501e613680a51282029c4b0810b0152027c01089b70096045405f851509ea017c46181dd0582013652189ba8043013401089b1063609b447b402180be230c03c891b0042024c032803d00960ed41d883ad12da26e4084807b136a0b8c13282d9010e2584050812d019615842b184f30a0201f428640cb936a009c1658373114e04744d7824b01950286049802105b2042401e804b0a5614a429384f309f62c9c03ec52f167201f40f589bb090626a2043c0e9054501ee026805f118601ec15f8275137501ee03d802700f2246c025862b0c8a01dc32f407b88d2015a03cc0270101013602689b1004e0752026c05f118626cc02582b30cd5009e013891b005e04440414027810e258403d896d009a230c01389b1006e0e7403c89b706362d2c146407980de024c073804b014226cc15b81dd09e213d427d852d0256148c08389b9135e24fc55489a700f226a2050c9570b79021e03d8075073a15fa03dc04d1186009c4d880e701ea258403d89410bae0c841c18093007a012c1d78a33137226d40868375038e175456c407b8096042c1d783b5137226dc4f885110a3a2cfc1b9837500bb28cc4da404d804e00b44d84027804e024c036402780f626dc026894100be009c073804b11860ed44b68105119a17f429584f30a5e26ec24180f31351013603d89b7073a039c02580a5151226e402e88c3076a25b4084812b009a14aa03dc0e70142250403d80dd00ff25841a7804b057a)) (q (ReplayFast.packedGroup 6 0x2e242258b8480e311a40388091018a2e240b6840d092a055c01780d681a30054064848101a22a0c4ec40d1802a034402cc1f900b22942068c48101b20324154805f147a088402e80dd16c6185419b833d06221f8c0ab8be9155e28e4013823f0d1a034c068826911dd03761548a3d081a2e240628adc81b3069412140d788d20712066c49507820572064c0c9055228f40d2811502da10343f18bc5179903261cf82a9147a069408a8951067a29740fe408786de035c58340519022032400a87e90e8e21b42198087098a16cc28b868500aa0144376812901b1014606480cd10ca01444ac40cd8e8e03244368433010e13142d885350d0a0154060801507a605343f4899b0f29032606487471522219c066886507761d1c2158087058a20da066c7470d0a0154433842b08ce10e41f980cd03fe13aa066c43915ee1f0a043c6850c920d8c1ac884f10da21740438bf307aa03a2028c9bf10da20dc22d828700a22042064c437013b024c2ba408780b62192035c1b704d501a65a08b8d06d21caa033c85106be2062032c4a51541018e118810c80930f3c39b401180ca019c00880490b5601a406e84a70c360f2425480630c1e21ac060406580d6004402485ab019201a406e848d0f9e019430b83db0bc101ae2f28011009216ac03480dd09521f3c262860f00ba0392034c5e1009216ac00885e70956130421985f6809301245ea806680931804008806b010e012429d814d00d21792043c087002101a6064806500d208c45e4406b8abe027430340678c3e00440a980e115a2165c2c38ae304fe032412480a30b5a13141ab834f0b361604033806b17e61c9c06640e58c0e0d842ec40e180b6185a066c6131596181a064c0150bd50276035806508b62bca043c3d30c2d01260608616808f12dc3c1827b0fc5004600a85eb0022011c2f240118bc20044119806700ca01a40f68049010e06ac26e80ef0a4a1534542404980920042043c53d0a962a12008c0110bb9011e0238011002a019c03580650c2617742f58233013a181c1778086813b188400885dd002a17ac11980470c26019c03580650736046430782f1010f0ddc024c1290bb1011e00885dd002a17ac119806b00d20e545b688c90c02185c30f83930c0500463108111002a004405b8bc1051a0f8c1f48045949e0d540fe4011816e2f04229839d00be011407b80110bc20124557804680932bfc024808700aa17440f685ce810f0194043847f11290126035806500d2231c4908891027205fc48e404780d6019403489251252222448f82b3088a231c493401180ca01a45c985e90bc61c942f885ef046207b42e18010808b017c5e0806700ca01a4022890b0eca243c44384450272231c02c890912222434159817f0e49011605a80828083044c108824c8043186c0d2804510ee088424384b3006a2c1457b80cb008e107c52f80e500be298c532834f004203cc10d83d706620cec19c834b14ba171c5c083b904fa2d140cf80ff01fa03e4161804903ee10542ed8479013a2d642078041020604244b140418bb6072c02081ff0a0a059c27d817f01e22b0c46e404991e6201c02487fc808b0334064811d0b6a153c02287550f3a1a244348237176e219c07080b704b9038606480450f3a033408e85b50a9e1d5443482370456038434481a5091a1d145e588711622030208ec7cf098a02dc35940c98f9e069408e811f098221c43a280c103f6032208fc5b50a9e011406687550de61e740f682510d11047602280cd0f9e12843aa86f30f3a07b40a784db035e20fa022c83f0f9e0474075814d023e04cc26d812308b6011450f86f2824703ac0a6848d14da0114379845b0b89047e1e98870823b1f3c1e988710d1220fc43f80b710a9033609987ec80a310b4066404f80a2013c392411996da0daa04cc099013a235202ec11b00ba046411e84b905e616345f9411b834a0d4202ec469017201745f981a909720bcc18d834904da0aa4179811712cd017608c84b901ca02dc0d481fd018612e4179820b14d60e441158229072e2b4c02e81490326296208ccb6508d605640d48aec822f006c02d80b30c510356321822301a9045617f899707ad044e19d8af0821b0eec212813a81ab228c06a893c821717345f08344820f0bec168410580b62d1a07ac0a701ea261a068c0d501a22272069c97b115a034c49d40fb851a1904152818281e7032c196833514c103c62ed800302fe2362074c4b101cb16dc53840dd8f9e130206bc49b05e60d5426940cd86ba1832065c221061901e60ba807881930e841e0886a81530e2c05440c7879a272a05fc0a5071102ee17e81308153115c16d40938442293c0464047842e086409f8093008d02860f38ad5037e049204fc4b30442297c243838d016a026e28480f10b8d024e1e2820f04262e6c3b14087911a0ac44474079930225fc15988b080b7119c5d7895700b601e4060815902aa104202dc05b087221140438bb100b610e45df895710b61be414080150fe61a342b5826902521462043c05b0872209203dc92f13d6010c4b989ef139a27444f182e302122c6a02dc05b149e01ec04384d480ff1bd437582c90db1016e03f80c100f2255c1e98bb103f6016a043c46700ad01fe4ab805f05d601e42338b090b161cd400a819b046a2c2c043834f00fe024c04d884d07de) (ReplayFast.packedGroup 6 0xf244a2889f16c5008e00d81a5000a12dc1e48919049e2514011849f028a095c11580af06fe1f8c05c8304800b006c1108005000d008e1e483a48043056c0aa83e100e6228200fc4b900360884003843b12ae286c11383c30c59006e0fe80350046001c0a6800102be008420f8725002a007c21d8159104a0b942d88535031a006c3bf401f8002001c011813f0bf2009425b8401093e007c17c8a3b096e008c0008007027e17e4200849f05f200ac21a85088057001c01181e5029a0094010841f000214cc1418819101a20942b984a91686208a012c0010bf2008c01281fd027e02c405a8021000e228458884010875009625c80230042001c012853300ba07f421d8157080223f2012c023034a00940fe8035027e03345324025834a008c57880c303fa00d458885088047008c01284b9034a0f5c0108007130e2d7c1a880b915be10ea011c0250972069410d83d70046008400381fd016a2c4421d85c7163a0cf423c85ba804b001c01081c10009008e01080070a6607f401a843b02a212dc4a88217014a069409087e303a22eac0564021969e12cc187802103fa05442ba83c480432c140d284b303fa2f0c5fc803514ba142424e84b31732134c02087c0803707b43e9400d802a1f4a004c0011049001e003814d00022e4c00a8af70012006c0ac88190ef200343af86cb00421f44367880108e208cc52040218002200c000866b0012001c00d8159103200343af801500421de4365814d10fe116c3e68233048d0086363887f0d8900760008015020a007412381c30fa500763e886cf0606208200dcaf70002209400d8001002a00243518007029a016c40c825301da091a00dc05b15ee00043358725002a206441280118efe208c1de8010802f000440c84a306120054351814d0e4a2e4c00b824706b5005e5fc80010f321b2c5128291096e0e62008cbcb0fa500260008725000e2bdc4ab800900562f040888bf904a620640a68015104a255400889d908ee00843b387bc802307ec33e400d80022bdc163400992ae001c0888b2a800f001c08880070012121c00080151726016c3af8819084203ac3e888770d9e2004404823305d900260038111000e1de44d684b700be121c0008725159e1d7c31480eb08960b5c1f6847111da28140c48998800f0004392805f000e060400a8058800f005400381d703f1001e0fe8b8516921812000c0090002001c110800d00be07ec1d68057076a0ec42408017011e016c53a847508d201e439e801d02121d0c174801b00220a940128bf3016e23ec0758060802300444ed899d1406008c4e14025807a0a9415980b7010a27744d089c7126a072c04b401b813207fc00d401d813207fc0c080250037082c102803f0536004408482e903a602242a1858304720e8c12587a0802f12dc00683b1000e015c1d681fb0442002453a8475018e105c209820b07960d341b880b714b203ac31140138afa21d2006c05f000e000411080090402003400988ef03f622e423f8bc100b6120c58480eb01021a3412f806701ae053c17b4013801a00040048201000e08840fd847f1782120c58480eb01021a3402480d700aa0d7c2c98930801b00040048201000e08840fd805b14ea11fc584802708e1001e0008009000e07bc00683b503ed00360fe803500020024003800d082a16a40dd8082801b016c0008007001207bc0fe80570902176c0068075024e0e74080806f075a02c405b80e7012a00d4021806b002602ac1b884b307a2027c06588e3033e054458e804703ca03ec5ac81cd081e01ec00b88d91136168446e401780220acc02a82611291004e0fe80350002002400381ef022212e404d400d83fa0004004800703de0ec402b803500b611d453a8b45065214240368bf303820082003c02b03f9001602d843a8003016c0bd800100b60d4c313831d017e001c2e484b90025000600682210002001421d895700fa29d2009c5b714b22a8a002c013000a02dc25b88d11545001600288d10c4d001601b80b3062e0a3a000c001096e001405b80b5157100160d280370002004c468862701660c5c4b3400180020c6c000800d04420dc425c878e80030034004800104121e3c00b859f0009005e0d2803701662b7c1398a70800b2fbc138849e80030024009800d044207fc000821d000a126400b8011005a00fc00d83df034a2aac3de826f17be10844e4892b13fa2844480895f1346285c0e7864100a6043c0b182e114d1006e05b81a5159200b4144842101d61a3406a8a39155a11a40c082b4802f00745ef8a7080030034106800102e6051c5b38317093d0006596800d041a00dc00480130442022c0eb816b000216dc3de8a59159218a41ef81bd01820682009c1fb001b036410a81fd0072003402d8508801b14cc234801309cd00260068071003609b400b80090c2a05a2004c3c30166002200dc26d003601c400b80a7153501c600581a504da0aa451e8abf05e62de4149401b803608bc1ff8228803709b40ca8117002f069411d400d80e209e413b800d0036005c00e88a112ce0ab2047c05b084101c600a8a3d055203640688091018a01c4045808f02de2e2419e834101862afc20587e3090a02d45b940c586720cdc2068b888123101c204833d171101c603881a5012101c60648a3d055203640688071073e03145c4840d13aa))) (q (q (ReplayFast.packedGroup 5 0x460088469175e014402d80410ebe2f045a28015006206440cb801f005e00a420f848508da10fc2cd856901520092014c01f00722b8c2c48595091200fc014803a802300441228015009a2e72008c469178206fc2f94007800e0042020c00710e9004e0038012807f001c03f403d800e0a1201dc0070b1d00e6003858a806f001c11a402f800e11c2016c00716fd00ae0038758804f001c3f94025800e2112011c00710b5008600386f8803f001c43c401d800e1e8a00dc2f500a1005e1c08050802308c43c28a2c8013005407a8922800f000402d8007002a002405b8010801300243e34011897a00540028c03116a16c429a822501461f1c3f58687001200443a78055002e04443cd401783da2bd40c74011883e078a006c001011900260ff803b0fd600340ff803b01d60534008879b00121d3a008c1ff0142028a006c1ff0146003418580eb029a07fc01d86f1107a0e4c3a880a3001a12843cd825b002214fc0d984e2802301dc5f281ac801b07fc01d8870800b004400285750019004600a8001000a0d54258836d002e004400e8a4f00360f1c24e82fd020e113409e8345021616bc115401d803a12740028355149e004400a84b1002e1dac58481fb11fa00bc0bb846e803b00141aa801b802a000400284b106da293c24f83c7067e0d1a006c81f001a005e0088bc0801b1b4400b82330019005e368801d10460efc00d80111726016c40c84a308aa15942a38725084a07d40a680150fa6017c33582510252005c0f48a3902f1007600a80010142016c392801b103200345c980630efd006e1c384e70023004400d88028023004440f801d0e4a000402d8819002a2e4c01080630f490076234877e80371c9400d846909ca001402d838f0726007400f81610042000c3b9836b06a90086392805b1032142c006401f8022201c05b86cc803b00043d780b70d5d006e00a801780022f6a008c00500b620642348461002a295c1a7820300022f6c2578a57086e11a423084e500020cac5d582d305ba12741e68599033a229c1c0833302e10016000882504aa016c41284610002001440c4009902e2a1c5f54007800209542308001000b2f0401d4001800a007c004835700360884000800700b62064101801701d5001e000800907a6206400d8221000e11a400f841f168a2f041c38027029a0072004c01b04420022002c01b044200044128001000e001421a881900420ef422a8bab034a007c20f8725002a046c00885d30a82008c0a680b50296081c05881d08047206422a83bd083e15040a680ea8023004433540218002208c00fc01b0442001c01180250876008400f40258046) (ReplayFast.packedGroup 4 0x3405d800b146e0d12005c007086e0aa2001c1fd00b6000c1f3839b168a2ed2001c011002a00045ed800300be002c2c286411092004c0bf88d900a2236c003843716620ab2009c8cf00a6273a008c1fd002a0004026400b800e00040438008800f016c005839b002a00440038001173a139c57f8bb517f22f0c00c801b063e2dc41d6801b002d002e00a8011001600dc015801d0042016c0128077004e07b4011801f0082004c01e845107ba14fc2488064803f007c012845f0039007e012845b08ae010400f81590065004600880391689004601d80db0052007c008802d008208a40c8802f004a1154018402f822200841198026805b05640174019948e00640ce8b328033006452481410f3e2cca005cbc108ce001e023804108ba128c088801300560094003802d04060d3c005804907162e3c0134007802a009401f838b09b200ac02380130082128c0888007004d00fe1ce8043007e20740d287bc8017010c1ce822b045e2a6c0ef800b0106040409785f280932e3403480df0751011e088801c807f00fc023804880770044115400f92e6003c4a540178076005a002c2b90009014e15e800480a30abc0024049870a0142023c2cf00a1010e0718050807f0c04028403b872e014201cc39500a100c61c58440805f00045ce402995aa)) (q (ReplayFast.packedGroup 3 0x2f5c02b8b9103aa1fe41178b03036e26340ce40098022001a002c0070006293c003800d0c82017c0008015078e02dc073800b00060d5400480cf013a012c002889b11b60fec43080bd0e210016002804f001d00460018a4e801b017c0038001002212c41aa800d000600545ed804d0cf900460068007000622ca006c00700060112005c0070006024c0038003001612c4268400b800e11cc25782ac8007001c21b8259000e000c26681fd006a131c00a80010016003424f85c701422d145298319130d003624e831511f9002e00384cd03fa00d426383e507c2139c24f831311f9000e00a8001078e11fc00380030992) (ReplayFast.packedGroup 0 0x7000a000c00a800100120d540fe803509aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16305 : (runProg 6 (evenMask 217) (s16305,get4 s16305 0) p16305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h63 h64 h74 h76 h84 h90 h93 h94 h104 h112 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s16305 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5661 u100 100) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1355,Z7800,Z1355,Z1355⟩,Z2643,(R (R (R Z4551 u63 63) u102 102) u127 127)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6617,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,Z1723,(R u120 (R u104 Z2920 104) 120),(R Z4877 u76 76)⟩,⟨⟨(R Z702 u94 94),Z6879,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u121 Z2126 121),Z3380,(R Z5064 u84 84)⟩,⟨⟨Z977,Z7472,Z977,Z977⟩,(R Z2342 u125 125),Z3739,(R Z5262 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5703 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z1424 90),Z2668,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u1 Z398 1),Z6760,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1789,(R u62 (R u57 Z2966 57) 62),Z4922⟩,⟨⟨(R u71 Z748 71),Z6976,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2189,Z3452,(R (R Z5134 u84 84) u100 100)⟩,⟨⟨Z1077,Z7550,Z1077,Z1077⟩,(R Z2423 u48 48),Z3825,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5748 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1585,Z2744,(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩,⟨⟨Z519,Z6807,Z519,Z519⟩,Z1838,(R (R Z3093 u28 28) u64 64),Z4989⟩,⟨⟨(R u65 Z843 65),(R Z7217 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2233,Z3545,(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1126 u94 94),Z7609,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2535 121),Z3876,Z5484⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z5810 u63 63) u127 127),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,(R (R Z1658 u94 94) u128 128),(R u126 (R u120 Z2800 120) 126),(R (R Z4839 u76 76) u100 100)⟩,⟨⟨(R u93 Z631 93),(R Z6846 u28 28),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u7 Z1990 7),(R u62 Z3193 62),Z5017⟩,⟨⟨Z926,(R Z7322 u28 28),Z926,Z926⟩,Z2258,Z3665,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u71 Z1171 71),Z7732,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2590,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z5616 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5670 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1374,Z7813,Z1374,Z1374⟩,Z2649,Z4602⟩,⟨⟨(R u7 Z317 7),Z6720,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1746,(R u57 Z2936 57),(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z714 7),Z6919,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2157,Z3386,(R Z5071 u84 84)⟩,⟨⟨Z986,(R Z7491 u28 28),Z986,Z986⟩,(R u62 Z2354 62),Z3775,Z5271⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5712 u102 102),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2675,(R Z4738 u76 76)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z6782,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R (R Z1814 u100 100) u103 103),(R u57 Z3021 57),Z4933⟩,⟨⟨Z770,Z6986,Z770,Z770⟩,Z2204,Z3470,(R (R Z5139 u84 84) u102 102)⟩,⟨⟨Z1098,(R Z7578 u28 28),Z1098,Z1098⟩,(R (R Z2453 u103 103) u127 127),Z3858,Z5433⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5760 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1606,Z2761,(R Z4774 u76 76)⟩,⟨⟨(R Z541 u76 76),Z6814,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1879,Z3106,(R Z4993 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z7249 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2239,Z3616,(R Z5178 u84 84)⟩,⟨⟨(R u7 Z1132 7),Z7628,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2544 121),Z3881,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u1 Z1674 1),(R u126 (R u120 Z2813 120) 126),(R (R Z4847 u76 76) u100 100)⟩,⟨⟨Z654,Z6854,Z654,Z654⟩,(R u7 Z1997 7),Z3326,Z5030⟩,⟨⟨Z943,Z7407,Z943,Z943⟩,(R u112 Z2269 112),Z3677,Z5241⟩,⟨⟨Z1182,(R Z7747 u28 28),Z1182,Z1182⟩,Z2605,(R Z4423 u100 100),(R (R Z5631 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1386,Z7828,Z1386,Z1386⟩,Z2659,Z4628⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z6725,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,(R (R Z1761 u100 100) u102 102),(R u57 Z2942 57),(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R u7 Z723 7),Z6925,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2162 u10 10),Z3424,(R Z5097 u84 84)⟩,⟨⟨Z1023,Z7518,Z1023,Z1023⟩,(R u62 Z2367 62),Z3782,Z5286⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5726 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u62 Z1515 62),Z2682,(R Z4743 u76 76)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z6791,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1821,(R u121 Z3047 121),(R Z4955 u102 102)⟩,⟨⟨(R u112 Z794 112),Z7012,(R u112 Z794 112),(R u112 Z794 112)⟩,Z2219,Z3505,(R (R (R (R Z5147 u63 63) u84 84) u102 102) u127 127)⟩,⟨⟨Z1103,(R Z7589 u28 28),Z1103,Z1103⟩,(R u112 (R u104 Z2491 104) 112),Z3862,(R Z5449 u100 100)⟩⟩,⟨⟨⟨Z156,Z5777,Z156,Z156⟩,(R (R Z1632 u28 28) u64 64),(R Z2770 u125 125),(R (R Z4801 u76 76) u100 100)⟩,⟨⟨Z553,Z6832,Z553,Z553⟩,(R (R Z1919 u102 102) u103 103),(R (R Z3119 u122 122) u128 128),(R (R (R Z5001 u63 63) u100 100) u127 127)⟩,⟨⟨(R u90 Z895 90),Z7265,(R u90 Z895 90),(R u90 Z895 90)⟩,Z2244,Z3620,(R Z5183 u84 84)⟩,⟨⟨(R u7 Z1148 7),(R Z7690 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2551 121),(R Z3999 u76 76),(R Z5596 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5856 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1694 65),(R u120 Z2852 120),(R (R Z4857 u76 76) u102 102)⟩,⟨⟨(R Z677 u10 10),Z6860,(R Z677 u10 10),(R Z677 u10 10)⟩,(R u57 Z2095 57),Z3352,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R Z964 u84 84),(R Z7445 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R Z2292 u76 76) u100 100),Z3712,(R (R Z5247 u100 100) u102 102)⟩,⟨⟨(R Z1205 u56 56),(R Z7752 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2611 u122 122),(R Z4475 u100 100),(R (R Z5649 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1390 u89 89),Z2663,Z4702⟩,⟨⟨(R u7 Z339 7),Z6753,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1765,(R u121 Z2955 121),(R Z4916 u84 84)⟩,⟨⟨(R u71 Z740 71),Z6955,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u74 Z2175 74),Z3439,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨(R u93 Z1064 93),Z7540,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u126 Z2384 126),Z3806,Z5301⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5739 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1578 u63 63),(R u120 Z2703 120),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z6798,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1828,(R u121 Z3060 121),Z4981⟩,⟨⟨(R u1 Z823 1),(R Z7192 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2224,Z3525,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z1114,(R Z7594 u28 28),Z1114,Z1114⟩,Z2507,Z3868,(R (R (R Z5463 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z5785 u63 63) u127 127),Z163,Z163⟩,Z1649,(R u62 Z2781 62),(R Z4828 u76 76)⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z6840 u28 28),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,Z1931,(R u62 (R u57 Z3130 57) 62),(R Z5010 u102 102)⟩,⟨⟨(R u90 Z908 90),Z7275,(R u90 Z908 90),(R u90 Z908 90)⟩,Z2251,Z3651,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1163 71),Z7709,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2581,(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R (R Z5607 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5871 u63 63) u127 127),Z268,Z268⟩,(R u65 Z1701 65),(R u120 (R u104 Z2910 104) 120),(R Z4866 u76 76)⟩,⟨⟨(R u74 Z685 74),Z6866,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u121 Z2119 121),Z3372,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z971,Z7461,Z971,Z971⟩,Z2325,Z3729,(R Z5253 u100 100)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),Z7774,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,Z2620,(R (R (R Z4512 u63 63) u100 100) u127 127),(R (R Z5655 u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5662 u63 63) u100 100) u102 102) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1361,Z7801,Z1361,Z1361⟩,Z2645,Z4554⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z6619,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,Z1724,(R u120 (R u104 Z2923 104) 120),(R Z4881 u76 76)⟩,⟨⟨(R u7 Z707 7),Z6881,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2128 121),Z3382,(R Z5067 u84 84)⟩,⟨⟨Z980,Z7475,Z980,Z980⟩,(R Z2344 u125 125),Z3754,(R Z5264 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 Z1433 90),Z2669,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u1 Z402 1),Z6762,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1790,(R u62 (R u57 Z2970 57) 62),(R Z4925 u100 100)⟩,⟨⟨(R u71 Z749 71),Z6978,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2194,Z3455,(R (R Z5136 u84 84) u100 100)⟩,⟨⟨Z1079,Z7562,Z1079,Z1079⟩,(R (R Z2426 u48 48) u63 63),Z3830,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5749 u63 63) u102 102) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u93 Z1590 93),Z2748,(R Z4771 u76 76)⟩,⟨⟨Z535,(R Z6808 u28 28),Z535,Z535⟩,(R Z1839 u40 40),(R (R Z3094 u28 28) u64 64),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),Z7220,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2236,Z3610,(R Z5167 u84 84)⟩,⟨⟨(R Z1127 u94 94),Z7610,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 Z2538 121),Z3877,(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R Z5813 u63 63) u127 127),Z194,Z194⟩,(R u1 Z1663 1),(R u126 Z2803 126),(R (R Z4840 u76 76) u100 100)⟩,⟨⟨(R u93 Z635 93),(R Z6847 u28 28),(R u93 Z635 93),(R u93 Z635 93)⟩,(R u7 Z1992 7),(R (R u62 Z3194 62) u64 64),Z5019⟩,⟨⟨Z938,(R Z7359 u28 28),Z938,Z938⟩,Z2262,Z3670,(R Z5235 u100 100)⟩,⟨⟨(R u71 Z1172 71),(R Z7741 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2598,(R Z4207 u100 100),(R (R Z5624 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1375,Z7815,Z1375,Z1375⟩,Z2651,Z4614⟩,⟨⟨(R u71 Z325 71),(R Z6721 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1758,(R u57 Z2938 57),(R (R (R Z4900 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z716 7),Z6920,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2159 u10 10),Z3388,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z989,Z7497,Z989,Z989⟩,(R u62 Z2356 62),Z3776,Z5275⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5715 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2676,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u65 Z424 65),(R Z6783 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1815 u100 100),(R u57 Z3022 57),Z4935⟩,⟨⟨(R Z780 u48 48),Z6988,(R Z780 u48 48),(R Z780 u48 48)⟩,Z2207,Z3471,(R (R Z5142 u84 84) u102 102)⟩,⟨⟨Z1100,Z7584,Z1100,Z1100⟩,(R u112 (R u104 Z2482 104) 112),Z3859,Z5437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1614,Z2764,(R Z4778 u76 76)⟩,⟨⟨(R Z543 u76 76),Z6816,(R Z543 u76 76),(R Z543 u76 76)⟩,Z1893,Z3107,(R Z4994 u100 100)⟩,⟨⟨(R Z859 u89 89),(R Z7250 u28 28),(R Z859 u89 89),(R Z859 u89 89)⟩,Z2240,Z3617,(R Z5179 u84 84)⟩,⟨⟨(R u7 Z1135 7),Z7639,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2547 121),(R Z3895 u76 76),(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5834 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u1 Z1675 1),(R u126 Z2816 126),(R (R (R (R Z4848 u63 63) u76 76) u100 100) u127 127)⟩,⟨⟨(R Z673 u10 10),Z6856,(R Z673 u10 10),(R Z673 u10 10)⟩,Z2083,Z3328,Z5034⟩,⟨⟨Z954,Z7412,Z954,Z954⟩,Z2271,Z3707,Z5243⟩,⟨⟨Z1183,(R Z7748 u28 28),Z1183,Z1183⟩,(R Z2607 u122 122),(R (R Z4467 u63 63) u127 127),(R (R Z5642 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5693 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1387,Z7830,Z1387,Z1387⟩,Z2660,(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u7 Z335 7),Z6727,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1762 u100 100),(R u57 Z2943 57),(R Z4911 u84 84)⟩,⟨⟨(R u71 Z733 71),Z6926,(R u71 Z733 71),(R u71 Z733 71)⟩,Z2163,Z3425,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨Z1046,Z7520,Z1046,Z1046⟩,(R u62 Z2368 62),Z3783,Z5290⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5728 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u62 Z1516 62),Z2686,(R Z4749 u76 76)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z6793,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1822,(R u121 Z3048 121),Z4956⟩,⟨⟨(R u112 Z800 112),Z7018,(R u112 Z800 112),(R u112 Z800 112)⟩,Z2220,Z3506,(R Z5151 u84 84)⟩,⟨⟨Z1105,(R Z7590 u28 28),Z1105,Z1105⟩,(R u112 (R u104 Z2495 104) 112),Z3863,(R (R (R Z5453 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z159,(R (R Z5778 u63 63) u127 127),Z159,Z159⟩,Z1637,Z2772,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨Z555,Z6835,Z555,Z555⟩,(R (R Z1920 u102 102) u103 103),(R (R Z3120 u122 122) u128 128),(R Z5006 u102 102)⟩,⟨⟨Z897,Z7268,Z897,Z897⟩,Z2245,Z3642,(R Z5185 u84 84)⟩,⟨⟨(R u7 Z1149 7),(R Z7693 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2556,(R Z4014 u76 76),(R (R (R Z5597 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5859 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1695 65),(R (R Z2877 u103 103) u127 127),(R (R (R (R Z4858 u63 63) u76 76) u102 102) u127 127)⟩,⟨⟨(R Z678 u10 10),Z6861,(R Z678 u10 10),(R Z678 u10 10)⟩,(R u121 Z2112 121),Z3353,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R Z966 u84 84),(R Z7446 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2295,Z3713,(R Z5248 u100 100)⟩,⟨⟨(R u120 Z1212 120),(R Z7753 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2612 u122 122),(R Z4490 u100 100),(R (R Z5652 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5698 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1391 u89 89),Z2664,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u7 Z340 7),(R Z6754 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1770,(R u121 Z2956 121),(R Z4917 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z6961 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u74 Z2177 74),Z3441,(R (R Z5129 u84 84) u100 100)⟩,⟨⟨(R u93 Z1067 93),Z7542,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u126 (R u112 Z2386 112) 126),Z3808,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5741 u102 102),Z88,Z88⟩,(R u93 Z1580 93),(R (R Z2716 u84 84) u100 100),(R (R (R Z4757 u76 76) u84 84) u102 102)⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z6802,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,Z1832,(R Z3069 u127 127),Z4982⟩,⟨⟨(R u1 Z825 1),Z7194,(R u1 Z825 1),(R u1 Z825 1)⟩,Z2225,Z3528,(R Z5160 u84 84)⟩,⟨⟨Z1121,(R Z7595 u28 28),Z1121,Z1121⟩,(R u57 Z2509 57),Z3873,Z5467⟩⟩,⟨⟨⟨Z165,(R (R Z5788 u63 63) u127 127),Z165,Z165⟩,(R Z1653 u94 94),(R u62 Z2789 62),(R Z4829 u76 76)⟩,⟨⟨Z599,(R Z6841 u28 28),Z599,Z599⟩,(R Z1945 u40 40),(R u62 Z3181 62),(R (R (R Z5011 u63 63) u102 102) u127 127)⟩,⟨⟨(R u90 Z910 90),Z7276,(R u90 Z910 90),(R u90 Z910 90)⟩,Z2252,Z3656,(R Z5211 u102 102)⟩,⟨⟨(R u71 Z1165 71),Z7710,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2582,Z4100,Z5608⟩⟩,⟨⟨⟨Z269,Z5969,Z269,Z269⟩,(R u65 Z1703 65),(R u120 Z2911 120),(R (R (R Z4867 u63 63) u76 76) u127 127)⟩,⟨⟨(R u74 Z689 74),Z6867,(R u74 Z689 74),(R u74 Z689 74)⟩,(R u121 Z2121 121),Z3373,(R Z5058 u84 84)⟩,⟨⟨Z973,Z7464,Z973,Z973⟩,Z2334,Z3733,(R Z5254 u100 100)⟩,⟨⟨(R u90 (R u74 Z1328 74) 90),Z7780,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,Z2623,(R Z4514 u102 102),(R (R Z5657 u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5666 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1372,Z7806,Z1372,Z1372⟩,Z2646,Z4566⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z6714,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,Z1726,(R (R u120 Z2926 120) u128 128),(R (R (R Z4882 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z710 7),Z6883,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2131,Z3384,(R Z5068 u84 84)⟩,⟨⟨Z982,Z7484,Z982,Z982⟩,(R Z2346 u125 125),Z3756,(R Z5266 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1445 u76 76) u84 84),Z2670,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z6779,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1791,(R u62 (R u57 Z2971 57) 62),Z4927⟩,⟨⟨(R u71 Z751 71),Z6984,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2196,Z3456,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127)⟩,⟨⟨Z1082,Z7566,Z1082,Z1082⟩,(R u112 Z2428 112),Z3833,(R Z5431 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5752 u63 63) u102 102) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u93 Z1591 93),Z2755,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z538,Z6810,Z538,Z538⟩,(R Z1844 u40 40),(R (R Z3097 u28 28) u64 64),(R (R Z4991 u100 100) u102 102)⟩,⟨⟨(R u65 Z849 65),Z7244,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2237,Z3613,(R Z5168 u84 84)⟩,⟨⟨(R Z1128 u94 94),Z7615,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 Z2541 121),Z3878,Z5495⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5827 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u1 Z1666 1),(R u126 Z2807 126),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨Z647,Z6848,Z647,Z647⟩,(R u7 Z1995 7),(R u126 Z3207 126),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z940,Z7398,Z940,Z940⟩,(R Z2264 u48 48),Z3672,Z5237⟩,⟨⟨(R u71 Z1174 71),(R Z7744 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2599,(R (R Z4251 u63 63) u127 127),Z5626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1376,Z7817,Z1376,Z1376⟩,Z2655,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u71 Z328 71),Z6723,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1759 u100 100) u102 102),(R u57 Z2939 57),(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z720 7),Z6921,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2160 u10 10),Z3390,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R Z992 u28 28),Z7499,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u62 Z2358 62),Z3778,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5716 u63 63) u102 102) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2680,(R (R Z4740 u76 76) u102 102)⟩,⟨⟨(R u65 Z428 65),Z6785,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1816 u100 100) u103 103),(R u57 Z3032 57),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z783 u48 48),(R Z6993 u28 28),(R Z783 u48 48),(R Z783 u48 48)⟩,Z2216,Z3472,(R (R Z5143 u84 84) u102 102)⟩,⟨⟨Z1101,Z7586,Z1101,Z1101⟩,(R u112 (R u104 Z2485 104) 112),Z3860,(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z5766,Z141,Z141⟩,(R (R Z1628 u28 28) u64 64),(R Z2766 u125 125),(R Z4782 u76 76)⟩,⟨⟨(R Z544 u76 76),Z6822,(R Z544 u76 76),(R Z544 u76 76)⟩,Z1894,Z3117,(R Z4997 u100 100)⟩,⟨⟨Z864,(R Z7253 u28 28),Z864,Z864⟩,Z2241,Z3618,(R Z5181 u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z7645 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2548 121),(R (R Z3978 u76 76) u84 84),(R Z5588 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5837 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u65 Z1689 65),Z2825,(R (R Z4850 u76 76) u102 102)⟩,⟨⟨(R Z675 u10 10),Z6857,(R Z675 u10 10),(R Z675 u10 10)⟩,(R u57 Z2086 57),Z3337,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z958,(R Z7413 u28 28),Z958,Z958⟩,(R u112 Z2274 112),Z3708,Z5245⟩,⟨⟨Z1193,(R Z7750 u28 28),Z1193,Z1193⟩,(R Z2608 u122 122),(R (R Z4470 u100 100) u102 102),(R (R Z5646 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5694 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1388 u89 89),Z7832,(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2661,Z4674⟩,⟨⟨(R u7 Z336 7),Z6729,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1763 u102 102),(R u57 Z2945 57),(R Z4912 u84 84)⟩,⟨⟨(R u71 Z736 71),Z6940,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u74 Z2166 74),Z3427,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R u93 Z1054 93),Z7521,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u126 (R u112 Z2377 112) 126),Z3801,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5730 u102 102),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u62 Z1520 62),(R u120 Z2693 120),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z6795,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1826,(R u121 Z3058 121),Z4960⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z7020,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,Z2222,Z3512,(R Z5152 u84 84)⟩,⟨⟨Z1108,(R Z7591 u28 28),Z1108,Z1108⟩,(R u112 (R u104 Z2498 104) 112),Z3864,(R Z5454 u102 102)⟩⟩,⟨⟨⟨Z161,(R (R Z5782 u63 63) u127 127),Z161,Z161⟩,Z1638,(R u62 Z2777 62),(R (R Z4826 u76 76) u100 100)⟩,⟨⟨Z564,Z6837,Z564,Z564⟩,(R (R Z1921 u102 102) u103 103),(R (R Z3123 u122 122) u128 128),(R Z5007 u102 102)⟩,⟨⟨(R u90 Z899 90),Z7269,(R u90 Z899 90),(R u90 Z899 90)⟩,Z2246,Z3645,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1158 71),(R Z7695 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2560,(R Z4020 u76 76),(R Z5602 u102 102)⟩⟩,⟨⟨⟨Z247,(R (R Z5862 u63 63) u127 127),Z247,Z247⟩,(R u65 Z1698 65),(R u120 (R u104 Z2907 104) 120),(R Z4859 u76 76)⟩,⟨⟨(R u74 Z679 74),Z6863,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u121 Z2115 121),Z3355,Z5052⟩,⟨⟨(R Z967 u84 84),(R Z7449 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2310,Z3715,(R Z5249 u100 100)⟩,⟨⟨(R u120 Z1217 120),(R Z7768 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2613,(R (R (R Z4510 u63 63) u100 100) u127 127),(R (R Z5653 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5700 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1393 u89 89),Z2665,Z4714⟩,⟨⟨(R u7 Z342 7),Z6756,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1773,(R u121 Z2961 121),(R Z4919 u84 84)⟩,⟨⟨(R u71 Z745 71),Z6965,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u74 Z2180 74),Z3443,(R (R Z5132 u84 84) u100 100)⟩,⟨⟨Z1072,Z7544,Z1072,Z1072⟩,(R u126 (R u112 Z2390 112) 126),Z3823,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5742 u63 63) u102 102) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u93 Z1581 93),Z2735,(R (R Z4759 u76 76) u84 84)⟩,⟨⟨Z503,Z6804,Z503,Z503⟩,Z1833,Z3071,Z4985⟩,⟨⟨(R u1 Z827 1),Z7200,(R u1 Z827 1),(R u1 Z827 1)⟩,Z2230,Z3531,(R Z5161 u84 84)⟩,⟨⟨(R Z1123 u94 94),(R Z7596 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u57 Z2512 57),Z3874,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5795 u63 63) u127 127),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R (R Z1655 u94 94) u128 128),(R u62 Z2790 62),(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨Z621,(R Z6842 u28 28),Z621,Z621⟩,Z1949,(R u62 Z3191 62),Z5015⟩,⟨⟨(R Z913 u84 84),Z7277,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2256,Z3658,Z5216⟩,⟨⟨(R u71 Z1167 71),Z7716,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2585,(R (R Z4119 u63 63) u127 127),Z5611⟩⟩,⟨⟨⟨Z270,Z6021,Z270,Z270⟩,(R u65 Z1704 65),(R u120 (R u104 Z2914 104) 120),(R Z4874 u76 76)⟩,⟨⟨(R u74 Z691 74),Z6868,(R u74 Z691 74),(R u74 Z691 74)⟩,(R u121 Z2123 121),Z3375,(R (R Z5061 u84 84) u100 100)⟩,⟨⟨Z974,Z7465,Z974,Z974⟩,Z2336,Z3737,(R Z5256 u100 100)⟩,⟨⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z7792,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,Z2632,(R Z4518 u102 102),(R (R Z5658 u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5667 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1373,Z7812,Z1373,Z1373⟩,Z2647,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u7 Z315 7),Z6715,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1729,(R u57 Z2935 57),(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z713 7),Z6913,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2136,Z3385,(R Z5069 u84 84)⟩,⟨⟨Z983,Z7490,Z983,Z983⟩,Z2348,Z3763,(R (R (R Z5267 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5711 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1487 93),Z2674,(R Z4734 u76 76)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z6780,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1813 u100 100) u103 103),(R u57 Z3020 57),Z4931⟩,⟨⟨Z758,Z6985,Z758,Z758⟩,Z2198,Z3469,(R (R Z5138 u84 84) u102 102)⟩,⟨⟨Z1088,(R Z7568 u28 28),Z1088,Z1088⟩,(R u112 Z2434 112),Z3854,(R Z5432 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5759,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1604 u127 127),Z2758,(R (R Z4773 u76 76) u102 102)⟩,⟨⟨(R Z540 u76 76),Z6811,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1871,Z3105,(R Z4992 u100 100)⟩,⟨⟨(R u65 Z853 65),Z7246,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2238,Z3615,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨Z1129,Z7616,Z1129,Z1129⟩,(R u121 Z2542 121),Z3879,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5831 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u1 Z1672 1),(R u126 (R u120 Z2809 120) 126),(R (R Z4844 u76 76) u100 100)⟩,⟨⟨Z652,Z6849,Z652,Z652⟩,(R u7 Z1996 7),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨Z942,Z7400,Z942,Z942⟩,(R Z2267 u48 48),Z3675,Z5238⟩,⟨⟨(R u71 Z1175 71),(R Z7745 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2602,(R (R Z4367 u63 63) u127 127),Z5630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5685 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1384,Z7827,Z1384,Z1384⟩,Z2656,(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u71 Z330 71),Z6724,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1760 u100 100) u102 102),(R u57 Z2940 57),(R Z4904 u84 84)⟩,⟨⟨(R u7 Z722 7),Z6924,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2161 u10 10),Z3422,(R Z5096 u84 84)⟩,⟨⟨(R Z996 u28 28),Z7508,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u62 Z2365 62),Z3780,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2681,(R Z4742 u76 76)⟩,⟨⟨(R u65 Z431 65),Z6786,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1820,(R u121 Z3046 121),(R Z4954 u100 100)⟩,⟨⟨(R u112 Z788 112),(R Z6994 u28 28),(R u112 Z788 112),(R u112 Z788 112)⟩,Z2217,Z3501,(R (R Z5146 u84 84) u102 102)⟩,⟨⟨Z1102,(R Z7588 u28 28),Z1102,Z1102⟩,(R u112 (R u104 Z2489 104) 112),Z3861,(R Z5444 u100 100)⟩⟩,⟨⟨⟨Z155,(R (R Z5767 u63 63) u127 127),Z155,Z155⟩,(R (R Z1629 u28 28) u64 64),(R Z2767 u125 125),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨Z551,(R Z6829 u28 28),Z551,Z551⟩,Z1914,(R (R Z3118 u122 122) u128 128),(R Z5000 u100 100)⟩,⟨⟨Z877,(R Z7255 u28 28),Z877,Z877⟩,Z2242,Z3619,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z7689 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2550 121),(R Z3983 u76 76),(R Z5589 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5855,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1692 65),(R Z2848 u56 56),(R (R Z4851 u76 76) u102 102)⟩,⟨⟨Z676,Z6859,Z676,Z676⟩,(R u57 Z2089 57),Z3351,Z5043⟩,⟨⟨Z961,Z7440,Z961,Z961⟩,(R u112 Z2280 112),Z3710,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z1194,(R Z7751 u28 28),Z1194,Z1194⟩,(R Z2610 u122 122),(R (R Z4471 u100 100) u102 102),Z5648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5696 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1389 u89 89),Z7838,(R Z1389 u89 89),(R Z1389 u89 89)⟩,Z2662,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u7 Z337 7),Z6750,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1764 u100 100) u102 102),(R u57 Z2948 57),(R Z4915 u84 84)⟩,⟨⟨(R u71 Z739 71),Z6942,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u74 Z2171 74),Z3437,(R (R (R Z5127 u84 84) u100 100) u102 102)⟩,⟨⟨(R u93 Z1058 93),(R Z7529 u28 28),(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u126 Z2380 126),Z3805,Z5299⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z5731 u63 63) u102 102) u127 127),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1553,(R u120 Z2697 120),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z6796 u28 28),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1827,(R u121 Z3059 121),(R Z4979 u100 100)⟩,⟨⟨(R u1 Z814 1),Z7032,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2223,Z3515,(R Z5155 u84 84)⟩,⟨⟨Z1109,(R Z7593 u28 28),Z1109,Z1109⟩,(R (R u112 Z2503 112) u128 128),Z3866,(R Z5458 u102 102)⟩⟩,⟨⟨⟨Z162,Z5784,Z162,Z162⟩,Z1640,(R u62 Z2780 62),(R (R Z4827 u76 76) u102 102)⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z6838,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,(R Z1922 u102 102),(R u62 (R u57 Z3129 57) 62),(R Z5008 u102 102)⟩,⟨⟨(R u90 Z907 90),Z7270,(R u90 Z907 90),(R u90 Z907 90)⟩,Z2250,Z3647,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1161 71),Z7708,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2570,(R Z4042 u76 76),(R Z5606 u102 102)⟩⟩,⟨⟨⟨Z267,(R (R Z5868 u63 63) u127 127),Z267,Z267⟩,(R u65 Z1700 65),(R u120 Z2908 120),(R Z4862 u76 76)⟩,⟨⟨(R u74 Z683 74),Z6865,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u121 Z2117 121),Z3359,(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R Z968 u84 84),(R Z7451 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2320,Z3725,(R Z5252 u100 100)⟩,⟨⟨(R u120 Z1223 120),Z7769,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2619,(R (R (R Z4511 u63 63) u100 100) u127 127),(R (R Z5654 u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u90 Z1421 90),Z2666,(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z387,Z6757,Z387,Z387⟩,Z1787,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z746 71),Z6971,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2183 u122 122),Z3451,(R (R Z5133 u84 84) u100 100)⟩,⟨⟨Z1076,Z7549,Z1076,Z1076⟩,Z2401,Z3824,Z5308⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5746 u63 63) u102 102) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u93 Z1582 93),Z2741,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z515,Z6805,Z515,Z515⟩,Z1834,(R Z3092 u64 64),Z4987⟩,⟨⟨(R u65 Z840 65),Z7211,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2232,Z3534,(R Z5163 u84 84)⟩,⟨⟨(R Z1124 u94 94),Z7605,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u57 Z2518 57),Z3875,(R (R Z5480 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5806 u63 63) u127 127),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,(R (R Z1656 u94 94) u128 128),(R u62 Z2792 62),(R (R (R Z4838 u76 76) u100 100) u102 102)⟩,⟨⟨(R u93 Z628 93),(R Z6844 u28 28),(R u93 Z628 93),(R u93 Z628 93)⟩,(R Z1950 u40 40),(R u62 Z3192 62),Z5016⟩,⟨⟨Z917,Z7288,Z917,Z917⟩,Z2257,Z3661,Z5218⟩,⟨⟨(R u71 Z1169 71),Z7728,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2586,(R Z4154 u84 84),Z5615⟩⟩,⟨⟨⟨(R Z294 u72 72),Z6023,(R Z294 u72 72),(R Z294 u72 72)⟩,Z1712,(R u120 (R u104 Z2916 104) 120),(R (R (R Z4875 u63 63) u76 76) u127 127)⟩,⟨⟨(R u74 Z696 74),Z6878,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u121 Z2125 121),Z3376,(R Z5063 u84 84)⟩,⟨⟨Z976,Z7466,Z976,Z976⟩,Z2339,Z3738,(R (R (R Z5257 u63 63) u100 100) u127 127)⟩,⟨⟨Z1341,Z7799,Z1341,Z1341⟩,Z2642,(R Z4530 u102 102),(R (R Z5659 u100 100) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16305 ok16305)
