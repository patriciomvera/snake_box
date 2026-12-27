import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 83567984410648) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 9372062982216054931510) (lf 13624729795) (lf 13624729795)) (node (lf 7047274597) (lf 7305604288900155785236) (lf 7047274597) (lf 7047274597))) (node (node (lf 1269899) (lf 774704900767711243) (lf 1269899) (lf 1269899)) (node (lf 15637880997) (lf 819740899189112860) (lf 15637880997) (lf 15637880997)) (node (lf 5436465227) (lf 9150639026026098540640) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485231) (lf 7305631313796454940698) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812127763) (lf 123154631229492) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 8043600165833586163756) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 7305604282303086018568) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 8781587019075087368230) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10404098780955983101962) (lf 1035947767908483083) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622809) (lf 1053947873035026484) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457250336) (lf 7969885227341442498568) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244321) (lf 7969885260326791331908) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 8265006124671490523280) (lf 8633941001194523066392) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1035941177349128326) (lf 1116998268758032448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098570) (lf 7231916391796985692180) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 774704907278172292) (lf 1035913683047514123) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745468587) (lf 9371810766343270563868) (lf 11745468587) (lf 11745468587)) (node (lf 16040714443) (lf 9372063008604333998182) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 7305658338692754096160) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10268876933) (lf 136347495333899) (lf 10268876933) (lf 10268876933)) (node (lf 11879686289) (lf 9371810775139363586092) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905947) (lf 7453223270889304653832) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204243271902) (lf 7305766433879904206896) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1946378253) (lf 1144037459983581280) (lf 1946378253) (lf 1946378253)) (node (lf 368669) (lf 1080983764853276724) (lf 368669) (lf 368669)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 8191327255104513048646) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338083) (lf 1116976278525476888) (lf 29140078338083) (lf 29140078338083)) (node (lf 7046995977) (lf 126450683117644) (lf 7046995977) (lf 7046995977)) (node (lf 16175177963) (lf 8781587009179482718228) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695883) (lf 94567060308012) (lf 1695883) (lf 1695883)) (node (lf 3020201997) (lf 8486511165991677591580) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 5534689829625983565832) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 7969930276531855818784) (lf 974947) (lf 974947))) (node (node (lf 13745439023113) (lf 1008911878707740736) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557072917) (lf 8855446056262632734764) (lf 3557072917) (lf 3557072917)) (node (lf 15101305051) (lf 7305676339897124077576) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 972885284000301124) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 1144040757645852683) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117039) (lf 1117019159478976564) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892455) (lf 828759097855049740) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 8560289168072744091736) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 136348502523915) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 8633850931400998748188) (lf 11745419427) (lf 11745419427)) (node (lf 981897982089117834) (lf 1053962166686482522) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110620845065368920025317422) (lf 7674701301061115166742) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288604689) (lf 1116987273641295883) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 9150666010240467468316) (lf 3288719399) (lf 3288719399)) (node (lf 14765719748) (lf 6272568599774962565128) (lf 14765719748) (lf 14765719748)) (node (lf 7986798647) (lf 7969930278730879074340) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349911) (lf 128649974611975) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642841239) (lf 9372026947921477763116) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195679) (lf 1044936277747367944) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 1044953873154637912) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 702645111464624152) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 1080963973643862070) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 8560181039900245147660) (lf 131407143526599) (lf 131407143526599)) (lf 3342673)))) (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (node (lf 123705863938201) (lf 1035911484024455192) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 1080969471202000960) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7305631310497920057364) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143965709) (lf 85771235524636) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637880969) (lf 8633895967397272535068) (lf 15637880969) (lf 15637880969)) (node (lf 5302214727) (lf 1080990361923141732) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017710) (lf 7674593216869081333786) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403094675) (lf 126450682724359) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 8633895976193365557292) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901657) (lf 828750301493461000) (lf 8120901657) (lf 8120901657)) (node (lf 1121531562716496056) (lf 882806693443436586) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120407194837147) (lf 123154362826848) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819194011) (lf 119852807847988) (lf 12819194011) (lf 12819194011)) (node (lf 123710025212065) (lf 7674755336560062316552) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 7969930296323065118788) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 6644097059) (lf 1080947480969445400) (lf 6644097059) (lf 6644097059)) (node (lf 4765294601) (lf 8855491103254022799424) (lf 4765294601) (lf 4765294601)) (node (lf 131407546245323) (lf 972878684514615316) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 647179) (lf 1116978478823964700) (lf 647179) (lf 647179)) (node (lf 15772016811) (lf 1035913683047907356) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092566125297862) (lf 9372063014101892137072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107185) (lf 882806692772347936) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 30238247673875) (lf 864791188308672519) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030833297) (lf 1053936877918847020) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275482) (lf 6272640657369000624136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1148553160883421374) (lf 7674737344151785357360) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521223397525) (lf 131948912345099) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956079) (lf 1035951066443415604) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181492323) (lf 828747003226963980) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 8781695123058330501190) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275589) (lf 9150638986443679940632) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047159817) (lf 1053968763756265548) (lf 7047159817) (lf 7047159817)) (node (lf 1957999) (lf 828750302432985110) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 981879285827190828) (lf 1433759) (lf 1433759)) (node (lf 130303739125925) (lf 9371954881531346681884) (lf 130303739125925) (lf 130303739125925)) (node (lf 131956429430990) (lf 6493920521460625080328) (lf 131956429430990) (lf 131956429430990)) (node (lf 811059) (lf 7453250307880231714852) (lf 811059) (lf 811059))) (node (node (lf 48929945346057) (lf 1035933476740448320) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 1053936877919043628) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 828759097586614280) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 972886383511928902) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1144042956669141003) (lf 4228112411) (lf 4228112411)) (node (lf 17114325175) (lf 1144042956669141044) (lf 17114325175) (lf 17114325175)) (node (lf 56631493189671) (lf 882806691430170636) (lf 56631493189671) (lf 56631493189671)) (lf 3457353))) (node (node (node (lf 1368199) (lf 774702708119928856) (lf 1368199) (lf 1368199)) (node (lf 12416508069) (lf 819740897712701468) (lf 12416508069) (lf 12416508069)) (node (lf 8634058124478159274122) (lf 9150621008329054142554) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735787) (lf 7674737329858134196246) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805715085) (lf 1144008872681259052) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 864785690750517292) (lf 7449468971) (lf 7449468971)) (node (lf 14967054535) (lf 7305586267904576503816) (lf 14967054535) (lf 14967054535)) (node (lf 16712130743) (lf 882806693175001126) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349909) (lf 131950455947340) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 981884780365135924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862863) (lf 7674701293364533772296) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 8560172060188781084734) (lf 3211543) (lf 3211543))) (node (node (lf 53328528793629) (lf 774702702281457688) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624206496) (lf 8634085132875273601078) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805726941351) (lf 8560226075896518934540) (lf 135805726941351) (lf 135805726941351)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 106113677861009) (lf 1143997876691959832) (lf 106113677861009) (lf 106113677861009)) (node (lf 13222035588) (lf 9150566950839874437184) (lf 13222035588) (lf 13222035588)) (node (lf 136905372803303) (lf 8191075026037589147668) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017446539126980612) (lf 85767007469575) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936279761125512) (lf 864776895462899740) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449731143) (lf 1117021358502264932) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 909828290133966874) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013756563) (lf 128651921014836) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 864785691555921964) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711950553) (lf 7674566185375712411656) (lf 16711950553) (lf 16711950553)) (node (lf 2089087) (lf 7674737340853250474026) (lf 2089087) (lf 2089087))) (node (node (lf 14698143899) (lf 1035951066443415563) (lf 14698143899) (lf 14698143899)) (node (lf 12752076954) (lf 128649974612020) (lf 12752076954) (lf 12752076954)) (node (lf 123709890961617) (lf 8191291192222633558024) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162411) (lf 8560262135479863541828) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 1008889886126374936) (lf 15235063971) (lf 15235063971)) (node (lf 7047159879) (lf 1053962166686400588) (lf 7047159879) (lf 7047159879)) (node (lf 131407411962027) (lf 7674728321559367811092) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81605370723245044590002182) (lf 94567060111404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 1144000075715411996) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965263) (lf 6051162634893771505672) (lf 7583965263) (lf 7583965263)) (node (lf 132507057856689) (lf 7305766425083811184672) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256632915856673923078) (lf 100062269456395) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 132504104607889) (lf 8265123224305089069100) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610379350219) (lf 7453232278088559411208) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293443) (lf 8560262124484747264048) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 139646433263627) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719620923834398) (lf 1144037459110920244) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15772442819) (lf 7305631306099873546252) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 8191327257303536304202) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 9372062965723380514840) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 1117021358502264908) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929839) (lf 7305658333195195957270) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187857) (lf 94564711235591) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 1116978477548732444) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 7305577260705321746440) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859763) (lf 891813892295540772) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233353) (lf 1116998268757737483) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578646) (lf 8634112148975479734316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 7674638242969750470664) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 936859785516154954) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 1144050653854679160) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588483047582) (lf 864791189114060854) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 108203214782563847118798886) (lf 999900281742016524) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244363))) (node (node (node (lf 9739988966106397196292) (lf 83571944226840) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 1008892084880834588) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 1035951066443448416) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058063) (lf 7674755344256643710998) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456905) (lf 5100699655) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 94564711301164) (lf 11879702699) (lf 11879702699)) (node (lf 14564253847) (lf 8191029983444245594120) (lf 14564253847) (lf 14564253847)) (node (lf 2023655) (lf 7305793449980110340134) (lf 2023655) (lf 2023655))) (node (node (lf 119309428007061) (lf 136347495530507) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526455) (lf 1080963973643681844) (lf 12953526455) (lf 12953526455)) (node (lf 140202699612319) (lf 7453367386077380771848) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424537) (lf 7969903271426765963326) (lf 3424537) (lf 3424537))) (node (node (lf 53328528777241) (lf 8264916047727113371672) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033730115) (lf 1080963973644058678) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 828744804740546580) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 8264866511433774596240) (lf 864774696439644184) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027736546106338197510) (lf 9371954901322555981888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136355549880550) (lf 7305658332095684329492) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 6346382602072256233604) (lf 1008892084880637963) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994466657705893576714) (lf 8486367050803601473564) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966989007) (lf 1144050653250650212) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 7674737332057157451802) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182728842672787832836) (lf 131950455947316) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953460911) (lf 8486367059599694495788) (lf 12953460911) (lf 12953460911)) (node (lf 15101272217) (lf 6493992579054663139336) (lf 15101272217) (lf 15101272217)) (node (lf 1720444884563509310) (lf 891813893100847152) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888236565) (lf 1080987064931844192) (lf 18143888236565) (lf 18143888236565)) (node (lf 532525) (lf 1008926169741606964) (lf 532525) (lf 532525)) (node (lf 1013431976714764448) (lf 8560262102494514708488) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178801) (lf 7969930297422576746566) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 9150593950447406153752) (lf 12013887651) (lf 12013887651)) (node (lf 7047094341) (lf 1053965465221333068) (lf 7047094341) (lf 7047094341)) (node (lf 1071986469458690218) (lf 7674755343157132083220) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433745) (lf 819749699509993516) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 8855419025868775440412) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 7453115184498247565320) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587504) (lf 7674737335355692335136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12282224791) (lf 1144014369366392839) (lf 12282224791) (lf 12282224791)) (node (lf 12282388643) (lf 9150566939844758159404) (lf 12282388643) (lf 12282388643)) (node (lf 122060556427418) (lf 8560036922513145774088) (lf 122060556427418) (lf 122060556427418)) (node (lf 3449251) (lf 936853188446388286) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084564) (lf 1080990363735162982) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953575599) (lf 136347495727156) (lf 12953575599) (lf 12953575599)) (node (lf 1603338648727339076) (lf 8560027917512914272268) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3547567) (lf 8781623070961850581072) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 9060319243) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 774704902915325980) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439491) (lf 1144050653250650188) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826438324327) (lf 891813891356016662) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 1053936877918584843) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907596) (lf 9150620974244193681436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832836805) (lf 8559955857719852957704) (lf 14832836805) (lf 14832836805)) (node (lf 8121147495) (lf 7674728330355460833316) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954929301) (lf 123151745384459) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091751) (lf 8855491092258906521644) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451407) (lf 909828288926007304) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 972891881070067792) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 7084252369413516525592) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 8855301946572114755638) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726957799) (lf 7674728317161321299980) (lf 135805726957799) (lf 135805726957799)) (lf 3440973))) (node (node (node (lf 221195) (lf 1116976279532273688) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 1080949679992504348) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920104460) (lf 1144037459110953056) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773485287) (lf 8781587010278994346006) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14027202705) (lf 119852807651339) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1116987273641361452) (lf 12819226795) (lf 12819226795)) (node (lf 122060287819926) (lf 6125012661583527231496) (lf 122060287819926) (lf 122060287819926)) (node (lf 1693419988264484952) (lf 7969885243834116915238) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6789122479188201341064) (lf 139647305891916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622839) (lf 981890277923356724) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 8560172030501967134728) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 8560262132181328658494) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293657) (lf 9150359763266782461976) (lf 53330676293657) (lf 53330676293657)) (node (lf 6644359235) (lf 8855491097756464660534) (lf 6644359235) (lf 6644359235)) (node (lf 9076870067985174806694) (lf 7969669061156398088212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 106113677910169) (lf 981868287690702872) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235342531) (lf 105559827775552) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 7674539170375017906196) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1400971) (lf 774704907143184412) (lf 1400971) (lf 1400971)) (node (lf 15637717129) (lf 8264961085922410414108) (lf 15637717129) (lf 15637717129)) (node (lf 5436465223) (lf 9371999954911015813216) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 7453205266386399789082) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422740499) (lf 6711312391) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 8264961094718503436332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120967257) (lf 7453178234893030866952) (lf 8120967257) (lf 8120967257)) (node (lf 136905708339416) (lf 8781695105466144456742) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 85232590831888008332066826) (lf 1053962166686400523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1116998273120780440) (lf 1080969471201902644) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12986944728738332016672) (lf 8191246156226359771144) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195173) (lf 8191246189211708604484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 9150449835259330035736) (lf 2617548835) (lf 2617548835)) (node (lf 5436399685) (lf 1144019866924908608) (lf 5436399685) (lf 5436399685)) (node (lf 1630363545429098538) (lf 7674638249566820237332) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 139271) (lf 1053928081825431563) (lf 139271) (lf 139271)) (node (lf 11611234467) (lf 981870486714155036) (lf 11611234467) (lf 11611234467)) (node (lf 14966972615) (lf 9150666053121420951658) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792259289136) (lf 7305676353091263610912) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10537312389) (lf 136348770959412) (lf 10537312389) (lf 10537312389)) (node (lf 16174686381) (lf 981879282807177260) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 7674584199774221926408) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271870) (lf 7305793455477668479024) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 18143888187405) (lf 126450683117579) (lf 18143888187405) (lf 18143888187405)) (node (lf 1423172670111186972) (lf 1117012562409111604) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 8560262136579375169606) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 1143997876692353048) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047159889) (lf 131948912345164) (lf 7047159889) (lf 7047159889)) (node (lf 15906726061) (lf 8560262109091584475156) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302663) (lf 94563100622859) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 8634085118581622439964) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298487312) (lf 5903624711100845686792) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 8560226086891635212320) (lf 974931) (lf 974931))) (node (node (lf 48929945346069) (lf 105559827677191) (lf 48929945346069) (lf 48929945346069)) (node (lf 1387137825643986964) (lf 9150593961442522431532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1810651) (lf 7453250292487068925960) (lf 1810651) (lf 1810651)) (node (lf 3178761) (lf 1044942878038360132) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 1080992560946429963) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117023) (lf 1144040757645852724) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029942616135) (lf 7305703363693911605260) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 8781695132953935151192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 702645113813434392) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 8855211860285916020764) (lf 15503515811) (lf 15503515811)) (node (lf 1053955576127045770) (lf 1080983764853358682) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110621361578709332299202606) (lf 7305793441184017317910) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436088337) (lf 1116987274916986924) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 9372026939125384740892) (lf 4228259887) (lf 4228259887)) (node (lf 14765719700) (lf 6493929528659879837704) (lf 14765719700) (lf 14765719700)) (node (lf 17114800375) (lf 8560226089090658467876) (lf 17114800375) (lf 17114800375))) (node (node (lf 119307817394327) (lf 128649974611979) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642742935) (lf 9372062976718496792620) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321423) (lf 1071957875511640072) (lf 15101321423) (lf 15101321423)) (node (lf 3195157) (lf 1071984267011932264) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 8633778871607937433624) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 1144014369366573110) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526567) (lf 7674755338759085572108) (lf 131407143526567) (lf 131407143526567)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 106113677893777) (lf 1053925882802372632) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778626117) (lf 1116998268757835840) (lf 6778626117) (lf 6778626117)) (node (lf 7584161893) (lf 7453205263087864905748) (lf 7584161893) (lf 7584161893))) (node (node (lf 42334217805837) (lf 864776899422322716) (lf 42334217805837) (lf 42334217805837)) (node (lf 828759099600830600) (lf 8855256896282189807644) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 1117019159478976612) (lf 6375989323) (lf 6375989323)) (node (lf 8855513644349823500462) (lf 7453250302382673575962) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 126450682724363) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 8855256905078282829868) (lf 62125695672337) (lf 62125695672337)) (node (lf 1843417) (lf 7231844327605877866504) (lf 1843417) (lf 1843417)) (node (lf 136904768684216) (lf 891813892698193962) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10537361555) (lf 123152013983755) (lf 10537361555) (lf 10537361555)) (node (lf 12013887643) (lf 123151745384500) (lf 12013887643) (lf 12013887643)) (node (lf 123710025179345) (lf 8191264170624869285896) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 8191291225207982391364) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 6644129827) (lf 1116976278525280280) (lf 6644129827) (lf 6644129827)) (node (lf 5973352519) (lf 9150639008433912496192) (lf 5973352519) (lf 5973352519)) (node (lf 131407546245291) (lf 1071957876316946452) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 385031) (lf 1144000075715018759) (lf 385031) (lf 385031)) (node (lf 15771984035) (lf 1053928081825824796) (lf 15771984035) (lf 15771984035)) (node (lf 1712209) (lf 5534653800828964536328) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 891813892027105312) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30238650343447) (lf 864791188308672523) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460881) (lf 1080958476085723180) (lf 12953460881) (lf 12953460881)) (node (lf 1558297154224209946) (lf 828753600028393480) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195139) (lf 7969885249331675054128) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 131950724382820) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216672815) (lf 1053965465221333044) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772475619) (lf 7305604284502109274124) (lf 15772475619) (lf 15772475619)) (node (lf 3178813) (lf 7969930299621600002122) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 9371999915328597213208) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101532535098593296452) (lf 1080990361923141708) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 62129856929895) (lf 7305631311597431685142) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 981879282806915083) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 1035913683048103964) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751184) (lf 828743704423596040) (lf 123159329751184) (lf 123159329751184)) (node (lf 1666396739890462770) (lf 8560054952304818077732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619751945) (lf 1053947873035026439) (lf 18143619751945) (lf 18143619751945)) (node (lf 65424633159703) (lf 1080958476085919788) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810589) (lf 7231916385199915925512) (lf 1810589) (lf 1810589)) (node (lf 3326217) (lf 999907981276201030) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1117024658312331376) (lf 6375596059) (lf 6375596059)) (node (lf 17114325167) (lf 1117024657037197364) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 891813890684928012) (lf 61029808136231) (lf 61029808136231)) (lf 3490121))) (node (node (node (lf 1630343) (lf 83571944030232) (lf 1630343) (lf 1630343)) (node (lf 11208532105) (lf 864776894657495068) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 9150639022727563657306) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 7969885235038023893014) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879456909) (lf 105557411659783) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 94563100688428) (lf 4228243495) (lf 4228243495)) (node (lf 16577716441) (lf 7453160220494521352200) (lf 16577716441) (lf 16577716441)) (node (lf 17114783975) (lf 891813892429758502) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394325) (lf 131948912148491) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076626847213796245654) (lf 1008906378532012084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070927) (lf 7969849198544423469064) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 7674737351848366751806) (lf 3227927) (lf 3227927))) (node (node (lf 35736342749209) (lf 7084324427007554584600) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115221553312) (lf 8855446061760190873654) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143297191) (lf 8560262104693537964044) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3506539) (lf 548883) (lf 548883)) (node (lf 123708011454617) (lf 7084369463003828371480) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 1008911876358930496) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 8560009907512451268628) (lf 16175145191) (lf 16175145191))) (node (node (lf 95117487743109) (lf 85767007469579) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044936280432230536) (lf 8043645193033766928412) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7449862223) (lf 1144042956669141092) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 936849887898239002) (lf 1974385) (lf 1974385))) (node (node (lf 801725406134829203) (lf 128649974415371) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879702701) (lf 8043645201829859950636) (lf 11879702701) (lf 11879702701)) (node (lf 15101272217) (lf 7969714090555602108424) (lf 15101272217) (lf 15101272217)) (node (lf 69826438225983) (lf 7969885246033140170794) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14698111123) (lf 1035951068926492768) (lf 14698111123) (lf 14698111123)) (node (lf 11946770586) (lf 131948912148532) (lf 11946770586) (lf 11946770586)) (node (lf 123709890896033) (lf 8560226073697495678984) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195179) (lf 8781695121958818873412) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 8486511163792654336024) (lf 11476983971) (lf 11476983971)) (node (lf 5973270537) (lf 1080983764853276748) (lf 5973270537) (lf 5973270537)) (node (lf 131407411765419) (lf 8560172037099036901396) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 94561490010123) (lf 1187979) (lf 1187979)) (node (lf 3288703019) (lf 981870487385358364) (lf 3288703019) (lf 3288703019)) (node (lf 6510223437) (lf 6272523563778688778248) (lf 6510223437) (lf 6510223437)) (node (lf 132507057660081) (lf 7305793446681575456800) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10256632915856606773254) (lf 1035927979182309430) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466419) (lf 981879283478380588) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 7674593206973476683784) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 8781623053369664536624) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 1053968763756265483) (lf 121506840682645) (lf 121506840682645)) (node (lf 96114251527134608588390430) (lf 126450683117620) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772442787) (lf 7453205258689818394636) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 8781623067663315697738) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 83571943604235) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 774704901304713244) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 1144042956669141068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574823) (lf 7305703369191469744150) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957193) (lf 94564711235595) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 1144000075715608604) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430928) (lf 7674512142180183867400) (lf 131956429430928) (lf 131956429430928)) (node (lf 16510632114) (lf 936849888569327652) (lf 16510632114) (lf 16510632114))) (node (node (lf 10330573011789929414664) (lf 1116998270033264704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512780695877238806) (lf 8855473077860397006892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034719) (lf 8781442887394336833544) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293453) (lf 972888582535184458) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 1144050654123114616) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 1044936278015803404) (lf 131407277777123) (lf 131407277777123)) (lf 3342667))) (node (node (node (lf 684626317392527492) (lf 1035911486239457304) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637815463) (lf 85768618278940) (lf 15637815463) (lf 15637815463)) (node (lf 1495239061920104516) (lf 1053965465221365856) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192058031) (lf 8560199059796312801302) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940553) (lf 9060319284) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 1035922479140732972) (lf 12819243183) (lf 12819243183)) (node (lf 16577667223) (lf 8559964864919107715080) (lf 16577667223) (lf 16577667223)) (node (lf 16577781943) (lf 7674728331454972461094) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394313) (lf 136348770959436) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115288719513) (lf 1116992771199516724) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587343) (lf 7674728314962298044424) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 7969930293024530235454) (lf 3490073) (lf 3490073))) (node (node (lf 53328528777233) (lf 774702705502683160) (lf 53328528777233) (lf 53328528777233)) (node (lf 5570601027) (lf 1144014369366769718) (lf 5570601027) (lf 5570601027)) (node (lf 8781695141208057757862) (lf 7231799298206673846292) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 8265006119719660945432) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13893165251) (lf 1035933474257403968) (lf 13893165251) (lf 13893165251)) (node (lf 1925227) (lf 7674593213570546450452) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 1008892087766876188) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90068884478223274941366282) (lf 8633941003393546321948) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 9150639029324633423974) (lf 16040730831) (lf 16040730831)) (node (lf 62129454063665) (lf 7674755346455666966554) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 131948911951883) (lf 10268876947) (lf 10268876947)) (node (lf 16174686383) (lf 8633941012189639344172) (lf 16174686383) (lf 16174686383)) (node (lf 136904298930329) (lf 828752500516749320) (lf 136904298930329) (lf 136904298930329)) (node (lf 1720444884026638398) (lf 936849889374634032) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 532509) (lf 119853479051316) (lf 532509) (lf 532509)) (node (lf 1013431976714698912) (lf 8560289124092278980616) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211569) (lf 8191291226307494019142) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 9371954879332323426328) (lf 15235113123) (lf 15235113123)) (node (lf 5436383241) (lf 1080987063388209228) (lf 5436383241) (lf 5436383241)) (node (lf 1071986469458493610) (lf 7969930269934786052116) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695889) (lf 864785690750451719) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 9150566931048665137180) (lf 3288703013) (lf 3288703013)) (node (lf 7584096337) (lf 7674476113383164837896) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367919390896) (lf 7969885240535582031904) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6715326495144419672198) (lf 1144014369366392843) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 9371927868729675431980) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253801626) (lf 8781397851398063046664) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 891820490707484740) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084556) (lf 1117019160485757030) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575583) (lf 139646433263668) (lf 12953575583) (lf 12953575583)) (node (lf 1603338648727339044) (lf 7305658327697637818380) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211591) (lf 8560289163674697580624) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 123154362793995) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 8043555121041219354652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461699) (lf 1008926170010091610) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076833871) (lf 936849887629803542) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731785) (lf 1080958476085460999) (lf 2214731785) (lf 2214731785)) (node (lf 1062944631225090188) (lf 9371981903129110954012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832836757) (lf 8781316786604770230280) (lf 14832836757) (lf 14832836757)) (node (lf 8121147447) (lf 7674737337554715590692) (lf 8121147447) (lf 8121147447))) (node (node (lf 84122774184073) (lf 6711509003) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091735) (lf 9150638997438796218412) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321435) (lf 936849886690279432) (lf 15101321435) (lf 15101321435)) (node (lf 3260687) (lf 999913478834339920) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 702645109854011416) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 9371810780636921724982) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777095) (lf 8560172032700990390284) (lf 131407277777095) (lf 131407277777095)) (lf 3457357))) (node (node (node (lf 352267) (lf 1116976279800709144) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 1116978477548339228) (lf 11879620745) (lf 11879620745)) (node (lf 1495237412451287052) (lf 9150621011627589025888) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994831) (lf 8560262110191096102934) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7674638256168252833928) (lf 123151745187847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 1144008871808237612) (lf 16040452267) (lf 16040452267)) (node (lf 135254830153878) (lf 6272586614173472079880) (lf 135254830153878) (lf 135254830153878)) (node (lf 206716307161192) (lf 8560181054193896308774) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7969714099905612644488) (lf 119853479051271) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526425) (lf 1008911876090232884) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 8781532959386884407304) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293467) (lf 8781623061066245931070) (lf 3293467) (lf 3293467))) (node (node (lf 87045020344130017658339344) (lf 9371720692151699734552) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277955) (lf 9371999931821271629878) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 8191029990041315360788) (lf 1908841) (lf 1908841)) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 1008889885857579032) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 1035933474257207360) (lf 15235375299) (lf 15235375299)) (node (lf 7584161895) (lf 828750302298767380) (lf 7584161895) (lf 7584161895))) (node (node (lf 1663115) (lf 85770967089180) (lf 1663115) (lf 1663115)) (node (lf 12416589961) (lf 819740900799725596) (lf 12416589961) (lf 12416589961)) (node (lf 6376005711) (lf 9150666047623862812768) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 8191075029336124031002) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570224147) (lf 6711312395) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 819749696892747820) (lf 1450033) (lf 1450033)) (node (lf 6510288921) (lf 7674539163777948139528) (lf 6510288921) (lf 6510288921)) (node (lf 136905708339384) (lf 7305703380186586021930) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10404368998033136959498) (lf 1117012563684425818) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259563) (lf 1116998268757737524) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401054597152) (lf 8560181037701221892104) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227941) (lf 8560181070686570725444) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 9371810764144247308312) (lf 2885984291) (lf 2885984291)) (node (lf 5973270597) (lf 8634112159970596012096) (lf 5973270597) (lf 5973270597)) (node (lf 1630363545428901930) (lf 891813891221798932) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 253969) (lf 1116978478555529244) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 1008892084881031196) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 9372026982006338224234) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107241) (lf 828759099197227040) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 702645114753925252) (lf 139646432870407) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106114751766673) (lf 1008900880974053420) (lf 106114751766673) (lf 106114751766673)) (node (lf 50033349713947) (lf 8191093033839028895752) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204243140798) (lf 7674728336952530599984) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214830093) (lf 126453166162020) (lf 2214830093) (lf 2214830093)) (node (lf 1564735) (lf 1144034160575987764) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 7453151215494289850380) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 8781623065464292442182) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338053) (lf 9150620972045170425880) (lf 29140078338053) (lf 29140078338053)) (node (lf 5973352457) (lf 136347495727180) (lf 5973352457) (lf 5973352457)) (node (lf 16175177901) (lf 8560289130689348747284) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 94567328743468) (lf 1433735) (lf 1433735)) (node (lf 130304007577771) (lf 8855446047466539712540) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353743) (lf 6051198663690790535176) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 8560262115688654241824) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 105559827677195) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 9371954890327439704108) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 8191120055436793167880) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 1071964475802632260) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 1117021359509012586) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 1080992560946430004) (lf 12819292335) (lf 12819292335)) (node (lf 61029942616103) (lf 7674638245168773726220) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408201) (lf 8781695136252470034526) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122439) (lf 702645114081869848) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 9150359765465805717532) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173398212746) (lf 1117012562409193562) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 110621361574202983892762670) (lf 7674728322658879438870) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5436219409) (lf 1144008871808172039) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 9372062967922403770396) (lf 7449485359) (lf 7449485359)) (node (lf 14497120404) (lf 828744803935240200) (lf 14497120404) (lf 14497120404)) (node (lf 16712130791) (lf 8560262117887677497380) (lf 16712130791) (lf 16712130791))) (node (node (lf 119309428007063) (lf 128652189450316) (lf 119309428007063) (lf 119309428007063)) (node (lf 7010591510958326464662) (lf 864791188308672564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114603743) (lf 7231979435594699227144) (lf 17114603743) (lf 17114603743)) (node (lf 3227925) (lf 7305793463174249873470) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 9150287705672744402968) (lf 14966841503) (lf 14966841503)) (node (lf 106115624272048) (lf 981884781036519478) (lf 106115624272048) (lf 106115624272048)) (node (lf 127008828350631) (lf 8560199054298754662412) (lf 127008828350631) (lf 127008828350631)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 1080947480969248792) (lf 123705863938193) (lf 123705863938193)) (node (lf 5167947781) (lf 1144019866924712000) (lf 5167947781) (lf 5167947781)) (node (lf 8121032805) (lf 7674566191972782178324) (lf 8121032805) (lf 8121032805))) (node (node (lf 80999653353768227677749252) (lf 864776894657298443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044936280432230564) (lf 9150404801462079504412) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7449731147) (lf 1144040757645852772) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762365821102) (lf 7674611231267590848538) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403111059) (lf 126453166161972) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 9150404810258172526636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2040025) (lf 7305631303900850290696) (lf 2040025) (lf 2040025)) (node (lf 1941725) (lf 999900283755282474) (lf 1941725) (lf 1941725))) (node (node (lf 120407060603027) (lf 123154631262304) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752142506) (lf 6711509044) (lf 12752142506) (lf 12752142506)) (node (lf 123710025179297) (lf 8560199052099731406856) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260711) (lf 8560226106682844512324) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 1143997876692156440) (lf 11208532131) (lf 11208532131)) (node (lf 7047094343) (lf 9372062987713613070400) (lf 7047094343) (lf 7047094343)) (node (lf 130307900137643) (lf 7674701299961603538964) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385055) (lf 1144000075715018763) (lf 385055) (lf 385055)) (node (lf 8633859947400709554314) (lf 1080949679992700956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412365) (lf 5682227753418909384712) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074417) (lf 936849888300892192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84022336846697872777953286) (lf 981884780365135883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174817457) (lf 1116987273641558060) (lf 16174817457) (lf 16174817457)) (node (lf 1558295504352788506) (lf 7231871349203642138632) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 7969930285327948841008) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682651) (lf 136348502524004) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823216672799) (lf 1080987063388209204) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007363) (lf 7453178237092054122508) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 8191291228506517274698) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 9150666008041444212760) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12101532535098593280008) (lf 1117019159478976588) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 69826572574827) (lf 7969714098252183502870) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695919) (lf 1008900880973791239) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 1053928081826021404) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422773392) (lf 7010429355525432049672) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023651) (lf 7453277329477995986980) (lf 2023651) (lf 2023651))) (node (node (lf 48930482233365) (lf 1053947873035026443) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437260579116744491030) (lf 1116987273641754668) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 7305703361494888349704) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 1044943977549987910) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 1144046255204073483) (lf 4228112407) (lf 4228112407)) (node (lf 17114325151) (lf 1144046255204073524) (lf 17114325151) (lf 17114325151)) (node (lf 65427854647335) (lf 909828289194442764) (lf 65427854647335) (lf 65427854647335)) (lf 3162443))) (node (node (node (lf 1122313) (lf 1008889888475185176) (lf 1122313) (lf 1122313)) (node (lf 15637733541) (lf 85767007666204) (lf 15637733541) (lf 15637733541)) (node (lf 44535388921869) (lf 9150666044325327929434) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 8191246163922941165590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14026940557) (lf 105562176487476) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 981879282806980652) (lf 7449468967) (lf 7449468967)) (node (lf 14967054487) (lf 7674521149379438624776) (lf 14967054487) (lf 14967054487)) (node (lf 2089207) (lf 1044936279760633894) (lf 2089207) (lf 2089207))) (node (node (lf 101715094446217) (lf 131950724382796) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 100062269456436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587355) (lf 8560145008904202862600) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 7969885257028256448574) (lf 3277079) (lf 3277079))) (node (node (lf 53328528793625) (lf 774702703892070424) (lf 53328528793625) (lf 53328528793625)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 8781695091172493295628) (lf 135805189808295) (lf 135805189808295)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 8264961083723387158552) (lf 123708011454609) (lf 123708011454609)) (node (lf 6912794691) (lf 8634085138372831739968) (lf 6912794691) (lf 6912794691)) (node (lf 16712016103) (lf 7674584206371291693076) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293082253) (lf 1008892084880637959) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044936280432214152) (lf 8265006121918684200988) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027448523) (lf 1117024657037197412) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913489) (lf 7674701303260138422298) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 128652189450292) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 8265006130714777223212) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711884953) (lf 8560009900915381501960) (lf 16711884953) (lf 16711884953)) (node (lf 1720444884563640414) (lf 8560181056392919564330) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8043492070650799079562) (lf 1053965465221332999) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104465551409306) (lf 136347495530548) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709622460577) (lf 8781587002582412951560) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244331) (lf 7674755370644922777670) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 8634085116382599184408) (lf 12013854883) (lf 12013854883)) (node (lf 7047012361) (lf 1117012562409111628) (lf 7047012361) (lf 7047012361)) (node (lf 129207851638955) (lf 7674737328758622568468) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187975) (lf 94567328546860) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 8486484144393913319452) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965261) (lf 6493884492663606050824) (lf 7583965261) (lf 7583965261)) (node (lf 132506789224625) (lf 7674728328156437577760) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282175639) (lf 1053942375476805643) (lf 12282175639) (lf 12282175639)) (node (lf 3691421747) (lf 8634058105779951190060) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 7969741112153366380552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 8781695110963702595632) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 1053968765970890854) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732696719070564040734) (lf 128649974808628) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1053968771877191842) (lf 8191075021639542636556) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3350935) (lf 8191327260602071187536) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 85770966892555) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 6715389547731715719196) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 1117024657037197388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574799) (lf 7674638250666331865110) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731789) (lf 94567328940076) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 8634112140179386712092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 7969660047360073564168) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 972878685588357156) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421454856) (lf 123151745384455) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11437512784544503480342) (lf 9150620983040286703660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701903) (lf 882806691161735176) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 999910180299456586) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 6346382606463792283672) (lf 10805829783) (lf 10805829783)) (node (lf 4362592305) (lf 864791190724673590) (lf 4362592305) (lf 4362592305)) (node (lf 128108608643271) (lf 7674701295563557027852) (lf 128108608643271) (lf 128108608643271)) (lf 3375437))) (node (node (node (lf 1138699) (lf 1035911484024225803) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 1035913683047710748) (lf 12416508041) (lf 12416508041)) (node (lf 12248998395249496195084) (lf 1080987063388242016) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735759) (lf 7969930271034297679894) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879587985) (lf 5100699659) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 1053936877918650412) (lf 16040468655) (lf 16040468655)) (node (lf 14966907031) (lf 5903651732698609958920) (lf 14966907031) (lf 14966907031)) (node (lf 2023607) (lf 8560172046994641551398) (lf 2023607) (lf 2023607))) (node (node (lf 119309428072601) (lf 139646433067015) (lf 119309428072601) (lf 119309428072601)) (node (lf 136902151184567) (lf 1144014369366392884) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587295) (lf 7969876220142187741192) (lf 17114587295) (lf 17114587295)) (node (lf 3195163) (lf 8560226103384309628990) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 8486276976612030644248) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 9150620988537844842550) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 7305586274501646270484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 864774698050256920) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15503777987) (lf 1053947873035321408) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 8781397857995132813332) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774698310208405636) (lf 85768618082311) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 10994736873683535806474) (lf 8855301932278463594524) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893198023) (lf 9150666050922397696102) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662138960) (lf 8781695098869074690074) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10537312403) (lf 131950724382772) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607919) (lf 8855301941074556616748) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 7231862342004387381256) (lf 1794139) (lf 1794139)) (node (lf 140204310388927) (lf 999900284157935664) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214830107) (lf 1117015862219309152) (lf 2214830107) (lf 2214830107)) (node (lf 434221) (lf 1035947767908483124) (lf 434221) (lf 434221)) (node (lf 1013431976446263456) (lf 8781695088973470040072) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244337) (lf 8560226107782356140102) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1053925882802765848) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159877) (lf 1117015860944044108) (lf 7047159877) (lf 7047159877)) (node (lf 1062978719843958954) (lf 8191291198819703324692) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302667) (lf 864785690750451723) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 9371927859933582409756) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223377) (lf 8190984947447971807240) (lf 6510223377) (lf 6510223377)) (node (lf 1085498367650955440) (lf 8560181050895361425440) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 105558217064459) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 1008900881242652716) (lf 1466531) (lf 1466531)) (node (lf 120960977551514) (lf 6494019600652427411464) (lf 120960977551514) (lf 120960977551514)) (node (lf 3514795) (lf 909834889216999492) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 1117019159478976523) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114341567) (lf 1053968763756265524) (lf 17114341567) (lf 17114341567)) (node (lf 1603336999258325028) (lf 7453250294686092181516) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 8781650092559614853200) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 9060515851) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 8264916049926136627228) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314800843) (lf 9150593986731289870426) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324303) (lf 972878684648833046) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473609) (lf 1080958476085461003) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693858444) (lf 9150638988642703196188) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564237461) (lf 5682272789415183171592) (lf 14564237461) (lf 14564237461)) (node (lf 8523800679) (lf 7969885242734605287460) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715094462613) (lf 9328951372) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 9371999926323713490988) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 972878683709308936) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 1044949475108126800) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 8043483061248158040088) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 1035927976699068470) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777063) (lf 7674737324360576057356) (lf 131407277777063) (lf 131407277777063)) (lf 3490125))) (node (node (node (lf 614411) (lf 1143997877296545816) (lf 614411) (lf 614411)) (node (lf 15637815461) (lf 1144000075715215388) (lf 15637815461) (lf 15637815461)) (node (lf 1495239061920055308) (lf 9371981940512506298464) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407411994799) (lf 8781695096670051434518) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1543675923) (lf 123154362794036) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 7084369473998944649260) (lf 12819226791) (lf 12819226791)) (node (lf 135254427353238) (lf 6493947543058389352456) (lf 135254427353238) (lf 135254427353238)) (node (lf 206716307161176) (lf 7969930279830390702118) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7969822186296669536392) (lf 119853479051275) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711688377) (lf 105559827677236) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457315920) (lf 7453376393276635529224) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 8781695118660283990078) (lf 3522845) (lf 3522845))) (node (node (lf 87046200935750735069642768) (lf 819738698689445912) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 9150666024534118629430) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 8559964871516177481748) (lf 62129454243941) (lf 62129454243941)) (lf 3391845))))) (node (node (node (node (node (lf 286727) (lf 3424615) (lf 286727) (lf 286727)) (node (lf 106113677893785) (lf 83569595023384) (lf 106113677893785) (lf 106113677893785)) (node (lf 1017924579749298371) (lf 1053947873035124800) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 8121032807) (lf 7231844334202947633172) (lf 8121032807) (lf 8121032807))) (node (node (lf 1155085) (lf 85765396856843) (lf 1155085) (lf 1155085)) (node (lf 15637881009) (lf 8486322014807327686684) (lf 15637881009) (lf 15637881009)) (node (lf 7449747535) (lf 9372063005305799114848) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017742) (lf 7674584209669826576410) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 9328951348) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 8486322023603420708908) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769369) (lf 6493974564656153624584) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905708208312) (lf 8560081977201117233194) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10671595675) (lf 123152013983751) (lf 10671595675) (lf 10671595675)) (node (lf 12819259547) (lf 1144019866924613684) (lf 12819259547) (lf 12819259547)) (node (lf 123710025212113) (lf 8781541966586139164680) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162407) (lf 7674755369545411149892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 1008889885857775640) (lf 2886000675) (lf 2886000675)) (node (lf 7047012421) (lf 9150620994035402981440) (lf 7047012421) (lf 7047012421)) (node (lf 1630361895557480490) (lf 936849887495585812) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385035) (lf 1116978477548142603) (lf 385035) (lf 385035)) (node (lf 15772000427) (lf 85768618475548) (lf 15772000427) (lf 15772000427)) (node (lf 16040845519) (lf 9372063010803357253738) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107217) (lf 7305703374689027883040) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 139646432870411) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 94564711497772) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224275530) (lf 8781388844198808289288) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140203706269886) (lf 8560172052492199690288) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10477894764999764770828) (lf 128649974808587) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823350956087) (lf 123152013983796) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778806307) (lf 7305586270103599759372) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 8560289158177139441734) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 9371981900930087698456) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094281) (lf 139646433263692) (lf 7047094281) (lf 7047094281)) (node (lf 131957302050988) (lf 7674539171474529533974) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1695879) (lf 981879282806915079) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 9150593952646429409308) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 6124985639985762959368) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 8781695102167609573408) (lf 811091) (lf 811091))) (node (node (lf 48930482233367) (lf 105562445217856) (lf 48930482233367) (lf 48930482233367)) (node (lf 30239992635415) (lf 1035922479141126188) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843421) (lf 8560054936911655288840) (lf 1843421) (lf 1843421)) (node (lf 3227913) (lf 936857586492899398) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1117021359777448042) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 1117021358502264884) (lf 12819292319) (lf 12819292319)) (node (lf 57731273252903) (lf 8560081960708442816524) (lf 57731273252903) (lf 57731273252903)) (lf 3424585))) (node (node (node (lf 1237127) (lf 774702707851493400) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 9371720694350722990108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 1144034160576069722) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192090855) (lf 8560172038198548529174) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9731940489) (lf 1144008871808172043) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 819749693805723692) (lf 3154468903) (lf 3154468903)) (node (lf 14765555860) (lf 7231799291609604079624) (lf 14765555860) (lf 14765555860)) (node (lf 2040055) (lf 8781695104366632828964) (lf 2040055) (lf 2040055))) (node (node (lf 88520954912905) (lf 131948912148487) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 100060658843700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321375) (lf 7305766411889671651336) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 7674728344649111994430) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 9371648634557661675544) (lf 1318945) (lf 1318945)) (node (lf 106115624272032) (lf 8486511180285328752694) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805726941383) (lf 7969930265536739541004) (lf 135805726941383) (lf 135805726941383)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3441003) (lf 548875) (lf 548875)) (node (lf 123708011454621) (lf 1116976278525083672) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778560517) (lf 981890278594658368) (lf 6778560517) (lf 6778560517)) (node (lf 8121098345) (lf 7969714097152671875092) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000833945388945089052676) (lf 864776899690758172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044931881714614408) (lf 9371765730346996776988) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6375989319) (lf 1080992560946430052) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 891813891624452122) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013723795) (lf 128649974415367) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 9371765739143089799212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777817) (lf 7453205256490795139080) (lf 1777817) (lf 1777817)) (node (lf 1933532) (lf 1044936280029069354) (lf 1933532) (lf 1933532))) (node (node (lf 14698127515) (lf 1035951068658057312) (lf 14698127515) (lf 14698127515)) (node (lf 12752142490) (lf 126450682921012) (lf 12752142490) (lf 12752142490)) (node (lf 123710025113761) (lf 7969930263337716285448) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 8191327254005001420868) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 9150566928849641881624) (lf 12013838499) (lf 12013838499)) (node (lf 5436399625) (lf 119853479051340) (lf 5436399625) (lf 5436399625)) (node (lf 131407411962059) (lf 7305793440084505690132) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647215) (lf 94561490010119) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 1116978477548535836) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 5903588682303826657288) (lf 6510223439) (lf 6510223439)) (node (lf 132507057856721) (lf 1044936279357980704) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256524826167014998022) (lf 1008906381149601846) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686353) (lf 1144008871808434220) (lf 16174686353) (lf 16174686353)) (node (lf 12765570287405265141786) (lf 7305658325498614562824) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3252619) (lf 8560226095687728234544) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 136348770959460) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 1117015860944044084) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007331) (lf 828750301761896460) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 8560226109981379395658) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927599370608644) (lf 9372026936926361485336) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1663051) (lf 1080992560946430028) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 8560009908611962896406) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7600842271574581133446) (lf 1008900880973791243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 1080949679992897564) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670224) (lf 7231790284410349322248) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023603) (lf 8560081973902582349860) (lf 2023603) (lf 2023603))) (node (node (lf 48929945329673) (lf 1053947875249963072) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578662) (lf 1144008871808630828) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034767) (lf 7453277314084833198088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 1071965575314260038) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1144046256076603504) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833759) (lf 1144050653250650164) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563847118798918) (lf 936849886958714892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195211))) (node (node (node (lf 1677860873) (lf 1008889888743620632) (lf 1677860873) (lf 1677860873)) (node (lf 12416589991) (lf 981870486713958428) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 9372063002007264231514) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735783) (lf 8560181045397803286550) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715081) (lf 105557411659787) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 1008900880973856812) (lf 7449600047) (lf 7449600047)) (node (lf 16577667271) (lf 7969669054559328321544) (lf 16577667271) (lf 16577667271)) (node (lf 17114783927) (lf 1071957877524906022) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307280490633) (lf 136348502523980) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 1053942375476805684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070879) (lf 7305793433487435923464) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 8560181067388035842110) (lf 3293463) (lf 3293463))) (node (node (lf 35736342732825) (lf 8043555118842196099096) (lf 35736342732825) (lf 35736342732825)) (node (lf 4765294659) (lf 1035927976699265078) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 5903633724897170210836) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 7084274890716363292816) (lf 819738701776470040) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6912860231) (lf 9150593972437638709312) (lf 6912860231) (lf 6912860231)) (node (lf 16712081641) (lf 7231871355800711905300) (lf 16712081641) (lf 16712081641))) (node (node (lf 95118293049477) (lf 1008892087498440732) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 864776897073512476) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 1144046255204073572) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913457) (lf 7305793443383040573466) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 131948911951879) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 864785693166534700) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950553) (lf 6272631650169745866760) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884563640382) (lf 882806693846089776) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1286173) (lf 1053965465221333003) (lf 1286173) (lf 1286173)) (node (lf 532533) (lf 139646433067060) (lf 532533) (lf 532533)) (node (lf 1013431976714764496) (lf 8191327221019652587528) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309867) (lf 8191264204709729747014) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 8855446045267516456984) (lf 15235080355) (lf 15235080355)) (node (lf 5973352517) (lf 123152013983820) (lf 5973352517) (lf 5973352517)) (node (lf 1071986469458690250) (lf 8560181044298291658772) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302673) (lf 819749693805658123) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 8634058096983858167836) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192781) (lf 7305541231908302716936) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587536) (lf 8560172043696106668064) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282159251) (lf 1116992772475125814) (lf 12282159251) (lf 12282159251)) (node (lf 1499315) (lf 8855419034664868462636) (lf 1499315) (lf 1499315)) (node (lf 122060556427466) (lf 8191102041038283653128) (lf 122060556427466) (lf 122060556427466)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 1080990361923141643) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575607) (lf 131948912345140) (lf 12953575607) (lf 12953575607)) (node (lf 57731139018789) (lf 7453223273088327909388) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 8560262142076933308496) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 100064618266635) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 7084324429206577840156) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1144046255204073548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574767) (lf 882806692101259286) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288473613) (lf 1035922479140667403) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907620) (lf 8855473069064303984668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586579) (lf 8191020976244990836744) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 1044936279626416164) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573015638421438472) (lf 123154362794060) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 101717107957911) (lf 9371981911925203976236) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701855) (lf 891813890416492552) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 1044946176573243466) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 702645108243398680) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 8633941017687197483062) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643239) (lf 7305793435686459179020) (lf 128108608643239) (lf 128108608643239)) (lf 3391821))) (node (node (node (lf 106507) (lf 1035911486507892760) (lf 106507) (lf 106507)) (node (lf 15637880999) (lf 1053928081825628188) (lf 15637880999) (lf 15637880999)) (node (lf 12248998395249496195084) (lf 1117015860944076896) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735727) (lf 8560226081394077073430) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14027071633) (lf 9328754740) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 1080958476085526572) (lf 11745452199) (lf 11745452199)) (node (lf 135254830153926) (lf 6051225685288554807304) (lf 135254830153926) (lf 135254830153926)) (node (lf 2039929) (lf 7674737338654227218470) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007049) (lf 139646433067019) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639129) (lf 105558217064500) (lf 12416639129) (lf 12416639129)) (node (lf 9371954918371161129118) (lf 8191237149027105013768) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244315) (lf 8781587032269226901566) (lf 3244315) (lf 3244315))) (node (node (lf 53328528744465) (lf 8633850929201975492632) (lf 53328528744465) (lf 53328528744465)) (node (lf 5570617411) (lf 9371981917422762115126) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266164902) (lf 7674521155976508391444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 8486367048604578218008) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503843527) (lf 1080969471202197568) (lf 15503843527) (lf 15503843527)) (node (lf 58830516477995) (lf 828759098391920660) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 774704907479523466) (lf 85768618082315) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 10994736874783047434250) (lf 9150449837458353291292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972619) (lf 9372026979807314968678) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662138928) (lf 7305649331493499338784) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10537345173) (lf 136348502523956) (lf 10537345173) (lf 10537345173)) (node (lf 12953460909) (lf 9150449846254446313516) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905995) (lf 7305649318299359805448) (lf 52232909905995) (lf 52232909905995)) (node (lf 140203773386943) (lf 1044936280431722544) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15944730714125) (lf 1144037459715145824) (lf 15944730714125) (lf 15944730714125)) (node (lf 434205) (lf 1053962166686400564) (lf 434205) (lf 434205)) (node (lf 1013430876934635680) (lf 828743704692031500) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309873) (lf 8781587036667273412678) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 1080947480969642008) (lf 1351717) (lf 1351717)) (node (lf 5973254153) (lf 1144037459110920268) (lf 5973254153) (lf 5973254153)) (node (lf 1071985919098699946) (lf 8560226080294565445652) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433739) (lf 864785695783780396) (lf 1433739) (lf 1433739)) (node (lf 3288702989) (lf 1008892085149630492) (lf 3288702989) (lf 3288702989)) (node (lf 7583965201) (lf 8781280757807751200776) (lf 7583965201) (lf 7583965201)) (node (lf 1085497268139327664) (lf 8560199065293870940192) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 18143619768341) (lf 105562445021248) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466515) (lf 8634085127377715462188) (lf 1466515) (lf 1466515)) (node (lf 122060489179290) (lf 828755799051681800) (lf 122060489179290) (lf 122060489179290)) (node (lf 3547567) (lf 936856486981271620) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489035404) (lf 1117019160754192486) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 140200686117047) (lf 1080990361923141684) (lf 140200686117047) (lf 140200686117047)) (node (lf 1603338648727093284) (lf 8560054939110678544396) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3260743) (lf 8781695128555888640080) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 126452897726475) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 774704904525938716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 1035947767908565082) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324271) (lf 1044936278686892054) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5435957257) (lf 1116987274648551468) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 9371999917527620468764) (lf 3288719403) (lf 3288719403)) (node (lf 14832672917) (lf 5903633718300100444168) (lf 14832672917) (lf 14832672917)) (node (lf 8523800631) (lf 8560181053094384680996) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954929289) (lf 126450682920971) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841255) (lf 9150666019036560490540) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862875) (lf 999900281473581064) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326223) (lf 1071971072872398928) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 8264843990133075312664) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 1053942375476985910) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805324288199) (lf 7969885229540465754124) (lf 135805324288199) (lf 135805324288199)) (lf 3539277))) (node (node (node (lf 1155211) (lf 774704900767711239) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 7084369465202851627036) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 8855491120846208843872) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 828750302701420570) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 123151745187851) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 819749695282135084) (lf 16040452263) (lf 16040452263)) (node (lf 135254830006422) (lf 7231817306008113594376) (lf 135254830006422) (lf 135254830006422)) (node (lf 206716307046488) (lf 8560226090190170095654) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1269787) (lf 119856096378970) (lf 1269787) (lf 1269787)) (node (lf 136902151184537) (lf 1035933474257109044) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585320401457315872) (lf 7674737322161552801800) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178785) (lf 7674737355146901635140) (lf 3178785) (lf 3178785))) (node (node (lf 106113677910173) (lf 864774695634239512) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 9372026953419035902006) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 828747003763834900) (lf 66527500755045) (lf 66527500755045)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p30918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d523e6c84110291ee642087cc8f6f1ee43db477d8f721df23fbc7f90fed1fae3fc87ea8fbb1fe43ee47cb8ff21f2a404c8271021201641388088fb7209c3ed47c9904e1f22400c82710011b2e42486ca8fdb212440547b5909220123d5c7b510391e0e3f6881a8e57210c395473590861e0a365c82b0d950e8e3d583a2802b1cd400a472d8e5a0052395c72b002907ee06d805d03f541460309050846f1b9c11b50238106408a810c08320413fd607b8ff488c3021423040a180fe028204ec07f0139118e042846288cf0214233426780d2099a156c0830559108603584208277019c09d409980fe026204fc07f013d06560408194a1530574854502f8dca40ba86ec04d04413f260348fc8a1b70c0484b50d980ce07540b0813a83f707ec038506383aa019c0ac9062a18716c401a476b81ba1daa6d2c6410d7d1e5e074809b80fe026a0afc06703aa057c09d47938f26066c0cc8da48f2736cc0cf8e0a8ea70a6c3c9879710861fb43cd8753061a02341e990c2a0e741cc3c9504b808e019482550d783b2163410c50d581ee1342869c53d0aed434632182d88f6719a439347af8fda1eca1dac3b50f171e2c41887ae8fa71ed43e9478f80ee035c15e803f01191cc600a87310f1d433e04081df218d433608480349fbf01347ef50cb85f61a423adc4a30bf1096e030825a80e7019403940b18eb602c2864c0f9092e033a863c0f9210712640674091a1060242862c319019d0c6e18d80ce8f771dd43dd50c3832e085a828c2e720a143063dd87cf90861f3a85fc08305e2033a232c08508c90ca619480cea17b03d410c4469810a11a285cc1c900f242e285dc24b072e0c3240cc349103142e608083490e5d42de01b8090a16b1d1c3ca475f8ebe02c2859c05d028a04ba3aac755016142c619683e8a0a7414c12d482d908a20b436550af81ba413a83bc05d007601c2830c14501b60b8440c431187ae0c4240cc05d10321fb43c7825900220014830481980ba1d243b790768f6320643d850ada0de1dda833c0150162419c39550ab8fda1e5a854c10721251f0e3da87c2a107420c05847578eae02c2834c0b120d206020fdd08f03f5429e3a38750853301ec14c50a58f2e1fb43a950a38dae422e2a887a88fc301fc07582cd21151cde39b87e08e631fb439850a189a615fa84fc6d70df51f9642287e4906f20e441b475d8eba02c284ec4a509fd426e10783e8a13317fc7ed48479092211c81f50978936033a84ac4a70aed42060739080a127019c0f0835b02751e464208790a12320c43c5508f8f021d1e41887468ed70184847472f80be1cba3acc0f70b2a087a397c0b10eb21cbc3b58132a11f00e4038474f90861d3a826d04d061d42367e787faa117014404c50898f12421e4218792a10b083c1f5507b80c241ea841c75510821d32840c07f008e026239bc0b10e6e1d7a83fc75901611ef641887bca0fb1e3c3f687c0a0f7089c12d507987ea1062804c049201141de0388003025941d6046830d0e9e41ce421879aa0e3021424a80ce8f3f1e7c058506f90621daa3cfc76b10621d62399c7330f3d41b632c8af28ecf21043b3505d80be00ec06d8145104b01c405888250e851de640c87788f0f41743c3506b90821e1a3bac8430ee941a63ba906790861d5a3bfc0e103f602c4412877ea0cb02c43ac872f0ed604ba831c10702754186096807120bf1d9c82ec8410e851d8e4218762a0b7038482750598e661e3a82bd01509fd4156425880d908a2032829c78f01621ccc3ae5051844e0962827c30d209b02c43cc882590821d5239dc73b1049412e0738072a0931b5c38b90479fa21be27f1c4fb09fa128c7f14fd58dae3f5280ec66f0e451ea628184bb0c1e407239fc73f0f5108de2868706846b08d411b86d28e831d04423504583e215fa821c13506d5410636c86070df140fe36b8718a07b20d43d0c8450f411d063a088330df940ee30b8704a0731b5c37e5037845e00d281ac6df0e311e9642487a4a067143c2a5811f09c540c61be8706905f20bc36547738dc61c8a39ec73d0ee51f8e42487e2a05f1844381502d841e167a39cc7390f4e0d42815c38f07220cf4156502986620c7406750278d4a1c3a812c02f006216d2811c23b05f60ab2810c2f70559407e38a869d108e212440f501d8df2406e2be84d3906e20e43f944c9899202ec2695019877a0e3a80bc10b02493fbe2008feea02b021424e840108d1404e0ac9011820e0492807d00f1b1e10b46c0500f8886364c2188d7ea01b1e643d6c8410f59402e05d80cb0431110e221842b1b09400e80184fca0130194077816700e5401e3df876d90321db22efc4210bab17542ef86d2a00b020c1c9500383b21bb42bb42318182031c01a422f845e08c436950018de213e4035849d08413ffe37387029ffb129c0674ffb8d9a13ea7fcc6e50e113fde2a88580844303bc032817300e5086e11080b704353fd62c78ff3893213427f8c2f50d1d3fbe042849d08c13fb62c9870e9fd7161c3874fe983b208642c4870e9fcf13ec27c86f11fcb125c7f1c06b07f610827f0c1d90b1e12642bb4fdf80ca03cc0394fdd8db6141c37e4fdb8df616ec7ecc8350ffb21143fe4fd788a214b27eac6fb1fa71c5c7e8c8331f9f21244234fcd8db61bf27e5c3090d453f2611982f704cd3f1e25a84bb1879) (ReplayFast.packedGroup 6 0xe328cbc7eb10a21fa4404864d0c421b0438a519581d602728b6c3b70cbb0cdc1c645598ab2197438a5159a2b20faa8b1cfcf0e29268e109854713454566886859ea293168c2dd49c18fee214228dc51b0a9216624dec31f07d526de2a384e090eb193438b447588ea21d428689bc93230be41e8498190261f748b1495f8c821c3a46bc37f0e0d2286200842088eb22844e0807900fa01dc23a899111ae150c4af91591301235e46b84e093671b9c383447588ea45224d1c59f0b320fac88683e688eb268c8b6807d00ee1c3c322864312be26dc4d9840b08e9451e3fc880e88eb12d423a48d7a32a257c26f840900fa01dc23d87d50fda268c8a289b3228e45ec46b518180ae104223ac475230245128cac8a1138201e403e8077226e2604271854712be26448acc4b322fa1fa43ed8478a2a715442bf51378a86138a43ac875106a454a43ac80d10ea44dc8ac89912327151c38751598fae456243ac7d710ea151c8ac899090eb26dc43a895f0fae01f403b84e7081212d423b51539142270436b91531322140c37e51918fae1fc28c7c6f509fd463637a8368a3170cb435c51539142270436b91530df9461e4048626a2a721d4280914b8a8e138a485c6f5026a0da243ac90b229621d44c891518a921c3a8a5d14b130221d44c89151136e452438688a113821b5c03c807d00f6190c4d989a30c9a4614304880f1026203441b87eb104214ac2a69186a297462c8a59152a31721d44c885410e1d46261538392a29721d44c885411142270436b807d00f6452c4d9864d230a203c404880d106e213c41087150a9a461c30489a2a30f1a7437c84ab0a02165a8c2c64d0c49460e10783e6a3031fb43ea487590ea242a8bfc6f5026a143c27d4875a2fe22844e086d70a96047c43a85070dfa20f43fb857d0a9a15448b98980a2ff12cc4af517d8aa214aa8bdc6430e1d45e619683eaa2ef20d437e51758a8a45ce0c78538a2e31b0c37e516f83f216128abc4090b714536255857c9143455c38788a10fd220248a6516d8a92242a8b3c07d00f61892194c3170651457e33b80cea27b083410080ce9143459c89e89910aca151c387915f0c8a260446b85390742063c450516b906e3f328b4c60f0df5459e89e89910a8e457c4c0855f22ce14da8b0c8130fba45828b3d13d1322157c8b386ed0e4218a43875167a1ea1284345830122cb1bb4392516380fa01dc8b0c4b508f1457e89e89910a8e01e403e852b0a9a1bb428584f70b2e3f94270515d854e18e28acc07d00ee45644af513da2ae44f4387515b854e0e328acc4b308f1455e2a5890b91420e7c4855155864e1aea89ed13d22a726dc8a8c645229144f689e914ca29f01f403b913aa29b268c8a289b32297190c8a4c8d7228f0e74485514580fa01ec89a513d80fa01dc40987dd2279450e31386f9228320dc407513f863e0f9289ec95f227712dc23c51398932131c067513780fa01ec32089a3136644d62d28626801b01843e087bd20b241fc006825aa26701fc07480cea00f017c4179007026544c62d58636a25f15240df512da25a343c0698db2a25b036c06a8cb8a257011c04d51298ad614da856c0bb017242b42d5868ca24f057409d412d839a0d2409650c38a82156c29b4fad8b66430a7cbcf97090a123c7ca4f979f5a120c7cb45e78bc2179c36951258b6a1b4a891c54b0e1d44160e59104a243100c36941b5836a026a88fc6750e41447603580ce8f0f088c83b878704b1446e37685650e4944660f1813aa22f190488ac6690c751ace359870ea2270334265511187a20cdc1c9510f8776033a886c2f303ca431a7fec1e51ff9442e0788072a2131a3c34691078b5618f2335c66b019d44162478844a1b7078403390daa1ff129c87f4ffd86023ff2881c5ab0be9440687c84d0a11f423c0fe50ff8e3e42b287ec0710e861d9c87650fba1f243ea24bc497099543ee07484cca1f31abc38741b781da06dc04d50e3a1c61d0a87bc033082142b6180868e830704bc8568182853f089c3c8829e8ea7037416f807b056a00dc3a9404b809601ca87ac6ed0e4143ce32182d6a1e30784877c107027543b60e38101025d43ae2d18fdaa1d3071c09750e78e3e0c041e847478e8e01c2872c3fb0821438e3b3881aa1c303b404e50dfa16a01c2864d06f025d42e61ff8034a16f03dc10c505fa0be01c2859c3ff0da541e6849810f072541d637685650e4141863fb857ca0bb152c0dd505385c2403e06b803f057a2122802c0f709951e5e02781b10f2d0db637a836e86cb0d94367836ca0030abc04e484980ee41d2048c0770121211603090528bbf01ac2ef4843809201ca420c1c120b920e680084fa86230b8c188483185d642e2417c48b20f120ae2fd900e904f0204802481d80d6432240dc1c1216520560e09060902301dc85b4443888a110a038c05d00e1060603c818084b3018412c429d80f60a7214dc07b0535060e03c8182830b01e40c2408d80ee023222ac07d08a91066031841884bf018412f425d80c20972099c05f026504be02f812e8263017c098412d80be04b2229c07d08a5023e03b808e901712dc239429f80f60a7a22bc07d08ad201e41c882e8fff20e440347c790721f1a3d3c8390f4d1dc641c87708ff320e43ff47d7908a1f5a396c8310e591e1641887848ecb20c43b247559082)) (q (ReplayFast.packedGroup 6 0x3f409f929705da0b846c386ad1a99230603580651b02136c479870f0c8a0e744604969896612ec4b451e9897647a42598968a54f0f7410f4d1d8c320a1c14085c11a963474950c223108947a68f48065085a10bc211929b1af1495e3759256a18305d410f4453a182114a8f4c423085e10ac25784b3097a12ec93a80c701860194011929b1aea35546bb92a10aee143c27591e919fe06542a592510e1e1a941c192a5877a1c8a8f4c71100ca019c67380691a5a016c03c81c71062359438f8d7b05da172c8f452a180ca35dc2a192a10a7a4a8e3879299818e009c94c52a18a3a01940348d2d0a6a35c41fa84530fa21ef424690271af54a7e3769272a53b150c387413180b60d241758857026133d646f891f048e26b2657d29d195e067c67a529d83460664656529b804e005c2084015802a1f0c20c52998c82118a94bd0650a1e214a94ad2831aad4a4e035806519b210b4668525f86f2497a948c6e30e094a3e2d185b8a51b0c9c1f5528b90da4a26259886aa50f01946aa4ccf80d6333c217843b1c5d333e035806519a2108c6674e4980ce01947245285825604a48335283885e10ec79d52818dd20dd4382527f885e10b46cd527d885e3d2a93dc06b00ca365c2178fa0a4f301ac033842f1cd6051475d5277818601ac0338e751f320d242e58f7321ce3ee293ac6e70a1a49ce035806709f949c61be82369c9338147248ccb00ce0194937c13f19c939260338e0500ca3422702ce05028a052c6f84e059c0a0504724526d884e35ca935c1411cb549a626d870ea4cf02d42655265816a031c2655263a0c21c62930c6e70e0941868308850a4bf1ba4382525d8a8a063c0dc525b828a052c6fb52599d6a1104761525780d601a433785f6a4ab0ef41f452538a8a1c3a928c06900ce0f24927c33706dd49367a3924b88523cfa8fec0c7016a47f231ac6330c6a17ba006c2e1001921161708844a4930cdc1c752478a961382922c2310841490e2528420a48316ac31f523f87fa118210ec0f507be087410b858d02f948f63778722830b148c0c250a585be429291dc05f039e1d728fdc4050da5097e173825ea3a31c4438f8d6907ae0ec20c1c1c70202066409f81829fcb1b6c88d83bd07922f641cb8b708bc31284317840508c50d862b290752236142c8f591d123f6165c831836109ee13847f285e10da548e6227863ea27b44f4910523790121fa291ac37107cd48ce41a92318ffa16e2917c6e30ee61a94381522d8cde48ae3758720a4531b6437c52278dea1b4a912c6e906f21c1a911c5a50b7148862a4859aa43f1bbc1df8724a07b14dc45084fe8f47102c30685b88d8b182436288010b761b0436486fb207a0d0a362c7a310760d0c36286faa43b075c8cf52198aa2486436386c32437188482a8714a43315448cb9208a42f1b5c37c521586fa1c12909c1bb0372013c04e52118c02168c907c5b908e648363ee8802a4171bd427b52098aa2149a903c64b0b521882883c0850106441a902c3050d3d3d167a28d6308523d3a901c7f910454076375901ca0771b9c81d5201896a1a728ffc6e50e0947f635584d0936714444d951fb8aca1bb427d51f984260faa8fbcfcf0e2d47d62a686490e4d44563209114a3e7081c0dd51f18c7a18fc320868e9bff192438b4d9f9c0a37fc0cd8d9ea3cb15048f251ef80fe020c19391d6a3db1c3416c51e380fe02048f151eb8a8e142c27151e98cc61e0c3ae51e78b4a16ea8f2c0850102157c29d51e38a92083c0dd51e1810a02042a1853ca3bf1144313505d80fe020482e51dd8e1a06ea2e9c5d30da5476e1c089b2a3b325cc2678451096e3a6a8ebc64505b1445604280832229475636d91d48e731ce4426473f8e7e0d428eac3510dfa1cfe39f883ea3a709ec1f551d18aca16628e7c085010214f28e6c07f01021c340dd906303791a8618286a0a3971b9c28a8706847308e411d86d2a3931b4c11d8392a38f01ec16f875ca38b12241fa84192182115a8e1c0f9099d123624683f50b9610628e0c0d701c232ba8dfc04f01d60b0c04e51bd8c360ab28ddc6dd0e2d46e607a91b783ae033a8dac0f5236707640674847908e20ca8d8c5a51fb546be30485bf235b3f6437d51a980ce46a22dec5a50b7946ae7e4828ea34b467c067808107250d561aa8382a1b7450431150798d3e177e39d883a86ab075c10f86e70a221c0c38383550bbe0e1c83c861509f613f425191a497af2dbc1cb8bd6a1b3284c1cb89fc8bbf0d5437381d7043e085c2a485110e0e0e4c040818b21b2436c1e880cd0bbd4476230863e8bbf1b9c10f85110e0e43642ef50db87961594390859709f2126c88e435583ae087c28886e7042e152404182f907a21594390859721b60d548d4c06b09f10d5637381d7043e467c288856509f21294390434d869a1b141aa4e1d85c20b9470e45df8dce1b4c27e87030806177a8d3c52308a5429615a90a4a1fb050487e50a5811a429414c51a588420fec4db51a3838e04040c051a18a1a1c0a853d0a7011943f601b80d321f9467e04182f9019d467604e8645099d419602f9064a16b42d414c519b856a43261138298a0d30ba48344777833e071c8648777030141ce02c80349bf716b437986d29beb0b7c18690730531228624e88a08f3f37e46fd84e91be904c60e0879f0261466631183a5052e) (ReplayFast.packedGroup 6 0x17ec148816910f221c6306887090ab00ec93a818303660a7c2c187f30ee2055c41b80651cea1bfc43c817110a939d601d927503060a7c6f3c0c7016a01942658d8e9a0b05a46ae885582d634220b4c17102d2344a408d2651b251e3603480651a6a1374696472b8d9a13f20d9c0c7016a00ec26581b28b931f2c41e41b3830649d406380c500d601a40328d33036620ac6c78d930a06400c21289bb1ae6137c94f85cb1b2a409c34741b380ca060c6c88d5b24ea140426e81711ae60fbc02284271b2606cc10ec0a9050e3542054c06700ca33b40e080691a66088c07080a9020506ce032807700f2214c65d8d0503e206bc42a410385c2016c3ab875d108a1cac82c85cd0b92040c08282590d964a1441986f910f102a603480651a660b840338ced0382031c061805b0152124420b84891b2a096c6c487890f1a1cac3d881011a0a14d48e885768077060c0348067043a3a3c79b803b09ba05c426d81b3102210a44e280db13a23bcc7328223028a41dc4298743050e41ac79282e11082105c12d49d1818e02d488049c589b613744e290f9114b05c406180b500d23ad47798e8104320f8445249c582e2031c06180b500d2134475a8ef3050e3a0410c88a583623c941e9819720a63762408c17109b6140406380c3016a01ac0348811114a134477b8eb9050e3a0410c81b11e520f4c0cb89ada0a63772452c17109b6031c06180b500d622947cd8eb909d63a0410c870f07ba06a494c86a50e46434a452c4db21f1204693a881121f2036c2fd806b00ce39a40a2887920ee1bfc3a1861310661d9c43888731036168c36c8103020a1b2a408c5fb24ea031c05a806b00ce13447348145102221e20d9ce8f0076087479b8183036610a4140886189b6031c05a806b22023b6a0d9ce8f0076136c26e8f37030606cc10e82811e6d06ce06380b522023b6201dcf370bf6060c0d98433102200ea3c3c2eb103100ee0d984331e6e3a3c10e818324ea031c05a806910c246a42688efd05023b8401d8223050e3cb406e82e1114a21e4038878706f60ddc3a1927720d6096a452c0691dfa0b840338e75018602d409e81451d82086410f819703620f4c8078de690c306cc2148f370bf6060c93a8613137621844d685a3253e49cc4e886d50e2a48c442548618866031c05a80690b96196e2658efc83673a3c93a81b3053f140c2828879023e247c1cf88a4836708747478f372006060c93a80c7018602d40358f9909a247f435a8fa51e56496c4dd82811dba0a7c75d8169043206cc87c429f807601ac0348ef910c2037417680671cd6051442080710cb61d0c4e2829f19ea0a9c789525b8bf620428f4c61309a1400e3789272a003400c26e9001085243a69328f8ca00711242208435018e02d403590029e6f3a3c0c180c7016a01ac79b900108921104801d0032183132c7cc500380d613749328f7ea00301ac7a5d2651f393cde0c180c7016a10a421a8f3709963e3279bc4331d1e137421a80c7016a060c2658fb68bef20444dd445388a610622f9c5f70d9a17ca747c183018e02d40358e8f099638d2747c183004e005c2149265082238c270ac2811c2939060348e1b05c2037411180671bee030c7408e0d24b6070440a907710320d143a18e2d20d6439c12d85cb1c813a0606180b52181204680d86fe843b060c06380b5043a132c713421d83061e7c0c180c7016a20440358183018e02d4219821c9b5736ac22484331e9936ae7a484351ec120462658f58801b003420c479f818e02d403584dd09b6493488084bd897a11042148f4c897b3cec21a8f42843b132c7a3418380d601948f481831aae11149418f49043a1374712421d830601ac8f480651aae3d2c0338e5900d23bac25984bd0976030c08a814101fa1e7c3a187450e921d9c3a78733025a3cdc4088dcb1b563a040bc821d035643a47474e81a3d2019403581831aae019c72c8141251136ae03580691dd602d400b8f1905c24004187481180ca01ac6ab8039022a030c033808f1022065c0d1819f1d563a3c1c4821d1e160ad478c479f80ca01ac6ab803900ce39640a080708d5b1ab4740819f1b611ab60d181991b55060e0c1843b088a47a425784bd00d6019c356813d0f3e400c93c84dd1cc605147595003818602d4035806900ce009c00b8219043e06a41ee84111cc63bc474bcf6510623a5a3cfd1e903061ab403384450f3e417c09e90028f3f052c0a2879ea0bf01ac0338e4b02823822801c0c3016a009c00b82190a961044273496f8b4a25a691986fe8d5b060c22286ad251223ce063806b00ce0194287927b02f644dc80148c1a0be206a435c6d70e291ab60c1844523d212bc25e928b00d605c40b48ebb00d601a477c80671cd60314061929f24e61bd4098837b07a23db20c1c4b324ea060c281896e830712cc8f4806500d6360c42c84af097a3604356813d02e205d46688d0d00ca01ac0338ce9038203f40348d2f018e030c83282ed05ce0bac6c38d411ace1c7c2bb851d0712060c68046ad80d647a403280691a5e019c67484af097a030c05a86ad1a1a086410f83dd1ace07341a482eb106234040d581a9196e334403b80fd0e5d1ab603591e900ca36040338ce909661ab46c284391ade1374668813f10d51ab603291e900d6019c67481c11b0201a469784af096612f44b488c119a2))) (q (q (ReplayFast.packedGroup 6 0x2d406384cc87ef031c05a806b1f4210fc22484451f063e9c7cd84df001d0fbe7e89034836302a4035806503620fbc6c08d7f086e0fda1f7c06507de363c211929b1ae90fbe032842b084a4a6c6b943d7908e427a0d8c00d001602a40d8806b00ca0f5c1f78431087a0fde94d8d6e87df0f5c05a80c7099a4a6c2c390f900d601946c284251af10f5e05a80c7099a161c032806b1b0243e46cc929b084e35d21a5c01721c20d1e322870e853f1b8c38142418cf21c8a0d8c06b00ca365c6c184251aee137c032806b1b06365c2188d9b085606c46c8421d8dde49420d8c70f02af031c05a81038d5e1332054c50b001901be759842f1d690036005800d24ea01bc0d880a9131e040c21784290f3e266c303806709ba05c443684db02ae0a044e88e651db20514452415789ba43a2081c00d00de02a44c792751336181c0d8800b00ca040c26e83468207003493a899b0152263c30381b10a021b6437c883d0e7a01bc42d800b018e02d40348065048213740b8886d09b6054c0ab829f0846040c8808d328207108c20b841524ea01942e58771008a040c8fe821d1b21040e11181c1018e02d40328d9509a21ad46a980e10205087603291fd04390a7e0e092751336263c30386d90df220cc7e7883b0f92105c42d806500b61e346bb844d0b96038c6bd82871a960b8405887b1053e1c544cf429f85c20704388871f1aca0d241eb83b284830034054898f036201bc005806900ca34ac2e58d6323fa356c2118854815306c400584dd001a002c03781b104820a7c06380b500ca02a46aa842323d2356a054c00d001601bc0d882410bf60a7c28092751336216c033806502e221b4054878d19ce0d2c6b984830c26266425f86ff107a1cf40ab81c11a390d2e06380b523d102a60d89275001605c403580670de213fc006886d00de09042fd829f0a02266c30986ff107a1cf40ab85fb1336266437f883b0e76031c05a84d107de108c42d80651312103c14086a30152348a120c29f24ea266c03284dd04820d1e6bc842310210a7e217900109ba10a421780c7016a01ac033861309a24934732817110da0514114c9c505023b620d8c06f001a0a7c2178435086608a406380b500d206c432d429f801a49d44cd8065053e400c4c78607068e366214fc06f001a01a403285fb068e34d40d88229a006263a0d8d275133617342e586f9253e20cc8b1899e80df002c1a583f700de17ec223900080df0fdc005834b2536003414f898910da17dc037850124ea266c42d80c7018602d4035806900ce13ac26889990dfe20d441d87fd0e7606c421d84b11f0a3bc473185b9050e05142d182291e463acc422821f039a0f747b241b1818602d4035806900ce39a47ce8ef70d4605141408eb910c2086410f819703620f4c4d645f780d64a0c3cf44eb80d613ac7c2843b1e9513ae93a85011336184c4c786d90b461be441a87fd0f46255a1fcc6f5249d0fde94d800d00d601946b789890816255a1a5c06b00ca0d2c1a38d8086974a6c06380b500d60d1c7c0843b21810d1e00692751336002c284886d053f047c44b839f11f909161228445088e3e8a122cf9908923e72005c06b004e005c00580131c6a10446674013a3d64992007d0f90999002e06380b5001610bc21a8433001e390c71f8e450b16132a007c00b085e00348f592651c7a10cc21780c3016a01a40338df71c4e386c71d800f10da0514706821f07ba0dc47168349125d003e70a837b050e3904711400ba4ea019466b800d0026003c4cd800b19b209063068988801700340328cd70026003c665800b19a610ac479400f80ce0194007851302f5002e09e806500d2331c035806723fa002c66d8cc30b9605d44c7803b8de213f2009c01323d621b4284899a8027019466a84eb23d601940348cc700ce330466580c300b6216c436899b24ca334c9498483085a00ec14f834702d21d7466d873320b2004c2e684150df220f439e8157050e33241408cc50482088c4a0825907ae0d148738ccc8483216c02d83d306e20c3449788fd04820914942401390b6004c4c74347818602d403280e301ca330c66483e1043d0a7e03380651982030c05a81cd038233349538cc280270194665803b00d2331c0338cc100b605a40098cdb0666174a01dc06500d2331c17082871991004e83f87bd0832004c1fc83f70e5e0d2c01d41698b960bb483f87bd0832004c1fc83f70e5e0d2c1a3803b8df21b2c419400f8b1a163c66a842b19a500360328579030600ec006926519a5002e03380651982070406380b509a201a4663806b19a2016c35a91fd1992336c70e80e10922172c0058419001e004c832400b8f7e1ef43b6907f001604ba006c5790076060c0358065001a49946bf400da4ea0a7c9328183007605a4006877100d201946998d8f0b96137493685f68ee301943b88de709ba49949368d928ee301943b8806523fa0a0469345f7801a060c01d81691a0a192493a818300d601a42f985f69a0b019493287718502348a006d275030600ec3b880c7016a01a403380651ab634ac6728d5d1a0a13440e08d6109ba47f435a8d551ac635241f784910b9603840064d0580ca00ec6ae842710ab13746aa477180ca160c3f988370ee2055c68281b390f221c437f41698076060c93a806900ca08fc0d9829f0b061fcc3b8815710aa) (ReplayFast.packedGroup 6 0x30c0cb802300d6000c005805b0d5a06542a081a30e1e4a6c6eb843f0882377c6f0858b001d016e0cb803d816a005c04d400b80d6019400180671aae33a407e800b1b0200f4686813f038204bc837878100b604cc6bf859102d203543b841698b2215e4032806b00ce33a40e0813f03fa068c3b841338af20194035806719d2070407e813f025e41bc3c080b5002e038c0fe81970346026c65b405b80ca01ac0338ce90006355c01e8d0d038203f409f812f20de1e049328d7f01c604c40fe81970346016c65b41318af6060a02dc0e300ca01ac0338ce9038203f409f812f0ede1ccc3b680691a5e02d402d801701320abc0998d4102620b0c25d84b11a9a216c17080b082670194035806719d2070407e813f025e1da484380691a5e0b9c8644131816a005c04c82af00d201ac0328d2f0586353417080e1061d00f60358065001636040338ce901fa031c05a8131007a132c6bf403d9d020f4c032806b00ce33a41ee8d67039a01a469783e11a9a0b841a481330ede1ebc1d98711007a03940b4872f106201dc68081ab196d05a6032806b018e030c24284af090212c46c18d7d133215dc29892a2826301ac032800b0a16360201ec17500d201ac0328d2f00ce33a406180b521ae085c10c8d8307c20f742ca81cf1a9a359c6bf82e101ca0d24242872f07f2215a005c06500d6019c6748143022a002c01e8cb7016a005c04d8501022a02962a584e2807b0194035806719d203f401e87771a0100f601e806500d6019c67480fd00d234bc0618023032a065c08c87610eca1d9c3a8812d025e359c0528389011a1d4c6a0400b8a0244da001c0c7016a1cdc2658003253601ac032800b1aae35542118d5a80174a6c00181310e6e105c005854d00d601a4033806500b61e7c26d85f7102213fc37886ed108a05a46c38d6f1a5e35fc24982ed01c615ec42d898f133e194c4c4840b098505a694d800302621ec420b81710e02136c005854d00d6019c39b84ff0de21bb4422879f102217dc2fd850100d20194247865b02d2108c2bd8d2d1af6172c4c7416980d2019402d8d331b2a172c4c788731376217c0fb8168908b031c062869112be1a3a408c06b00ca1efe6858d11084634323d8c06b00ca1ec46b78d7f087236123d8c40f1af2108c6c9479f801615340338003253604c420b817101861cdc05a821f07ba08640d4806b09fe1e36367838e8ee30d2c65b4753856a0ae46a682791a3d0d2e06380b506961332365c06b00d21bc42fa465b80ce01946738629884633b2207c42d24d904c60328ccf19a5037e2ef869c801f031c05a870d001e166a001c417018e02d403580690262037c21d84410006386477b8efb09b6003a001c4170006103c31485910e1d18a60639267081f000c06f843b0262105c03592691c69055e0a28103a11e01c2001c0df088210ec098806b0206103c0018227044618a40ab82811db518a60358017004a3c5476f82c904a9103e0358e3502ae38da081c0df08764a6c06380b500d6493408184bc8007037c220843b0262105c03580031f3a142c9324003882e1c040b880df087604c400580c7016a0a1c20781030e1a1534035806700b639a47948eb90b36073c0a2885310da000c2aa84ff0dda21f2207c0df087604c420b806b0d4a3ca406f843b00ce04c403584170d4a39a4005854d018e009c06e82e1081e18642e0825b20b2196c91d848b09263e5c7cf862908c51a962ca92648cb721742058858881f031406180b500d6005c01286af0c8219143529299055a02747ca8f9f1e22196c6ee40df82624a6c20b800b00d63cec717840f0a16037a1aac3dd06a9196e30e875281bf01ac7bf848501be05c40338e630cb601bc2bd814510d9196e03580691de2019c73180c3016a087c10c83dd03523a5a207c0c7016a132c035929b02623cec20b8e2f02e2019c73185951d66051420788710a2e21e2207d29b026201ac0338e63082e1654759814509563cec71781710a023e1422587010f9221e4114c83b0dfd04c632d842f08524a6c20b800b018e02d40358229026205c428984cb249908a624780c7016a01a4033805b1c6237cc70b9265099a073c2ca85910d6a0d2c7038e211b42051403b80028263002c2a6865b086a10bc214848f2536105c280806b00d2019c3658f3f1cca3bcc38081cf0e6e13fc37a86ed0452016c06d814510a621e4098840f10f91cde28584168d97031c05a84cb099a164487c465b886a10bc214800b091e4a6c20b80c7016a01ac034806700b612f47198f8d1cce3bd40b884cb099a073c2ca85911d6e051442980030d663c9a2fbc06700ca07140e78cde89871cdc26145cd844609622e4c6530b9d13ae2e4844a897f332c712842f1c4d120e36784fe882f002c2a691a880070374170875520ca1d0c0018070881f05a482441b1836210cc1fbc42f1eb106c67a480a9888a3d1a006c433085e10d47db400b8016003405481b107ee10bc2148433081e137c7c785871f11103e0d883f70152103c21984350852031c05a929b001e3e42207c433085210bc94d8f8887ef02a40d8806b004e005c1fb840f087e11142088f7e881f01ac7cc843b082d0fde05481b100d6103c1fb8fa30882105e94d8f80882b0b9c83d440f8362112421f806b07ee4a6c7c243f78362003400580a907ee103c2c390f8881f)) (q (ReplayFast.packedGroup 6 0xaec2df472f80fa01dc321872e8e83482c831473780fa01dc39b468780fa01dc343891b0e6f1904397c91311ea241435ad14510261f74205847a8d0f1ad44898687228a2412343c68708ea1cdc35a891300f201f4409880d0fd6208434f86490c9a249c915854d0a5623e42af88ff0e5e23d2343c7370d6a244c03e864b0d0e481a39bc60b12091ad632188b3120a0e6447786b50bf617f4304847512421b9490a46b591ea241420586b48e5f12dc8a786a30fba20a235ac643116601dc1d08887073223bc47a89050e1a01f423d87d90fba20dc3fc88290b721a8c36085a3095612dc23a88ff0d6a083c490859f0a021be235ac6150dca48541cc88ee8d4b1bac9524689877e48f2343c80d10421a7a32dc6ed0e4517de00d80310821176e35185df0dfd1646076809e8b0f128417d86330d1515ee25381e50e3e15da12fc22704bd14d6376856d09ed130e2b68538897b3d5c7b1861d1e1d12be1cf83a115f1124630586050c1e322a221c42f01310036006882a848b00346c984431b3100360068244882f1bd427a836a87f3102c6244183806e060a1d9c22305d609621abc0e722550d2e06c848701210c3e36990b3045b16bc01a41fd8dae411c38a41b58bb6490a0d9c63308c506c611990208307034c853807082d3127c29a857682af043484941338a920d1a097c10706ae449a081c6f10bdd030e0f083d080d708b4133403d8d0e03343444017854e0b5a009c7350f11003e03c8101038e419a005c6d90b4648cc37d4003800604bc00592652536019c32d8429085e3992001c12f007a003c0058017085210bc21a929b00263e3438080030282040c28081b3107a1fdc03581328047108c6c840178006040c94d8017027e04b408a80c7018602d4273854b0432132c4084017a536040c001812f022a030c05a80650046005c273854b0a8608644318195013632ba099c5010b0a21b208cc7410e29040e287803c81ff14d40ca40db87120fa2062c2992156471a035c00301fa055a034c7f70b0900f60018115025e031c061806b00ce13e489b929f0aed003e0018065001e00f4034814102863572034c03d0016019c0328ce50866397201ec003022a003c72480650016019c01e8ce5085e1a94935403d8006003c0a0929b00ca000c08a800f1c92002c94384230d4a356a007c065001e004c6ad800b08464a6c6aa40258a32085a009c003022a004a007c00b018e02d4035842f086a003c06d80251b563d7407f8eae804b003c06d80dd01a6002c21780251e36370408c8ea4804b031c05a80250d6a1332012c06b001610bc94d924c801f000c01c807100d6003c94d84bc801f4a6c3a18767001610bc21484330006019c7a08f3f1cae03f4007859510363aa2007c00b085201a4774842f1e7e1d2439987430f9a41ac06380c5016a01ac032802509a247f434986b51e8a3c5c24885cb05ca0c3c83d8661055e46f4784400b818e02d4035800b001e00f4081929b250603fc7a34103801601ac01e800f020606c208cc0c7016a005c0da90fa807b4a6c007800b0006045406180b500d6046401e8175025e0864098c54b09cd04be001812d822a47aa08cc6a5020749942c791a881ff16542654099813210ec2208f9c81333dfc2238f84807b00f4222843f1efd00f67c0843b1f31003e005800300d6003c755803d1d4e026407f806b018e02d422484471d763ae409984ca81ff0a1c75e409980d6019c72580fd022a417c01c8db101a6026413c8e9f20ee1d143b18118813301ac6d880d300ce392c0348ea1022a417c01c86ad01323ac4056c1cd0f0d026603583891d46026415c82791d3d0266034806b1d42089c17380d321be0a6201ec00300d6019c0078e4b01fa01a475081150016417c3b582e10e861e443b3812d1d6200f404c8db10d5a0e248cd8ea28133000c005800f00d600f40cb811520be01a4750876b0e921ccc17080dd016a005c04c82af07360c3201ec06b00ce392c07e811520be01a4750876b0e8a1d8c01c8118801f000c005803900d601a4033814b001e00f40978103015a07040e18e591ca239a47298445088e04c43b58e6b1cde1d0c3a2870120d61d8c08c801101fe09648ea899b0a3221e2081c00b0006052c035806900ce040c77b8e691e5203f40b441038016000c0a580db007204c4081412f807a002c06d8003007201ac0338183026207f40978e5883fb060c098800b088e00f400180db007204bc0fe41318af204c20fec06b00ce0a1c73741fb838207ea0c1c00f0016000c033806b1cd203f40a5815781b600e4460403d801e002c001814b01b602d4035806900ce005c0cb81a3033200f477b8e691bba3a640e08099055e055c3f082c31db63c4483b822305ce42d20abc06700d639a40348ef71e52055c3b588190e863dac3c8838921923c4201ec0030346065c03580b500ce005c01e809b1b4d00f60cb8003034601ac05a8069002e00f404d8dba807b000c07e81970016111c0d1814b00d600f46e58de1050e370c0b4d0e30ed5055e03582e105d60b9c79083891e0904be0e0815680b7070406d8156801f016c0e0806700d60714736800b0006052c032811524ca162c2c3800f02f60d2c0df886280b7031c05a84cb0016000c0a580db007204bc02d41338b220d2a097c7470f01016e2bc800b0006052c06d81fd001f) (ReplayFast.packedGroup 6 0x3a8e1cc8af09d4306c439b4e9983623a6274fc32d0d753a661b88736865f2f3c32c8bc086370cbc18d4e419c822e1a747c6e90c2e3a3a74bd06d15f53a3e1bc87049d1b1b8c3904a57873a295a745ca53073229aa740c7f90c0216e270cc6d91c3139d625586490d7539be02880a094cb0e745324e6d84261662735c32d116d39662d486590c411e161d08af084971e141254e458736391252fc39d14bd395e37987369ca70e8457a4e51873a2c6a725c39915e939261cd839f1c8b0e845744e4380a2026a720c65916fd38f61cb8a709c770e7c5bd4e338b723f6490b4e31880a16d2717ca6d07362dda45bc495116d38ae0c985389c4b12cc3d84e21873e2a9a70ec49508c5386e36b8e198bfe1bea70bc3c90dde1c92308c61112ad385625984729c0f0cdc6fd4cc5998a2f226fbc401093a118a6f9c1952221379e36783929bc31db43924ddf866e0f1c1c64ddd871a07740ca4dd7910e0e6c47747698ed2244a446c39711191d063a084f89b871bb43694dc183ea07bc5184dbb863e0a34147837b00e536c604284e109c60ff408e803493a32a744e84dab94223f745ba472f810a00d4092872e90af215c54b4da78a0614245184da181960f426cdc4d30df1365e04284e109c60ff4866436586e20d926cac80f0ff2488a6c3c4bb0b0935ee065813a98430e5c61040c7866a0d0a013c027018d352e1328366985b0e5c6164d49872e304269ac32305b926b65e589ad175d34ae36f83a70e2d348e36d86fa9a3b1b0437c40c7818e11a2394c3c90e51341637884f699db1b9c27b47298dde1ca266dca7507362dfa66bc603130621b6436884c999f180c9144ccd8c1e1be2664c6530c0641221b4c369198f076c0868194998b0e9c5b74845877a211254ec39f072e2a7a53fc6090d3d274653d839b170925064a08872938b0edc92449bb873e2b723b1c763101d26b65d181cb179d24be4978870933f0e940bf838e90570e7c567481b903620aa4cdc39f15912666406898f90421a724c4c4bb0d39260e36e86530e2926060b9821892e30e7c569496b86fe08624abc6e50bdd25061cf8397153924f671586991c4d24be1cf8397154123f601886e709fe47ec19b813a848b00d419f86d2801b003412248f9826e463a479c55107ad2376640855118d5230e1cf8a7e91831f8c3f748bda30e1fa245bc4a10d75229619282dc9147032410f489789a61bfa445c8470df92216326860903f921f618f82dc90f31934824487394f20e6c5c1487194fa0e6c5c3486d906e427a431c653237521860e980ce90bf4504914485da28e16ea42dc6d71fb5216641a86f890af07c450e4855a2824612429cb7d10930e6c539482b94ee0e6c5c047e190561f82422c7270e4a1bac2c348318dc61c92417c39f158520ae1cf83971115206e1cb839f1535206636b86db16e9204690b8fcd16e91f86442839b11d91f7e06b8848836712840d9400b8bfe002a2e4c6dd0b911f3606b90a48f63102c90847af839e401a3cfc0f31085110e2558442802f190c00b440f886a103a0e5c64d243106160e581848a37082428d479185e646e2188c0e106211e1e031882e8d6b151435a416983be05a207fc1df01fd0d8637683608efb03748e047778bfa45223a3c3a720691a1e0f290e686ff0dfc8e541b7809e06da23dc6312045069e34381a708f6190432187468ed7184c210476588c61cbe1fe84e68d6b063c29d46a1817202ec156803308c511ee0d3847b0d0d160625180ce8a5b129c17d80ce88f70e7423d872f00fa01dc29686b511a514b6397807d00ee191435a89a888f7270c32288d8834f1a1c397870d00f201f403d852d034e153435087770efa14ac4c1847b0fb61fd41ce876b11b2063c2ad8765096e16040f381bb0596025404b8e8b1d1a127c8ce4781896e15f23bec52d0e5e1c3403e80770fd21f6c8a784790eca12ac285859f041e1daa3bbc1a70d0e190c350854d0a5a1c3403c807d073a1dac23d87d51f9e1f8c29588cb031e14f4316916d072222dc1d283bd206a239a23dc07d00ee1cbc23d84090a5a453c3b287718a1626da0d3c687034e1a8635086430edf0e5c1ce88bc8d4314b41cb894c834f1a1c29681a70eca14b4397914f0fb61dbc3ee88290fea1f543f184b70e1a01e403e86a122e61dc432189c922fa260a3b8c39d00f201f4473917d11951a8638683bd0d421c940f386cf0b0a406428081a909c51dbe296876a8edb1b3c1c646a1877a1c9c1f486490d411dae1cf839d1146190c44041a78d0e14b4386850b0b2e16640f3820f034e1da61cf88a2834f01f403b872f095611e43ef877d0e1a01e432184e3022a069c1ce88808ecb265c321839d119d14b6296876500fa01ec8a2918513611d964c0872e8ec720dc37d452d872e1cbc03e807700f614b48b086268ec30ef48b24753841e48823a2c6cf2031189618f909a8a5b01e403e807b0d8e16a42d28475128a1bac1de87230e4a192431288130fba1fac8a7852d0e8a262a397c72f12b51d162af897c8e5f1cbc3a24747873a23723a2c745073a230a3a2c64512d51cde19b83668e5f0e74397864311851cbe1ce860b1186258c8a2880f106e0e7c1cb8893127a0c7c93889710dfe427c281872f21362562397c3bd12ed1a1e47a872f11661cdc48d8687120a102c03e8077096a11e43ec87f90c16)))) (q (q (q (ReplayFast.packedGroup 6 0x128439383bd004a2a742a5870f0c8a2c7a3c6c6a108ce101423284a1004a4054227878d17462ebc5e7855120ce41ac5e0478d8d420094233840508ca128424a9015089e1e3484c8cdb185a41ac1cb8b9c99b742646a44b9d982e423c6134b33835e0e423c6c6a1004a1e3423383fd0a96139c23280cd080a128480a8085089e2c7c53283a520d60e745b190b516a9299681581a921611e3601287848ec73c9c5c241058de616bc36940258d42119483286a108ce0ff4202801f006200cc23284a1092a03340828027202a113c012909902d60ab48b687630a9636c438784e70a02047c3c685a510e241ac7408ef91e8921c65cb8bb1166636aa3c6cba717362eec5b68a070aa23f748338837230e2eca3b1c465019a119c01984a1092a4264202803101964054042844f032a40ac1a983a50ec642d477a8af28ec72bec269c3a114f90096350846707fa00cc2328495019603340428025020a1a8423383fd080a007c01984650942125406580bb004e405422784d30ec6152c6d884e70a02047c10f878d10be41ac36b8b7f17522e74504855103f2295a3c6cb87172e2ec450881f9081612cc75a476388ce101401884650942032c0669015089e065443887630f1a336a269c1050d42119c1fe801f0066009c72c854b1b62139c280811f17762e6c5be8ba7140e15440fc857f09a6299272cc10510a52c1e0d8838c86a740840b8c393071e0be415641058d42009c78d846508ce125425080330062007c84c816b08d204120b5c5470ea6166c109872e820b119c0198465019a12542509099055a45b41fe840507da007c0139015089e05ac2a58db109ce1c3c2808115023e069c84c81710b4a42641ce8e590dae1d8c37e8835106620dc3d0880d0f4a44d4310865f160e0cd441683430486092414c8795212210541a9805f020a1cb2583cb071602461c5814e59a1322c3c5a289fb168f2cbc7ee8b33906a1ff43d141719e761b5c37e839d106a20dc5998b3d101a430472c86cf200e2d1a0b5c46508ce00cc1fe801f0062009c0b5870d1cd505ae39784e709c205c40b591789e371a8423290650d42119c1fe803308ca125406580cd010a408c012c5470b36009427381a90e1e19141568f1aa0471a842338405003e00cc23284a1019603341cf8027202a113c8b185a52336152c6d88501072e440436b876322ee16944069135052e408c3fe87a31809440688086d50db61b4c19b8bdaa2031bf441a87fd2201466e0188195072e2a843b18a990f1b381c1e8878d200d458e3508467003e00cc23284a1073e009c80a91630a9636c428083971826113c61186d70dfa20d441b880d1cb210142278c0f1836461e81090c0a2e712cc2be5163872e2a5a852c39d1631400e306850322ca16ea7c8c337244d38ce1d28390804b032c2a3802494cb1b5c87d86fc94bf1b441c64a57a1421bf2350c54322ea1c3c32286a114ae12be2578a7a94af1a842a1870f0c8a45d43c2c39f14c91a862a185390322295c38786a10c8a45d452f878514a629f4539844f200645523c2ca5f14ae150c29c81910e1e1a8432287850b4a3e441d08aeb22aa14047194e818c8a3a04579840921f6217a801c50121493e46322900294bf295c2a1870f0c8a45d41cf8f910dae297c8b1912a9f23150c29c81910e1e1a8432291751f2145967ec86f89c67183471951638c1a4586205906ca2ab150c270913707fa4602895c39d14b1449e3068fda8d430ef43504e458de21b4a52bd0e322ea295c72251018f463032722d0e322ea3912012c0bb092a166c0128596a1f7140427050e981c24a82873c6f3061d438e322929ca1bf150c866c0592193015427350c18aa21f9c426917d133f267c81f50b58cb2396482a91baa14f0cdc37486d2a14b18347a250998c8a4552847c55120cd41fe1e8838c8ec71b5c2ff87631cb141ee80d9216872b0cdc1ca506f867e0e32836d1ad244541ae378900690bf39642ff885e9c67102c71950679cb241547c24ea59d4a2bd2784ce4514af0e5c1cf8a569d170e7c52f4469877a1c9c6f084a10cee3c242344e459c8a3a2a832c6ed223d417e1cb89ea916f191445b4a61873a0e7c5304b519c4a2d42829c397162541261ce8b46a08f2dfc1cc8af2a04f081c0df50239c0e0f441c690218d9e401e30985ee9df317ec77c500387422bea47ec8fd0a2a13da800cbb517562e447128bbc9f4b0e7459f4fa3966a0e745cf4fa197923e7e1ce8b5c9f2f0e745ad4f95892a119258fc397163d3e461ce8a66916f0c8c45b4f8f873a29f2792cf2516f53e1632c86dd0e293d5e19a882d22ed3d2e1ce8b329caf099472b4f458b4a485c41a87fd101a16ec15b91349e830e745b14f3b873a2d3a58fc39d163d3cde1cb8f2b873a2c4a793c39915f13c961cc8aee9e472de41cc8aec9e433c5c590c39716413c6e888902a96430e745904f1795f63c561cc8b869e2722dc2324f11872e305a787c39718253c2601982ac9e0b05fc1c84efd805e0ab26f9c1951be60e42350d2990c8a02143938de1094219dc35080ce9df70ef46f04ef9865a1af274bc39916ed3a063228af10b4a3a5c57986211d02203a77ac3a114e93ba6374837506cd3b861d08a729dbf168c36c90989dbb0cb41f24edb8de60daa75dc5151ffd3ac61ce8b849d4f0e5c5394b17873a2c5a752c3991701) (ReplayFast.packedGroup 6 0x39434c82e520994b565a1839d175d3d5e36d8f569fb31be47ec91e6a58f102c00552bf8c8e1c3a8fbc6772052476e74080cea11f2cf41ce8ba6a0ab47dc40f4b3f967e0e745d547e9a4e21fa458a502f968a0e745d84f25805e423a58acb151e493d2e1cc89f09e57191c8914f178c2e4852728c7f90fe51fa693887e896a714342714b4f9e962e6a579cb4f073a2eea54ec37d153921761ce8b528e374b4482a871a8fd32c5c3f4885d1ca23c5c95c839707324b5c8cd8ea50aa21144833850d205e2bca78bc7e910ba394496a8f17258e33b278bd2b70aa2466c5c0845120ce143481790468a2b14548ed4e519ca24b0258dc4b308163a8242ec7e91ca2217478b8b1a9e371b0c2944f1787324b6c1cb8f1696371fa472892bf10bb4b547958b1b10ba0e7478b4b1b96223c6c58d52db99da2bd274cc5510b4a193438d8e990e2921761ce8b808567169434f82b30576217496849898c16262296cc39723354b0e9618b82a5af0e645908afaa5ab2c845c352d38372408c06481d720554b462d286229ca3063c2a291750ad614f423183fd1ca147268e48170a59f0e745a552cd872e307a961c39d163948be90186a296271dcc25388308fd31fa41de854b0a1a1c3c91786468fd32c5c96287e925862c4a965c54b2323063c29e5177a32211ca3f4c7e9257212cc205845108e61f643fc92230bf645da3f4d2c70fd14b262288472a58f0e742a58b110e1e12cc22886470f622c64751c50d205d1fa65bb854b0966102c228870f0f6211cc3238b7f0fb640bc91687f50fd12c5e58b83971d452c5e58b8b7ca58b33b475252c3872e436c7914b13a5860e7486d8b12a587436c5bc52c19e564afe1cc839715d93cae7958b78a57b200c3e5844ca57742cc20852b9872e3a5a95bcb11073a2dda95ac4fb09fa128c2bb52b3896a11ca7e9cfd30df949b606584ca8fd3140493647e78fce1fa441b88090df61b0431152b185f6196a957d2a10af94ab63758722a5570e6450d52a9893e1192953c64d1cb14a8e1be9178a5431fdc414529fa49e4a6602981bca52f0e04382529386f21c22945c2690be94a26228920693230e4c4c8838ea50f194c34f4b598c9a1b7c38a4b2987de2d6459484b720354a16307909ea0430ef4810527b87a240aa93cc49f08c549de71985df199d49d61cc8b64a4db15342be4f179e2e3c6c74b526b84160cac1f4526786ee410a932c2250e5a1e5414c525b86e6242a928c6d70aa2140c259901ba0361bf2927c1b9037a03a404e436d826a0db2926d16d03621cde1db86f50e6d492625b923d8c9a1a7291dc04d051d436e2b691748f17436c37d4763963e1d8a1d7c78b075d48ce19a86db069d3f9e8318fe6a4631b645e14d91817a3642914d06b07194866040802b02e12fde36b86db0db22fda908cbc90aa22e7a905c509140947fe24f84a11d1947f62288e979d2e2baa8f4c5a90c96188a8e8c39915cd472e2be88c10a55471e32686df203d47067c58b74a37b152c72851b989661a728d6cbc507de2f248458b9ea33b12d406f519b95ee0e645c15199a0460e3c0eb81b8a30f183c5e249ad978e2e8c5ca8451135945de286829ea2c70e3c1c8808320d544060408083072142d605980bd043e4172851d06b006a423e0c58170a0d70cf419f8034a0cb020403f81bca0c3087c0dd502187220e3c04186cf204135ee80a84651af613fa3a2c7451f29409e1de83e6a04706e40de80e9043d40861de902b0722400617d87229ff3101c01a4b07866e0f243778b0706dd1ca619b872907921bbc7cdc38d08f61b4a7cac3bd0e493e2e36d87a89e8b0ff42314f3b8c9a21aa793c45103960e745af4f1b88a2072a782c39d16853bee83087149df3037c90b4ef58b5219648cc91ba9d4311cc8c8857c9d331b0c1d286230a520a5c7824e8184160fa2735c11f204d396683c909e9ca314342704e338ca6180c34e4e258a1240cc51a4d91819207948154c8f8976183c06f909e96a30a5c7194b15873a0e5c58a4b09876e45b437a8e98953b18548ff4a658c2a3fe2530c33707920e3a45bc33707920e32422c035067a0c3a308d16d076e3a82013c39d004d11a6307860d191d10164228efa87df1b5c36d8bfa82d70b94827402796b2428c5ae4025810a2a74013816b004a2a7423284a1092a0fbc84c8645116e1c3a1f7c02507de2a74233840508ca128480a844f08d22f1c308900088d30fbc0128a9d08ce11940668af517562e7c1fe84a1092a0214752846917921b5c2a88e9f0e1a139c27085011df2485c1d0883314ee3f3c38c83a514c922de2a5881a87df2a7423288b707dd27de7c58f9b085236421f7ca9d08ce101423284a1202a009422783ef13ee3e5c308839d16922d4459449f78d4232021f7c025153a38942348fa514c2119c0198465019a0ab48b683fd010a152c273811f14ca0e941ce8b5d166a27dc584855107de3f72712c02519db0e5c7284b9d94c22e7266dc6490d712a762a19175004a1c3c3228a9d173b394c53b4a9d8a861c3c322917514c11e361cb8c1a804b0094397cdf70d4314346764025810a1a84013802502d7151c7ca859b0b2e14642328467019a032c0198031003e0ff40b5872f09ce06a43878645055a05c481591110d9e447a012c025089e1e349168a9d172a2ebc5e08e2517712a7635084650f1a)) (q (ReplayFast.packedGroup 6 0x1fdc3db857f0b0a15342a9854f0a3e18843248727074a41341ec44d59e460cdc93a90330b4a0cdc19981970db60e6447588ef13fe3f7441a883d101a20b43fb84d709aa15fc979857d03ee07b429281810c4244d43bc848705d202c226ac5a50d9e1f4a1a9c2071d610c3e31092370a550ace15984d5163e152c2d2821d066e1fa41ce8b0d11be2ce41a988e316c6154436f8b2d1e4e1144833921b061e2d521a9c7e9206627e446f821d0d9e0ef48108f950cb602040c3854d0ae619248fb8b5f0a0a12ec9578988856708743f484d517460cdc5b9891f12462c7c2a585a505662f3c2a886df135a2e5422890671782486c187c64906a6138c273850108120c3a1a9c54b0e1e0cfc19e86d10d9e048c01a841d06a617bc1c381a90d620fa2159c21d0fd22be449186cf077a40847ca865b030e15cc32492e50c160aca26ac54b043a0cf43f49175031e14f42a6856b0492048c26a844f0a9a152c1ce88df1b62140458d8b2c89ab113c2a5891f1b62140458d8b94861f12cc75042efa06642d42a5833722ea063c86d856f25a649ec09180b9043e02740dd42498a961d9210ec21d05de3e941878b09061e4bfc43385a5043a05c4177839d119a233c5988b03168a1b6c19a860d213e20d441987fd101a20b43d284d509ae09242288b2490cf0bbc10e87e91e090cbe37886d3045b16b411642ef843a2eac177821d065e40cc905432f843a1694177832f0dae1bf441a87fd0fd71e8c5c5479588121382197c21d061e4bfc5d8430f843a2c52177c21d0fd22eba10ec32f043a141c28082ef073a40cc792921910ce152c27184e10246102400589f50de20c3a10ec2ef0fd60cbc10e879519da0e742a886d70e221bf45848b2996ee2ca23cac21d05de33b497f8f9e843b0bbc3f5832f043a154444287951d4b0e7436b86fd0aa220dc5bb90c111db11445954795872e1b5c1ce86fd106e3a948604373876e0dca396cb771fb9087617787eb065e40cc10e92ff073a27ec58492ff11ce23942d28b0f25ee3f7426a84d7106a20cc3fe880d0f4a09242288b2e849316943109135052e0ba41c683a52466089c14c879521221cb420a82490bfe452210ecf2105de1fac19786ed043a47240bf839d0cc20e742d286db1eae0e5c37e88350fca2034476852b1d4b114458848ed8dda16943e9c54d0a3e3e8c3104661872e2bf2177c32f0a060bba240c64d25d10bbe47687eb065e3a947a082ef2066282a177c5510dae243c48990b1106620f441b899f1f9e1fdc86084d5207e1c542bf857d09020bbc0fb81ed0ebe1f4c3d58660a1633f745848b6e933f20d441987e51f9e267c2944f4191da3a9497f8bc89d4b40cc47687eb065e3a945848551110a1b5c8018551110a1b5c7a08a0d1fba20dc86090a388a22e4a801cb711e832ddc37e4ea591da2c242d288ed065e4bfc43848118c1a20425bbc833107a3f3c3fb903f0afe0e940f390b086e70dcc1f348ed865e23b42838b771c8340cc4f44b77865e23b4283903314af0e644ff48ed9d4a1fac19785a5206623b457489e903f22ddc10e8afb0dae154452b4b7795ce3f3441a87fd0f462baa476c54b0fd60cbc90c90030e221b5c2a8888507322e0c4768b770dea3d0481f8715074a1924720838d020a381c0d890a306de184c09185f309e2138a7a0c84d106e3d025bbd03313fe2d947ee8837218211445bb50038fd60cbc801821d1e41400e78a86ed239205fc801854d07324bce81989ff16ca3f7441a87e523fa14aa801c3990dda40cc2d289ff16ca3f7436d9003106a0adc40686231f471924390488b8dae222a7a0c60d242d1fae0b88fa30fd62c247a052e3a5be16ea7a0c5a51e8205c4819832f073a2c044f78fdd106a1ff4960c7a316453d063f58b0902e22e7c2d2903314060cbc5b48b079fba20d43fe87a3171122f6171881381ca413a308c3710c211ca61b88edc847706a41f4421d843a489c2a586f5243222dc58392f90e5208ec276812309c242cc85147eb82e24b0238dc18f25fa45d2197c7e926022c7c58492ff1e821544197871b02fe0e742a88b5b161a169436f87eb052e0e341d2871910961f94979917c8fd72cb422888bd22f91c6e1c7839323920e9414b86d50de21c64425839d101a2d6c5aa865925a10cbe97f8f410aa22f1c5b986df065e05fc3f58297071a0e9438c884b0fca1c6a3f5cbc725c6204c3f5871b972a11448be432f978e0e3c1c991c9074a0a5c378832f0e354b8e5e385a525c6189a7a0cf41179d4c063f4817125c14bfe1de86ed1f36196a970d2e1167135266a48ba2a5fb15bc4c852fb8a02138a97cc54b160e138c27687288cc3115425b846b0016198297bcafb1eae2c3a97ac3d106020bf42f952f388a22cb2403c3350dbe201a0b8c18f02e2063c019854522ea4bc62b584630a793ac61bd9178963f1fa47588b1ea4cf1bd493352ef873a2db2976c7e925d72d341ce8bb8919319241e98b3511922c048fb86db166e1bf4304883510763f64406873b04864b4434e869f01ca37d2974c60905653ac61cc8eb0a5cf153439352e5923e47dc5e552e388a22e52758c7e91d614b861ce8ba2963f2c7c57c47b98cde48b435c910d0d6d1d363dc874ca5bf200411452dd8ae61c8296dc2b125a10ace15988210ffa20348f392d7856e4b426cacd9525a1031616f80c4a09b) (ReplayFast.packedGroup 6 0x443a45dc187072122c63219150915f025419282d8910b0df44d94871874a21d241fd03314210e9e30483a71fa91fae37885f0840302c42a482010e1e191c05884ad8a92478c107850b0b3e166427084c5098e1acc124929b095913567328ce7085e398a100c2010162152426a84e302460cdc08f84e1067e1b3c20883fb07b313f488c84f68403135441f87eb09aa02c479583d90dee15248f590330246080427083830b3e104487c8fdf07f63d84433cd5d086a3d2241fc0b10a9247ac37a812325761382416c5a50f45204e36b86db17fd1ede2ff8609177d135628580b087b302c42a487b71e56204c367833d066e138c08f812307b209541c18ed519ea13546d88f53232220b45ad8247178d20b622892e0902702c48f581230a921edc27087630dce4aea100c20103522642408c0b9016e0f423f5c0b10a920d823f4c40720d5135626a8b2c8fa7131426391a48f6f02c428b87628ef31694310472d8526012c14646cb8c023272358cbf70df119861db92348cbf0e5c57545598db641b2295d2d9258514a63269079242d147e1e4911a8a37159491642b38aca0acc88d44d78abe45d226ac247172912b606783b907d112061de911a87df156c8ba43d98c2e1c0a177c7fd131d0ade10483548567152428889b30a36166410683548493061c6c841b186fa0faa0b8c3cd030e0e3a071c3cb20020e32058c027211e009c0588b49073a2ed2058c0b10a0609240d880b1004e2d3c0718af30aa205c2071c0270162038c19b854b03621b4436783bd2042196c7ca870f0102061c2a685730902079c2bf82b322d61fca124c54b0362038c19e86cf0162009c0c7917521b614f42a6856b0492048c28f817195e61b5c37e883316ee3f3c79d92cf176d038e05880272066038c01380b1036205c45a792ff15e6154436b86fd10662ddc7e78f3b1d4a2eda159d2ef160906c60138b1681c7141c4f9839d140d02c69768027804e2cfc013854b0162038c28084e3023e06c410ec39d0a1227c20d8c54b01c61404271811f0162009c90540e381c602c42d28027043a0cdc1ce8b030db61bf441a87fd0f462c92071c0b1004e087419b8b6b0db61bf441a87fd0b4a1faa058c7e925aa009e3f480b10a96009c28084e3023e140c2828a48804f087405880e303620acc19b82b707de33b41ce8b3516ba154437e8b77004d0ade10e80b101c606c42a586d10d9e33b41de90211f2a1c3c3918081030e1534253848103ce15fc3f98003106e47dc23486fe85670cdc0c791750a9a0acc1f786fd05de3e841ce8b288567408467641b181c602c43f48f9681c702c410e83370fd22f1c57a80e3179206c49088399170240cc50590b116ee46b20d8c21d01621fa45e3854b031e14f41779033089e282c85888350fae2e442058e1481c702c410e8af50fd22f1c19b8b6f0db6244448a86cf07322e041de90211f2a1c8c0c3854d0ae647dc3d48bc48163087419b86d10d9e0acc0d883d90162140c256839d09aa1b5c0718b010aa2221437e8b771615038e2d286d707a6065c7ab86fd056e20d4419883d0ffa1f944068fcf0fee4514960855109ae1564435903f0afe15f45bb865f0386038c46d87570eea0604476852a89ab40cc2d284d48a43194482d44ad8a960ef48108f950e1e1c8c040817f030e15342b9839d119212040f3857f0fe21fcc3f2883722e214a2240c3e907ce0bd4354868b06560a1c36580ce856f1b5c37e8835101a45144198fcf10761cec3f286090c9a221474c88791cb21a742aa8557118e0eac40940b18566140c10e8337056606c41ec82b7066612045768afb15ce154444280b089030adc81983d903620acc10e83370666148424084ad0dae400c058c6d7206616940cb8661102220d4419883d16ee1f944168fcf0fee283448d891709ae40fc2ac857f0756070c0fb80b10ef20604851852a8cc3280c3968ba0895b1694256448189024702290d0330b4a14842a88b69160e280a290c5a510e10ade2a581b10566087419b86cf077a40847ca870f0cb602040c3854d0ae6140c15b88b115ce47dc36d87a915ed0ade324808125d20adc1f482f50d52246419580ce856f152c2d281e7035215fc27387f108121ff440685bd056e188a25ed2a91af50f66159821d066e0cf4367818f0a8a45d429e856b0492048c25e83d90a3f14049398db087b3063c2a2853d089e45d42a690db0b4a0e741ec903309ab27ec5a38b0e897b45d40c785450a7a113c2a690db0b4a0cdc28183d9206612b66d588350ffa1e8c5cb43d98dae1bf441a8833101a3f3c89a8b51207d06c6159821d066e1b4436787e905de40cc1c183d9095a3cdc1ce84bd0cc21b6c37e8397164220cc2a88fcf110a3e1438a8b1d03622c62256d033073a12b425ec50720bd12b619b839d0cc23cdc1ce90330b4a065c36d8f570dfa0e5c26b876f106a20f445d89eb0fca20343fb84bd0afe15f40fb81ed256e114425686210a5641a489a44bd866e0cfc367854d0a42147c31086490e4e0f341c3813b20ae3a421ecd033066e1b44367850307b23c8c25e8ae915f62b9c1d38551111512f67918f150dae1544240839923362d944ff8fdd10663f3c7c28715208e06c63248613020617c480a81b10c1a12f21ecc5a5066e0ccc26a8ae915da22cc4578ae71c823f3436d81f9106a20f441f880d105a))) (q (q (ReplayFast.packedGroup 6 0x13327a2c4951e8942860f38c2ca11f142c2cf508d844a0ac46fa5023a04607540dc4c1980924042512d08d183228940f88aa0a11b423456481ef147542360fc81f513cd121e24984870af9420e2498664a0cf412c14550618c8a0b5a81fc37b1db940ee32a85550e293f7e29c853d093e0ff446491628987150c2614f538db243aa70dc39f15d5197e32f8b2d0c1a2c9a52ec05904a9197e52e837d0cbe2c4252ec5fb24c126062d6841d0be9226e24f8460912b12d420588718d3a480c2dc470b952a226c7a9906710e22b1c385889515891c2e1be832d0c2e4a8c76e870b052a075c07789809133102c2dc48959582225418f9000912b0df41f283a510c6213c81d8abe90e3419c5608a951136297456286030ca6226444a8abf10e20dc47ea8fdf1c322a0c1d683ab20c121c655f8a5d10e22b1252ec6450c82297455f8ac30bfe40fc41a8e1aa0cf226c8338a952106226a81fc7fd207e479a841cac5153a2b1c36b8a71157e182484f839d106a20ec52e880d0e76190c5618aa520fb1934836877920d311ac34e48718dae182484f88331f9e3f7c52e831f0c860f944388ac29ea72a5411f8abf1ea62b0454e8ac70dae41a456291af08162a92834cf5315822a7456386d70c822b0c2d291269ea73d4c56290678c8a40027a9c5a30dba194c3bb8fd30bfa1ff41d28fdb10422b1c34f837d1ea5417e2d585f0917b12140e888bca09b201442744eb89d61be281dc6530bfa168c400880512d71cec2dc85c908461a7244dca9512d620ec419873b1f9e226c54e837d15822afc81d8ac50bfa194c431904d0d3d40ee1be903a9137226c55f5057863e005a44dc89b200141361d28f52a087117c29b489b952a410c562889b158e25ac4198fcf10761cec41a87fd063e415c82f904ca0c320cc7e7883b0e761a744358b7714fd417e3268808a0af0abc36b8a951132225411f85bb23ce168456182a70e6245b43248a830d3a21ac38b8a7f03a20eac5bb504392d620d43fe9043158e184c56085a30f462a92826c0171585410e1968ac70dae25ac4198fcf106a203435f86b90c921c5c1d29001065a26641f280f706f608640e98391052e0a9c9688ac291372b1c36b896b10663f3c41a880d1136000c2fd8abf0bfe18245608ac5065a1afc35c86490cce19cc38b8ac3074a4b4414b8f70a07f091c5385003874a0f924b5c96b200329747efc39d14e13dc61c883e903a63b524b5c31f157e25ac11f8fdf1ee22b1a7efc89b00062a741be8ac107ca0fac1d281d71fa62b1430b86bf0d720c0476a4fd390c642343bb496b863e0b747e98ac706fa0f941f580e903ae25aa7e9cabf1ee3183484f4b7781ca121482748098b4a20044048f710b75266619383e88e73266431045cb80b22d1a057c29705722dda033c06722c6043401a40ab8b9617147a640a78dbe1ce481a4015815e02ac053801480cb03cc03281e52105164624a85910136007c028801708c505860ea816104313f0633486b89f7719a431c4fb38a8614e27d8c5ab0e613e9e7d0836e9f4b113c31b4fa1874a222a7cfc4291f193e5e28190a12081177e2ef86fa9f0b050409f8d149ef31b44366836a9ee34b4411f829705ad3d7e32283270d713d4e18283e49e831cc41538a5e8e63190c8ae43b384461cc41d94f2b8dce3caa5ffc64117fd33562a08cd4831b15140c64f398a861382246c5cb091a41f412e4f37864a0c540674f2b8a221c0a793c6eb1e4b18543814f158dd61a143914f058f72407276ac0f7212d3b3639182fb01c60e4408881949d9319d48af4ea59cda1c8c39283e71d430f9474cc2f5236939b61e183c1019d397628c8e6c86c3151c1b04e299c5235740a08e5c908f211c90b4e918aa240d2452c0951149399605c80bb0d19398e06480cb0d192da6040807f16d1393609b84fd165213ea720c13706d5385636792b49c1f039c04e4df9844206fa6dbc20f22f135ee2a28d7a9b57248c1cb89528bd317a43694d91841e44ba6bdc6b50a7a44a40ef80ce9a271bcc2fa491ba0d6246a67ac54b20ca047c85a491b8a96246c01a48a38172228a277c4ef224133be01a818b22c5246619b8918869701041a54ced960a1aea66ac55b0a7130b67028d0924de332a5ffc6670c712dde6db8ecd056a3b225b4c0b3017a41825a3c085168d05a62bb816903ca0e3a5aecfb11f661c4c7b8418d831a14e2178c2f105ea18e25a8c0b724d92d265828b0083b7076c086813a968f0ff401a4b399672383c66a81451bf12cfe19382dc96732cd4677814b1c992cd609f81411a251fa636887e896630c043484b2989461082590c545031a4bc42a286b50a72118c0c682308313062429c491b923604740c581130372058c8cc4b018d7e2c0435c473f8dae1cfc81c4b1f8de62ba43694b1d985a2f3a58dc3fb24892c667d3927f1f7526264c48f5a961710b42238d5695d30ce45744b0781961082279c4f30da52c1605c80bb0d212c0e7e18f790e263f02580c49b09952ba619d803495cf126426549f58dae3f4a08cc6d7023126b60fc898e91db23b4811498f896616124c4cf5f0e263ce248fc6f506761b4a48dc54b006a047427149198dea410a3d3c7a71099042e08586d2922f02ec065821e91db07640dc48df821206ea46dc7011e7d233e04a81ba919b1bec84f923090db21b443548c98772) (ReplayFast.packedGroup 6 0x34fc6ac80110c3a358a008c00f0bf64a443ba89ae801f04fc05783bd02ea17ec0c086eb0b8201fc041808100c6003c00a826904de0b54008871f12ae1b448e4401180220204080822519ee036469241018106020467d8d4501b31e1c3dd818480c717ec14f801504de0e0405e807f00c632d43be80e50eb232ea031c0d701b203546a887591a0d005637581ea801f17ec0418175002a020467d810100fe32cc1fa84890dd6170403180bd005207ac1348d17070200fc09d800f19c107ae2fd85b6820317041a2835906b617cc670871f02021ebc6a2401582ea0fd424485fb053e14040c086eb0b8200542db40c58da2209a00ac063017a01fc014808301020d64134838104de04ec16a80c519fa32d468c8ce3007e003e0808015001d031603f80c5056a0ac465840c5817a00a409d80b310d222fc45c88d5018a08040f5812b042e337a0bac5fb053e14040c080bd0166021403f80831972350c0ba878904d2348454e838104de00fc11282b905aa353c43488bf11aa1f340f78201042e343a3c4c083010a350c0408d030b8201d42fd8d310be60b9c113871f220a362a0bac08500fe32e405e80d9225a36241ee81750eb102be2fd8181135e271c05787758cde182c4e540af80fe020c2f9826904de0b5447180af0eea18746598d17057a34f23baccbf1aa60af469340af810a01fc0418cb9015e350a0c0c6eb0b561f2a09fc5fb030204fc6ab86f100fe020c41386d10bea09a41378d1f05aa449a09fc5fb0dca1c1437280831a8201fc2fd8a9d070216dc1378269027e353416a8d1f056221a22dbc081010617d420ac6d1072504fe05e802906f20e0409d8ce901063504059807f0bf609bc1348d4d05aa347c15888d50b6e35bc795813f043e34320c0c02d003206042088414827f04fc0a38cd109ba360220ac07f196e02146be8d6f08de18044ae41c78c0226ba0c0c9bf134a020468080831a8202fc05e80b3005200ac2fd860b13723a3c13389331a5e10543c487751aae0e0443b813b19d20d2408081c71ace0d547958d0d132607c40c042f3a2ca488a161c2c305e60e4c0ee80cea45f48bc1519228a45f00d40c99162a4330a9c00b921185b603ac04d48958c162252903c56d21e947de2cb870d0d6d476e077804aa38317e430c47b78f6e2ecc3018bb6a13b427439051b58ffa16fa8d6c47d241a16fa8ccc18f138943de79b91daa0ef083c2cc5069854e45b27c3c70b1591096e170825a9e233c445d74f0f9e1e2e9a7a5c2131d613c1601285369db315cc88f43af872e2f0212ec2eb06920ebc12e4ea18de60dba187c451061d381e3218b138b5618e23c5c5a90c96180c3c54a3583a642f2518c1d903a61d123a5c3bd162620c43a58772942b0e2c7cd49f186fa44fa3a5cea1204d091e3259069240d009e3758a311e0a28dc0138a35147218243a58247143519963c18664848f0dc45028a15073a20ec4f88247254928d654e874b1435091e39d8f05146e091c51886490cf229fc51a83051011009e1238027146a19e42d586390dd6381c9528a1a9c0f0a9c7a549df877e44fa013ca05004e27c41cb8a1b063e25be1de83e4804f186c51882af004e46b246dc61b08a2119c7c3474b872e2812380c2a30725091e3808a390e961024513870d0dd62814123850109c6015c208803107f6381c1ec42479e0a28dc25a8a310c12236c12389f10c8625bc51a48db94623c1451b86090b7e20043fe883b10420e5c50a88db0d391f2e33c85ee8e031d2c513870d1e0a28dc51884c90c1612d43e5805700b2138c50287010c2a0d0471f486f8c921a223e5c74b144e3c14264841107f60ffc38687cb09c63c1451b84b514621bac502886f13be1854945929093bf3c1451b8a310c161c0677187011da521be305824713e2190c30a8a350bde169432488948f97137479347c3803a43da3a5c6eb10de000c3a5801d006616bc83586d28e971c3427084e71e0a28c43e5874b023a1f0a46dc6490d12286a3e5ca27146e1324205860b096a236c7c6474b8e1a139c43780030e9600d409187c3940a0e7c4ef474b94623c1451b8a390c121bac8cc8643146a169438684e10a02289c2e083ed0b5a132420584b50f46225420e8f8d1efe200c3fe86490c9e10643e588210bf209b43e1844d0d463b643a580dd20ed3b665138a370992102c25a8ed8a35b0e844ef45818b0217ca782c00310de184c782864513e240741de92aaa33719e4344519993e20e745024a159a4628528c8c0ef04313a662538e98a2e348bc2df516b8dda15d4392510f8dea04d427e50bb8aa221aa707c5410a920652023c0471c1d42468f585470a1639fe02b84e097ff193431141118c860a9c1c8838d0da2044407f863c8f3b129c88741a38b562ffa0ccc1a31cfe066239ac78921221cd43ce90baa2bf17f432986dd203d44c63339130a2bb020c17d8ed48347068c0cc51039fa6294278dc03d0d16129c3924e0986e209941464e018aa23f3c3f18f1b0e2936be73687249b47165c07b85988337066c6d14da98d1a440c347419b9c12066c70041999b5e06646d44e7f833e39fa897c5df0d45449e4d788e3048e248a88dc0370fbd443e180868c8d67126435950f9805e0492875c02d082138de71f842f1c6d430624f923e80b700dc02d46b38d6603e426650b18116238a851c0b70196)) (q (ReplayFast.packedGroup 6 0xc9c1f246ad8de6352a319c4150876360230fc5ab0c3117d69408ee904e60f922f6c645099917a62fe85a310e117965de86031789178e07c8ff28bb3143c27145d38c96181434e45b78c86381c16b86492409164e30685be8767190c153863c85730c048db40fd81fa0d241d942b5856a3c1c15c8ece856b0af415a8eca8b0f00f434784a10c7914ce001915c836b0fec0da45258c860b7217ac0f905e909661a4825889bf17942f686d2891f178c2f444558e421b3431b42f585ea425a229c54709cd0bee8599072855b0bec25086330b0e118c23280330a660d1c156443d8bb2174a20cc095037d105620a8d75085e3e2220ac4230852363a0ccc1991b3d0fd64ff839f13b101ae0358294872b3f345f9435f8292053c0a88dee86b304e416fc6f509f506262a2818882e705cc16d429d8cce417a12fc39303ba0e32115c593200908967f0857b07d1085e11f801683d710bc2118d7882eb27047fb400f801e18344838175072e251a0bac90702ea47bc1ce88d483370994149415f803200ac12a817302bd06060cd839f0301066e0cd8888838f12dc2c2419f877a44020cdc3a1116906061ce888282eb05d4007860d135505d6307800e82e70064015819a80430394846401187ba4402007c181001e47844c2400f830236ac007818102ea267406080b3010a020400891ef13960c7c05391d9138d00460c08010801f06040b9800f02ea0082053c07f01064342010c8a90a3a267406080bd0042021403f802d0032020c0408923015e209c8b190b520ba24dc19983a5077a0f7c1ee89d30aee154481a80a71e3a3d546e88f0d109a468c15a8525100e1dec115861f21560a720b9c51d0302003c43d8175133a030405e80b300fe00a400c8081032e07c410c81c7138e05cc4e985770aa236d4742819f024a38420e3c181001e21ec0ba899d03e202f405981970432071c2288972838f065c042807f005200640408e83024a1e4a0cdc32304a9003e0c0819b0a9622a4386897323c226140ba899d001e0304059808500fe00b40408421099612cc883850f138e114474d8fab1bc610f40cf88db09be38e20cdc181124601fc040839f072e22a48f9895282e7060488a89af139617f44df867902e506060078019005a00ac0148181248906162868ffe83031b942fd91a082eb17ec795817482ef0c8c35c41759b56478c454839f124505ce04280832481059636786d10bdd058e11f82d482bf01fc04191d6827f0dec88080c1017e021403f80830102478c103917923ba0fac18f83bd01620316884863a801f003c0628923027e0e7c454413f801e03146d58197001e01fc04183d3220241741ee83df027e3c2c78c8dcb05be0ad488d413f886a003a062c5fb1d760312081c0bf017a020c04080af07a20e42062c0c520ba17ec08180bd01663cac10f40998bf610d404c40c58bf6040c05e80b3042e0312081c0830102379c90a41018dd24a4a062c0190052049403f8081020210d40624101803200a409285fb10ca22240808397111d040605e802925020df409d8e04818b1ab40cd401192460e74471400f81660064007801100e603144d78083010218044df860b1396440408086eb0cde10548034101817e02f4014808301020f441c986cf1d62057c0b984fc81b302cc00c8072818b1b9c2fd8705018a02cc00c817700e503162fd80b300321c241c08072802303640088083010203141ca83d3017e02f404180812221031604089c512a50046041808107920e52007c011001e03140e380d98bf6497a062c5fb24be26fa057c337104d0046007813f017e02f42fd80c501b200442e389bf220248541e84011817e0304041808100221a4420a80ae802302fc0158267010a34c40408083002234ec2e189b5082a18fa06cc0d90b8e26fc2e385fb25220df44a483971219036605f802b04ce00b400c8427082234b2062c6cf104d02be06080bf010a020c8f840119a52187469d400f810602046f3800f015e004409384fe801f0214040853f001e440406c85fb018202fc05e808501060204869870d0a8a1bc40809109018a17ba080c0830102105405e85f50da60d7c97a91ef153a238c1d088a881b3021404085410a79004600891e1015f02bc00780c1017a15dc378850b09f902be00780c1017a00b400c84ed23c215dc031c54708221382008d101001e021404180810bf6004467d8d4319c2351429180d880234404007808500fe02042fd806301b2004465c8cad0a4632f2008c5fb001e440406c80bd010a00a404180810022362c05792f5072604ec1bf86cf13a613dc2a88513133902be042835b1ab100462fd800f220204fc00880d9017a1bc405785ab220e17d4321836325ea473454e90b11151036605e80850052020406c92f502760dfc29f898481b3021404086f306b614fc3828984802304fc1fa84892202003c2e0845307ea12242e085fb00221f4422a861b015f0fd424485c1018202fc05e80290106020437884190f82416405792f5072604ec36884f7020605940b191790d1900461fa8489002102be1a2836304be33e42918d3680c7170409f8085010233746788ceb0a46123c1fa8453010a33ac03f8cab005a0064237841119cd00563798014801f020c040800f0721005613285f50da20d9a008c7bd0831003e2fd8181001e4a444e380850106) (ReplayFast.packedGroup 6 0x108c2dc403f84922f1c106837d007e206a106c24913662f1a01fc20d0a9209245e3803f0a9a1abc5e28f2b0a22159430a859f17922ed45de84ab22bd08361248bc70dce00fc2c68249178e1c0c2fd8707041e2e04106854d0d5e2f1430a8379177a2ed415982b7179200f4662915f0ca617242158f7a8f1f15248ac9182849300fc12488be8ea341e437d42498d5e461c12445818a9240b2137c4a70d1909263578bc5007e15344368653177a0f5c1d28649122224543a8824914ee0e8457a913f063e0dec1f485890b1a09bc79c913700ae1e24917426f9222138c27087890112015c8b14249841e460c1f4826f063e0c641958287049216023a8c6af178a00fc2a6886d0ca62ef41eb83a50e22244448a8b81198a206c2a486f304ca0cdc1b7838f071a043445445e587362e7c8ba8a768bbf108c460403f8a1600fa1b2c26506c9169e3028a9d177900fe2f2803f1702037c125c54709c2452c02b87890821037e2a49076807f1abc5e2803f0bf6461c5e387030dca2ef42fe8bb4807f1abc5e280df179224cc5e386d70df620ec39d85df0d463f2c41a87d70ffa2e443578bc5176a2f1c1cd840b113211f48d785a70f1e00fc1258750926724cc3728f249267177c06f8bc9177a251c4998bc6928f1abc5e286dd0df620ec39d8e3292671abc5e28bc90ca61b743a092251989179649985130bca1662499c54914ee24cc5c0821306f60fac18f8e52926715241cd8a768413082491045df97221abc25a8bc481bf177c49986af178a037c25a8b908bcb08244a440df81be385c5b740df8bbe41d432486db0d5e2f14280918701be33322efc9470b2e12ac35785df122a24444a38da30b32165c83a82b989360ae22efcbc510621c943938479178e1b5432485e50bbd254e5e286db0df618245da49498426206a4a3c54914ee0e6c2408b80926714445e3421f843e26da48cc5471cb9242e322919291ab142c2cc46af8d5e464a460c5a30c02173a357c8c10c8a2bd43578bc7074229dc5da90331416142410046af8e1a3cac28886af0b3d230632292c50c8a2bd410783a114ed22fe2b28bc88c6718cc7cc48b995ea0e840588a76916b0bf47e4838c907320e464e8659194520e6326865319351cd66508ca90c96329a06bc223057a035c01f87348adf16a432c85d0838707140e18846831315bc0c445c98b46260c82685c885df193417792228e83415434e45e98ca617a22ced1e123d6142c2ad8cd52186424408491a907fa3d1441c859d20c61d0419b90e7114122a637a850b1f22424427082392171087e2cb8fe70b3103d607a821e8a6b13f408383d8836b14d490381b51e71223e14582fd85fa099a0aec23f1dbd04be27184e100ae104401883ff07f613dc27e81e302ba04ec097922691070cdc485487b877a1d7e3af8f9490ef084443848258ada3e522efc5df0d39205e2d086c11bfe18e2353c507207103ee00188170e3e20940dd81bf021202041c386a70e1e1bc407d487186560faa354c12309ba3fe2353c71f094e43fc4af8b3081f71b4c11690ad00921a9c35480fa904b15142a4857a902f1c7c0f28301094e3ff48cf8081222206ec8f18545212907ee0a281fa8fc71aa438747d98f1216d4812801d02491f56736916b1d911eae34187208ebf0f9c1f28e990e45198e30a925e8a9f1934968448b8cd21a2223cc6eb0e490dde24591a6853306ec02781b883e70174170882483d30ddc438419da1962cc41c6408b82120652044c10903a60652003c543000e0224045819d08a21434637419d800e022c43b84d909b6150c2a3850d190e143c52884b3033a402c232822b03d238e20cecc8714a207c40f9819d08c907ce6438a5103e2382c0f4c117179d067606580bb202a119c24a8031003e383475a8eb9032a026c0398429195d022e2868c588113001c2868ca6800f21dc2a380071906314c2878a4b03e202243f887f30ffa20dc7ee8bfb1f2216843d18c92811314044c7400790ee001c04484510115001e43b800701130e7c5cb40078112001c045c543073e2e92044c54700d30e7c5d840078a86151c386850109660e6c03485fb0c1e181c003860d0d8e1f646118c97191a143c8c5832d148619c435f8b011e2607c411580ed1b65001e25980690c0e183c04484790faa1f6c3f687f50c42189c2c283a1090e0ba403d81e903e6001a044c08b011201dc0d281a10b0a472c3f885530a9e2034310862705d2001e33188170f56421c3af8007053101a60ce84790fb21b0c37c883d034a01a23ecc1a5034216144608fd6833b1f643ea87db106e1f8c3fa86f90b0a06743618fd690ef2b7c43b850d15c921de5588547159212cc2a18abd08a22b4c306840b0b4a483a438c265123121a6334865a8d9712ec2598c3289231244365860d0c0e3222365c4910d963252432c4b322ee263a2b0c56103111b2e24886ca900f164c30691648fa318247ea416f82de1e7a3e6c643054e0b6a3e5c64504a634d23e0c6690e451ef6320913103463fbc31a47bb8cce3ec23d7c645064e1afa335c66d0cd517be2d6841d0bdd1e4e2a3859e8f1300c400f81248f0f2d7c5a184b716590ad6042849f23650ac615a8dc71b720ac46df477d95c2045c5e5477b9cb6389c0a08d5a8eeb00c423047599c521d646f8814f19c91d660a4814319951c26172900e8dd3))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9e1cf8bb68537089c173829a94170a9c86849df9ff61faa296c0830a59134605b80cb09a11886235862093b33f347e88d2a9383333c8a091e8804b00942f2472b8e563fea1b1c36305f926e624886191ec102ae7b180ab1dd91a5e7dc86971e5926d66508ca90bfa32624d5cb5516be17f45a641d582760754756473590721cd24d2c6cf0da217c24d1c7890ec9267630085a31131264e377855f0e49260e36e85510e31260630a81848fdf15f470087ee92af12dc35149538bb2143c3a787c707f613824a4c6130b05251e0eb916a92672ba401a85b3244d245600c90ea9227128423049118ace0d62487c147198123f603f82d4805300a40924113826e044a46bc60d181d1cae594872a917f094412980348efb1df452648b99c263e1472748a98bee139a44bc39f1521220e60f8397176d20a633492069017183456747f3872e00fa3e3c11b024200d23ced10120550ae607b82b88adf1b742b740078a96001a0bbc61702ed0966175825883d710b40f5459181da1642302c02f0c09160e2c1901c8bdf1bc42f7471f8e3e1e720adc15b18311ee61b889de8eaf0c9c830474f8a1e443a397c6f113011c6e3208fba8dcb191459f408983520222357c6ed1db11ab632091308d430f2c7664169893e05a2200c40111f918ce28c89a2891b0bb4246460580362c822d3d0db0e35160e92b87b88aab0f0495843398a9636c20a1c1431669041619c810489d70fec273406b80d60a4a212c055206d105609280571e71103602a825486ff014c1fe8410856f0adc20a8433085610946b942b7856e0dfc21f84371afd0dfe7bf84451add0ade3198f8084934a547a3420d8246047411641b18a0e225c822408d8a0645cc3f887f30ffa20dc68e87a2807f06c45e3803f0c1a2ed201fc1b1178e00fc5d58503011a1bfc41e87f7131e2e42046c03f175602345c081f9141607d48198a768363023440d81b10dc60ada0d8c37f177a10345e28605007e2eac25d820d179206c432982490d391036046881b007e089445c437f8dca023440d82b78a960ace286812f046d09265e4803f175602345c0881f10523f3c3fb91bb0b0a33140fc86af141508963229122841b00fc5d586e70a0a0acc50541b1811a2e041bc858282c30dc43af408d841a0232080c20b07d502361128a7702c22f1401f8bab172212dc0468bc70b4e04040d88e8d0c9246e441187c7056e092422542b7881246f20d8c101172202345e385a7007e2eac0b08bc5096e089453b8911122a15342b9857d0fea1cec8dc86a30c920c143b98e6d041606c2080cb91011a2f1c2d3803f175605845e284b7056e1534080857d0d821fc43fe889917690ade5e48b91011a2f1c01f8bab02c22f1425b82b7173e1544264850d1f690ade5c8808d178e089453b872f0d69023601f8bab02c22f1425b822514ee243c48982b7106a20ec41e87d70e761fdc2be85850a9a07141bf8bc9117215442aa82af230e2e7c8dc86a30d6a195c070844f0eae202c89d874f081a02321bfc161178a00fc5d586ed0e4219248c391b8856f05848c386fe844b08945e486ed007e2eac0b08bc51222245445c83bd1f2a196c8b5854d0ae6192479b83e903ce15fc3fa873b172246e48c385a7178d08961128b908493104c350422582c22f141bf8653177a1c4401f8bab056e13ac5cf8551044a092215bc7110a9a0adc0808bc70dbe2dbc1ba8337076e1ab21bfc16111060dfc5e386d7178a333441d873b230e00fc5d588bf1789220e01f8bab02c22f1444187f50e7622a45e385a7117f46e45c845a782c2169c5e248a98fe620dc8c39216910700fc5d58a0b03e205846c38bc490cb1b8c78b48518cde1a220b0c03f11721914891803f17562e4425988b921c62e7c1068851133205847af87af093640120b0c20d007e2eac5c888b921c62e7c25988511332079c4c787f3106e1ba432285fb0dfe2f1c43281610dce0dfc2868fe909f5219601f88b913321ba43228911017202dc05d913305022cfa428c03f17560e941db83bd16de2f2436f87078aa2498a2e4c89908164af2106c03f1756140c282820d178d13ae2e48b810de23e545e4870709ee170428e84eb08162ed2275c501007e2eac25b84eb238a21940f8850f141513ae34985010a1a2f1c36b918709d51c1e6fb85e58a8614da2c1cbc9007e2eac2c1854d0aa217922e4c3d322ea206a2c1cbc90d262dbc3a3884d10a220dc3fb858314160e044a98bc68b0700fc5d581f90a0a15fa15bc54d17921b5c0804225978a00fc5d58bc9096e461c83d4101807e2eac15b822514163aec5e385030b062e047258101056e00fc5d58bc906461722357c3a51105172681c8119107a19243fb914d0d79160e15b8101007e2eac5e488b91ebe1ebc32484ab1df5089615b8101007e160c2e48645064e3d7c3d7929d0449172601f88b88b074b1401f8bab17020adc0808bc90c8a0c8c2c18bc70dce3a3c38186bf198a140425592628b0707e42839039023220f432487f70d7a12ac2c142b78202184c15b8617178d0ade5de803f1756140c820883d0fee45cc5c8410182022ed2159c50d11ae40cc40d420d86fe282a080cbc5041a2ef401f8bab09761ea45e3850d153a2e0430a803f17562f24532810107023314505850524c5092654e8bc6841b2f242fe89830b46457c2e4884b0ffa) (ReplayFast.packedGroup 6 0x65419f8f9a99cf085406747458abe1d12672c0eb013d14b60588f088007000c29643d180060f42317c0030c5d03fe00180fe92a7000c4a94933800624ca212c003084922fe00188be8f8f000c3e3474b80061d2a106c00304190ae600182b88f1f000c3c7475f80061d7a43dc00310f50c6e001831a8d53000c35442b580060ad2671c003227908b6001822c865f000c197466b800619aa298c0030a613386001907085f7000c17d45cb8006172a17ac00305e90b0e00182c299bb000c87b4cd5800648ba58fc003163d0916001824499a3000c8624ccf800636ba665c003245133160018f369983000c7364cbf80063b5265ec0031fbd32ee0018ec89973000c7b84cb7800633ba3f4c0030fd132d60018d7a9237000c48d4b4780062d1a464c00311911f4e00187d295d3000c5744cb3800641aa658c00322c521160018844995f000c6cb433980060ce2656c003243932ae00190be9953000c8cf479180061e42319c0030c650ca600183289933000c8994c95800644e2619c0032219306600190ce981f000c8634bfb800640a2067c003019d00d600180348c6f19a415386368b0719142c146378c6e1c825e4c5490266257c1004bc7831e29825e2c5b11b8514fe6fb853e969b000c06590a32279226e90191b882c31bbc0b045118dc615042888b4c82c3000c1df81608c6f445c44d871a88ab000c32086690d6e2cfc88a84550c6e443436687c08203000c3af83c31d4a3cdc08042418dd609025dec6d1066e1a1c31c4a5f854e297c1d94bb5831e4b2c929862d0721208e41191369757000c8218034973f1b4c5c8c0031f592d36001855f23ca03fc5a64b818a1e44da5b7c6791f612d362af872087970f2c3408722913716c444d4b3f8c823f023a2c3bd08f21c9c6f087450a820ab429b4b358dda14e40ed903c96434a848dc4af78cf248aa57acccd0c1e4672548c4291de529de10383ea94c7153406f4a4b8f0246e42a68fa2919f04ac0e891d49113257c058487788523ae2439c54112bd21862a184e6906f180c36c864b0ea1208e2c6925c8fc312ac89747d58c961a723e8c5a30bfa16e23dac20b119d1e2e15583928eeb015c94c469b9d163b84578469594c60e7c57b462f877a440443d45cf86f621da0f5c1eb1b263e7c7ce444384da47020f5c44303d63612258c64f09621a722c8c6210d390f3e1e7916a8a631f54736865a88d31a5434d8f32880311a4648860b19450f460408860842f01dc03e8dac82ef01ec03b807d1b79043663b8c99192a32440e58c6481ff1c942cc82b90b2d030e36c878a816b3c2432180b5021a16ac06188730cd205dc07f410d816a3c2415387310e3619e429840b59e1202d405b810d0646282c7218016821b3c2415382170e6216441d9864310e6161c2008a72816b3c2410b87310b22043417883b3054e22243f083d1019e0e341c8833f016a06522c8c67d0cda14c60618872842f043478482a70c861b442d5838d04be030c1e8887306020c5c31d8a0b0b221aea086cf09054e190c44487e1066e377c1c683c5042e005c3e680eb019e0bc42d885ab018621cc335810d0c750bc61d984a10e61085e78482a7066e0e341e28ddf0fc2085c1d987310942469478482a7016a1dd210bc23f1e120a9c19b838d074a24bc32185ab14e629d406186dd10e6085c31d86490e2e212c3fe91490bfe3a3c4e842178b56030c439862f1d1e03fe53a89d1018621cc78482a70c8622243f0863b0e6229cc36886cd0b620e3412f80ff14d222dc1e2815d021b0a9c32180170652117490c801b149503fe2ff83451ea608fc00b8329062e127c88f83d0818729d478482a70c8622243f0869301fe030c3689189071a097c539810d13a2085c32486530c7624bc1e58f53047e005c3e680eb019e117490c801b0329085e4e88f090db21d447a98305042d04363498a7501fe030c78482a70b6229d4321810d0c92194c31d892f23fe3a34387853108c104363498f09054e1b441c683a5231229cc12f85b10d9a168453a864311121f84178869f060a005c11f88bf1fa645240c9810d125e1fec45b87b514d21b842e787d10c7647fc23047d1882643fc27f42f1874a3c2415386430fc2208440f87fd1f9e1ddc8dd823f125e005c1e58321019e47fc33f863a81ff17f453940c394d63c241d987310942192453a82a70c8621cc44487e114e6030c34f882110461ff441b8777047e005c3e682f11fe203ac45b80cf14d20f3412f8e19072227440c880fe81873c241d987e1060a282c00b8051047e3b7c4e88a770186117c83544019e1229ac1538fb10cf219244978401066e29a4695884f0e761f4430585b68fa329ac7848fb10cf224bc3248401066e29a4695884d106e1b7c19f85ab010a1f8454886090fa12a4653580851e121f8437d87d1917e274422f80c288033c247d88679125e19242d582a7071a29dc1d287d113a1030e7848a770d9e0e6c1cb90a714d21cc432483b3054e03fc1c886870602030c1e684011e12244e39889130765030e0618fef09fd03fe1cd839714de0cfc367844f02fe0e1c07f8cc7106224bc695884b0fca13ec8be851114e129de8538731054e0e3412f830107a21b8c36948979c5e0e5c44b4a4b9be6032c23040b58642282c0498017016a02cc22f88bf20d6064c8c44775817602dc05c87751be5)) (q (ReplayFast.packedGroup 6 0x28c48228cdd159d0a36307860d02322fc41468a3f1fba20f43fb8bb7073e2b3c6218503096645cc6f8854d22ea318a146c60f0c1a0c7c281811917e21b6c5db86fd066a20cc3d2828d04a2094c433428d86f617ec146825720060d3a1e2c0670c1e18345a580b11015019e1e280670c8a046400785fb06461ae435f86710ce6131c21880ce891f371c16e44318ace087a207c0ed05b10f1e825828e813302642078d6f087235fa033c3c5123e003c2fd83c704a2094c6e4806716ea219c20e872f089210c4134826b1aad019e1e2825304a21bc419186450b06046437b838300ce00c42d6841d091e0f62396cb0b1ab610d47a3448fa53a1c3c78984d9080d019e378800f0bf632cc24785e70e5a02dc4088cd500ce425427f4867801e17ec2878b75083a1cbc134826b10cd2dd62878b749b930f1c12983230b06046400785fb0bde379c35e88bf196610445a884e7021226421e3c3230c8a17ec16e83c70d7d371e1c1904b052934160768e4296eb1f1c0f4491f878a24442fd87af1ebe19c419390e30c8a160c1a38b0116a24014076857713320b641c285e71a0a140448f80069347064c4d14b0f96ea0e745874dbfa3d6018c20e8534878b0f146e349a38a8e3ecc29e855d13450f161e28dc9001e0cb42858dbe9b9302c41e24b5d86f6144c3c74ae98d2a2d74574480b8742202a6dfc0b11b7e037c2c083b9077632522c1c00f0bf6160a6e3c60d162d36fe84d80b09b7b083c0584ce384d609fc1b54cdb8ada150c81e4caf8ada14da5aec39d0d292ba61d08a788d97454c36549f582120e3a4efc1e50aed26de37a8e4c934b390c16c491f874a0f6c66d89f492234a3400785fb05733d7c3d782b90dd1235e1ce8bc291170e5c5c6486b8c0e306a424c397208d1e4e812891e8233181c08c47298646005a28dc3971091046630681190a361e345d945658dea45fc3a791211651146e2b28519876e1ca2231c19b0249105e28c82130f250f1e0768b00878b183434d435b878a0f1c0674359833632ba18dc54b041a138a0f4c41109c9066e73f84e282ab1c342cf41198aca17ec13281e902320dc4196828d0336476c1f541198aca07a413281191b960d64231831b1b9207e41ad86490cde371c81c89f5107a0e9439e87f7066e3a840938155088e16121adc56502320c6c6e481e908c60d646e585fb0de6099414e800f134a17cc1ad84e9082e377c6e389490e1a04ba1adc1f9245a371c81c883d0fee00948a9860d17350c6e1ac81190aca099428d8dc70dae40e44198fcf06361924338867310d61c5c2a683a519c50c6e2fd85650de609942f9841f134a046428d8dc706b20d6c278836f078e159400785fb06361af426383c5019d118e3068a0686b717ec3798265053a1cbc2f9841f08c6430c4d28ddf007e07a4007891113be47dc18d84c70d721cb4322835b16ba47f4791435982320d642818dc886b314042fd82650e5e018a08cc1e90bf6099439781190a020e5c6e885071b7e018e84880628233159408c83c9203904661cb81190bf60994397800f2122142c4db8ae90bee0cba08ccdbd0aca17ec3798265053a36fc08c89a50be6377c1ac84f106de0e944458551004a235a1acc6f304ca15942fd8119134a17cc6ef841f1b7e0a74007835906361af42558df11bde235a6f8c6d70aa2406a6f7cf051bcf1c3435c4dd18c1a287208ccdbf0aca40e44198fcf0c92046485d854d1ba2235a671c5fb0e5e1bcc14e84632186003c19b8ea10272033c2638ce3198e0e3a6f1d0910a16018a6efc54d09ea3e9a6e8c5fb04ca1bcc14e80249b9b016491d4dcb8c1a2df26e4c60d174d371e3068bba9b7f18346094dbd8c1a308a6d5c1e5019d15963068daa86d30cdc1db8369138903fe2b280fe9b730edc1f34db5873e2eea6d9cd87152d214e1cb88529b63157429b875308b2117470e4daf872e281a6d6c4a719b936ae37b84910c1e2edc6c7860f25991a163428683019d368e132872e9b3f047401a4d97823a139a6c7c3b706e2395a6c5cea7152d361e1cd839f16f936163078c749b032ecc1cf8aca85cf0b9c5674d7b957e0e7c5d34d758a8e4214378850b025d21c610a88709ae7025c2084d6388120454098402180421a72467c8cf20b529de1bd8a769ab30dec8fc48bb8c860a9c7d888af117518ce1bd8632917719ec33e88c91176033a422c535083a21126a9c6432245353e2d58e449047208c8ba4d4d8cce462a6a5c4090ee1087e2a391eb0a16087a6a2c50b01bd350e18f906710f91e3e10791e30f1e037a531ca6307ad268e4d192789a83331c1b74a15877a1bbc3448a1522d922a60ca808b11512226112854b111134fe33486b69a7b0ef469dc37b227d34de00b803e9a6b3c6c3914d318ff61fb49684d298dd618ba693d1371e7217dc20a40ff81fe1c82692c6eb045a1b4a690c3130642033a68fc187198934762b980ce88df0c7c92a42d1877a0b44165925503560e42236cb910c7d11ae2378d1d08da11ac6e44d1d9e7a11c46e6446f9b9e3d442378f3e8f571bb42b987aa9a3345549654d1783da343e0fb904e9a0f439429a4d038a1a489267ed1550bc90a46148910b051933ee148828d009a442a67cc1db204533de82582d1051d2d360648b4c8d5f0cb41de91011d0214c6357853099e30dec3174cefa20233461958cd099d7) (ReplayFast.packedGroup 6 0xf1c16e42ff85fe1c8a010c021142614a2010c0211426206a3bfc4b72372071c3c086a3090e0b940e2877e90a7020c03f82da8ab32de41cf8a9280431b6c2ac80670df620d442b80210ffa40cc42941738c8a020c03f817305b1156642b87710812008481980670ab236ca42bca1310ae286c281892a9437284c42b85031185284e819802090af008481986db00ce215a174d1450ef244d41749264929f193490047958b4a1e542dc48578df220d43fe8857101522f61c9825f01151fce9788fb28043008445e87f31441008645e802121b125361cc839713d1252e1cd839713ad214e3b884092446214a495c39b1c79230e71d8a948043008446188bd0db624ac1cb8a0700ce21e2495c3971253140c50248c3917a1b6c0108067118621e450e48c38a06286a45ec509004121e66a5906c82bb19249564021804205745eb45299836230c5b2415d804205741facc9f152e2d920aec0670042057437f8835072e30120aec2af0042019c5098929125605745ec86ff107620cc39d8fcf07ea123c1b08bda891f193429488791e7622f434e43f580ce1bfc41e87f710761cec5e98bd9125624a41578b7d17a105765ea85a50dee4b8c11f848f07e9008654d802102ba2952422d0251b85057601092c5004230740ae80211852253c51080670db61be441a87fd1296142c8f587712122047420487d1184a1bc4422494b982a0abc614894d1296019c36d86f9107a1fdc41d873b180e2df63c084b72372071c0e286a3090e0b94687415d82ba0084962415d82ba2a6e01087f282bb00840ae8a558c0a2a6a0aec02100ce1b6c37c88350dee30740ae803f066a1e84247823f236a358c1a1415d8042307461286f702ba0fd2445c4bb16491e3625a847c87eb0e0c52a402180421e34784402180ce00841fa88530db61be441a87fd10af20b444b43f580ce00841fa8daf00ce00841fa86db0df220f43fb86f70706215c50c8f0f135a222a50cc6f10a1636fa42bc6db0df220f43fb86f710ae26e430c850b09923d7450c8c43143f12ec61b4a19935a12d463a48578db61be441e87f70c8a0e5c5c689ad22a22e9a1fac6db0df220f43fb88350ffa1bdc1c1922323ce10241cb823f0ee20fd4247882d17262e2c25d8a0122de2e2a1fad1e7047e1bdc52a8619099220b47ae8b9309762e2a12bce2117190086033802107ea0abc36d86f9106a1ff437b8db323ce08fc42b848f04ad250e2ba8d1c927f1e7c2148d6090af0abc41a87fd0dee0e0c8f3823f14aa095e42b88968043019c36d86f9106a1ff40108a1d105a2862010c0670db61be441a87fd004208fc8f38b7d1805008603386f704ae1bc42a582af0db61be441a87fd091e215c6048c03127e488c0108409181a13842738123023a083472290db067a32cc25e841d0d51215e41e87f710761cec41a87fd105a25144a18c1f0962480425a86490c9a19443518c2320ea304c68b81c6891f0c8c3228613091d095e36d86f9106a1ff412b8a1d1432267450f42578db61be441a87fd10ae1b6c37c883b100a20d43fe86f7070632e460191e7047e095c52a8c0899731b6c37c883b100a20d43fe86f7070632e411f8b7d8db61be441e87f710761f2441a87a11fb22df40638115026247ac2048c130966263c0a5844c9973095c52a899d183d2956191864514a9327e1cb91d093d727fc1ce89ea98370e5c1cd8a6893c327841cf8a06980b1ff45b6882d16cd295616b82dd1f92419a42bcc1b105a301212bc5a90186192c41b82970ba20c1416a825720cd18161cf803e8beb29546e088571825177e32585df0ba503fe37680fe811b183404642e18062181210bc079042d035e17080d686eb0dd42fa40fd80c203f246dc51d11b52fbe8e78cbc96eb440465c42b38dce0aca0f9c0dd03e50b0e03f82c28d4303243504b498c86486212ec1cd04b92c2e8808cd495fb44046654a97873a2bf252aca9713c207e455f49d59e863d342118f5c8a4312ec25887a90d3a1a8c2c281c50a411f8618287e09387097c83f49a5888605924d1c031083a0f62013c5030a12009a010c6db0df220ec39d8835101a3f642d2864d0a5200845ff49478cb615cc6604697877a34d2234c4690d2d237e107854911be3642424c849214a411a11ec26304791eae92a83bd128e1eac78a8cdc923f021c23e4883992e17fc64f42cd938645144d442a3859a465211ec2a3047911e61de847890f70d5c8d5486b863e3562433c1f10b09204e619872081230b8404848118db61b645f7480b9b0e362a0f2c1e507cd1e361008b168d5f00c41ec41e183ca078427c4683873a2752339c39d14a919c62ad821e8b07269416b406780ce183430786071912181c306867100ce19cc2c18bb30c8a1834033800f0bf60c8c35c86bf098e13141cb886b2136330459846738ce2181c30680670ce62ecc303860d00ce17ec191878d0c8a3d7c3578b488ce7019c2c146718c0e18340338bb30c0e183403390488b5b23241f445838c0e18346c0456781d20b62207c40f1601118e4d1828d88c644da033c567051a019c307860d11060c7c5db839f1aea2b3a2b3c067051a151c95f44319fca204a1e2c1df19d50a36033860f0c1a36141e288830a06019c307860d02322fc436d800f063e0a3464b86eb0dfa20f43fb887b077a3e541bd8f150e460fa42a68a3f0d06))) (q (q (ReplayFast.packedGroup 6 0x1adc67083c30e461ecc3678c19203131066388c8923723102489c2a702223782452c3bd054226645188c990cea30dc84c4651896e1bfc2ed883b107a1cec3fb877f23721e040e386510c9e071468747bf8c86005c3e688a500fe025c68f88c905e21b445c8818b231115868f185491b621582194c2a716920ca43df801b003e218448986d11bba4622656d28d0dd2402c0748cac932f0e248ee4963932e453c4b145278d8e149a68fc2a714be0e447a084a11a3d376e5c48dd9a17639d46f84dd18ffa372e416803e9aaf427c41a87fd1076191419390e31012192435d84ab105a2e2c5c48d571be116de00b8305054e427c41d873b0dae2eb43a885b70ca62ea26e4c327002d36d632685909a2f2afc567924915992bb63219192889726742254ad39b6a2b4a538c653240111ce1d08a708897140c8b984b3081620b42a88473238a112a529ca531a2e2bb25fdc50322e514ee04080850a7516b65fd85ac968f2d1c29b472d8aba11742f2459f8e5a167a6e3d201256619247d24dc18ada0092618cc39189e361461844cd8b02133406f4a3b8a06142451d4dbf86e20edc89f4daf8a9639aa32ec3db0cb9368610785492425246648c8417099b03e42664d998a8e423a6c5c035083a13fa348ca9b20164014348427784ee0f92673c20519cd24a681989289b0f0aac48d4d85897637c26c0cb4116562cdc2598df116c135fe1d289989af32bb41d08a6e8ce70e7c33940f181e20b725b5c50316d535d61de88689adf0ef41f4900b1462326269ac6ed1a6935b66998a709ad70ef437687610cb615b41e24d639a5a29b26aec5090d0735741cf86829abb27a41d089d69aaf140c5c54d558a0635068008d3387420e7c57746058c0a2aaa698cd2d1a5f44ac5364d2d8742386a63ec6ed10492b6e1cf8afa86532d2402987cc833b067419486bc948f291c56d81b118f934766a0838e9a2f15440d84d09887a179c04c4ceba1663392392c02b005a16d2377c6ef06de13b4392429ba0a2422414d4a2f945e11445154ce99142490c31d4c918a1e1392622ccc709f530de24d84990e4d30ae6228c6508a23242608cd3123cd18de1538c370c6d302e6058c2b08a23042672c22f22493366340867f019d292e3f8882114950a8e02882a28e73114439c4cd5a37247d43c04ccb87823c5265ec1f1107a1fdc0e34cb983ce0f74973857e96432c840e34cb58c8a252249fcf4d1e8624fc4ea4a1f896a287a355c6ab04911ec622887b0993f250c84e4c8d851e0bfe13382fd05fd30de366871a814339bc6729081013e028414780b9003a099a609d119182518e63e190b30b69118631c863b0b621182609d0930e491efe5a4804f0f990fe637c88350ffa16fc7ec914907f1144e2d0915681ff144c07f41ef83de1efc0fc8ac6953f304c26e83f690ef38dc66c47bf944607bc54f406f8f7e01bc21d88768ac315840674a379ada3da421d8f7488473e4c7df84231f5107d60fa89e4917322e451b8cd88d231a4435d4c2983b613b47d94a41948216fa612c441088e3d9a611cf611d5e051c72f4c0d9a1230347544c1f948a194c5284c1d831e151422f853c849f03346d0424d808e37e2002c24d000a093a347c0b901761a3a60dc83d0e7a054a60bcd6d1eea10bc7b74c15a4220b5a520c5bd080114fe274853e936b293452291031481180e30189b483df07c40f78c1683eb28e40fa8a2298273dcc6b5842f1ed930362148eaa981312f42034a1d943a3422603c1db21e20e3a441c6ed0cfe4b72301c8830c06182464646298c5a0e4a0c4c1890c5232d222cc459097912367df8eff1f5e12347ce4c05a24213f2031c50b0ee20fec03146999f521a646ce4c038c3210aa5ebc7351ec51ace5eb84fa83d718640f545f98de208b42fc45998b3e1acc2cc44cd8932133225ec4bd0062119a5edcec3085e3af245cc8b9029605146fe43f797b60fdc214843b1ed52f6e7b38d65085e3d92513ca2719e52f661a48efe84b71b7c12d4bd7819643ba277c4ef01312f5675b8d79028a399a51bcf8519e520765a8881c90830bb44204a279cee10ec73343f79ace108c6b440a981520fda2e2c5c5146e12d451342b985724a32314c459019d135626a8a550c5233a22e3c79705a9171625984bb1451170e2e185c50b8e3d3a2e1ceeb0b863bba5e9cf5d1e8611c46e9446d899a126c67080c108d90fde7a483f71ab9161e2c38638804735dc0118d8297a33b146cc81451cf52df67f690b6857347bc15c4a979da210bc7694a1d943a3ab2548ca91152d2d961fd800c953702e40648218952f34cc69684231a5d2a46548843b085e3bc2548ca911ded07ae14982fd07c9026604c81ea94ab10ec2148e68911f223c1f24a13942610ec2238dda942737a42208dd88c3b36346a3861d1b391cb624c85988d3310bc7df4433942610cc22384391aa910ce6b0843b1e8510ae3968a9684b719343a04249849229549258d5a815302a46ad842b1aad02a621980a881af088c06b825a88d311a47e18f310d323eda54bcd611eba10bc7a645c9896a172254acc8703e22b92549c4b318a9295694184231aa9288695786a2943b10ec7544a1ba4fa3d6a0b3c16723a5284e7ae8d5b08823cfa2cec59d0ee1264e1e4899290af37ec1168b1e878f19141e3483f8dae20fa294c31b1f210f1e19182650c26) (ReplayFast.packedGroup 6 0x266c283839f13cd0ac62818bb0849705ac280809f07a6070c3ab90e3052e05f41bd909f106a20346e4824b073e3e1c28389dd13c61694313845113b5092e6ab803e82fb1b941ab8757065a4a3437482b9195a0a2c3cb861304660d8c0be41c382d6027c6aa416b8c1a027c1e9816b0386092c1cf839d1f0e2b8c55888ab115a299c194865115bd092e0e1816b013e2f345d88b9714fa0e841588afb063e0f941f583b703ce20646cd81c6838705ac0e1839f073a2ac453383290a321d5c8718adf151e0a5c55e85a50db611448a141c382d62e5c53e83a115f60ca428c803f1032102c179416b813e0f4c90b883b10661cec7e7824b073e0e747c3846302d610c455688931122123c1948aaa82d7485c41e87f710663f3c41d873b0dae2ba443f888114b240ec3bf81c712ae46e40fb81c302d5118e04f83d304960e7c7c3839d242e20cc7e7832d08c6296432290e31bb22a8a231c09f07a6092c1cf8f870863485c41e87f710761f2441a83e18fae1ff4225424ba42e20cc7e7883b0e760f4c12583e11ac623c447a8b93055e123c194803e87c3485c41a809f07a60f8418f80171ba10f8690b883d0fee20ec3e488350fae1ff41f0424ba42e20cc7e7809f065a10c46b18b8b0c8a092a218c32d013e10c46ab8d368863485c41e87f710761f2441a87d70ffa027c1e983e18896118a1b9cb93171e0c0e320830286630e7459243038c263532158c37b0dfe32f4508424ba1c6376a0fec0670c1207f204fc09f0496084c1b9424b8a16092a120c32d0c26382204fc241013e089c03342418c1a027e04f886b030218ca04fca19013d089e82b869a83fb415c57441f1877a090204fc2270a02027c43581f115da0cc40fe86fb106a2034158839f06062b345658aa725122aca181c39f03fa1bec41a87fd0a8e14043ca8ad505cf352c00542b183e207f437d8835101a027c43582270a022bb4198803f05622ecc5c6928917350ac604f8aed007e089c28081fd0df620d43fe85470f2907f61b08bf683e307c421886fb106a07f41734227813e0abc0f883d315da0ac440886f91076201439d82e706060e7c5658aa7044e2b32181c6f910761cec4028bb3171a00fc113c7d50c9616a44e08837097217441138df4856307c404f8aed055e1bfc41a81fd06c21bfc41d873b100a20d43fe83d305620e7c5fb830320da177c4168aa88607181456f8a7115a90ac65fb86ff10663f3c41d873b100a20d440687fd007e41b48a28bf70f3a177c484848e83fb1ff40fe839f15ae267455641fd977e26745c940a1863e21f443d82d6813f028404f81f11aba24648fc40a1813e07c437b850b1371027e240837b1aba2fdc37c883b0e7620d42a380a103e200f4347809f0c920f4c37b86190cda07f47ea81d10d362ba438781a714fe1a7457a862b05c634b4448830505622dda050c0a1040b0f842a3850b0b31028683a837b17ee357437c88350cda02841d283d70a9a087a050c37b17ee357437c88350cda1bdc0f8861901420fa42ca82050b1a11a46f58f311dca0af434a4205842a08142a386f703e218642cb870f0c8e0c0c45483911f920a3c80490dd08a50c0e7d985e50e5a228431683d1060609d460b8b190e261a622cacff50b2a2c0a336c28d15a507c60f885fb065a019c6d284c5001e131c46485fb065a019c6d284c50c82462c3368a1483e33d2c50c81f0942b440467383e883e3242c24081f093eb157c2a08b34831300b40c447f38a861fca11ec5af047926de01889b690e70f6c67746a9823a1aa2169c2d319ed03f602180fc847b0cf411e486d867e27d23b6c6ed19b514ee50a89c487870e145de42c38a762eaa156c0eb058507c60f88bc31aa907c60f8864907a60f0c156876d09a50a363fe828c8edb2fdc37c88331f9e118c85d84739af20e741cf8a5a855b0f0c0f882ad0eda1a6c5fb86f9106a1ff423988728edb19247ea83a5207d134e516839d09a50ab60f8869b17ee1be441a87fd051a150c324886d1faa15341d28cfd1f66179461482ad0eda40f2516cadb14cd0a363ce839d10e507c65e18d5517860a341d28bf707a61be441a883b107a1ff43eb87c90fee07c434d847310e60f5c231855108962c8a0f8cbf70df220d43fe81f117860a3434d847310e60e941eb854d0a1e33f2239cbf70df220f43fb883b0f9220d43fe839d0f3a1f5c3fe84730896358a0f8ca2d07a60a341d28bc31aaa2fdc37c883510661ff47e7869b03e2291c439c87316ad291e3418a47073e19cc7c38e9114b5291e5298aee83e32fdc37c88350ffa0e740f88d79074211cc2a88a7c945b28b42808d26945b2f0c14683a517ee1be441a87fd0a86257c0f8854d004907c61eb8a4715a6267461f8ab1145a07c47cb4bc3865a35646384873933a2cba3cecc8917850f0e5fb86f9106a1ff42a3895f10e50a36146832d07860fa40e980c916a23a7c320879c87870cb41e1828da07e31c4146832d1a623a7c386864107d22a6c454879c9a6342dc1f44c71a32619046ae8c70991326745cb4c7197ee1be441a87fd10e71a6c5ce86b7905a34c21e1c20507d10a3681f8543065a2fdc1e983c307d2257c54d80250f3a064c35b850105191ade2a681e70df220f43fb857f08c734cc7c343c3865a0fa443980250662085486b43318a86118a18ec455167e19a4320831d0662)) (q (ReplayFast.packedGroup 6 0x1941e981dd0a0601440588bb5040208741ce909f107a1fdc41d87c9106a1f5c3fe8d81089603ea10ec05101622ed4100821c845308a465b421da13e20f43fb883b0f9220d43eb87fd08962e246c28b9283bb077410e920a83bb01440cb81dd073a0cc45a0909f106a1f5c36b8af5081612d432b880708fa403c89741dda13e20d43eb815795de2e2c5d6824b0582077207dcd851645019602880fb063e426c43591e3041e15241008aed22460ee410f83cb2552055c8ee87b503720b2c464839300ca128c368833d0d5216020abc051063e426c435838905fa0196028909b07720e942a683d70a92083c842815723c61bdc24c858b00ca232404a8a190ee20b545fb8619081208fc8d78a4f0a122f421e5c549031e1ed42b043c5841a1aa217ec50b0b01055e854815703710a3637884fe81f7080407d86472246014207dc051040203ec28584cc81f701448f1820f0a92426c891828d05fa36640768d9111be06ec091838917220f1407d8771218218fa1e2cd4500a10bf6411818f183a4b2c0918cb30c510a36028909b07720eec1d291e304021bdc4648da103160e2417e87530a9a129c24f83d70c7e16ac2c08bf7051a140442c42fd89363384236863f003a048c2d5861f05fa3734229437383be2d321b1c3bd21350806028888900a20894028832d2136478c2a5895f04020eec1dc850101be32542c043578b420bc2156c3a51fa50aae19f88be84530aac57e41fd8976219a0c0c6490cb505ae1de891282a729540a940b58f06420a04fc0310329014604f88970c1a07f4028809f00d208fc0b58edf016a0e7c6978aad154a06041cf8fb116de19246478ab083fb1834028809f0302014404f839f15da34ba0b5c16b00a2027c0c0c1810db601a411f8fdb073e16945554181873e2a020b5c30300a2027c034823f1dbe02d61cf8aa880a3027c44b809f00a2019c30485ff06e5014604f80b517162d9c36d8a6d00d208fc37d883510661ff43f283a11f9e479c575803f0c8605ac2d58fdb0d8e1eec15383b316de3ec45c9844f172e192490488171cb22e241d2830508be282c0288b0a82d7027c034823f16ce1b6c37d88350ffa45245c740b5813e02d42e0816b00ce18241b9416b813e2d9c36d8069047e3f6c2d2803f14da2bb469640b5813e01a411f8edf171d027e04f8397013e0f4c01083d3073602d204fc60d03020e7c04f802102d60604034823f170e3b7c7248b6f16fd027e0c0839f00d208fc04f81dd8816164c400883b0df61bfc36d8b6a813f01a411f809f090220620e1c6130571060630681c300d208fc0c0802115423b7c54c8b6f1e110606034823f0302070c0ee81fd00d208fc5478a831dbe2a1c33986eb077a2dbc80e872315122a2c324889b23cd0776034823f03ba07f636d809f813e1bea0eec361151d06060e18a6b14fa0774304818114f107760e18a7d14d629a436d8069047e07748d8803e83bb01a411f8edf03e229d20e1c60d02d701a411f909f013f20d43fe840b0b7d01a604f851b00d236cc04fc09f00d2225a04fc06903860e5c1cd80b51036027c08c816b105a24ac40085030451070e034816b118601a4784809f02320ca440d81c3079222dc14b840b011a47d46ca41c39036046449786d722c105ae0348f09013e04640b5851f103624bc36b887883631dc4289922682d70cdc3e68b492312456c00b82ad003607740ca8e0f0aba117429b40a18c92480204fc06900420ca47844069813e0f4c03480a102d61a6c6bd82af063e070c1de847916de0fa469d854d00ce28c410c80e913c221f428381b1034e2b3c553889d0ca22b320b5c09f014201a434d8d7b02d60c7c69e881113c2141c37e883d0fee0ef44b7801707d22a6c8058cb91ade1b9434541818bf60c7403340a180d205ac05086eb19e201a40b580a1013e009c034816b014206040e181fd00d205ac0508181063e332c375809f16de0ef423c8d6f0e460fa42a682d50c92079c37f8297106a20f440687f725a215fc417803e83031bac1de8479203a1c8c33c864720424a741e2416b8f7206040b040a180d2027c0508d3d1aaa0dec1de862f12de409c81f86d5060a079c574816b0df220ec41e873b0fee1a7c32487270a9a15fc6a040a180d2027c05083cb063e0d5c1b143cb8d06141c6a040a1879602841e5831f00d2027c21883bd002e25bc1f48a9b20161bfc6b7868b107a0b543fb82971972118c1cf8ac1158a2704561446397522eb44e0803e88630d5c1e5c069077a060437b860d0dfe20d43fe86b7173a21a430c83bd0dda1d842b98d6b22d61d7c1e5839110e6033c7e483e901de0a3a050c5fb00ce190c0504363877a005c1f48a9b1a690d5e03482578eae2294372422792861d820e1d1ef196905ae2ff860910ba1eda034c16b00ce01a4113416b80d22b4c03481c302d6095a0e1c09f00d205f62818d7a82d701a434d831f055e027c1e99217107620cc39d8fcf02d605f44828bb71206123c69b417d873e0ca468b416ba42e20cc7e780690d36027c871816b0c8a0c7c6ec8d7a82d72e6c1cf8ab280d318340b5850302fa027c0348ac882fb05ac281817d013e0f4c1cf870a82fb070c0be816b0a06027c5c58bad065200fc179c5a50c9a2252158c8351076203439d859084972e2c205878c82fb05ac280809f04960ac40e1817d06f6) (ReplayFast.packedGroup 6 0xbde20384ff093e15da011c02313ed0bb61ef82e08047008c217843b1f050ba63c484e485c3159c2c142d983a603d2168c8bf05a9090e37a824282270cec08942c383ce263a152c54d17f50a7612a8a5d219104160828952849716c40c58b91117e025c3e642438676390211ec337076e0dd2113d1fb08cd04ae2a581230eea04c2083c33b020e04aa10ecbcb0bfa2f02100c4b522e1077625d857d25421a720e8c33722b503ee379826501f506062d8872a82e30ebc61341639f8e2a4c642415d847230520abc3370792456a0a9c509125104ae1328eda82530cdc42b40fb8c260a72050c2a50141038e041807f05b1030e04188fc8147365c45f40a18a8a063416140018c1a0002032c6ed193d01161de817101c63e546d6872280131ba414087af0a663d7a001cd1f141500060288001000614042a590330dda138c270819b1a0d000e00082010dfe20d40288009063e01148918643077a0b448808003101a1ff45f08bdf23ce08fc16a829725a2030c32492ad17b90116004831f0002080437f883d0fee20ec39d8835101a1ff402880452246190c1de925512de440403280038db60c7c92a81ff077a3a0489182d10c861d843d5865b0006058c1fc406580ca33545f485a52446091c2c8815d17cd01960f38beb17f232e42c285a524461924310406199b23d02022c31f06c60142004c00104021bfc004839d107a1fdc028806115fe2cac36d8481073a2c94462804480c3080400086ff00120e7441e87f710761cec02891230c8e01841de910100ca0ef4050865a80cb01945a040098402000437f8835101a1ff4028912300120c7c321803f0b4a479c11f80a317260ef416882d5052e188c0618649255a2e3a051c6ff106a1ff402891230012190c6e5400980a2000489182010dfe20f43fb8647001223dc1b080651715002602880012246080432386ff107a1fdc41d873b106a1f5c03080a3077a44040ab8957060a0022051c051175a2474032c00906560c64113406186c20002022c3bd0162002418281810ea100261de8e8124aa25bc0ff8cd9197100060328001001201448198a3a8013080400080fb055e019402883d30dfe20d43fe804512ea30fc4bc8c5717c625dc36d800918a61bfc41e87f710761cec29040458402019437f883d0fee20cc3d2883b0e7620d43eb800101f60abc1e9804501461e040e38957229e46e424981c505ca0384186904f0f32017c03089390f5a0ec41a640a380a21bfc41a87fd134200244168c82808b1bfc41a87fd00a2273c004882d1949002632187bf054e090c11f88af11920d5c2dd400183ba140c028820100ca03ec84f883503ba20f43fb88331f9e20ec39d87d70ffa1b5c15783d3032e011481d80010012028c095896317be25840948c4912ca152c6188c8f031e45d496582e11a3219243da87f3093e13a400f88c90bf2062417b83908253427c4198fcf0dae40ec66b865324ee33240e8875109820eac827400980a2065c1e980fb055e427c41a87d710761cec41e87f703ba01144198fcf0dae40ec00087fd11e223d4247812b007d00063c081c712ae453c92491b90aa2155c07082e5061a413c3cd800100121f3c3ef845722750116028820100ca03ec84f88350a9620f439e88331f9e20ec402880d0ffa1b5c10e8b9317c204ac62785a520da3f643ca8f5707e60d0402884090a96139c08f8a29024608fc0228c4f12ce2f844b682af0992092c62586f1041a08f4122841d078a113c25e82e9185204a40a9424b8dae196442f88c11dea113c20987e8843b427c41a81dd107a1fdc41d87c907c10776028854b213e20d43fe80fb00ca07742808795213e20cc7e788350ffa01440958e2483bb0194100909f10663f3c41d873b106a1ff407d82af07a6014412581dd12b22554247812b18710776100806501f60874125909f10663f3c41a87d70ffa0abc1e9805103ba04ac5f48963132a0cd417e83d71faa1cfc32b81cf05d90bf60ee8051213e20d43fe88331f9e04ac4ca87d712c62fa415783d3075a0eac176d09f10761cec3e486d7081612d4900912f089a1954857424ba13e20cc7e788350ffa014461d812b105a31fa095c6430f7e0a9c09582438a960c7c3df82a71416456c52f825107220cfc2e581af09cd0876032820100a2152c84f88331f9e20ec39d88350ffa1b5c07d831f055e0f4c5d688fb11fe123c01f86430b6e0a9c505823f235e16ec204881709ce0e9459941dda13e20ec39d8835101a1b5c83e40a3a13e20cc7e7883b0e7620d440686d7254e3f648a2854f0486123c0518df4825708fc1d288170b7503ee100806507a6014407d83a503ba2c3c81786db0df620d441d8833107a1cec3d287f7206602c430d821d073a0cd491988e516c2239c59789fb06a246e425b89570a0e04ac24382ed1a1e16120eec0fb074a080403283d300a2427c1eb8fd5106a20ec41e854d09261ff43eb87c90e761fdc819917503ba15442ab824b073a27bc59b8b231196231c283865712ae343c0e3424b8aa2112c5c440fb80a240cc100806500a20f4c07d8b0f0db61bec41a883b107a1cec3fb902f0162186c10e839d066a23945b088e7165e27ec8dc84b712ae141c17284870afa233c2c2421d8ffa2e5c493892515f628445e689570a0e46e40e3830706160aec24381ed0eba1ddc33240fb8402)))) (q (q (q (ReplayFast.packedGroup 6 0x27fc0008b09141e12a64a684a713fd0e9e4ff8a01074e12a450443a7854e283c3dd8e07141a192430483a689534b1c50744a7835a0002250c4b308fa48344ce449d9412004e25a8013140e102c4ce88030ffa1f7441086a308fa0c140438a0a802700fc009864b112a281a24ac8c906b6008202dcebf1b1a379402d8e72890328bc524447b9c2e0082236c54711a911a619b8d1c888b3d746b084451ec1119602a812486af0eec1f442e79e5210d46a840ab8b8602aa14cc4ed0a6d03ae0758cec849706ec14c80ed04950a8660b83571ed610d46b441b185420ee41c84105820a01a411f8bb700a23b7c4a08d8f177d04165db81b1000204640828bad172640cc50685070dfe20d441d883d0ffa1f5c3e487f717f6112c2a6921f179906c65c98105175a2e0c8198a0d0a0e183437f883d0fee26b2082cbb705ce151c48e81b12066041402841b1836214245064463807e019c8364457835a00fa173cbbf05ce2eda0d8c1b117422edc22b8b71000201445c18fcd10663f3c1b08bcd0e8e11762a6917488af2edc08c86ff106a1ff45c987a30b42168c5df86f3066e1b4a0d8c51d06c22f345db903908ae046441a87fd066e06c222bcbcd16e2068c0008b830a56276432182a70c9211841278f4088ab04ec087884488a7193477c4447809e04240d78124874f283c7ea83a7074a07444fe442f953a28221d4c94d13fd00164ff894d00ce427c41a87fd007e004c00291e7140d004e2d28a06800b08fc1578021066e019c84f883b100a20d44068345007e27fc21783a507520e3414b8bff141a0f1c50486590ade4b442e68013000910be033909f10663f3c36b803f10ea10bc5068659078e282221cc02b0106006404282550c8618f2216c033003e095210ec7b7043910162a2917a862b251c87a40d38db2034a17fd06f032909862c78ae6849717b4870420780ae43920f1cfef09ed072e25380ce82e3098417f40a18c860b748798097014105a62bd81690c750186030817082230ef419387af1ebe126c4648b3101da282a030c061087219145e0839f22462b62030cbc100c210b204ec643054e3d0452f8111080a12843478ff10b0501861258c9d08720f9c03080b9019a0a8418a83912136063c62684cf18f631a425b809d040e06a40d58a4503b6434416a8c9b08ca0f942288e7104fe38e40a08d88813b092c21c8061062a0fa2030c24b193a10e403080cb030e0e3c04e83910d9e31ec26882a709761a2c39184390496061c1c882a707ce3f2404e8c7b17ea328439a8f011eee0d2473c81e322ea3ef42a88c6880c3092c21c80610396326c321915b054e1b442c341cb80c2111c2298ca1193a10e44df8c7b039631a42a2818f0f6a45d42b580ce88a7092c312843880c3092c21c89bf19ba02ec0308d34888f092c21c844f14be4b2c64d8c6908a23132125cc8b077a0ee421c89bf088e190c15385870da20e4c125842d1781111e64e83bd19420f9c5fa86df074a326c41c8875109620343bc8c4d089e2f041cf845115b24b2c634443996aa0e745e0443199321b921f3c6f51b7e0f9a216c39f15b10f9e0d68610813b426c1078549053206ec075862501390dde50b8a3f147a471c52140d38dc21b74600408f873e2b4201bc03701a60ddc3a6808e87a312646d54369940e28442f48a0c856b2eb42fe8ba6843b08745dc4271803a43e20f2c7fd1339057e0af81e5086a10b468841e59d72111c686413f827e0c7c0238dae827f04fc1bd832d0656081c0f280a909da047c0bc41e583ca460c7f941e59866478c138413f827e081c1bd84a303ca3342154cbfd00022fc2139c1ad016109c606084ce835b0edc1b881ad04e2460c37a90c306d109c61b883b707ce1464264833706e20edc15a918d22da0aa44e2820b07a21cdc0d481ad20d209c423d922684e309c425484f1014909c627a83e504e609c421542b586e20edc1f28337138a0edc330925b146906b68b6862d056a0dc41db83e7138a06b438742b5876e0dc41f389c507ca0cdc41381d319a2117424e916d05520cac15a8cc7231d10be0338fd488271e1425744078a960aca1fcc6df069e1e9c81a433986fa185c15c431b80ce216a119c067254d057e5ed8d1481f7183407d81a30de6057a094c0af0251057e07d81a30c2608cc0af831b0262048c6d18b1e863703ec0d182650c2608cc2f8861301f6068c13282331a26152c87287e31b99057e07d81a304ca184c11985f10cde057c120810284671b44413854b041a139c204831b0a0216844b441a38002008207dc0fb0c2608cc00086f720661ab40d183831ec21bc43de863509d245d2119c6130a0216ac33386ad03460fe4119833887f3152c0cd423384661faa1f9c147029234521f0c6410d710dd61ba8427088234321efc669222a190422a8b3f1a7e03e424a83df07c21c6c36688130f810f866558571079a1eca1efc4550c8234fc24a8b3f01f219a42308cab079a21a2001c3bd0006244a1e5d1890da20eca1e2c60b0816480490185be86bf0dec4de414d80ce1bea0a1cb3906be0f140a1814d19bd0f161af890f19850ebe51b8c251ad210e46b243759d6610d46854357888e10b46b342d9837e0b640de4351922e43521a6c0b922250cc649e8e1e8617286c6af4307860e12cc25a8b40860f222c59542fd894e1d6a086cc2b0219) (ReplayFast.packedGroup 6 0x3ce427284a3021226dc26f836f14c2277a0f7c1ef03e90fce1b8810682a32f441f98150884704644e84015877e0dc400a43e189721bb466783150d02250a0ecc6f11345072e0ec81ca876b0e740a9431191920e3a0a8ccf302a2393a0fec50503f90bae17e84e503d307a418885f70f860baa17ec2fd0a6907a60f483d885d70bac58d41e98062006c0f443119fc6139217ec78908422ca435942eb8036007c583813a848b0b744cb82d4805f00bc00d90250489096617581cd06920ed412c42bd81320a1c124414590c20dfc29e40d58c621a2a048c0c1045a0bf2038c03f00ce479a020cc21177100963b880d51f26010404884c90f3e1a4c6ce843f08523f0c7d484f109d2125c73e80f9028a3cd403887430e921d9c39990ed06223a747be8389070e0f844448025117902467c980411f7e108c21b847108763f0c6ce828509e213a413f8f351cfa3f1413a8ee700be073c2428f03057a024225cc0bb018219fc18a44af82321bea100c60b08160802254c60b0952218a1bac375061d12762a592cb22ea063c1fe927922f64a7a119c61b046511de0d6924c830316ac0c0426181ee0982236c1051795118e3788d8a82db020c6c3416782da059a217c119213d10568f5850b08da424406f901309f50ac6505827d0f99054e1588baf02a606d45d68ba7056b146400042b182a606d45d6833908c506d60a981b517522a7420a41b5974e0ac40a98baf036a0002158c15308c60ac4427890106fa27c41d288630e962ec2158c15305620ad220ac153056b2ebc0da8001174d06d60da803f02a641a423142b1974e2e2c23181b5007e190c15a873b0fb6200444c840b0b42371a0dac153036a0ac411e8bae85632e9c0da81530dee0ac20dac1b5174d0ad63498153056a2a745d441b582a600045d785a50c162e2c25a840b11320bbc4018bb10fba2e2c0c2850d036a4b245cc4153893a2eb45c584af007e054c5d8864d085e2e9a0a9c49d175a2e9c305815308ee2ea43758ba70c2a1c0c2809297000a1c14257803f0b4a105424e8bad171612d4264840b0b923e3426e85f71c7e304c0a08e76882b054c23b841482a712bc01f849d175a2dec5d780670042054c5d344af96f624ac6a9846288ef11dc3008ba68953168c329884b109a213c3fe87ff12d511de23b8bad093b2dec2318225125511de2318ba71716168c25a840b133a225440187fd0c92192c3ee8821007e1a8c32182a7060a18ec505844f010e11da231cb1508c649c45d7447b952e346a231cd6d174e2c54139800085632ebc5c5846308f62ec436b82b1094e00fa23dc90102c1118e5c5846310a22ea4205847a88c72e2c24e8baf17621b5c205846285632eb408c82b10c9219343448bb0893b129c5d7447b80162eba0a9cb8b085e192c5d486630b4a2e2c5d7892b02a64b7c3d1442f8b4a2252158c5a50c361bec1588462882b198c5d4440f80ce041401f8905091d0e9e193840f0f5d03fe2af80ff15ee1d1423d851109ae1d144e8436999fe109c68040ffa3ca150407f899313e90c3e75e8eb708523452123c4b5133a102c906847c834b045c5634013872e00160858a07000a28343058012800b042c5038005141e10bc123830e821706945068369140a12ec1d38a110216281a1d4c4bb0aa21fba1d3ca0f000a281a0d2c1a5140a0da62a38a07000a0acc50741a594220694503430f93fe22244a541a5940212cc2058005141e0c3c504899d10061f743fb847d080e0acc4eb8543034a3fdc501430f940e00147518a0e848f10bc24e410b82161434373894b206227fa085c10b1406091c502855122be282428686e70a9604bc53242478e221a4c3b88f2b08120da430a8a088217143489b86e70e221a4c79c840906d2282430582ef007e16ac0858d190829004e0028a0f085e001450789ff048e3c9c5048a0100262532123c0050a1a283a002c6f7074e068c12384b9000a0c3c5084247874e1bdc0d18247141200fc2d283a9141a2144508831b047e09021d4c3a703460ea44f484a90f722842254c3a7007e169403386d7213e41b441a883b101a1cec6da8a0087531bdc15784ae874f12a41d38a11098228340ab83a8898313041d38829142113062608a0d074e18dc50843a78dee129c1d344c1898228441d481570951130625386f709810ea637b8001004228041d48a1109830e9c25743a9941e0ea49638a088753283c4ff83a91406150c4a5894d031e29848bd80208753130450284b7141e18244ff84cd07523ec44a644cd8c9219e401f85a50e7113064ff84b90a8e45ec4a6449d893a282428b8f26893b170450089ff0c0226743fe8821093a295c50689e90266252a24ec4b51f9612744f4442f885e1b8c30084c1140226741be90310ffa140452589b3140913064328a0c861f00fc2d283c9098208f43b9883113fe19242a6894b07920cdc01f8bc7071e280c0bf830f14011306507824714120ea432483c9203a28345028067007e22dc14b92d1101a20848dc8a008973283c0d180050a3e28421d4c1a307924ab2002c005141d091e50784b91c3220ec39d8835101a00fc2d280670db23f6c11f8463075213041238a008983283411280688973283c01f85a50346386441a880d098228443448649097113065078e19106a203401f85a50346196425cc623052e45b2257ca0f129a)) (q (ReplayFast.packedGroup 6 0x1343558720809f013c06ccd611e9a10a47a140b39b7e009437a80a7066e00740248d0319d61dc49138ce5080616843c9846509ca140413f821b047e0a04027830f03de4b8c2fa404f8436046406c4049803a094c19b8dfb0dea007411780251a06378c208804909ce43ec08a804f084a08c405984cb024a055c5b4404f866e489c2d0801d047e340c08e83f313a20464971880a809b07bc2fa831b1449012619b8dfb082200942a5804909b607d40924049866e37ec20880a70dea150c113854b0e1a378c132801d045e00946818345055e36fc10d804900fe412c15182c71a0a390c01a80b9017604dc1218281116e1afc8848423117209f42e29259144e3bfc40a8f2e8093007438683371bf6099437a822f009a09e407191ed009200d2026c265048604a2012c3370aca1d3c26f9266803b009400e850f206604d419b86f509ca1384090870d10a6305460282390f8d009600e917f0e9e128c2878135066e1f0c2fb891507f6254c3e3803516521c3426f8053009a0db416e879102f5007600e802501e2013c273870d04ca0dc46a1404f81e2013c012826506e233ea078c04f004a340c19b801d23d603c43868dfb09ce104402982651b9a0b6417d40f1803a03c4681813105f503c60278025066e00748f58d030e1e152c26c8dfb043601a420881ef009a0f1c26481631d823b0c2248d10809f17ec0128337087a013c38686451b7e00742738337004a37ec208805309c6140420492270b4247ac68180a70dea0bec0df81e7122e1d9408492cb01d61bfc41a883d0ffa1fdc2dc8f0f0b0a263c25d8c4281d7058c0b9810d0b0a39442dc404f804a0cdc6fd801d1a06013c16d82d7063e0bec045cd730261013e4298025066e489c2eb8d03003a0124197804f01160edc1c4812b05f5022e37a828706cd013e00e8d030dea0b74029809710c201a4045846880931bd409b811307120dba012c337003a340c05380250c32191419182d705ba1e4c0248225079e37040ca8a6080931bd491382390b6a007c8598131013603b40754025866e00748f58d03014e1bd40248645009e04c44308069244e1e4c0ae8025003e100c5a88b7d01e206544e280d983de0dd2027c337014e1bd431c9226809300748f584c9004b007419b80a70dea489c31c813109ce0094386912102b9009619b9227003a029c37a813109ce026438680f1003e057200ecd03066e029c37a804f0c8a489c00e8025046a012430c84910b6a42cc3b884c9127e09d404c404984ca00960278645066e0094024801d01ea029c2f98e651086398c91385e10e1a1bd414782c506260c7c6d4826f018244a447c820d1be50126012804f066e37ec6f18d03230200749138645087a049c024828901b2041c2fc412789920af4061828b041a0dc417d40f5809e191419b8dfb1bc613248c086f501ea3424084c3c90e4503d602480d91a4a0f244364025809e191401280a7066e489c37a8d030fb2048c30c870d052204bc1e486ee804b029c19b804f244e1bd46818645003a1f6409184910c321c3408a8345007a03d414882d3051e04bc16a806d044201cc07984dd0a02142c11c91dd004a38c41c48735091a0dbc37f85c5024e306a07ac0a7066e013c91386f51a06191400e87d902461c3430c8291050a04bc28584dd0992026200ec6f5014e0cdc027922701ea340c00e81090baa0b4a084c64502d103d6890823509be16d200ec6f5014e0cdc681804f0c8a489c031870d2242460427084f1003a13246fb8345055e3de41b781090b5e08e413884212486186424882d502ee065c065847f050a197407a827d144e284c0d98bd50305009676380251bd904261db833b023a0bea00ed121003a048c2da806909be0dbc045c3b713a1013e19b80a70dea214c0458109003a007c02782dd1f2216d40ad84df083e0dbc190835a821304e414c8853006a04740848d0306990a660458337244e04e42d792690e5509f66a38d390c3a0a6a0d9c43b1dc63b0c77f88411f7d056e04586f524d213f209cc33701161bd49348c0481170cdc37a808b00ae4aea045d12301161dc409c813710a6340c0d9815b024a013c16e90bd1b7201a40f7827c83670cdc9138137014e1bd41ae909308d20e342a18f39053208e427891fb1c6206cc2f9408ba24604e468182f301160d364e282fb80d22742179c1371e7213b409286f5066e150c29b91fb1f661b4c053801d009e16d416d82dd07120a1c72b42df995e12047a8415d8b6a339400e815c84fb2874606834d10390606248893e82e732046438c3d190a0bcc63b41698c320b4a0abd1ef010a01fc18f8371018611ac11f896d12e6257436288f681e3412c0788072814f0cdc32186f5244e353c2d985b105be47ac05388272312055c15381d104be33a40b9803502d223e20b9c01b00b2437c0988194814f029c16f817302620ca20b9c4d922f5029e21f81ad05be47ac91385b10b66353c32186f5014a13940c08137014e214c034803500a61f2c10d84c9244a07bc30f8491086d029e02c82fb0462003c053817304f2470c13d827d088906060c09226887f489c09a850f030110de0b18ec2867700d485a812485bf1bd491385b30b62190c4139189054e1f1c0848447084a0b6a0b4c643104e46241538169031e064c4308b9f00b20ca20fac771026e0cec37a84fd05be) (ReplayFast.packedGroup 6 0x76c0cb86190922010c10581ab063e0b547e48dba8087132443b83d302be22e42e28ee31b2639dc02181fa8097437403980e7037d00e6098804107fe0fec1fe8013014a14042a58b5323d640cc00e81db006e0c7c03280390096476c20c4065a066076c37884ff03be39140c79095134900e626483d3032e1864248887700ca0004358842b107a09a43fb80390b8a287c45c8c750586310a01ccfaf1f3a364c7978e771dfe01f4244803901ba05040f980ad1486073c42340658992058c6c98e77007205040fd8a2b1472293460f8b208083354c0458013063e062c0408041117e0b72020c54b037e079c01b8b5323d6004c444818f07a604c420480a50a0205fc0cb801d055e104486682d5052e010403381a30dfe20ec419883d0e763f3c3fb81a700ae0194365858480cb019c63a8987091e31ca02bcc47131e31e2020c17302c604342c287f10fea1ff43eb880d0e7629040208c59194e4b246374041808231ac6518c5108020ea44ab87090f1901062a785a50c4e31b42288c54802704c42a58b5323d640cc00e80370706354c0108013031e061c208808b219a0b640df82d505ba245c4519005071219142bb81630d1a029c4c48a508027152c81981db23d62d4c052813108120e0c0108013037e074c4518917200a007c11083fb006200cc040818f0aee120c23189c3116a432c03085c300824a3c3fd8b1d1f9e1fb41858ef511b9004e0d5904b185a004c511403780ae190c01b912302d500de02b86432246015c1538b6f006e190c1b0801d00ca143c1c180890c6e132404980971b862f1412f861f19d2065424885f713a9025e02b83871225024e00e805700ca143c5b7808901260a9c32186ed23120f2c1c88fef078613fa049c2a7198e46241c8833f079a04ea044c50f18521db2032c6ed00ae0ca411780650a86130c1ac8cae80cb015c00e82a70c861bb4441891308c21a1c62281e3079500de02b86432246007401b4057803a00bc022c2b30a9600de286829f0dda145430a82ea805f1bb400e80370042209401b801d0042067c00e803700420114034805700ca1bb418f85550c5e1d841de925504fe09a414085750ae6098432d8009005e1a2c3978cb080cb1d841de8575013d015e01b804504a601a2022c01d006e0084376806500ae0c7c00c801b003e04ac04b82d107160112032c01d006e00841129123059e49540d183612066369c03386ff107a1fdc01081e7041607fc032898d131e2572032c1a306c2369c03386ff10761cec01086ed062a19243428c4108aa0194667854d1f2e31d450f869c80af015c81982250dda007418f80c324aa082c0ff831500e61a1430c8c8c80af1bb411782390f8604c418f85c724a900de02b90db00ae0894819854b032e0d84376801d01260e0c051835102c612f416f8f510156491c0988f3f01121e5c80483f11d26373c2358d5b049200dc2748f5a8157029c831900909ba396c6ad81491eb1029e2a580a519f243743bd40a380ae08941b084c900ae089404990330a960d8400e81630dda12f41c18ead05be3d4460581f91e21024e237801d0dda015c8198361044a058c2648093041607fc18a868508aa18642488e7700ca033c66080a302e23dd45ec82a880cb033403240a3844a152c18a868509221864324836102c61324376801d0202033c6608ccf025e05c47ba854d0a023bfc0ee834917d9024e02b82250a960d8401680c123c241744c289c720ca272c86a91811f8e26bc4b9840b11b5015e02b89d10dda1d841de856d0aea15cc88086a1198a250c108925480af028c00d801913a20f4c1b086ed0e220074157862f0ec20ef4609856d0aea15cc32d8253063e1a84067819504ae4954068809301de13240b1869710fa1704386819b0a0213a40538057153e135404c825d0bba2a42053c0ab0bba02ec7448e471d0e3a541118258814727441e983610dda1c4400e82af01460c7c92a8761077a09845188a9b0432464407480110ada4aa432d80d1013e00bc80c8cb1042e0cfc80b83ed0276029c1fd86af09b21c3c1a382c902c61a5c05585dd017202ee06a80bb1c4635446e290fd1ca902ee17180bb201a0c3206ace2d1cc2375487e8d68817707241d840b99d12391c7018e8701fa3a52055c2a101560b8c18687990f5a0ec40e481cd1c8d02ae1738f2e814f1fa427482e8805f1bb40ca838b006200bc2fb8d08813f2bf404f839081472744376862e809f191419382e1251901264e880511015009601a8cb30e010076012801d1a060cdc05386f5009201340278ce519d644840988371044a18640c0404f8092007419b80a70dea33ac026854b0dea0cdc00e804f050202ac82e80a304fe448404c804d01671dc411284c88157012400e8337014e1bd4675804f009a152c012801d066e1bd43b88cf5122e028c890827f0165013e055804e8167401404c40ab8092013468182250c31013e026801d0dea0cdc01280a7009233ac91381310e4a491c67284031a06013c06c811900c21804020404f809609ac0b780b701760d9c1e4819d030101360248025003a340c19b80a70dea36fc913822f19ca33ac2d08e3108061dc410d80b30fb20ba427388610e1a013413d804b20960a0c671826b017202ec07991ed198e1afc23580d5033202ac554404d843608fc37a804f04da18641b584ed181a))) (q (q (ReplayFast.packedGroup 6 0x20ec39d83b5003e00cc157839d172e2f344ab83090162129c5c3401f8062007c000842f106a1ff41ce803980d208fc25380708063007c00082af04e5007e0218033055e1bdc2a580b12066012c00f85b1183a3e441c1805301f6353c378841d134613242808031073a01241268cf921420012018d0330a9600e426e80310491014e157839d02a6001435388351d2e0794424404b855e02c401981030096048c08e8cb302da08a45c889331386093c2d383012239012e2a592fb026212742088053037e079c024d039107a1fdc157839d02a6454c791404186e211da019c39d0dee00cc2fd80670c120f7c236403380920ed402086ff107a1fdc41d873b00661c441d082af0dee0e6429688ef11d6186c74b854b12be11b48dc877f0f02255c0e382e5090e07b40fb82bb0eba3b7c05a40498066010e1578f088083140c1da4033876a000408c8033007b140c37f40338dee00041ce803308da1a24324883510761ff4406873b14fe00f48cd80411dbe24340b0404180021a24324839d0dee00cc236883b0e760aec53f403d807e4b6c038403380020ed408c839d0d121924245803f0b4a140c37f92e3106a203496b402d865a04f44b791791dba0eec016803d00660ae46d286bd016208648c88b0505260a5413185eb14ba0922019c13d005a00f476e83bb22f2184c02088892016464402180490066012a024d1791dba0eec444821901d246448058613007a0cb44b78519111e01243868691056210b4025c76b049101261a3829c8087146419684d90f860d1c14e888e8083184c09e802d007a3b741dd91790a320cb4444900b232201043e185f7111e04ec02c81250eb10106174876b015100f676e83bb22f203dc4448218805b04f4016832d057221c46db91eb04e2210c2068294805b04f428c88711b6e0cb430991930c8a47ac1388843081a223a014c019005100961cd88868027020c04280bf01820312007c01d0092003600e854b2066004c00691eb026206f400786f1004a33e447684ff07f6022a012c0250026152c00681b903fe0f4c00786f103ce06f404a9033014a04ac098804b081214048f58407006e0074157808b0bee0dfc0a284eb07fe04ec27f909515ce17bc84c85fb08860ecc01680010dfe12fc23d883b10661cec7e78341008100b60b1810d01d61dec2d28a48804b004c2a5800d037a02540dc9033003a0092007c0130a9600340de8095206606e400e800f004b0d5489182cb0721003e2a5800d002606f404584eb206602940958131009647ac20382250992300a006c225001e491c08e8407002604ac819854b006e007401e87b517de0034658802521e20eec8f18e15104d0036923854b206604ac018811d005a0fec1ec86cf0de2301c188861909f21264006403d820600941fd83d90d9e0e3c0f08990801f08942a5917b0a1604742038013025600dc00e804302c600f46588025074a003c4e389d3126e096c4e5403d880e142c0218163099213742a59033002604ac018811d006e007402b805b007a186439a84911f7d016e01686f1045a107460440578a7e015c1c1824880af1ed40d881888087142c01b85012066065c00e82af0042019c1e986ff107620f439d87f7008600140a9803f020a0e8c25d85db0d3a193c2c2845305ca07b40fb8925124e1d52021c50b0992010c009805b071e0e9402b405b8026152c00e80210f6a06c428584c9008606240168033080e019c28090330dfe20d43d0811502560ccc36786d1068612f411f86a9083a18641338dba8087137408e8013025640cc2a5801d0fe6010a02bc05b006e142c280801d0042004c0d8854b0f6a04540c480670dfe20f43fb88330f4a20ec39d88350f42008400089b1188e324c64b8bf318ce31e402b8bfb096a12c42ed85d3018e48cc2a990e880b740cc00e801300ce142c26484dd023a04ac2a583d70a9a14e4021903309ba152c009812b0062101c02d83af07ee107430c405b803a40cc203854b002604ac01884dd004200b43da90f1092a106c04c828d0c31010e01080010f6a32c4012846700fe41741aa846b12b90106481840f177500c6804807301ce06ea009c54b056600c40408013024604741168037003a391401cc0810246047411686f12066076c0c781871966268c20e850b09ba0bda018c0311aa6089400981a9035e048c819801d03b600dc157803d007218640598041221612447b18e5f1ba63c7c7578f4317a63d7402f81c105ca0d2a020c0390166089401c8619006210ca01cc2250026048c819801d03b6137401c86192216439427c800d0bc603e424c85ed1fd500e600984dd0062354c11281a9035e40cc00e8037007a076c30c8491184600e41f1802117ad00e61d28245047e0fac01089b48063354c1128013035206bc08e8123206600740ed8081032e00dc1c1831f006215e428587710b3a160406f909b1e8a0e1c255879f0a9a091419782810922016c0a8837700021202018d033003a0e0c00981af063e08940d4811d010200c416882d5099209fc14083e9070e00e426e8b64807313bc9234031a06600741c18013063e06a406d4013a3d62224098804107fe0fec00f8031002647ac819801d03b600dc01c86f109fe077c7228387031e15dc84a809102ca0c7c13b4039807247ac020854b20660294098801f00960fec0098b53003a) (ReplayFast.packedGroup 6 0x22c02b82ef0f7e31aa045d2e1063e0192038c03925c208fc63283230c8a0b740438c35081601c43098061094204cc62e40718646191416e809502662c0202dcd49186a319420592e100b631b430584b504020f148d68305010e282c635864d00ca015a02dd2e1044a00e2022c6490ca601c201cc045073e2e6c022839f07362de401c9271174500e601c8050808b11cc537805b01162aec5598045153a2ad2022c04500ae0ce44f88ab9074a12a2045c08b00a22aca045ca6f00b608f455d8039803e20cc7e78835101a0cdc01c8a6f1566016c00a84a700ae2adc77a8d8f156900e600f88350ffa0e7c1cd8b9b00722de203cc0e503ee1612035c33d0f150196008925480bf1b34367915b0e3a1cc200cc6cd0d9e005c153825f05e23482008c3bd2202004407f820f042a00647ca87230d42072a00cc011041e28c4367901901fe151c4544011802200dc03c401183e200641be801507ba00441f088690416000c209402b834a054a00cc01900be00ac00a8043005a186202fc6e30c5d00ae28a80190426186433486411d3e0ef461b9004803300643dc831f0c86038c89f83c100d603bc1f0401992de017c94880150656006476b912707c10066032802b00320952032c32b07c1017e948831d0921005602f801500ca02c400a83bd220201f693583e080cb003400a405f802a083c2a4804b002a014e1de820f0a92478c84d80850ad2014a00acc7d002a01f402f83bd12261bb4350869680bf01f404587af064e3d7c322805f077a2dd492a80650a6501f603e809380021a6a048c0011056023200ac015000200dc34d40158116487c1df836509ea0052046c10514e600140fe81528117022c03482811a51022e37b861901160dc4140800104ae1a6a045c6f70c320cb44b74089827e29da042ccef07d1020e0ba8982810338ac5a3407fa3de1ebc5a8807a807b15448af4027886a109c6bb401f823212bc36c909f003a007c1b0802711ae2d5a013c01f06c2046437f8501213e009c00e88e90a52134a013c01f06c2007408c86ff213e009c81984d2804f0e74284810a803f007408c909f004e007c08c803c804f009c03ec01d0a75009e08c86ff095e1b6403e85030a12009c519407d803a40cc784401f98f2007c5a2407b8f5e32fc7af40798dda1d8481083bd18fa02c43508575032a3bf417f4025804a123a03bc02516ed01d6012904e80e730b40bc804280e32c4c03040458e2208dc1bc804500ad0196518925480bf19dc18b86b880b70e5c2ac4003877a000c5b7809c80af2e9402b8ba5073a003459d4057873e2af2029c72705ea166a025c3bb030e0d5c0dc81bb237e0e42024cae115ba19345724043800a0e741cf89f9001a2792001c3bd00060a9c6f08f41012a0e440ef8cd8804b01240258043001a0092025c3970085012602580438092010c039806700a601c4691893080a70124039806700be016c02180570002014c2178065139101ce02b8049094e016c0218057009201cc4d88077213d01ce02d8d7500ad017e02d8057009201d4039800100be26c403d864100f2252423a407b8092015c039800112621b6c021814c80f3012402b8073000201fc498405f80ae016c024804300be427a03bc3030c0e11d2039c07300e10196428806480e30124021842f0232016c02b89b110a201c2039c23f00ae0124021805b0482019202dc05b0092010c02b89a9000210bc4e6807502c1016e024804322d2012436c84750dae1b6c361805b00ae01e403e807b00e624b449d8479077a153432d852f0c9219e403387e7126901ce02486d908ea363c02b405b8092015c039800100b601dc4d4407f8db6010c30386fa80ef012402b80730002010c63e8049250a26c2039c04300ae012408c86fb0db2363c23a40718df61b6423a40659c3211d202dc05b0a32015a02dc04900ae000402189310db6016c02fc5fb00ce181c3208d4d08e9016e37d80488087015c41a880d00b6017c032880d0086451402480012332129c3b44043920a0e7c021889e80cb20d43f2880d0092019415a807900f625f44d3895b1fae1b1c8ef40658c82448c0d68049000201c202fc0491352129c166405b80ae016c41a805f00ca012400087d700fa01dc4d380711162262c89d895a80e3227c1cf890480cb0124000880d00fa01ec8c291e922ce11d432486a51361017e024800111a60e7402480011209016e41a880d00ae016c8a2805f073a115a02fc835101a015c02d914500be003402b883500b620348a281ad0ed1017e02484a711b1016e41a880d035a269c02d916710de26c202bc8ef00ae1dba02dc04900fa01ec42a842e80af0074477876f128a00c40244053a3ce451c8a2404980ae014c0248dd680af0e7c024888d00a7101c4908049080e0e5c4a8404b872e0e644594049a4e224841cf88a7001a0e744704043834e494a019c0510346152c8bd8001162a00cc00083f50db602342a681a30002010c30686fb106a20ec41e87fd0fae1f243fb844b1e41010e205800b15ee2122019c01f000201440d1854b00622c4457f8b250cbe1b6c28186fb107a1fdc819895f13da0c1c8b7403180a2152c8bd81a2803f007c01983a11f1e2224021801f00661bdc3018031073a2332021c3b5006603ec018860d073a1bfc37d8507107d00c600f8033006218241ce8bcc8063)) (q (ReplayFast.packedGroup 6 0x213c4c1829700ce102c6ca40078012010c01683dd00f60054372904b00fe17ec30980070e520c9c32286bb0c920a5c0218001004a36542048019006e432a00cd0e300120c9c32286bb0af600e41128675094a01bc01180ad0aa202aa003c009008600b403d80150dca412c03f861300c20be41ee83a521c600e411291ef0c8a12ac07683d10e1e06dc5a8809b092e006c09d81430a0214c427f80d3003202b4383800680ff1b948f787af1ebe126c07688c8802b00248718043005a01ec1c48297007200048f783270c8a08fc13f82811ebe19242bd8111070a0a9c2f380251e2616946088623101e1fe42de84090882005203dc6450eae0a041d34009844a47bc4cc86e900fe0dec54d807b00120a043ab40098dd226641bd8009201610c203fc999044a0c9c32280c9016e032c0e98347072208ac03f82a70d76184c2c18011219502b6444815300630e7c0464001800200c2055c001152901160008044815300044d5402b800200aa039c00100e50126000804880870004021406180020182053c001082502960008162814700043be40a180021e1a04fc0010ec5026600089d0812f000449140958002272a049c001165902460008b94811f0004557408d80022b1a045c00115c102060008b8480f300045b9407780022d7a03ac001168501c60008b6280d30004471406780023162031c001179d016e0008b0c80af0004572405180022be201fc00114f500ce0008a8c804b000401f89bb007e00041ce800d16b500160008bcf00b611b2000c001000a00ca000c00500020092002c3e7000900ce000880a803f0c9466288c903220e42000c001001a014400e8001803e0104000401f9e12152c0338f09000a007c05788350ffa00cc2968f910b4216cc2d885b900ae246a019cf0906c20fbc01c8f091e42040c2a58067213e3c242a5803300ce20d43fe806308124a3c42491eb023a048c094800480cf019c304895f0a55018e3b880339e1200cc58a80b10232007c19b88f30aa220d41d2899f0ffa0e3c36386f5031616e45cf80578812048c09840319772023c00692ea804f15244af83470959008628784e0802b0054010852306d100860138d82802b35c42138d7c80171e048dc895709260b9402b4005800a018c00580312571002e00a860d00e201a484f88350ffa20cc3d2883b0e761f5c36b800500c6014401985490816002c44c85bf0b421b24010839712be04146e384b50c8644bc23e83f507aa035c1a74071802a0d840194069802a0014028800d1e41018e00a803300a2001437b8069023e0e0c01880710a16018c6f186af0de22f244dc40718a1227aa018c031002901a600a91eb006500960068b16802b001458b8005001a202a002c00100d20094002801500e2151c34d8af3073a083c02589f30a12142c10f859f0a9a3e840424071800201c40348025000a369c00a800100722bcc1ce869b167a22246c28b4a80e300040348025000a00543388da700e220f43fb839d0d362cf48ba82a5164d01c681c839480d30004012869b004a000400a8af3004a001436b835300020f4c1ce88d11696183c038808b167900960028001004a003403a817d002a00044b88001073e40e441a87a100d208fc5428abf154e031c25981151be22e0401c4075801a01a411f8015000200940028da712e240e441a883d0f421fdc6bd807500720e7c5428aa7018e2fec08a854d10c2150c86f87c3010101d681c883d0fee20cc7e786d70aa2454c6c2871903ce35fc04840578f02071c03c81c500e900960068005000200544b88aed000a0e7c0338001159a427c41d873b0a8e2a9c4a78347159d0016000801507a6240c5b68bbb0db6015c5db860f000a333441d88330e763f3c03b82af004a00fc5768001176e183c5b686db000a333441d873b002a2eec48183d310663f3c1578025007e0c7c41e87f7036a12ec049808d06f616140f383ea812706d418f801500022eec48380930a9a154401c86b50142063422f88be812706d40008f8b16d901de0008b6d0db6015c5db8005199a20f43fb8015177601dc0da8093211600e2049caf1074229cc5c6845d0f0101de02b800116da1b6c5db8005199a20ec39d860f002a2eec049820f171a12d4351830507d20e942858a62800b241c2848503000a18cc0a94057800201dc5788057012a19048a88ee0812b0cb400a8bbb00ce0e845399151041e152484d8357074a0ee41eb854d0b361f4c26283870495015e5788057074202c4539405780ae3b8203bc001171a1914387807721c600e203bc0151776151c928815280af1904891403980ae101c01c405b8c9a00fa02bc09500b60e7402b905280b73c8c02bc03900b6015c8f1897f015e00ca02bc05700ee0256006803880ef016c03b84a7169d01de02d8095066e025a02bc05b0132016c6c78001013e31840338be5055e016c00a8057213e20cc7e7883b0e7625ec36b83d3014619146318875046648f45ac83ad075601da051c039185e454462d9249044a318a04fc0391176016c04ccd8f012f00045a7409580b6005402b803900ce36f484f8835106619844068fcf0002317c77a8c6081171b5c84f88331f9e40ec41e87f70a0612ec64787a9225e161432b855701c201d2038c37b210a02243f0820880b7016c63280711a9230d463684b50c16102c11f92e10072) (q (ReplayFast.packedGroup 6 0x6401a802d000e003c0218015001a000c272801b00aa4042005c019002a00d401b802d000e00140068001001600740128016803b000c1408019002a00d401b802d000e00140068001099202940128f8c8017140400c8015006a00b400383d3001e010c00682af000608fc00080130812016426e91b50f8a1fc441084c9014a104422683fb07fe01b402e801d0502007c01580a30016017a007c019006a003c2878015006a00340018019000e0c7c1bd80230236009c01084c90e1a0f941f580e302ce173c0eb82ed117e0adc20d8ca8804f008c1bd8035063e000c1288019000e143c00983eb02ce081c0ac803b03d5008e1bd8035063e006400a8037000a0034001823f0002004c2ec8c91004e0f9420483a50b7e1fec1cf8fcf011a00cc7488056802b00d400c800f10d60052001c019005200b401184ab0006006401c800d000a00bc011804f097600c201cc019004600bc255802d000602841ce8153097611b2001c417000500be00c802f005b0064016403580320042017c007002100b60078010805300dc00840238032004400c8037000a00340008023004b0e7c205808e804700640008011006e00240028329073e009404582ef00ad007e6698e3f086a38d200ece270ef6356c279814b021e075200dc4c9014a396c7ac8149028e356c8048eac803308dc1c0801b030a185400c401b8dce143400985150a6a081c28a86e70a1a004c8de898105f9006628684e50dce07a4009cd030025005e26480a51e7d004e00e8011814e00a400880010026102c026401380220e7400988892066010c00680b10022000404b8153012211b400f84b7002e018c2a885050c16288400d82bb2359005e1de807c8027003400b809e8023003404f80190002003403480b1003e2224050807700260044030401f805e04ac00f4011801a02c40148075007a01c41de8011110645ac0424013801a02c401481ad2066010c03a8889014201dc2a5806903e201c40118039003e15446a7860b0a0a28840098387060a08ec01640138de202c400f85ab0a9601ac92790ef023a00d4231841d03b2012c00986a8803f152c017801f00d6367c9274039807200bc09540398246003401480b103e201c40d68889014201dc2a5812b005b01d42a8805b0dbe16ac0bf8d4f0716182c97d901f2396192491c4029801a027a00fc045007100665ae8002802f000c4358b5d014d000e00b80031a89005e44280a7002b000c6df821e8007221400f8003110a007c0068015007e221400b801906e2007c006802915da009403280070a9a11441cf805100ae012436f91970a4e486a014c00d0051007e020839d110a00b4034801e808322140168097003d00b64428017005a0d8c053402d910a000400c83710a9a00b41d2804100c601e481a884b0fae02442058067003611f2020c02d074a2214000801906e21534096839d00ee024c038805b066a40d41fc884b109e1ff43d087d70e76031c20584b50c161f4423e80d70d4500b644280172136029a014c39f006500664388885002e421405388850086005c0168019210a04b44de85890b1e45ec38f80290ac62322014c09500520cc200cd085227e029a00bc88500de024404b8017040a0c64195831f014e00648c1878f008230640238053119101be00b820506320cac18f8885014e0e742a491e30032460c3c780410046024c6078cd1008e014e26e849f088e11aa00bc0170de21052026c39d0121005e026888506560cb40378019002e014a037c31f014d01364428061063e0cb4182804d1a96000494787fd104201bc1ce8071250e01da037c063250e11b2033c46d096a0242023c20f0a9206e4442808903b600346c883db008e01ca02fc091022e023a028c05108d90136026821c80a30034027c39f011501361ce80a8809714742bb40398a7a00e2022c45f007100fe2ad8038805f063c01c40278a8600e2011c1ff009500660068da0802f02f41b9401388b61162001c003005e001600980910d26000400180050031000e0018013801211b2001c643054e1a4c04b800d0132000c0318045035a01e436f801300720c7c00b823f004e3ec42d5867d0cf60ecc227802310961c5438b8551074a28540a94027863e005c11f80010d260184156809c80471ff4011806316de01843bb8000804700343f287d7002600e401f8aed02a645f40d0913b0121007e00380a7000245442a4820f1792012c28081550b3e131c2d6401b8122014415f82c1013e029c00f80270035007e053809100a20afc1608889003711b410080008033182c25a80632402207c7e788210fae102c1778025078a08fc00c801b01020c7c48f852480370e9469581d100f1006630584b5112a1b043a0401380261f343218853080a005c153801905e2007c04c40198032021c00085ab048e0182009c01b080a004a00dc05f003610e41d986d308be0aaa00dc2a70da216c4413801a8027004c11f800100321cc432483c48027190c3498013054e1b442d8801b8726064c45f4019812200561cf808e8013242c00388890131001e112804d12160024112800706f60d7c0e181e700c2005484c84ab009e0a9c1d290e30072000401283bd015a020c3d88066802b001c1bd81c300c224441af8203042200241d290e30072089400091ef064e1914324866b1976009440480ad009e) (ReplayFast.packedGroup 2 0x32004400c8037000a003400080030c16002402740038032000c01a800d002a003c021802d000e002c009827f0502007412984c9014a17dc2088fb71b2604941fd814f003d004e001801700b2002c00c8035005a001c00780150026132405284111eba076430c40178016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30918 : (runProg 6 (evenMask 217) (s30918,get4 s30918 0) p30918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h84 h90 h93 h100 h102 h106 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,(R (R Z4788 u90 90) u102 102),Z788,Z788⟩,⟨(R u65 Z1698 65),Z5508,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u36 Z2669 36),Z7061,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4055,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1011 84),(R Z4955 u102 102),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1981 7),Z5848,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2866,Z7300,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z398 1),(R Z4288 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5214,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z6772,Z2242,Z2242⟩,⟨Z3117,Z7626,Z3117,Z3117⟩⟩,⟨⟨(R Z620 u29 29),Z4631,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1440 84),(R Z5348 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6865,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3471,Z7799,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z810,Z4834,Z810,Z810⟩,⟨(R Z1814 u100 100),(R Z5641 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7120,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z298 u102 102),Z4103,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1051 93),Z4990,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2019 71),Z5868,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7416,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4307 u90 90),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1220 84),Z5246,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2308,Z6800,Z2308,Z2308⟩,⟨(R (R Z3258 u125 125) u128 128),Z7698,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z660 30),Z4672,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5394 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2507,Z6893,Z2507,Z2507⟩,⟨Z3564,Z7827,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z869,(R Z4892 u114 114),Z869,Z869⟩,⟨(R u36 Z1834 36),(R (R Z5738 u102 102) u114 114),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 Z2800 126),Z7166,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4210 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1093 30),Z5037,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2050,Z6731,Z2050,Z2050⟩,⟨(R u57 Z2939 57),Z7479,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z548,Z4442,Z548,Z548⟩,⟨(R u30 Z1305 30),Z5295,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2377 126),Z6822,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R Z7744 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),Z4707,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1588,(R Z5410 u90 90),Z1588,Z1588⟩,⟨Z2613,(R Z6982 u28 28),Z2613,Z2613⟩,⟨Z3649,Z7849,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),Z4933,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1919 u102 102),(R Z5824 u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2848,Z7260,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z342 7),Z4247,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5054,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),Z6752,(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨(R u57 Z3033 57),Z7557,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z578,(R Z4537 u102 102),Z578,Z578⟩,⟨Z1379,Z5311,Z1379,Z1379⟩,⟨Z2431,(R Z6846 u28 28),Z2431,Z2431⟩,⟨Z3412,(R Z7764 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),(R Z4745 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R Z5461 u102 102),Z1649,Z1649⟩,⟨Z2651,Z7020,Z2651,Z2651⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z797,(R Z4794 u90 90),Z797,Z797⟩,⟨Z1712,(R Z5605 u102 102),Z1712,Z1712⟩,⟨Z2677,Z7075,Z2677,Z2677⟩⟩,⟨⟨Z262,(R Z4060 u90 90),Z262,Z262⟩,⟨(R u84 Z1016 84),Z4962,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1990 7),(R Z5854 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2873,Z7327,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z418 65),(R Z4293 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,Z5218,Z1197,Z1197⟩,⟨(R u36 Z2262 36),(R Z6783 u28 28),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R Z3121 u122 122),(R Z7644 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z629,(R Z4650 u114 114),Z629,Z629⟩,⟨(R u93 Z1487 93),(R (R Z5365 u90 90) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2484,Z6869,Z2484,Z2484⟩,⟨Z3500,Z7808,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),(R Z4856 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1822 36),Z5647,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2748,(R Z7133 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z310 7),Z4116,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u93 Z1064 93),(R Z5007 u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2024,Z5872,Z2024,Z2024⟩,⟨Z2908,(R Z7445 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z496,Z4317,Z496,Z496⟩,⟨Z1224,(R Z5264 u102 102),Z1224,Z1224⟩,⟨(R (R Z2318 u46 46) u61 61),Z6806,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),Z7713,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z679,(R Z4683 u114 114),Z679,Z679⟩,⟨Z1562,(R Z5398 u90 90),Z1562,Z1562⟩,⟨(R u57 Z2518 57),(R Z6922 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7832,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z884,Z4899,Z884,Z884⟩,⟨(R u36 Z1838 36),(R Z5743 u102 102),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2825,(R Z7192 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4222,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1109,Z5041,Z1109,Z1109⟩,⟨(R (R Z2077 u100 100) u102 102),Z6737,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z2946 57),Z7506,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z555,Z4452,Z555,Z555⟩,⟨Z1358,(R Z5299 u114 114),Z1358,Z1358⟩,⟨(R u126 Z2390 126),(R Z6829 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,(R Z7750 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),Z4719,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1592 93),(R Z5414 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2629,(R Z6993 u28 28),Z2629,Z2629⟩,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),(R Z4937 u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1923,Z5830,Z1923,Z1923⟩,⟨Z2853,Z7273,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z362 71),Z4252,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5195 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2220 107),Z6757,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3048 121),(R Z7589 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z584,(R Z4542 u102 102),Z584,Z584⟩,⟨Z1390,(R Z5319 u90 90),Z1390,Z1390⟩,⟨Z2435,Z6851,Z2435,Z2435⟩,⟨Z3424,Z7774,Z3424,Z3424⟩⟩,⟨⟨Z762,(R Z4768 u90 90),Z762,Z762⟩,⟨(R (R Z1656 u94 94) u128 128),Z5490,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2657,Z7029,Z2657,Z2657⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z801,(R Z4798 u90 90),Z801,Z801⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5630,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2697,Z7079,Z2697,Z2697⟩⟩,⟨⟨Z270,(R Z4077 u102 102),Z270,Z270⟩,⟨(R u84 Z1020 84),(R Z4980 u102 102),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1996 7),(R Z5858 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2877,(R Z7356 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z430 65),(R Z4298 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R Z5236 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2274 107),Z6788,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3211,Z7668,Z3211,Z3211⟩⟩,⟨⟨(R u93 Z641 93),Z4655,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5369 u90 90) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2491,Z6875,Z2491,Z2491⟩,⟨Z3517,Z7813,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z4883 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1826 36),(R Z5728 u102 102),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2758,Z7147,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z317 7),(R Z4190 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5011 u102 102),Z1077,Z1077⟩,⟨(R u36 Z2036 36),Z6717,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2917,Z7454,Z2917,Z2917⟩⟩,⟨⟨(R Z518 u43 43),(R Z4347 u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1228,Z5285,Z1228,Z1228⟩,⟨Z2323,Z6812,Z2323,Z2323⟩,⟨Z3325,Z7728,Z3325,Z3325⟩⟩,⟨⟨Z689,(R Z4691 u114 114),Z689,Z689⟩,⟨(R Z1577 u29 29),(R Z5402 u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 Z2550 121),Z6939,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,Z7837,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),Z4903,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1879,(R Z5748 u102 102),Z1879,Z1879⟩,⟨Z2829,Z7220,Z2829,Z2829⟩⟩,⟨⟨Z334,(R Z4229 u114 114),Z334,Z334⟩,⟨Z1118,(R Z5045 u114 114),Z1118,Z1118⟩,⟨(R Z2081 u100 100),Z6741,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2962 121),(R Z7524 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z564,Z4463,Z564,Z564⟩,⟨(R Z1364 u28 28),Z5303,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,Z6834,Z2404,Z2404⟩,⟨Z3375,(R Z7754 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),Z4730,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1604,(R Z5432 u102 102),Z1604,Z1604⟩,⟨Z2635,(R Z6998 u28 28),Z2635,Z2635⟩,Z3665⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4026 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R Z4945 u90 90),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,(R Z5838 u114 114),Z1937,Z1937⟩,⟨Z2857,Z7278,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4269 u90 90) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R (R Z5202 u90 90) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2224 107),Z6761,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7605,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z588,(R Z4547 u102 102),Z588,Z588⟩,⟨(R u84 Z1425 84),(R Z5324 u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2443,Z6857,Z2443,Z2443⟩,⟨Z3434,Z7783,Z3434,Z3434⟩⟩,⟨⟨Z771,Z4777,Z771,Z771⟩,⟨(R u1 Z1666 1),(R Z5496 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z7043 u28 28),Z2661,Z2661⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z806,(R Z4827 u102 102),Z806,Z806⟩,⟨(R Z1791 u43 43),Z5637,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7100,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z294,Z4095,Z294,Z294⟩,⟨(R Z1044 u29 29),Z4986,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2012 71),(R Z5862 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,Z7378,Z2888,Z2888⟩⟩,⟨⟨(R Z462 u42 42),(R Z4302 u90 90),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1213 84),Z5242,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u106 Z2281 106),Z6795,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7690 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z653,Z4662,Z653,Z653⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5390 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2503 u128 128),Z6879,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3545,Z7823,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4887,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1830 36),(R Z5734 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2767 u125 125),Z7158,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4196,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5033,Z1082,Z1082⟩,⟨Z2046,Z6725,Z2046,Z2046⟩,⟨(R Z2926 u128 128),Z7469,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u107 Z538 107),Z4365,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1276 121),Z5290,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u105 105) u125 125),Z6816,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3333,(R Z7736 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z701 u94 94),Z4700,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u93 Z1581 93),(R (R Z5406 u90 90) u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6957,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3620,Z7845,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3931 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R Z4926 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1908,(R Z5752 u102 102),Z1908,Z1908⟩,⟨Z2836,(R Z7250 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),Z4239,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u94 94),Z5049,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2173 106),Z6746,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3020 57),Z7541,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z573,(R Z4527 u102 102),Z573,Z573⟩,⟨Z1372,Z5307,Z1372,Z1372⟩,⟨Z2415,(R Z6842 u28 28),Z2415,Z2415⟩,⟨Z3385,(R Z7759 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),Z4738,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5440,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2644,Z7011,Z2644,Z2644⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4042,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4949 u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5842 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2862,Z7286,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z370 71),(R Z4283 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z5206 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R Z2237 u105 105) 107),Z6766,(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7614,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z593,(R Z4552 u102 102),Z593,Z593⟩,⟨(R u84 Z1429 84),(R Z5344 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2454,Z6861,Z2454,Z2454⟩,⟨Z3446,Z7792,Z3446,Z3446⟩⟩,⟨⟨Z777,Z4782,Z777,Z777⟩,⟨(R u1 Z1675 1),Z5503,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2665,Z7049,Z2665,Z2665⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z790,(R Z4791 u90 90),Z790,Z790⟩,⟨(R u65 Z1701 65),(R (R Z5602 u102 102) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,Z7063,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4056,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1012 84),Z4959,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1984 7),Z5849,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2868,Z7301,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4289 u90 90) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1177,Z5215,Z1177,Z1177⟩,⟨(R u36 Z2259 36),Z6773,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7632,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z621,Z4635,Z621,Z621⟩,⟨(R Z1443 u90 90),(R Z5349 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2479 u64 64),Z6866,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3489,Z7800,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4836,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1819 36),(R Z5642 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7123,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z303 7),Z4107,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u93 Z1054 93),(R Z5004 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2021 71),Z5869,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7427,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4308 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1221 84),(R Z5260 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,Z6801,Z2310,Z2310⟩,⟨(R (R Z3259 u125 125) u128 128),Z7705,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z663,(R Z4675 u114 114),Z663,Z663⟩,⟨(R u30 (R Z1521 u29 29) 30),(R Z5395 u90 90),(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨(R u57 Z2509 57),Z6894,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7828,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,(R Z4893 u114 114),Z873,Z873⟩,⟨(R u36 Z1835 36),(R (R Z5740 u102 102) u114 114),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u126 Z2807 126),Z7168,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4211 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,Z5038,Z1105,Z1105⟩,⟨Z2054,Z6733,Z2054,Z2054⟩,⟨(R u57 Z2940 57),Z7481,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z550,(R Z4445 u114 114),Z550,Z550⟩,⟨(R (R Z1312 u28 28) u58 58),Z5296,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6823,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3351,(R Z7746 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),Z4711,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1589,(R Z5411 u90 90),Z1589,Z1589⟩,⟨Z2619,Z6985,Z2619,Z2619⟩,⟨Z3651,Z7851,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z4934,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u102 102),(R Z5825 u114 114),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2850,Z7265,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z343 7),Z4248,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5055,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z6753,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R u121 Z3045 121),Z7559,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z579,(R Z4539 u102 102),Z579,Z579⟩,⟨Z1384,Z5312,Z1384,Z1384⟩,⟨(R u107 Z2432 107),(R Z6847 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3413,(R Z7768 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),Z4747,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1653 u94 94),(R Z5463 u102 102),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2652,Z7022,Z2652,Z2652⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z798,(R Z4795 u90 90),Z798,Z798⟩,⟨(R u36 Z1724 36),(R Z5606 u102 102),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2678 36),Z7076,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z267,Z4070,Z267,Z267⟩,⟨(R u84 Z1017 84),Z4963,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),(R Z5855 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2874,Z7337,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z421 65),(R Z4295 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,Z5219,Z1198,Z1198⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6785,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z7645 u28 28),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4651 u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1490 93),(R (R Z5366 u90 90) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2485,Z6871,Z2485,Z2485⟩,⟨Z3501,Z7809,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z830 1),(R Z4857 u102 102),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1823 36),Z5648,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2749,(R Z7136 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z312 7),Z4117,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u93 Z1067 93),(R Z5008 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2030,Z6714,Z2030,Z2030⟩,⟨Z2910,(R Z7446 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z499,Z4319,Z499,Z499⟩,⟨(R u84 Z1225 84),(R Z5265 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6808 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3319,Z7714,Z3319,Z3319⟩⟩,⟨⟨Z680,(R Z4684 u114 114),Z680,Z680⟩,⟨Z1571,(R Z5399 u90 90),Z1571,Z1571⟩,⟨(R u121 Z2544 121),Z6925,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3598,Z7833,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u20 20),Z4900,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1839 36),(R Z5744 u102 102),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2826,Z7195,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),Z4223,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R Z5042 u114 114),Z1112,Z1112⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6738 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7510,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z557,Z4453,Z557,Z557⟩,⟨Z1361,(R Z5300 u114 114),Z1361,Z1361⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6831,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3359,(R Z7751 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),Z4724,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1594 93),(R Z5415 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2632,(R Z6994 u28 28),Z2632,Z2632⟩,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4006 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R Z4939 u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,Z5833,Z1925,Z1925⟩,⟨Z2854,Z7274,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z363 71),(R Z4261 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R Z5197 u90 90) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2221 107),Z6758,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3055 121),(R Z7590 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z585,(R Z4543 u102 102),Z585,Z585⟩,⟨Z1391,(R Z5320 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2438 107),Z6852,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3425,Z7777,Z3425,Z3425⟩⟩,⟨⟨Z764,Z4771,Z764,Z764⟩,⟨(R (R Z1658 u94 94) u128 128),Z5491,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2658,Z7032,Z2658,Z2658⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3808,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z803,Z4800,Z803,Z803⟩,⟨Z1765,(R Z5632 u114 114),Z1765,Z1765⟩,⟨(R u84 Z2699 84),Z7080,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z285,(R Z4079 u102 102),Z285,Z285⟩,⟨(R u84 Z1021 84),Z4983,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1997 7),(R Z5859 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,(R Z7357 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z436 u105 105),(R Z4299 u90 90),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u84 Z1209 84),Z5239,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2275 107),Z6789,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3231,Z7669,Z3231,Z3231⟩⟩,⟨⟨(R u93 Z644 93),Z4656,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5370 u90 90) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2495,Z6876,Z2495,Z2495⟩,⟨Z3519,Z7817,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4884,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1827 36),(R Z5729 u102 102),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2761,Z7150,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),(R Z4191 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1078 30),(R Z5030 u114 114),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2041 36),Z6719,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2920,Z7461,Z2920,Z2920⟩⟩,⟨⟨(R Z519 u43 43),Z4352,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1235,(R Z5286 u114 114),Z1235,Z1235⟩,⟨Z2330,Z6813,Z2330,Z2330⟩,⟨Z3326,Z7729,Z3326,Z3326⟩⟩,⟨⟨Z691,Z4695,Z691,Z691⟩,⟨Z1578,(R (R Z5403 u90 90) u114 114),Z1578,Z1578⟩,⟨(R u121 Z2551 121),Z6940,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z7839,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R Z4921 u90 90),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,(R Z5749 u102 102),Z1893,Z1893⟩,⟨Z2830,Z7241,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z335 7),(R Z4231 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,(R Z5046 u114 114),Z1121,Z1121⟩,⟨(R (R Z2082 u100 100) u102 102),Z6743,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7526 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z570 u28 28),Z4464,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1365 u28 28),Z5304,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2405,Z6838,Z2405,Z2405⟩,⟨Z3378,(R Z7755 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),Z4732,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨Z2640,(R Z6999 u28 28),Z2640,Z2640⟩,Z3670⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4030,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1003 84),(R (R Z4946 u90 90) u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5839 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2858,Z7281,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4270 u90 90) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z5203 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2225 107),Z6762,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3059 121),Z7607,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z590,(R Z4548 u102 102),Z590,Z590⟩,⟨Z1426,(R Z5325 u90 90),Z1426,Z1426⟩,⟨(R u107 Z2444 107),Z6858,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3437,Z7787,Z3437,Z3437⟩⟩,⟨⟨Z773,(R Z4778 u114 114),Z773,Z773⟩,⟨(R u1 Z1668 1),(R Z5498 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2662,Z7045,Z2662,Z2662⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z807,Z4831,Z807,Z807⟩,⟨(R u107 Z1802 107),(R Z5638 u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2719,Z7102,Z2719,Z2719⟩⟩,⟨⟨(R Z295 u102 102),Z4096,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1046,Z4987,Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z5864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2897,Z7383,Z2897,Z2897⟩⟩,⟨⟨(R u106 Z470 106),(R Z4303 u90 90),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u84 Z1215 84),Z5243,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2287,(R Z6796 u28 28),Z2287,Z2287⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7692 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5391 u90 90) u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2504 u128 128),Z6881,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3546,Z7824,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4888,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1831 36),(R Z5735 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2769 u125 125),Z7163,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4201,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1087 30),Z5034,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u36 Z2047 36),Z6726,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2928 u128 128),Z7470,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z540,Z4367,Z540,Z540⟩,⟨(R u121 Z1277 121),Z5291,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u125 125),Z6817,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,(R Z7741 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z702 u94 94),Z4702,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u93 Z1582 93),(R (R Z5407 u90 90) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6964,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3644,Z7846,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,⟨(R Z940 u20 20),Z4929,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1909,(R Z5817 u114 114),Z1909,Z1909⟩,⟨Z2837,(R Z7252 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z339 7),Z4241,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),Z5050,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2175 106),Z6747,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3022 57),Z7547,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z574,(R (R Z4531 u102 102) u114 114),Z574,Z574⟩,⟨Z1373,Z5308,Z1373,Z1373⟩,⟨(R u107 Z2428 107),(R Z6843 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3386,(R Z7760 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R Z4740 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z5442,Z1637,Z1637⟩,⟨Z2645,Z7014,Z2645,Z2645⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4044,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4950 u90 90),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5845,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2863,Z7288,Z2863,Z2863⟩⟩,⟨⟨Z386,(R Z4285 u90 90),Z386,Z386⟩,⟨(R u71 Z1171 71),(R Z5207 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 (R Z2238 u105 105) 107),Z6767,(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7616,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z594,(R Z4625 u114 114),Z594,Z594⟩,⟨(R u84 Z1437 84),(R Z5345 u90 90),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2463,Z6862,Z2463,Z2463⟩,⟨Z3447,Z7793,Z3447,Z3447⟩⟩,⟨⟨Z779,Z4783,Z779,Z779⟩,⟨(R u65 Z1689 65),Z5505,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z7050,Z2666,Z2666⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z794,(R Z4792 u90 90),Z794,Z794⟩,⟨(R u65 Z1704 65),(R Z5603 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u36 Z2672 36),(R Z7072 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4960 u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1986 7),Z5850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2869,Z7304,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4291 u90 90) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,(R Z5216 u114 114),Z1182,Z1182⟩,⟨(R u36 Z2260 36),Z6774,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7636,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R Z625 u29 29),Z4644,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1484 93),(R Z5350 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6867,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3491,Z7801,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4837,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1820 36),Z5643,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7130 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4114,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1056,(R Z5005 u102 102),Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z5870,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2905,(R Z7434 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R Z487 u90 90),(R Z4309 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1222,(R Z5261 u102 102),Z1222,Z1222⟩,⟨Z2313,Z6803,Z2313,Z2313⟩,⟨(R (R Z3260 u125 125) u128 128),Z7707,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4676 u114 114),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1553,(R Z5396 u90 90),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6895,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7829,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z881,Z4896,Z881,Z881⟩,⟨(R u36 Z1836 36),(R (R Z5741 u102 102) u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2813 126),Z7170,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4212 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1106,Z5039,Z1106,Z1106⟩,⟨Z2064,Z6734,Z2064,Z2064⟩,⟨(R u57 Z2941 57),Z7484,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,(R Z4447 u114 114),Z551,Z551⟩,⟨Z1341,Z5297,Z1341,Z1341⟩,⟨(R u126 Z2384 126),Z6826,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,(R Z7747 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),Z4714,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1590 93),(R Z5412 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2620,Z6987,Z2620,Z2620⟩,⟨Z3653,Z7852,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3976,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),Z4935,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1921 u102 102),(R Z5826 u114 114),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2851,Z7267,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z344 7),Z4249,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z5056,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z6754 u28 28),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R u121 Z3046 121),Z7562,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z582,(R Z4540 u102 102),Z582,Z582⟩,⟨Z1388,(R Z5314 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2433 107),Z6848,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3415,Z7769,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),Z4749,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5482 u114 114),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2655,Z7025,Z2655,Z2655⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z799,(R Z4796 u90 90),Z799,Z799⟩,⟨(R u36 Z1725 36),(R Z5607 u102 102),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u36 Z2680 36),Z7077,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z268,Z4071,Z268,Z268⟩,⟨(R u84 Z1018 84),Z4964,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1993 7),(R Z5856 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2875,Z7338,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z424 65),(R Z4296 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5220,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 (R u106 Z2271 106) 107),Z6786,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R u126 Z3207 126),(R Z7649 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z632,(R Z4652 u114 114),Z632,Z632⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z5367 u90 90) u102 102) u114 114),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2487,Z6872,Z2487,Z2487⟩,⟨Z3503,Z7810,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4858 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1824 36),Z5652,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2755,Z7140,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z314 7),Z4119,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1072,(R Z5009 u102 102),Z1072,Z1072⟩,⟨Z2032,Z6715,Z2032,Z2032⟩,⟨Z2911,(R Z7448 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z514,Z4339,Z514,Z514⟩,⟨(R u84 Z1226 84),(R Z5266 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6810,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,Z7723,Z3321,Z3321⟩⟩,⟨⟨Z682,(R Z4686 u114 114),Z682,Z682⟩,⟨Z1572,(R Z5400 u90 90),Z1572,Z1572⟩,⟨(R u121 Z2547 121),Z6926,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,Z7834,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z886 u20 20),Z4901,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u36 Z1844 36),(R Z5745 u102 102),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2827,Z7198,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z332 71),Z4225,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R Z5043 u114 114),Z1114,Z1114⟩,⟨(R (R Z2079 u100 100) u102 102),Z6739,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2955 121),Z7516,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z559,Z4455,Z559,Z559⟩,⟨(R Z1362 u28 28),(R Z5301 u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,Z6832,Z2401,Z2401⟩,⟨Z3372,(R Z7752 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),Z4727,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1595 93),(R Z5416 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2633,(R Z6995 u28 28),Z2633,Z2633⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,⟨(R u84 Z1000 84),(R (R Z4941 u90 90) u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1928,Z5835,Z1928,Z1928⟩,⟨Z2855,Z7275,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z364 71),(R Z4262 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R Z5200 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2222 107),Z6759,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7595 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z586,(R Z4544 u102 102),Z586,Z586⟩,⟨Z1392,(R (R Z5321 u90 90) u114 114),Z1392,Z1392⟩,⟨(R u107 Z2439 107),Z6854,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3427,Z7778,Z3427,Z3427⟩⟩,⟨⟨Z765,(R Z4773 u102 102),Z765,Z765⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨Z2659,Z7036,Z2659,Z2659⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,Z4806,Z804,Z804⟩,⟨(R u36 Z1768 36),Z5634,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u84 Z2701 84),Z7090,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z287,Z4093,Z287,Z287⟩,⟨(R u84 Z1022 84),Z4984,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u71 Z2007 71),(R Z5860 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2884,Z7365,Z2884,Z2884⟩⟩,⟨⟨Z440,(R Z4300 u90 90),Z440,Z440⟩,⟨Z1210,Z5240,Z1210,Z1210⟩,⟨(R u107 Z2278 107),Z6791,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7671,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z647,Z4657,Z647,Z647⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5371 u90 90) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2498,Z6877,Z2498,Z2498⟩,⟨Z3521,Z7818,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z4885,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1828 36),(R Z5730 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2764,Z7153,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z319 71),(R Z4192 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z5031,Z1079,Z1079⟩,⟨(R u36 Z2042 36),Z6720,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2923,Z7463,Z2923,Z2923⟩⟩,⟨⟨(R u107 Z529 107),Z4355,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u57 Z1239 57),Z5288,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z6814,Z2336,Z2336⟩,⟨Z3327,Z7732,Z3327,Z3327⟩⟩,⟨⟨Z693,Z4696,Z693,Z693⟩,⟨(R Z1579 u29 29),(R (R Z5404 u90 90) u114 114),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2556 u114 114),Z6943,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3613,Z7843,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3899,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4922,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1894,(R Z5750 u102 102),Z1894,Z1894⟩,⟨Z2833,Z7243,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z336 7),(R Z4232 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),Z5047,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2100 57),Z6744,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,(R Z7527 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z571 u28 28),(R Z4525 u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1366 u28 28),Z5305,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2409,(R Z6840 u28 28),Z2409,Z2409⟩,⟨Z3382,(R Z7756 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),Z4734,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u30 Z1608 30),(R Z5437 u114 114),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2642,Z7004,Z2642,Z2642⟩,Z3671⟩⟩,⟨⟨⟨Z194,Z4031,Z194,Z194⟩,⟨(R u84 Z1004 84),(R Z4947 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1946 u46 46),(R Z5840 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2859,Z7283,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4271 u90 90) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5204 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2233 107),Z6764,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7610,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z591,(R Z4549 u102 102),Z591,Z591⟩,⟨Z1427,(R Z5326 u90 90),Z1427,Z1427⟩,⟨(R u107 Z2446 107),Z6859,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3443,Z7789,Z3443,Z3443⟩⟩,⟨⟨Z774,Z4779,Z774,Z774⟩,⟨(R u1 Z1672 1),Z5501,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z7046,Z2663,Z2663⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,(R Z4832 u114 114),Z808,Z808⟩,⟨(R u107 Z1805 107),(R Z5639 u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2735,Z7106,Z2735,Z2735⟩⟩,⟨⟨(R Z296 u102 102),(R Z4097 u114 114),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1048 u29 29),Z4988,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u71 Z2016 71),Z5866,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7397,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4304 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1217,Z5244,Z1217,Z1217⟩,⟨Z2295,Z6798,Z2295,Z2295⟩,⟨Z3255,(R Z7694 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u30 Z655 30),Z4668,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5392 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2505 u128 128),Z6883,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3547,Z7825,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R Z4890 u114 114),Z859,Z859⟩,⟨(R u36 Z1832 36),(R Z5736 u102 102),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2770 u125 125),Z7164,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4203,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,Z5035,Z1088,Z1088⟩,⟨(R u36 Z2048 36),Z6728,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2929 u128 128),Z7472,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z546,(R Z4427 u102 102),Z546,Z546⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5292 u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2346 u105 105) u125 125),Z6818,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3337,(R Z7742 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z703 u94 94),Z4703,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u93 Z1583 93),(R Z5408 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6976,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,Z7847,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3951 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),Z4930,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1911,Z5821,Z1911,Z1911⟩,⟨Z2839,(R Z7253 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z340 7),Z4243,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),Z5052,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2177 106),Z6748,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3029 57),Z7548,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z575,(R (R Z4532 u102 102) u114 114),Z575,Z575⟩,⟨Z1375,Z5309,Z1375,Z1375⟩,⟨Z2429,(R Z6844 u28 28),Z2429,Z2429⟩,⟨Z3388,(R Z7761 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),Z4743,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,(R Z5459 u102 102),Z1638,Z1638⟩,⟨Z2646,Z7017,Z2646,Z2646⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4046,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1009 84),(R Z4951 u90 90),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5846,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2864,Z7292,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z389 1),(R Z4286 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5209,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R Z2239 u105 105) 107),Z6768,(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7623,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z596,(R Z4627 u114 114),Z596,Z596⟩,⟨(R u84 Z1438 84),(R (R Z5346 u90 90) u114 114),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6863,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3458,Z7796,Z3458,Z3458⟩⟩,⟨⟨Z780,(R Z4784 u90 90),Z780,Z780⟩,⟨(R u65 Z1692 65),Z5506,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z7051,Z2667,Z2667⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3787,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z796,(R (R Z4793 u90 90) u114 114),Z796,Z796⟩,⟨(R Z1706 u105 105),(R Z5604 u102 102),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u36 Z2674 36),Z7074,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z247,(R Z4059 u90 90),Z247,Z247⟩,⟨(R u84 Z1014 84),Z4961,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1987 7),Z5852,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2872,Z7315,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4292 u90 90) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1186,Z5217,Z1186,Z1186⟩,⟨Z2261,Z6782,Z2261,Z2261⟩,⟨(R (R Z3120 u122 122) u128 128),Z7641,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4649 u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1485 93),(R Z5351 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2482,Z6868,Z2482,Z2482⟩,⟨Z3498,Z7803,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z4852 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1821 36),Z5645,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7132 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4115,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1058 93),(R (R Z5006 u102 102) u114 114),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2023 71),Z5871,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2907,Z7437,Z2907,Z2907⟩⟩,⟨⟨Z493,(R Z4311 u90 90),Z493,Z493⟩,⟨Z1223,(R (R Z5262 u102 102) u114 114),Z1223,Z1223⟩,⟨(R (R Z2316 u46 46) u61 61),Z6805,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7710,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4679 u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1560,(R (R Z5397 u90 90) u114 114),Z1560,Z1560⟩,⟨(R u57 Z2516 57),Z6910,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,Z7830,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,Z4897,Z882,Z882⟩,⟨(R u36 Z1837 36),(R (R Z5742 u102 102) u114 114),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2821 u102 102) u114 114),Z7183,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩⟩,⟨⟨(R u71 Z329 71),Z4221,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨Z2076,Z6735,Z2076,Z2076⟩,⟨(R u57 Z2945 57),Z7488,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z553,(R Z4448 u114 114),Z553,Z553⟩,⟨Z1355,(R Z5298 u114 114),Z1355,Z1355⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6827,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3353,(R Z7749 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),Z4716,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1591 93),(R Z5413 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2623,Z6990,Z2623,Z2623⟩,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3982,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z4936,Z969,Z969⟩,⟨(R Z1922 u102 102),(R Z5827 u114 114),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2852,Z7270,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z361 71),Z4251,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5193 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6756,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7566,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z583,(R Z4541 u102 102),Z583,Z583⟩,⟨Z1389,(R (R Z5316 u90 90) u102 102),Z1389,Z1389⟩,⟨(R u107 Z2434 107),Z6849,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3422,Z7771,Z3422,Z3422⟩⟩,⟨⟨Z758,Z4750,Z758,Z758⟩,⟨(R (R Z1655 u94 94) u128 128),Z5489,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2656,Z7027,Z2656,Z2656⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z800,(R Z4797 u90 90),Z800,Z800⟩,⟨(R u36 Z1728 36),(R Z5626 u114 114),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u36 Z2683 36),Z7078,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z269,Z4072,Z269,Z269⟩,⟨(R u84 Z1019 84),Z4965,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1995 7),(R Z5857 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2876,(R Z7355 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z427 65),(R Z4297 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5221,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 (R u106 Z2272 106) 107),Z6787,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7650 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u93 Z635 93),Z4654,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5368 u90 90) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2489,Z6874,Z2489,Z2489⟩,⟨Z3505,Z7812,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4881,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1825 36),(R (R Z5726 u102 102) u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2757,Z7145,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z316 7),(R Z4189 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5010 u102 102),Z1076,Z1076⟩,⟨(R u36 Z2035 36),Z6716,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2916,(R Z7451 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R Z515 u43 43),Z4342,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1227 84),(R Z5267 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2321 u61 61),Z6811,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3322,Z7725,Z3322,Z3322⟩⟩,⟨⟨Z683,(R Z4688 u114 114),Z683,Z683⟩,⟨(R Z1574 u29 29),(R Z5401 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2548 121),(R Z6936 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7835,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z890 u20 20),Z4902,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1871,(R Z5747 u102 102),Z1871,Z1871⟩,⟨Z2828,Z7200,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z333 71),Z4227,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1115,(R Z5044 u114 114),Z1115,Z1115⟩,⟨(R Z2080 u102 102),Z6740,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2957 121),Z7520,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z561,Z4456,Z561,Z561⟩,⟨(R Z1363 u28 28),(R Z5302 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2403,Z6833,Z2403,Z2403⟩,⟨Z3373,(R Z7753 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),Z4728,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1598,(R Z5417 u90 90),Z1598,Z1598⟩,⟨Z2634,(R Z6996 u28 28),Z2634,Z2634⟩,Z3663⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4024,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z1001 84),(R Z4944 u90 90),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨Z2856,Z7276,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z365 71),(R Z4263 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z5201 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2223 107),Z6760,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3057 121),(R Z7596 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z587,(R Z4546 u102 102),Z587,Z587⟩,⟨Z1393,(R Z5323 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2440 107),Z6856,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3428,Z7780,Z3428,Z3428⟩⟩,⟨⟨Z770,Z4776,Z770,Z770⟩,⟨(R u1 Z1663 1),(R Z5494 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z7038,Z2660,Z2660⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,(R Z4807 u114 114),Z805,Z805⟩,⟨(R u36 Z1771 36),Z5636,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u84 Z2710 84),Z7099,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z290,Z4094,Z290,Z290⟩,⟨Z1023,(R Z4985 u114 114),Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R Z5861 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2885,Z7370,Z2885,Z2885⟩⟩,⟨⟨Z452,(R Z4301 u90 90),Z452,Z452⟩,⟨Z1212,(R Z5241 u114 114),Z1212,Z1212⟩,⟨(R u106 Z2280 106),Z6794,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7689 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z652,Z4659,Z652,Z652⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5372 u90 90) u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2501 u128 128),Z6878,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3524,Z7820,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4886,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1829 36),(R (R Z5732 u102 102) u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2766 u125 125),Z7156,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4195,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1081 30),Z5032,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2044,Z6724,Z2044,Z2044⟩,⟨(R Z2925 u128 128),Z7466,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u107 Z535 107),Z4364,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5289,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2342 u105 105) u125 125),Z6815,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3328,(R Z7734 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z696,Z4699,Z696,Z696⟩,⟨(R u93 Z1580 93),(R (R Z5405 u90 90) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2576,Z6953,Z2576,Z2576⟩,⟨Z3619,Z7844,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z4924,Z917,Z917⟩,⟨Z1897,(R Z5751 u102 102),Z1897,Z1897⟩,⟨Z2834,(R Z7249 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z337 7),Z4235,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),Z5048,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2102 57),Z6745,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),(R Z7529 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4526 u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1370,Z5306,Z1370,Z1370⟩,⟨Z2411,(R Z6841 u28 28),Z2411,Z2411⟩,⟨Z3384,(R Z7757 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),(R Z4735 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,Z5439,Z1614,Z1614⟩,⟨Z2643,Z7009,Z2643,Z2643⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4032,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1005 84),(R Z4948 u90 90),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1947 u54 54),(R Z5841 u114 114),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2860,Z7285,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4272 u90 90) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5205 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2236 u105 105) 107),Z6765,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,⟨Z3071,Z7613,Z3071,Z3071⟩⟩,⟨⟨Z592,(R Z4551 u102 102),Z592,Z592⟩,⟨(R u84 Z1428 84),(R (R Z5341 u90 90) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2451,Z6860,Z2451,Z2451⟩,⟨Z3445,Z7790,Z3445,Z3445⟩⟩,⟨⟨Z776,Z4780,Z776,Z776⟩,⟨(R u1 Z1674 1),Z5502,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2664,Z7048,Z2664,Z2664⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z4833,Z809,Z809⟩,⟨(R u107 Z1808 107),(R Z5640 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2738,(R Z7118 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R Z297 u102 102),(R Z4099 u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1049 u29 29),Z4989,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2018 71),Z5867,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7404,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4306 u90 90),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u84 Z1219 84),Z5245,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2306,Z6799,Z2306,Z2306⟩,⟨Z3257,(R Z7695 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z657,Z4670,Z657,Z657⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5393 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2506 u128 128),(R Z6891 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3550,Z7826,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z4891 u114 114),Z864,Z864⟩,⟨(R u36 Z1833 36),(R Z5737 u102 102),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2771 u125 125),Z7165,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4204,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1090 30),(R Z5036 u114 114),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u36 Z2049 36),Z6730,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2930 u128 128),Z7477,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z547,(R Z4428 u102 102),Z547,Z547⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5294,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6819 u28 28),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3339,(R Z7743 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z704 u94 94),Z4704,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1586,(R Z5409 u90 90),Z1586,Z1586⟩,⟨(R (R Z2586 u54 54) u58 58),Z6980,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3647,Z7848,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z4931 u114 114),Z943,Z943⟩,⟨Z1914,(R Z5823 u114 114),Z1914,Z1914⟩,⟨Z2840,(R Z7255 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z341 7),Z4246,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z5053,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2180 106),Z6749,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3031 57),Z7550,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z577,(R Z4535 u102 102),Z577,Z577⟩,⟨Z1378,Z5310,Z1378,Z1378⟩,⟨Z2430,(R Z6845 u28 28),Z2430,Z2430⟩,⟨Z3390,(R Z7762 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4744,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,(R Z5460 u102 102),Z1640,Z1640⟩,⟨Z2647,Z7018,Z2647,Z2647⟩,Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4053,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),Z4953,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,Z5847,Z1977,Z1977⟩,⟨Z2865,(R Z7297 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z395 1),(R Z4287 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),(R Z5211 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6771,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7625,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z599,(R Z4628 u114 114),Z599,Z599⟩,⟨Z1439,(R Z5347 u90 90),Z1439,Z1439⟩,⟨(R (R Z2477 u46 46) u64 64),Z6864,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3469,Z7798,Z3469,Z3469⟩⟩,⟨⟨Z787,(R Z4786 u90 90),Z787,Z787⟩,⟨(R u65 Z1695 65),Z5507,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,(R Z7058 u28 28),Z2668,Z2668⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30918 ok30918)
