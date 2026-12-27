import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s27808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123151745187851) (lf 57349) (lf 57349)) (node (lf 10773132750418740527108) (lf 1116987273641361452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5839167571) (lf 1130496974353940492) (lf 5839167571) (lf 5839167571)) (lf 2039929)) (node (node (lf 81000834017446539126980612) (lf 1080990361923141643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1035944469373550644) (lf 7449485359) (lf 7449485359)) (node (lf 15101272277) (lf 137999715532836) (lf 15101272277) (lf 15101272277)) (lf 3244303)) (node (node (lf 116558232961156) (lf 1008889886529028120) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 8412670162993851039802) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 1103489673596534846) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 120409073868947) (lf 1144016568389681180) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369543813) (lf 9372026971011221946454) (lf 15369543813) (lf 15369543813)) (node (lf 140203907735783) (lf 738667311682322444) (lf 140203907735783) (lf 140203907735783)) (lf 116557292929035))) (node (node (node (lf 1204359) (lf 918834384642424843) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 9150548925446248644652) (lf 15503515811) (lf 15503515811)) (node (lf 1744981) (lf 134702523645972) (lf 1744981) (lf 1744981)) (lf 2105589)) (node (node (lf 1187975) (lf 1143997876691763224) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 119853881704500) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569883) (lf 1103486373450989606) (lf 14698569883) (lf 14698569883)) (lf 3178785)) (node (node (lf 118209782145171) (lf 9372062965723380514840) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325111) (lf 8855392030659290234956) (lf 12819325111) (lf 12819325111)) (node (lf 57731273252903) (lf 1103500669518282826) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 2214846487) (lf 1080980466318344220) (lf 2214846487) (lf 2214846487)) (node (lf 14564253893) (lf 9372063005305799114848) (lf 14564253893) (lf 14564253893)) (node (lf 974947) (lf 8781397857995132813332) (lf 974947) (lf 974947)) (lf 1116976279532273688))) (node (node (node (lf 10000343173) (lf 102261695397899) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 837769590141796404) (lf 58827831877675) (lf 58827831877675)) (node (lf 48934106488855) (lf 134700241125398) (lf 48934106488855) (lf 48934106488855)) (lf 17249067249)) (node (node (lf 1187981) (lf 1026904284635496472) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 1080990361923141684) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602655) (lf 1103490771766001706) (lf 14698602655) (lf 14698602655)) (lf 3506477)) (node (node (lf 48930482233353) (lf 102258474123292) (lf 48930482233353) (lf 48930482233353)) (node (lf 140750240546976) (lf 8412724220483030745172) (lf 140750240546976) (lf 140750240546976)) (node (lf 1071983720075411622) (lf 5682272789415183171592) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457387)) (node (node (lf 53328528777241) (lf 1026943867054456860) (lf 53328528777241) (lf 53328528777241)) (node (lf 119860459299010) (lf 1117024657037197418) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056419) (lf 7305658338692754096160) (lf 2056419) (lf 2056419)) (lf 125351036682251))) (node (node (node (lf 1122313) (lf 1008923973335646294) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1026922976333217844) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769431) (lf 134700510019610) (lf 66526963769431) (lf 66526963769431)) (lf 3449251)) (node (node (lf 14161240211) (lf 8412670144302153367576) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9150548930943806783542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843417) (lf 134703730999344) (lf 1843417) (lf 1843417)) (lf 3309887)) (node (node (lf 119307817394313) (lf 1026920777309929500) (lf 119307817394313) (lf 119307817394313)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 972852293282758664) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408249)) (node (node (lf 2885984291) (lf 136347495776284) (lf 2885984291) (lf 2885984291)) (node (lf 121509793800333) (lf 134702523547656) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 972870984980430890) (lf 8523800663) (lf 8523800663)) (lf 981879282806915083)))) (node (node (node (node (lf 548869) (lf 126450682724363) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 837764095804915756) (lf 11611185285) (lf 11611185285)) (node (lf 5839151171) (lf 138001058463756) (lf 5839151171) (lf 5839151171)) (lf 206716307046488)) (node (node (lf 94567664820356) (lf 819738698689249304) (lf 94567664820356) (lf 94567664820356)) (node (lf 4228243495) (lf 1144030862041055284) (lf 4228243495) (lf 4228243495)) (node (lf 14564368537) (lf 1103492970386636836) (lf 14564368537) (lf 14564368537)) (lf 3195157)) (node (node (lf 47832447049751) (lf 8486529178191163850776) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004372998013082) (lf 9371900854828492554298) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1603338648727339044) (lf 1130514570298343492) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424599)) (node (node (lf 981886983952621714) (lf 1026932871938015260) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125908377182341) (lf 1035947768177016922) (lf 125908377182341) (lf 125908377182341)) (node (lf 139654084813030) (lf 909804097522712588) (lf 139654084813030) (lf 139654084813030)) (lf 774702707851493400))) (node (node (node (lf 1597587) (lf 963870381587218443) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 9371954890327439704108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531272257522516036) (lf 1103492969312894996) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007261)) (node (node (lf 1433735) (lf 8043555118842196099096) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 1026943867054456884) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 1130514568285077542) (lf 14832853205) (lf 14832853205)) (lf 3195173)) (node (node (lf 7896026205551489900678) (lf 918828887084204060) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819292335) (lf 8855464088253328293964) (lf 12819292335) (lf 12819292335)) (node (lf 61029808136231) (lf 134704670769240) (lf 61029808136231) (lf 61029808136231)) (lf 3424613)) (node (node (lf 4228112407) (lf 1008923970718318620) (lf 4228112407) (lf 4228112407)) (node (lf 14564253833) (lf 9371981942711529554020) (lf 14564253833) (lf 14564253833)) (node (lf 811059) (lf 101165002719252) (lf 811059) (lf 811059)) (lf 3489890315))) (node (node (node (lf 13221601413) (lf 963882476215304203) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1008906378532012084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564384967) (lf 1130514567211335702) (lf 14564384967) (lf 14564384967)) (lf 17249018081)) (node (node (lf 1204243) (lf 1116976278525083672) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 136347495776308) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159933796510) (lf 1130522265135022122) (lf 123159933796510) (lf 123159933796510)) (lf 3260721)) (node (node (lf 84122774184073) (lf 119852807651356) (lf 84122774184073) (lf 84122774184073)) (node (lf 4765294659) (lf 9371954912317672259668) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 828744803935240200) (lf 62129454243941) (lf 62129454243941)) (lf 3375473)) (node (node (lf 87046200935750735069642768) (lf 1117015860944044060) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14631395522) (lf 1130480481410842632) (lf 14631395522) (lf 14631395522)) (node (lf 1859763) (lf 90166933192740) (lf 1859763) (lf 1859763)) (lf 7113768971))) (node (node (node (lf 1188963496369373188) (lf 1035945571099918422) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3020201997) (lf 1144016568389681204) (lf 3020201997) (lf 3020201997)) (node (lf 53332287332377) (lf 134700912214048) (lf 53332287332377) (lf 53332287332377)) (lf 3383707)) (node (node (lf 29139004497941) (lf 9150539907251877609496) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 8486529194683838267446) (lf 16711622839) (lf 16711622839)) (node (lf 15101272225) (lf 16845176880) (lf 15101272225) (lf 15101272225)) (lf 3211591)) (node (node (lf 7969714099905612644488) (lf 1116992771199516700) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 55531042021381) (lf 8855446079352376918102) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676941) (lf 6051198665889813790732) (lf 15906676941) (lf 15906676941)) (lf 3506553)) (node (node (lf 12013838499) (lf 1144050653250650140) (lf 12013838499) (lf 12013838499)) (node (lf 7449731143) (lf 1103492968507588616) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 1071961177267748926) (lf 7986667575) (lf 7986667575)) (lf 1116987273641295883)))) (node (node (node (node (lf 548875) (lf 131948911951879) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 7896161321232462676012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698586323) (lf 134699570495500) (lf 14698586323) (lf 14698586323)) (lf 1121531563521802424)) (node (node (lf 112161729912964) (lf 963853888912588824) (lf 112161729912964) (lf 112161729912964)) (node (lf 12819226795) (lf 1035945568885194804) (lf 12819226795) (lf 12819226795)) (node (lf 9150593986187843240088) (lf 134701181108260) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3277079)) (node (node (lf 84023517546408279848181766) (lf 9371972893730832941080) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 483357) (lf 8412724206189379584058) (lf 483357) (lf 483357)) (node (lf 1099008066820260036) (lf 138001863475268) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440987)) (node (node (lf 15944730714125) (lf 1117004865827602460) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504384708614) (lf 8486529217773582450784) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139654017630382) (lf 828744804740546580) (lf 139654017630382) (lf 139654017630382)) (lf 918817891967762443))) (node (node (node (lf 872488965) (lf 100062672109579) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 8855473077860397006892) (lf 12416491657) (lf 12416491657)) (node (lf 119311307415701) (lf 1103512760522489876) (lf 119311307415701) (lf 119311307415701)) (lf 210015244697710)) (node (node (lf 1140957193) (lf 9150359763266782461976) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1117015860944044084) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 137999850209318) (lf 14832804045) (lf 14832804045)) (lf 3260711)) (node (node (lf 13745439023113) (lf 1008900880973791260) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 9150666036628746534988) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526567) (lf 5460866824533992112136) (lf 131407143526567) (lf 131407143526567)) (lf 3408231)) (node (node (lf 1319071) (lf 1117010363385823260) (lf 1319071) (lf 1319071)) (node (lf 1777801) (lf 9150666049822886068324) (lf 1777801) (lf 1777801)) (node (lf 2056437) (lf 828750302432985110) (lf 2056437) (lf 2056437)) (lf 116557292929052))) (node (node (node (lf 73735) (lf 1080976068271767563) (lf 73735) (lf 73735)) (node (lf 95669055742114) (lf 1080963973643681844) (lf 95669055742114) (lf 95669055742114)) (node (lf 14430134423) (lf 137998776467478) (lf 14430134423) (lf 14430134423)) (lf 3162371)) (node (node (lf 10134659219) (lf 9150404799263056248856) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1144050653250650164) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 1130534359763107882) (lf 1843297) (lf 1843297)) (lf 3473717)) (node (node (lf 101715094462601) (lf 7113965596) (lf 101715094462601) (lf 101715094462601)) (node (lf 13624713411) (lf 9371972926716181774420) (lf 13624713411) (lf 13624713411)) (node (lf 1621357445551800420) (lf 828750301493461000) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3482023)) (node (node (lf 10805829785) (lf 1080989262411497500) (lf 10805829785) (lf 10805829785)) (node (lf 1495237412451287052) (lf 1103469878763061256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 7453376409769309945894) (lf 2007269) (lf 2007269)) (lf 139646432673799))) (node (node (node (lf 1187977) (lf 1026940570868416602) (lf 1187977) (lf 1187977)) (node (lf 95119165653132) (lf 112157300195380) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709622509781) (lf 1103500666699710496) (lf 123709622509781) (lf 123709622509781)) (lf 3260681)) (node (node (lf 46732801122309) (lf 8486466127796380549144) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711622809) (lf 9371981917422762115126) (lf 16711622809) (lf 16711622809)) (node (lf 6778806307) (lf 134703463465030) (lf 6778806307) (lf 6778806307)) (lf 3195211)) (node (node (lf 1269787) (lf 963872580610506780) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 8855464093750886432854) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 15235080355) (lf 954857684640104492) (lf 15235080355) (lf 15235080355)) (node (lf 16175079629) (lf 134699302060040) (lf 16175079629) (lf 16175079629)) (node (lf 16712130743) (lf 130854232637544) (lf 16712130743) (lf 16712130743)) (lf 102258474123275)))) (node (node (node (node (lf 1106053) (lf 136347495333899) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 9371900847131911159852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14430134467) (lf 1103469879568367636) (lf 14430134467) (lf 14430134467)) (lf 2056379)) (node (node (lf 385055) (lf 1035911484024258584) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 1144031961552699444) (lf 16040583343) (lf 16040583343)) (node (lf 190221619183642) (lf 1130496976098770982) (lf 190221619183642) (lf 190221619183642)) (lf 3244315)) (node (node (lf 100615985504407) (lf 9371981900930087698456) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564735) (lf 1035930175990972474) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 1103500669249847366) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375457)) (node (node (lf 2214830093) (lf 1008922871206674460) (lf 2214830093) (lf 2214830093)) (node (lf 15503909063) (lf 9371972933313251541088) (lf 15503909063) (lf 15503909063)) (node (lf 1657386792662138928) (lf 720657311219318804) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1026904286984699928))) (node (node (node (lf 1409392645) (lf 918836583665713163) (lf 1409392645) (lf 1409392645)) (node (lf 101166211170440) (lf 1144008871808679980) (lf 101166211170440) (lf 101166211170440)) (node (lf 9002984002601856041108) (lf 1130491477466808342) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783935)) (node (node (lf 3288473609) (lf 918817891967991832) (lf 3288473609) (lf 3288473609)) (node (lf 3557187621) (lf 1080989262411497524) (lf 3557187621) (lf 3557187621)) (node (lf 17114603735) (lf 138000118186026) (lf 17114603735) (lf 17114603735)) (lf 3195179)) (node (node (lf 48929945346057) (lf 1080958476085461020) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819308705) (lf 963886875604074580) (lf 12819308705) (lf 12819308705)) (node (lf 131407143297191) (lf 828743704423596040) (lf 131407143297191) (lf 131407143297191)) (lf 3342697)) (node (node (lf 12819095703) (lf 119853881704476) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 1117019159479009382) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 7305658333195195957270) (lf 2056439) (lf 2056439)) (lf 119852807454731))) (node (node (node (lf 1122439) (lf 963886874261880843) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 954865381221548084) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777753) (lf 1130496975293464602) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 10403111059) (lf 8855355973274968883224) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 8043744286519220420662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556769312) (lf 134703328297008) (lf 193520556769312) (lf 193520556769312)) (lf 3424567)) (node (node (lf 119307817394325) (lf 837769590141796380) (lf 119307817394325) (lf 119307817394325)) (node (lf 14161600707) (lf 9371981933915436531796) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 7305658325498614562824) (lf 58830516477995) (lf 58830516477995)) (lf 3424627)) (node (node (lf 15100813457) (lf 1080990361923141660) (lf 15100813457) (lf 15100813457)) (node (lf 112713566560397) (lf 1103475376321282056) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 972868785957175334) (lf 8121147495) (lf 8121147495)) (lf 837764092583575563))) (node (node (node (lf 352267) (lf 1035953267681312868) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 963886874261880884) (lf 1433647) (lf 1433647)) (node (lf 15101272279) (lf 1130534359092019232) (lf 15101272279) (lf 15101272279)) (lf 3244301)) (node (node (lf 83572884127876) (lf 9371909843336049639448) (lf 83572884127876) (lf 83572884127876)) (node (lf 32439015923739) (lf 918836585679126586) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 134704671424600) (lf 15369789603) (lf 15369789603)) (lf 3457357)) (node (node (lf 85231410240267290920763402) (lf 1035930175722176540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369609413) (lf 9150621006130030886998) (lf 15369609413) (lf 15369609413)) (node (lf 69826572574799) (lf 7453151215494289850380) (lf 69826572574799) (lf 69826572574799)) (lf 3441023)) (node (node (lf 1351717) (lf 1026915279751774252) (lf 1351717) (lf 1351717)) (node (lf 1974417) (lf 1130484879725854732) (lf 1974417) (lf 1974417)) (node (lf 16577781975) (lf 8781623067663315697738) (lf 16577781975) (lf 16577781975)) (lf 117656804573236))))) (node (node (node (node (node (lf 90117) (lf 125353386082356) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 1144008871808237612) (lf 11611185315) (lf 11611185315)) (node (lf 6107603027) (lf 134699570036748) (lf 6107603027) (lf 6107603027)) (lf 1693419988264484952)) (node (node (lf 95117487743109) (lf 1117019160485757030) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468903) (lf 116555346772020) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930389) (lf 1103486373316771876) (lf 136904298930389) (lf 136904298930389)) (lf 3260687)) (node (node (lf 116558434312324) (lf 8855446045267516456984) (lf 116558434312324) (lf 116558434312324)) (node (lf 102816351084699) (lf 8486457139288823463994) (lf 102816351084699) (lf 102816351084699)) (node (lf 55531981545509) (lf 1103490773108179006) (lf 55531981545509) (lf 55531981545509)) (lf 3490133)) (node (node (lf 102265185853586) (lf 954875276826345500) (lf 102265185853586) (lf 102265185853586)) (node (lf 125908377247941) (lf 9372062999808240975958) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192058031) (lf 765688909446594572) (lf 132507192058031) (lf 132507192058031)) (lf 119855827861515))) (node (node (node (lf 1335431) (lf 954863185621057590) (lf 1335431) (lf 1335431)) (node (lf 12282355879) (lf 8486484153190006341676) (lf 12282355879) (lf 12282355879)) (node (lf 48933972369429) (lf 138001058529300) (lf 48933972369429) (lf 48933972369429)) (lf 2105581)) (node (node (lf 1302673) (lf 774702702281457688) (lf 1302673) (lf 1302673)) (node (lf 1369155862660497424) (lf 1080983764853276724) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14698504347) (lf 1103489671985922086) (lf 14698504347) (lf 14698504347)) (lf 3211553)) (node (node (lf 6715326495144419672198) (lf 94561490010140) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325103) (lf 8855401037858544992332) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 134703731245130) (lf 61029808365639) (lf 61029808365639)) (lf 3514795)) (node (node (lf 4228128799) (lf 1117009263874179100) (lf 4228128799) (lf 4228128799)) (node (lf 13356277897) (lf 1035953265735155812) (lf 13356277897) (lf 13356277897)) (node (lf 974931) (lf 972858889278455828) (lf 974931) (lf 974931)) (lf 1143997877296545816))) (node (node (node (lf 11074084997) (lf 1116994971229945914) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 918834384642424884) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104419557713788998) (lf 137998776008726) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17249067233)) (node (node (lf 10805715081) (lf 1035911484024455192) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 1117019159478976564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114554527) (lf 1130512369530224682) (lf 17114554527) (lf 17114554527)) (lf 3178801)) (node (node (lf 10330573015638421454868) (lf 112155286732828) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 17181425824) (lf 8486511196778003169364) (lf 17181425824) (lf 17181425824)) (node (lf 1108012517094375590) (lf 5903633718300100444168) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506539)) (node (node (lf 53328528777233) (lf 1035951066443415580) (lf 53328528777233) (lf 53328528777233)) (node (lf 13691871426) (lf 1144050653250650218) (lf 13691871426) (lf 13691871426)) (node (lf 2056403) (lf 101165808025632) (lf 2056403) (lf 2056403)) (lf 126452897726492))) (node (node (node (lf 9739988966106397196292) (lf 1008923970718318603) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288703013) (lf 102261695397940) (lf 3288703013) (lf 3288703013)) (node (lf 53332287348761) (lf 1130534358689366042) (lf 53332287348761) (lf 53332287348761)) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 8486457120597125791768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9371909859828724056118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272225) (lf 138002265882672) (lf 15101272225) (lf 15101272225)) (lf 3350935)) (node (node (lf 119309428072601) (lf 1035927976698888220) (lf 119309428072601) (lf 119309428072601)) (node (lf 55530505150531) (lf 9372062998708729348180) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177957) (lf 5534689831825006821388) (lf 16175177957) (lf 16175177957)) (lf 3424633)) (node (node (lf 2886000675) (lf 139646433312796) (lf 2886000675) (lf 2886000675)) (node (lf 8707854107422429315212) (lf 1103486371437723656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 118754235842608) (lf 8523800631) (lf 8523800631)) (lf 1026915279751708683)))) (node (node (node (node (lf 286727) (lf 7113965575) (lf 286727) (lf 286727)) (node (lf 15369347237) (lf 8855274919476792344620) (lf 15369347237) (lf 15369347237)) (node (lf 5839151123) (lf 1103490769752735756) (lf 5839151123) (lf 5839151123)) (lf 1153058410315284696)) (node (node (lf 112159850864772) (lf 837753097467166744) (lf 112159850864772) (lf 112159850864772)) (node (lf 7449468967) (lf 981902372551442484) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 1130514568150859812) (lf 16711950553) (lf 16711950553)) (lf 3227925)) (node (node (lf 84022336846697872777953286) (lf 1026904285038542872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126002723126591642) (lf 8412697184591615311930) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1603336999258325028) (lf 1103500669115629636) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3227993)) (node (node (lf 18143888236565) (lf 1035940071326973980) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 8855473103149164445786) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436235950) (lf 972854492306014220) (lf 131957436235950) (lf 131957436235950)) (lf 774702701744422923))) (node (node (node (lf 1597603) (lf 981884780365135883) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 9150611975841031946284) (lf 12416508069) (lf 12416508069)) (node (lf 1531272257522515988) (lf 1103500665894404116) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1941725)) (node (node (lf 1433759) (lf 8264916047727113371672) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 1035951066443415604) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 1103500667102363686) (lf 14832853197) (lf 14832853197)) (lf 3162407)) (node (node (lf 7896026205551422750854) (lf 954857684640038940) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 9150611993433217990732) (lf 12819292319) (lf 12819292319)) (node (lf 108203214782563847118798918) (lf 138003205652568) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381)) (node (node (lf 10805829787) (lf 1026938369496236060) (lf 10805829787) (lf 10805829787)) (node (lf 1777861) (lf 1080989262411546724) (lf 1777861) (lf 1777861)) (node (lf 679987) (lf 7969849205141493235732) (lf 679987) (lf 679987)) (lf 100059182235659))) (node (node (node (lf 11074183301) (lf 1026932874287022156) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 1026920777309929524) (lf 102816082665643) (lf 102816082665643)) (node (lf 16577667287) (lf 1103500666028621846) (lf 16577667287) (lf 16577667287)) (lf 2105593)) (node (node (lf 1543675923) (lf 1143997876691959832) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 139646433312820) (lf 105015777091751) (lf 105015777091751)) (node (lf 139653010899102) (lf 134701583761450) (lf 139653010899102) (lf 139653010899102)) (lf 3309873)) (node (node (lf 101715094462613) (lf 123151745187868) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 7969669054559328321544) (lf 66527500755045) (lf 66527500755045)) (lf 3408241)) (node (node (lf 10625756950164884652048) (lf 1144037459110920220) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1679437) (lf 1103463281693196296) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 101166076461092) (lf 1728691) (lf 1728691)) (lf 131948911755275))) (node (node (node (lf 1188963496839159814) (lf 1080981567373705302) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11068262641749675245580) (lf 1008918473160097844) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426865689) (lf 137999447097376) (lf 66526426865689) (lf 66526426865689)) (lf 3178761)) (node (node (lf 46731190542357) (lf 9371900836136794882072) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 8855464076158700388406) (lf 12416639129) (lf 12416639129)) (node (lf 1859683) (lf 134706147213360) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 7969822186296669536392) (lf 1144014369366392860) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 13758931139) (lf 9150593984532266614870) (lf 13758931139) (lf 13758931139)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909)) (lf 3539321)) (node (node (lf 15235063971) (lf 819749693805723692) (lf 15235063971) (lf 15235063971)) (node (lf 1843405) (lf 1130514566271811592) (lf 1843405) (lf 1843405)) (node (lf 17114800375) (lf 108864000032838) (lf 17114800375) (lf 17114800375)) (lf 1144008871808172043)))) (node (node (node (node (lf 286739) (lf 131950455947316) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 1103512759985618956) (lf 14295916739) (lf 14295916739)) (lf 1153058410180837560)) (node (node (lf 253969) (lf 981868287690506264) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 117654858416180) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 137999715991588) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 84023517546408279781031942) (lf 1035911484293300248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 434221) (lf 9150593969139103825978) (lf 434221) (lf 434221)) (node (lf 1099008066820260004) (lf 1103512763743715396) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473755)) (node (node (lf 1946378261) (lf 1144026463994478620) (lf 1946378261) (lf 1946378261)) (node (lf 98531217821735768159698950) (lf 1026943867457142880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 7969669061156398088212) (lf 1974385) (lf 1974385)) (lf 954846692946640920))) (node (node (node (lf 1409359877) (lf 1080963973643681803) (lf 1409359877) (lf 1409359877)) (node (lf 101166211170440) (lf 9150620983040286703660) (lf 101166211170440) (lf 101166211170440)) (node (lf 121510330671253) (lf 1130534358286712852) (lf 121510330671253) (lf 121510330671253)) (lf 1720444884563640382)) (node (node (lf 2214731789) (lf 9371720692151699734552) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 1144037459110920244) (lf 12550824099) (lf 12550824099)) (node (lf 1008927827197329612) (lf 1103512761730449446) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3309863)) (node (node (lf 48929945346069) (lf 1026915279751708700) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551866551) (lf 8265105231896812109908) (lf 140200551866551) (lf 140200551866551)) (node (lf 127008828350631) (lf 630578721601978376) (lf 127008828350631) (lf 127008828350631)) (lf 3424615)) (node (node (lf 10671579287) (lf 1144031961552699420) (lf 10671579287) (lf 10671579287)) (node (lf 118760544960648) (lf 9372026978707803340900) (lf 118760544960648) (lf 118760544960648)) (node (lf 2007267) (lf 7969714098252183502870) (lf 2007267) (lf 2007267)) (lf 116553869918219))) (node (node (node (lf 188423) (lf 1117004865827602443) (lf 188423) (lf 188423)) (node (lf 102266259734699) (lf 1116992771199516724) (lf 102266259734699) (lf 102266259734699)) (node (lf 118211661586583) (lf 1130534358420930582) (lf 118211661586583) (lf 118211661586583)) (lf 3187075)) (node (node (lf 10403094675) (lf 8486340027006813945880) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 837769593363054646) (lf 135802102669463) (lf 135802102669463)) (node (lf 23623114840) (lf 16443179056) (lf 23623114840) (lf 23623114840)) (lf 3522869)) (node (node (lf 119307280507017) (lf 131948911951900) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161584323) (lf 1035944469642133588) (lf 14161584323) (lf 14161584323)) (node (lf 1621361843598311524) (lf 7969714090555602108424) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506545)) (node (node (lf 15100813471) (lf 1117018059967332380) (lf 15100813471) (lf 15100813471)) (node (lf 182524098150412) (lf 1130491476527284232) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007253) (lf 7969885243834116915238) (lf 2007253) (lf 2007253)) (lf 139646432673803))) (node (node (node (lf 1253513) (lf 1026943867054456843) (lf 1253513) (lf 1253513)) (node (lf 129753983303844) (lf 1080976068271767604) (lf 129753983303844) (lf 129753983303844)) (node (lf 14564384981) (lf 1130522264463933472) (lf 14564384981) (lf 14564384981)) (lf 3293449)) (node (node (lf 83418980732527781374738436) (lf 963853890255241240) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 1144014369366818870) (lf 16711622809) (lf 16711622809)) (node (lf 7181492323) (lf 138001998348358) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 32437539397651) (lf 981886979388424220) (lf 32437539397651) (lf 32437539397651)) (node (lf 125907840311491) (lf 9150611998930776129622) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 7010429357724455305228) (lf 62129856929895) (lf 62129856929895)) (lf 3359103)) (node (node (lf 12013887651) (lf 963864884029063212) (lf 12013887651) (lf 12013887651)) (node (lf 16174915729) (lf 1103512759717183496) (lf 16174915729) (lf 16174915729)) (node (lf 17114783975) (lf 972881980096708670) (lf 17114783975) (lf 17114783975)) (lf 112155286732811)))) (node (node (node (node (lf 1204357) (lf 139647037456436) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 8265105209906579554348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430134419) (lf 1103472078591655956) (lf 14430134419) (lf 14430134419)) (lf 2105595)) (node (node (lf 647199) (lf 83569997479960) (lf 647199) (lf 647199)) (node (lf 1369121227842879504) (lf 1008926169741606964) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 190221619118106) (lf 134701314867238) (lf 190221619118106) (lf 190221619118106)) (lf 3277083)) (node (node (lf 118208171548823) (lf 1143997876692402200) (lf 118208171548823) (lf 118208171548823)) (node (lf 69823216705591) (lf 8855473085556978401338) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 134703462809670) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 10477894764999764770828) (lf 1026937269984591900) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127008023044291) (lf 8855473106447699329120) (lf 127008023044291) (lf 127008023044291)) (node (lf 202317723664432) (lf 7305658332095684329492) (lf 202317723664432) (lf 202317723664432)) (lf 1026904284635267083))) (node (node (node (lf 2483134469) (lf 954865381221548043) (lf 2483134469) (lf 2483134469)) (node (lf 12349390984) (lf 9150666019036560490540) (lf 12349390984) (lf 12349390984)) (node (lf 9003002017000365523092) (lf 1103473178237517846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114718399)) (node (node (lf 3288604689) (lf 954846689523826712) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 1117018059967332404) (lf 3557072917) (lf 3557072917)) (node (lf 15101255839) (lf 138001058709546) (lf 15101255839) (lf 15101255839)) (lf 3244331)) (node (node (lf 18143619751945) (lf 1116987273641295900) (lf 18143619751945) (lf 18143619751945)) (node (lf 17248542905) (lf 8855401042256591503444) (lf 17248542905) (lf 17248542905)) (node (lf 135805189808295) (lf 7305577260705321746440) (lf 135805189808295) (lf 135805189808295)) (lf 3359083)) (node (node (lf 1302679) (lf 1080983764853276700) (lf 1302679) (lf 1302679)) (node (lf 99739700883462732043010058) (lf 9150666050922397696102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 972859988790083606) (lf 2023651) (lf 2023651)) (lf 123154362794012))) (node (node (node (lf 1237127) (lf 1008922873824018516) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 963872580610506804) (lf 3288703019) (lf 3288703019)) (node (lf 53332287348821) (lf 137999044444186) (lf 53332287348821) (lf 53332287348821)) (lf 3285391)) (node (node (lf 12013723795) (lf 9371864807339775852568) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8412679167994082541622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556769312) (lf 138001863180336) (lf 193520556769312) (lf 193520556769312)) (lf 3522871)) (node (node (lf 101715094446217) (lf 918834384642424860) (lf 101715094446217) (lf 101715094446217)) (node (lf 15235342531) (lf 1080980466318524500) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 972852292208689160) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506547)) (node (node (lf 1008894837821472912) (lf 1117019159478976540) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14832738501) (lf 1130496974085505032) (lf 14832738501) (lf 14832738501)) (node (lf 8121147479) (lf 93465468076074) (lf 8121147479) (lf 8121147479)) (lf 918828887084204043))) (node (node (node (lf 614411) (lf 125353386131556) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 981901273039798324) (lf 3288719403) (lf 3288719403)) (node (lf 16711885015) (lf 1103475378200330276) (lf 16711885015) (lf 16711885015)) (lf 3260685)) (node (node (lf 954846693886673028) (lf 9371927857734559154200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11584834533905444192282) (lf 8855355991966666555450) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15504007363) (lf 16443179112) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 85232590957989897410068490) (lf 102261695397916) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13758931077) (lf 9371981935014948159574) (lf 13758931077) (lf 13758931077)) (node (lf 69826438324327) (lf 7969660049559096819724) (lf 69826438324327) (lf 69826438324327)) (lf 3473791)) (node (node (lf 55528894275619) (lf 1035922479140732972) (lf 55528894275619) (lf 55528894275619)) (node (lf 16175079569) (lf 1130491476795719692) (lf 16175079569) (lf 16175079569)) (node (lf 16577781943) (lf 1071967769371410506) (lf 16577781943) (lf 16577781943)) (lf 117653515960331))))) (node (node (node (node (node (lf 155653) (lf 125351036878859) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 7896026213243641315372) (lf 15369281699) (lf 15369281699)) (node (lf 5704933395) (lf 137998104920076) (lf 5704933395) (lf 5704933395)) (lf 206716307161192)) (node (node (lf 112711552868493) (lf 774702701744455704) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 1080980466318344244) (lf 4228243499) (lf 4228243499)) (node (lf 123709622493337) (lf 1103489671851704356) (lf 123709622493337) (lf 123709622493337)) (lf 3293455)) (node (node (lf 1237015) (lf 9150593950447406153752) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 8855392020763685584954) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731139018789) (lf 1103500668712976446) (lf 57731139018789) (lf 57731139018789)) (lf 3359063)) (node (node (lf 119857371898002) (lf 963882476215304220) (lf 119857371898002) (lf 119857371898002)) (node (lf 117111747289221) (lf 8855464095949909688410) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203907735727) (lf 76972793659404) (lf 140203907735727) (lf 140203907735727)) (lf 83571943637016))) (node (node (node (lf 1597575) (lf 954863182198259723) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 8855419034664868462636) (lf 15503581351) (lf 15503581351)) (node (lf 46734814781461) (lf 1103489670777962516) (lf 46734814781461) (lf 46734814781461)) (lf 2105565)) (node (node (lf 1433745) (lf 7822194189957278826520) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 1117012562409111604) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 1103490771497566246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244321)) (node (node (lf 7895918115861830975622) (lf 819749693805658140) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325087) (lf 9371909871923351961676) (lf 12819325087) (lf 12819325087)) (node (lf 61029808365607) (lf 138002266128458) (lf 61029808365607) (lf 61029808365607)) (lf 3375461)) (node (node (lf 2080595991) (lf 1144030862041055260) (lf 2080595991) (lf 2080595991)) (node (lf 1777863) (lf 8855473108646722584676) (lf 1777863) (lf 1777863)) (node (lf 974899) (lf 81370840170516) (lf 974899) (lf 974899)) (lf 94560953008139))) (node (node (node (lf 10000375941) (lf 1144016568389681163) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 954863182198259764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12618104419557713788950) (lf 1103489670912180246) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2105599)) (node (node (lf 1187977) (lf 83569997676568) (lf 1187977) (lf 1187977)) (node (lf 11437512780695877238806) (lf 1144040757645852724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114521759) (lf 1130514568553513002) (lf 17114521759) (lf 17114521759)) (lf 3211569)) (node (node (lf 10330573011789929414664) (lf 116553870114844) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17181376672) (lf 8855446078252865290324) (lf 17181376672) (lf 17181376672)) (node (lf 1108016365720617126) (lf 6051207670890045292552) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244399)) (node (node (lf 53328528744465) (lf 123152416636956) (lf 53328528744465) (lf 53328528744465)) (node (lf 14631403723) (lf 9372063014101892137072) (lf 14631403723) (lf 14631403723)) (node (lf 2056371) (lf 972865487422292000) (lf 2056371) (lf 2056371)) (lf 126450682527755))) (node (node (node (lf 9739988966106397196292) (lf 1026938371845161046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 1080966172666970164) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882073) (lf 1130494776672829472) (lf 66526426882073) (lf 66526426882073)) (lf 3514795)) (node (node (lf 1220629) (lf 954846691000483864) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 8412724203990356328502) (lf 1515703) (lf 1515703)) (node (lf 1843361) (lf 134704670638128) (lf 1843361) (lf 1843361)) (lf 3547567)) (node (node (lf 119309428007049) (lf 100062672109596) (lf 119309428007049) (lf 119309428007049)) (node (lf 55531042021443) (lf 8412724221582542372950) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177933) (lf 5682263784414951669772) (lf 16175177933) (lf 16175177933)) (lf 3449251)) (node (node (lf 11208532131) (lf 1117024657037197340) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 1103489669972656136) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 130849266532400) (lf 7986798679) (lf 7986798679)) (lf 94565113888779)))) (node (node (node (node (lf 155659) (lf 9060565044) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 9150422824656682041388) (lf 15369281669) (lf 15369281669)) (node (lf 6107586579) (lf 1130512367516958732) (lf 6107586579) (lf 6107586579)) (lf 1153058410315284664)) (node (node (lf 918828891648401540) (lf 918817891967795224) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600047) (lf 1008923970718318644) (lf 7449600047) (lf 7449600047)) (node (lf 15101272217) (lf 1103500666968145956) (lf 15101272217) (lf 15101272217)) (lf 3162391)) (node (node (lf 84023517438318590189256710) (lf 8855464059666025971736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 483381) (lf 8855419042361449857082) (lf 483381) (lf 483381)) (node (lf 1603338648727093284) (lf 1130522266879852612) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359067)) (node (node (lf 18143888236557) (lf 112157300195356) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027664488512300269574) (lf 1144034160576118874) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139654084812974) (lf 5682272796012252938260) (lf 139654084812974) (lf 139654084812974)) (lf 83571943833624))) (node (node (node (lf 873787397950718084) (lf 1008906378532012043) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532105) (lf 9371972904725949218860) (lf 11208532105) (lf 11208532105)) (node (lf 1531270608053633044) (lf 134700107366420) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1153058959936815324)) (node (node (lf 95668115996806) (lf 8412490000317058220056) (lf 95668115996806) (lf 95668115996806)) (node (lf 12550856883) (lf 123152416636980) (lf 12550856883) (lf 12550856883)) (node (lf 15101305045) (lf 1130522264866586662) (lf 15101305045) (lf 15101305045)) (lf 3211559)) (node (node (lf 1253401) (lf 963864884028997660) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 8855473095452583051340) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118798886) (lf 1103512765085892696) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506533)) (node (node (lf 10805829783) (lf 117654858416156) (lf 10805829783) (lf 10805829783)) (node (lf 1613961) (lf 1117018059967381604) (lf 1613961) (lf 1613961)) (node (lf 1666396739890462770) (lf 972858890352525332) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 102258473926667))) (node (node (node (lf 13221666949) (lf 1026932871938015243) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 1035927976698888244) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564384919) (lf 1130522263792844822) (lf 14564384919) (lf 14564384919)) (lf 2105585)) (node (node (lf 1812111379) (lf 7822239225953552613400) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1117024657037197364) (lf 105015777091735) (lf 105015777091735)) (node (lf 139653010866334) (lf 138000118644778) (lf 139653010866334) (lf 139653010866334)) (lf 3375413)) (node (node (lf 88520954929289) (lf 125351036878876) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033746499) (lf 8855464092651374805076) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 675614717875765256) (lf 66528037642343) (lf 66528037642343)) (lf 3441009)) (node (node (lf 10625756950164884619280) (lf 1035953265466703900) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 182524098199620) (lf 1103464381204840456) (lf 182524098199620) (lf 182524098199620)) (node (lf 9224480056518695862450) (lf 972867686445547556) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136348502523932))) (node (node (node (lf 1122437) (lf 1117010364392734806) (lf 1122437) (lf 1122437)) (node (lf 95119232770189) (lf 1026932871938015284) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769369) (lf 1103489671583268896) (lf 66526963769369) (lf 66526963769369)) (lf 3211529)) (node (node (lf 46732801155093) (lf 8265105198911463276568) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515673) (lf 1035927976967716918) (lf 1515673) (lf 1515673)) (node (lf 6913040483) (lf 138004682096688) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 7969822190145161576584) (lf 918836583665713180) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14295802051) (lf 8486529212276024311894) (lf 14295802051) (lf 14295802051)) (node (lf 15906480301) (lf 6272559594774731063308) (lf 15906480301) (lf 15906480301)) (lf 3187075)) (node (node (lf 11476983971) (lf 837764092583641132) (lf 11476983971) (lf 11476983971)) (node (lf 1974477) (lf 1103500665089097736) (lf 1974477) (lf 1974477)) (node (lf 16712130791) (lf 111063023288394) (lf 16712130791) (lf 16712130791)) (lf 100064618266676)))) (node (node (node (node (lf 548899) (lf 131948911951883) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 8486457131592242069548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (lf 2089211)) (node (node (lf 385041) (lf 1008889885857382424) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 1080981565829988404) (lf 12819226791) (lf 12819226791)) (node (lf 50033349713947) (lf 1103512761596231716) (lf 50033349713947) (lf 50033349713947)) (lf 3490073)) (node (node (lf 100615582834835) (lf 8855473066865280729112) (lf 100615582834835) (lf 100615582834835)) (node (lf 434205) (lf 9150611983537613340730) (lf 434205) (lf 434205)) (node (lf 1099004218327990436) (lf 1130534361507938372) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490139)) (node (node (lf 18143888187405) (lf 963886874261880860) (lf 18143888187405) (lf 18143888187405)) (node (lf 14430036163) (lf 8855464099248444571744) (lf 14430036163) (lf 14430036163)) (node (lf 62129856913457) (lf 828750302298767380) (lf 62129856913457) (lf 62129856913457)) (lf 954846689523597323))) (node (node (node (lf 2483101701) (lf 1116992772206690358) (lf 2483101701) (lf 2483101701)) (node (lf 12349391012) (lf 9371981911925203976236) (lf 12349391012) (lf 12349391012)) (node (lf 9003002018649834406084) (lf 1130488178931875862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 210015244697662)) (node (node (lf 3288473613) (lf 819738698689445912) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 1035953265466703924) (lf 12550824083) (lf 12550824083)) (node (lf 15101288663) (lf 1130534359494672422) (lf 15101288663) (lf 15101288663)) (lf 3326247)) (node (node (lf 18143619768329) (lf 1035922479140667420) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551866543) (lf 8412679184486756958292) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805726941383) (lf 5534689829625983565832) (lf 135805726941383) (lf 135805726941383)) (lf 3457383)) (node (node (lf 12819095707) (lf 1026940568519524380) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 9372063007504822370404) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 720658410730946582) (lf 2007251) (lf 2007251)) (lf 117656804573212))) (node (node (node (lf 319495) (lf 1144026463994478603) (lf 319495) (lf 319495)) (node (lf 102266259726498) (lf 1144014369366392884) (lf 102266259726498) (lf 102266259726498)) (node (lf 14430036119) (lf 1130491477735243802) (lf 14430036119) (lf 14430036119)) (lf 3195139)) (node (node (lf 12013707411) (lf 8855274908481676066840) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556769312) (lf 16845832240) (lf 193520556769312) (lf 193520556769312)) (lf 3359031)) (node (node (lf 119309428007063) (lf 136347495333916) (lf 119309428007063) (lf 119309428007063)) (node (lf 15235326147) (lf 8855473099850629562452) (lf 15235326147) (lf 15235326147)) (node (lf 1621361844068098150) (lf 720650714149552136) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3359091)) (node (node (lf 10805780625) (lf 1144039658134208540) (lf 10805780625) (lf 10805780625)) (node (lf 13758980293) (lf 1103472077786349576) (lf 13758980293) (lf 13758980293)) (node (lf 2023543) (lf 909818391173873702) (lf 2023543) (lf 2023543)) (lf 94561490010123))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 129753983303820) (lf 1117004865827602484) (lf 129753983303820) (lf 129753983303820)) (node (lf 136903762043093) (lf 134700912672800) (lf 136903762043093) (lf 136903762043093)) (lf 3326217)) (node (node (lf 117108257235091) (lf 8855401009271242670104) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 9372026953419035902006) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 134703731900490) (lf 15504023779) (lf 15504023779)) (lf 3342667)) (node (node (lf 50031738724379) (lf 1008908577555300380) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182403) (lf 9371972927815693402198) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826572574827) (lf 7231790286609372577804) (lf 69826572574827) (lf 69826572574827)) (lf 3383707)) (node (node (lf 15235113123) (lf 981879282806980652) (lf 15235113123) (lf 15235113123)) (node (lf 1974497) (lf 1130534357481406472) (lf 1974497) (lf 1974497)) (node (lf 17114783959) (lf 909835983359918150) (lf 17114783959) (lf 17114783959)) (lf 116557292929076)))) (node (node (node (node (lf 1335429) (lf 139646432870411) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 8412679162496524402732) (lf 11745419427) (lf 11745419427)) (node (lf 14698569923) (lf 1103473178103300116) (lf 14698569923) (lf 14698569923)) (lf 2056429)) (node (node (lf 647215) (lf 1080947480969052184) (lf 647215) (lf 647215)) (node (lf 1369155862660497452) (lf 1026940568519524404) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1558295504352788506) (lf 137999849750566) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293467)) (node (node (lf 118209782161559) (lf 9150666008041444212760) (lf 118209782161559) (lf 118209782161559)) (node (lf 11732412989545260630046) (lf 9371981919621785370682) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029942616135) (lf 138001997692998) (lf 61029942616135) (lf 61029942616135)) (lf 3440993)) (node (node (lf 1302559) (lf 1035944469373550620) (lf 1302559) (lf 1302559)) (node (lf 1035945575395639430) (lf 9371981940512506298464) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194349) (lf 7969741118750436147220) (lf 16175194349) (lf 16175194349)) (lf 1035911486239457304))) (node (node (node (lf 4630814725) (lf 981886979388424203) (lf 4630814725) (lf 4630814725)) (node (lf 12349374600) (lf 9372026947921477763116) (lf 12349374600) (lf 12349374600)) (node (lf 9003002018649834291348) (lf 1130494776001740822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9445881521099734106302)) (node (node (lf 9731940489) (lf 963853888912785432) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 1144039658134208564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 17114603679) (lf 1103486373719425066) (lf 17114603679) (lf 17114603679)) (lf 3260715)) (node (node (lf 48930482233365) (lf 1144008871808172060) (lf 48930482233365) (lf 48930482233365)) (node (lf 12752191648) (lf 9150548947436481200212) (lf 12752191648) (lf 12752191648)) (node (lf 1108016365720846534) (lf 7969660047360073564168) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391851)) (node (node (lf 1564831) (lf 1117012562409111580) (lf 1564831) (lf 1564831)) (node (lf 99740291233317385788735498) (lf 9372026979807314968678) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 972878684648833046) (lf 2023635) (lf 2023635)) (lf 123151744991243))) (node (node (node (lf 1368199) (lf 1035944471588290644) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 981886979388424244) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882133) (lf 138001058578458) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 14161207443) (lf 7896161310237346398232) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8486466144289054965814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 134703462531120) (lf 1843421) (lf 1843421)) (lf 3391803)) (node (node (lf 119309428007061) (lf 954863182198259740) (lf 119309428007061) (lf 119309428007061)) (node (lf 15235375299) (lf 1144030862041235540) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 972878683709308936) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3252619)) (node (node (lf 1335331) (lf 1144040757645852700) (lf 1335331) (lf 1335331)) (node (lf 13758931085) (lf 134699301601288) (lf 13758931085) (lf 13758931085)) (node (lf 8121147447) (lf 101166479114282) (lf 8121147447) (lf 8121147447)) (lf 954857684640038923))) (node (node (node (lf 1155085) (lf 1144039658134208523) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 1008922871206674484) (lf 3288719399) (lf 3288719399)) (node (lf 14564384921) (lf 1130496975964553252) (lf 14564384921) (lf 14564384921)) (lf 3162383)) (node (node (lf 116558434312338) (lf 8412724187497681911832) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911276715) (lf 9371864826031473524794) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007331) (lf 134706147819630) (lf 15504007331) (lf 15504007331)) (lf 3375445)) (node (node (lf 102815008776339) (lf 1080966172666970140) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369674949) (lf 1144031961552863318) (lf 15369674949) (lf 15369674949)) (node (lf 69826438324303) (lf 666609717644263436) (lf 69826438324303) (lf 69826438324303)) (lf 3506559)) (node (node (lf 55528894341157) (lf 94565113954348) (lf 55528894341157) (lf 55528894341157)) (node (lf 131956429389968) (lf 1103472078054785036) (lf 131956429389968) (lf 131956429389968)) (node (lf 16577650871) (lf 1071975465952804952) (lf 16577650871) (lf 16577650871)) (lf 119852807651339))))) (node (node (node (node (node (lf 286725) (lf 126452897726516) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 8264979109117012951084) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107619411) (lf 134702523580428) (lf 6107619411) (lf 6107619411)) (lf 206716307161176)) (node (node (lf 112711552835717) (lf 83566373601304) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 1117009263874179124) (lf 7449468971) (lf 7449468971)) (node (lf 16711885013) (lf 1103490771363348516) (lf 16711885013) (lf 16711885013)) (lf 3326223)) (node (node (lf 47832447000599) (lf 9371954879332323426328) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004372998078618) (lf 9150539925943575281722) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1603338648727339076) (lf 134702925938750) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3408215)) (node (node (lf 119859250970779) (lf 1008918473160097820) (lf 119859250970779) (lf 119859250970779)) (node (lf 125907840311429) (lf 9150612001129799385178) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203773452463) (lf 101164465848332) (lf 140203773452463) (lf 140203773452463)) (lf 83564762955787))) (node (node (node (lf 1335443) (lf 963870384875814966) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 9150593961442522431532) (lf 15503646887) (lf 15503646887)) (node (lf 48933972254741) (lf 1103490770289606676) (lf 48933972254741) (lf 48933972254741)) (lf 2007277)) (node (node (lf 1302663) (lf 7895981166252251250712) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 1144034160575987764) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 1130512369261789222) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 7896026202252887867526) (lf 837764092583575580) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325179) (lf 8486529206778466173004) (lf 17114325179) (lf 17114325179)) (node (lf 65428391780391) (lf 1130534361910591562) (lf 65428391780391) (lf 65428391780391)) (lf 3391845)) (node (node (lf 4228112411) (lf 981902372551442460) (lf 4228112411) (lf 4228112411)) (node (lf 1630345) (lf 9150621013826612281444) (lf 1630345) (lf 1630345)) (node (lf 811091) (lf 972878684514615316) (lf 811091) (lf 811091)) (lf 9060122652))) (node (node (node (lf 11074117765) (lf 954875276826345483) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 963870381587218484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511405016791359471638) (lf 1130512368188047382) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17249018097)) (node (node (lf 1319057) (lf 1080947480969248792) (lf 1319057) (lf 1319057)) (node (lf 101717107957927) (lf 131948912394292) (lf 101717107957927) (lf 101717107957927)) (node (lf 139653010899158) (lf 1103500667370799146) (lf 139653010899158) (lf 139653010899158)) (lf 3244337)) (node (node (lf 88520954929301) (lf 117653515960348) (lf 88520954929301) (lf 88520954929301)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 675614714117668872) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 10625473221738958618640) (lf 1080987063388209180) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119860459299010) (lf 1103458883646619656) (lf 119860459299010) (lf 119860459299010)) (node (lf 1859795) (lf 765702103586127908) (lf 1859795) (lf 1859795)) (lf 7113768967))) (node (node (node (lf 1188959098322862084) (lf 1026938369496236043) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288702989) (lf 1116994970222805044) (lf 3288702989) (lf 3288702989)) (node (lf 66526963769429) (lf 1130496975696117792) (lf 66526963769429) (lf 66526963769429)) (lf 3547567)) (node (node (lf 46731190509587) (lf 8855392002071987912728) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639129) (lf 9150593966940080570422) (lf 12416639129) (lf 12416639129)) (node (lf 123709890961569) (lf 16442523696) (lf 123709890961569) (lf 123709890961569)) (lf 3162439)) (node (node (lf 6789122479188201341064) (lf 1080963973643681820) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55531042086981) (lf 1008923971389489238) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 5903624713299868942348) (lf 16175177901) (lf 16175177901)) (lf 3473785)) (node (node (lf 11476967587) (lf 1144046255204073500) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 1103490769484300296) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 891817192172601406) (lf 7986798647) (lf 7986798647)) (lf 1080958476085461003)))) (node (node (node (node (lf 286731) (lf 7113965579) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 9371783753541599313964) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430150867) (lf 1103492968776024076) (lf 14430150867) (lf 14430150867)) (lf 9445854497302812229816)) (node (node (lf 112161729937549) (lf 954846689523630104) (lf 112161729937549) (lf 112161729937549)) (node (lf 11745452199) (lf 1026938369496236084) (lf 11745452199) (lf 11745452199)) (node (lf 16711884953) (lf 1130522264732368932) (lf 16711884953) (lf 16711884953)) (lf 3227927)) (node (node (lf 84023517546404981246148614) (lf 9150611964845915668504) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 483373) (lf 9150566947541339553850) (lf 483373) (lf 483373)) (node (lf 130307497435301) (lf 134703328591940) (lf 130307497435301) (lf 130307497435301)) (lf 3391835)) (node (node (lf 2214830107) (lf 1080976068271767580) (lf 2214830107) (lf 2214830107)) (node (lf 12027736546106338197510) (lf 9150666044325327929434) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1144046262788341934) (lf 5903633724897170210836) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 819738704125280280))) (node (node (node (lf 1089541) (lf 1026920777309929483) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 1035922479409578028) (lf 12416508041) (lf 12416508041)) (node (lf 1531272257522401300) (lf 137998642249748) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2089087)) (node (node (lf 1187857) (lf 8486276976612030644248) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 1080987063388209204) (lf 12282388643) (lf 12282388643)) (node (lf 15101305037) (lf 134701315325990) (lf 15101305037) (lf 15101305037)) (lf 3227943)) (node (node (lf 18143619768341) (lf 981879282806915100) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325167) (lf 9150621000632472748108) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 134706147213416) (lf 131407143526599) (lf 131407143526599)) (lf 3359079)) (node (node (lf 12819112095) (lf 1080981565829988380) (lf 12819112095) (lf 12819112095)) (node (lf 14564237449) (lf 1144039658134257764) (lf 14564237449) (lf 14564237449)) (node (lf 2023669) (lf 7969687076654419230742) (lf 2023669) (lf 2023669)) (lf 112155286536203))) (node (node (node (lf 13221798021) (lf 112157300195339) (lf 13221798021) (lf 13221798021)) (node (lf 837765199746654370) (lf 100062672109620) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14430134471) (lf 134700241584150) (lf 14430134471) (lf 14430134471)) (lf 2105569)) (node (node (lf 1812127763) (lf 8264961083723387158552) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 1144046255204073524) (lf 101717107859607) (lf 101717107859607)) (node (lf 139652608213150) (lf 1103512761998884906) (lf 139652608213150) (lf 139652608213150)) (lf 3391797)) (node (node (lf 101715631349911) (lf 126450682724380) (lf 101715631349911) (lf 101715631349911)) (node (lf 13356277955) (lf 9150611997831264501844) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 7969687068957837836296) (lf 66528037642341) (lf 66528037642341)) (lf 3457393)) (node (node (lf 10625756950164750401552) (lf 125351439925276) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 182524098199564) (lf 1130485978969063432) (lf 182524098199564) (lf 182524098199564)) (node (lf 2040053) (lf 891813892429758502) (lf 2040053) (lf 2040053)) (lf 136347495137291))) (node (node (node (lf 10268844169) (lf 1008926169741606923) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125925) (lf 1035940071326974004) (lf 130303739125925) (lf 130303739125925)) (node (lf 12691792317210438565912) (lf 1130514567882424352) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3227913)) (node (node (lf 46732801187861) (lf 8412679151501408124952) (lf 46732801187861) (lf 46732801187861)) (node (lf 2039993) (lf 8855473083357955145782) (lf 2039993) (lf 2039993)) (node (lf 7181475939) (lf 134703329247300) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 7969822190145161560200) (lf 954865381221548060) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15369543875) (lf 1026938369899003990) (lf 15369543875) (lf 15369543875)) (node (lf 1080994217999302828) (lf 666609713886167052) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3219847)) (node (node (lf 12013854883) (lf 918828887084269612) (lf 12013854883) (lf 12013854883)) (node (lf 1679505) (lf 1130522262853320712) (lf 1679505) (lf 1679505)) (node (lf 16712130775) (lf 118759604682840) (lf 16712130775) (lf 16712130775)) (lf 100059182432267)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 9150539918246993887276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698602707) (lf 1103464382010146836) (lf 14698602707) (lf 14698602707)) (lf 2056411)) (node (node (lf 647185) (lf 1026904284635299864) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 1117010363385823284) (lf 16040452263) (lf 16040452263)) (node (lf 190221619183690) (lf 1130534359360454692) (lf 190221619183690) (lf 190221619183690)) (lf 3195163)) (node (node (lf 118207768879251) (lf 9150620972045170425880) (lf 118207768879251) (lf 118207768879251)) (node (lf 368669) (lf 9371972912422530613306) (lf 368669) (lf 368669)) (node (lf 9003074083391570215076) (lf 1130514570432561222) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 2214830101) (lf 981901273039798300) (lf 2214830101) (lf 2214830101)) (node (lf 15503777987) (lf 9150612004428334268512) (lf 15503777987) (lf 15503777987)) (node (lf 202317723713640) (lf 7969714097152671875092) (lf 202317723713640) (lf 202317723713640)) (lf 1008889885857349643))) (node (node (node (lf 4630585349) (lf 1144014369366392843) (lf 4630585349) (lf 4630585349)) (node (lf 11141415048) (lf 1080958476085968940) (lf 11141415048) (lf 11141415048)) (node (lf 9003002018649834406036) (lf 1103469879702585366) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783983)) (node (node (lf 2214731785) (lf 837753097467363352) (lf 2214731785) (lf 2214731785)) (node (lf 837769598262853778) (lf 125351439925300) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 17114603739) (lf 134701583302698) (lf 17114603739) (lf 17114603739)) (lf 3162411)) (node (node (lf 48930482233367) (lf 94565113888796) (lf 48930482233367) (lf 48930482233367)) (node (lf 9371806279240076607646) (lf 8486466160781729382484) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 135805726941351) (lf 5903624711100845686792) (lf 135805726941351) (lf 135805726941351)) (lf 3309929)) (node (node (lf 1302683) (lf 1035947767908483100) (lf 1302683) (lf 1302683)) (node (lf 58829040083011) (lf 1080990361923174502) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007219) (lf 7969732112650693017622) (lf 2007219) (lf 2007219)) (lf 117653515763723))) (node (node (node (lf 581639) (lf 963886877550231636) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 918836583665713204) (lf 1417261) (lf 1417261)) (node (lf 9076770979996205891734) (lf 1130494776270176282) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227907)) (node (node (lf 14161191059) (lf 9150422813661565763608) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 9150539923744552026166) (lf 135801968320663) (lf 135801968320663)) (node (lf 23623114784) (lf 134702925594672) (lf 23623114784) (lf 23623114784)) (lf 3408183)) (node (node (lf 101715631349909) (lf 139646432870428) (lf 101715631349909) (lf 101715631349909)) (node (lf 13624729795) (lf 9150621005030519259220) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 7969732104954111623176) (lf 61030076604459) (lf 61030076604459)) (lf 3391859)) (node (node (lf 15100813465) (lf 126450951569436) (lf 15100813465) (lf 15100813465)) (node (lf 13758980237) (lf 1103473177297993736) (lf 13758980237) (lf 13758980237)) (node (lf 8523817079) (lf 8781559997477323096102) (lf 8523817079) (lf 8523817079)) (lf 819749693805658123))) (node (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 129753983254668) (lf 1144026463994478644) (lf 129753983254668) (lf 129753983254668)) (node (lf 119311441764505) (lf 137999447556128) (lf 119311441764505) (lf 119311441764505)) (lf 3195149)) (node (node (lf 117108257235077) (lf 9150548914451132366872) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 9372062982216054931510) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 138002266783818) (lf 15369789635) (lf 15369789635)) (lf 3375437)) (node (node (lf 50031738740763) (lf 1026922976333217820) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295867589) (lf 8855473100950141190230) (lf 14295867589) (lf 14295867589)) (node (lf 69826572574823) (lf 7305577262904345001996) (lf 69826572574823) (lf 69826572574823)) (lf 3408255)) (node (node (lf 8338730055520019054755) (lf 1008900880973856812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1843345) (lf 1103463281961631756) (lf 1843345) (lf 1843345)) (node (lf 17114783927) (lf 8781560015069509140550) (lf 17114783927) (lf 17114783927)) (lf 116553870114827)))) (node (node (node (node (lf 1597573) (lf 837769590141796363) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 8486466138791496826924) (lf 12282290339) (lf 12282290339)) (node (lf 14698569875) (lf 134700106907668) (lf 14698569875) (lf 14698569875)) (lf 2056413)) (node (node (lf 81605370723245044590002182) (lf 1116976278524887064) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 1035947767908483124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558295504352788506) (lf 138001058676774) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440925)) (node (node (lf 118208171532435) (lf 9372026936926361485336) (lf 118208171532435) (lf 118208171532435)) (node (lf 11732696719070564040734) (lf 1144016568390074426) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 61029942616103) (lf 1103512763877933126) (lf 61029942616103) (lf 61029942616103)) (lf 3473761)) (node (node (lf 2214846491) (lf 116555346771996) (lf 2214846491) (lf 2214846491)) (node (lf 1630405) (lf 9150666047623862812768) (lf 1630405) (lf 1630405)) (node (lf 140753663541484) (lf 747678908983590932) (lf 140753663541484) (lf 140753663541484)) (lf 1080947482513244184))) (node (node (node (lf 9463472261) (lf 1026922976333217803) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 9372062976718496792620) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 1130496975025029142) (lf 1761367) (lf 1761367)) (lf 17249067257)) (node (node (lf 10805715085) (lf 1008889885857579032) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 126450951569460) (lf 1499191) (lf 1499191)) (node (lf 17114554583) (lf 1130511270018580522) (lf 17114554583) (lf 17114554583)) (lf 3309867)) (node (node (lf 48929945329673) (lf 100059182432284) (lf 48929945329673) (lf 48929945329673)) (node (lf 17181425848) (lf 9371909876321398472788) (lf 17181425848) (lf 17181425848)) (node (lf 1108016365720846502) (lf 666607518621007880) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3441003)) (node (node (lf 1318945) (lf 1144034160575987740) (lf 1318945) (lf 1318945)) (node (lf 120410282221763) (lf 9372063008604333998182) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 972859989864153110) (lf 2023603) (lf 2023603)) (lf 125353386082332))) (node (node (node (lf 1630343) (lf 1117009264881107028) (lf 1630343) (lf 1630343)) (node (lf 3020251173) (lf 1008908577555300404) (lf 3020251173) (lf 3020251173)) (node (lf 48934106603545) (lf 1130512368456482842) (lf 48934106603545) (lf 48934106603545)) (lf 3350935)) (node (node (lf 12013756563) (lf 8265096191712208519192) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 8855401025763917086774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304993) (lf 138001997414448) (lf 15101304993) (lf 15101304993)) (lf 3244351)) (node (node (lf 101715631349897) (lf 1008906378532012060) (lf 101715631349897) (lf 101715631349897)) (node (lf 8338874188302428700867) (lf 9150666041026793046100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 891787499989942280) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3375481)) (node (node (lf 2617548835) (lf 131948912394268) (lf 2617548835) (lf 2617548835)) (node (lf 14832738445) (lf 137997836484616) (lf 14832738445) (lf 14832738445)) (node (lf 8523800679) (lf 909820590197129258) (lf 8523800679) (lf 8523800679)) (lf 963864884028997643))) (node (node (node (lf 80999653353768227677749252) (lf 1080990363466727526) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1026937269984591924) (lf 4228259887) (lf 4228259887)) (node (lf 136903762043033) (lf 134701180649508) (lf 136903762043033) (lf 136903762043033)) (lf 3211535)) (node (node (lf 954846693886673028) (lf 8486511163792654336024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276699) (lf 7896161328929044070458) (lf 105015911276699) (lf 105015911276699)) (node (lf 1035953273856082082) (lf 138004682702958) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391829)) (node (node (lf 120409073901723) (lf 1116994970222805020) (lf 120409073901723) (lf 120409073901723)) (node (lf 14295801989) (lf 9150666042126304673878) (lf 14295801989) (lf 14295801989)) (node (lf 110621361578709332299202606) (lf 8781316788803793485836) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 102263641554955)) (node (node (lf 55528894275589) (lf 1080958476085526572) (lf 55528894275589) (lf 55528894275589)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (lf 9372063017957162926262) (lf 123154362794036))))))
set_option maxRecDepth 524288 in
private def p27808 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14142ab8ba298b7186c1a24c4382e63b2475f8c9d0516015430c8c43015606740da8c5b00ee027c34086590d5e33a428f821703ba078c12a8cb89887301475f8c9d02e63a2c7678cb9188633fc7664c4383c60a2c02a8c43042e14a476a8cde98873b2414580550c2e185435786590d02027c6218ec69d9f186430a829104a609b419b82e504693a2e30c807700f2316c65c8e8b0522009c12a4ecd9d920a2c02a86190c2a027c34086590d5e3b3415f8337052232e40f18ed09d9b015430c82151d3a077465c8ecb85220952602c1731d923afc64e828b00aa325c6028ea500ea32e47678ed31d9a027c6218eca99ff305467f4c43833e068462d818918853b5630b861508aa133a769c1e30516015434086590d5e3b4610b851f19d13b3e60280b318d731ac19c8cd49d9b01d40ce81af013e02cc6354ecb9c5a31aa764c61707ce0fa46718b2f19bd3b1e7118c6a9d8b0b9416f4bf58c362fd2761c61514623b0c51b4ebf852a017475f81af0c2e185405681d909953b0e2bd8a3c9d7f186c1a282950c32185475f4ec180f2097405a800a9d7f0b2c7434ebb80c6001408542a18542027a75ac07f053619dc362c76f0d89349e693809e8d1f1d743474e9b8d1e3a563ae86809a4f1a0c71a810a85431a1415086cb8cba1b2a68ac009071d002e140861705363a64361800b00a6015c3298c3f188e1adc59782470aae312262cc07700f2316267fcc5b034a310a676cc59034a30fa346c76d0d193346031809f1d2a19aa34dc7470d35196e71c829a82e705cc32d861d04e61864148825500463a6c65ac1bd0159318e13e80551d3105ce0de81729867095c14d41738c36186430a8173052a0cdc1658bf59c5a0d120b9ceb50cb633b467f8bf5017209b46688cb503c601546198c1518c6011c74d808b04f601e412b829b0d86194c1ee83d70ca21adc68a8d27048a00dc1a58173002d1a8e35186aa9c5b185c7164eb7834a042a74fc6c305353a2614a82de98673a7c6198cff17e930ce75d8295196a02a46768c331d6a196c676826d19a2078c13d82bf1d6e3a2267fc23119fd3af63b686aa9d7706fc30d86190c2a0cdc17283448d2f1dbc34b4eb58cb6325e30e861904ea09dc1488c969d37196c30e8619014a030413a8277192f079c12a4c798eda1b9a629c6970ede19fa32dc65b19fd305630c8617030d196e19c8ced1d4a334432d8259192e097460a804704f6186430b8c791d3608c45fa808901463a440c382bf059a0b2c6318c53196a033c0f18eb49d7306d47454c339d7204b409d81351866314c06881229d7302ec74d8055038e1a9432c866f00d53ade02a82150d56194c33580b91d363ad409a800500c53ad602a813502160854348c6910e8e1ac2759c10b00c63ac634686a38eda19aa344c6a30ede1a22757c7750ea93ab605d8e989d430f5c1e2465b837a3a8430b86151d5a029413c865b19d93ab60de86190c2a0cdc1728cfe9d5719743594ea98eee1cf63b8873c9d4f1acc04f865d0d09062630c861703113a9630c8ea38522094a750ce9b1d3f31e419c8cfe9d37067430c8617033e068474d4e9d83c60852744ce8918a53a6e6298c63031303640c4465b8cb6388c63c4e998536027c3618e958eda19f232dc6190c2e185405d829b0d92196c35384cb09a2072c74a818718c53a5e30c86151d0d3a560c5818d18663054749c04501113a4630c86150e9f028c05283368cc7198c3a74e8f8bae18cc707ce0f0c053a3630f85c30b620df421a4e8b8c32185c0c44e138bae384a744c2cd19fd3a1e0de83368db719042c0863c8ccf174c1bb84b1086907c633386da83df07bc0f885cc9d0b173c243860a9d0710ac740c7030c0e199633287688cd319a43b94e7f83821352037c06f03aa05b273ec11d05bd39ee2eb86349cf31d84367c7710d9d19a6334875f0c0d39de2eb86069ceb07ac0164e738e0210aa738c5e30c691b563ba86d49cdf1bfc3b8871a9cdb101c24c4e6b820e0b0a734c5ef08f6192c73047598eb216b2380c7650e01399e06383448d2b199434a470d8eea1c32732c70d0eea1d7a731c1d9015939862e7860a8cc3198436c82c29cbf1bf4382c7750e09397630c830706120acc1284e5b804e00a427f4e5983ea0a4c1284e578bd2118c72ac1070889093e148824e9ca70a3c1284e518c62165c3b987750e91393e3018e4d89a6392e3b187650e3939262e885110c5610d2723c401085139160f481e70615390e183830b03ce390614882509c7f0c9c1834e3d88aa113c0714b3181aa03e2597c35707912cb60a380d101f12c9e5938b2d0a92153c5974b2d9662152c5964b2796562ca42a68b268003001c000827d042e38ee14f8e398d561db4361430b8c320c2a71bc6150c8a18b271ac7470d2107ae0f481eb0b9938ce0d884c88c27192c3094e3182ae040a717c4931c5b18547114e2b8916184a714c5cf0c252c7e30a8619163d389e0d881db1c4b193c26f862c87830d441e04e238362139426543c187aa0f02710c5dd08da181a70fc6050a1238763b087278ee21c9a70dc4af0c5938661dc849c9c2f14e47004e1587ee02b2709c6051c2318cc707c75f1c1b1dd43b94e0b8bb611943034e0981c20612703ce07168a11745b44e0788c2119c59d4e058bba181a701c413082a00b2700c1ed051e08a26ffc407092d) (q (ReplayFast.packedGroup 6 0x322c64986ab0b2a147c1398c7d0dce197a0c4c5c10b621874289823717920624355827315da16542b98ccd04b2197a576cec304b209946618c01199a14a405e803f174a023428283d9197d1aae30c861715d9194e17283368313077c02a82810c3a06246928baf042e197c2ca86ab04e6194c14886c30a4a0a7c05d8c6e9793185c5978d250b2a147c5d28505074634225dbc135067231ba5d7c25704b23a946624913817202d45ef8bc88cb309b40bb86190c2e19644898c4915da30fa489c65904da05dc5d18ebf02e6186430b85c10b722ebc597854712263264576c29104aa00ac1e449138b8a16e448982df19aa3a5a489c617165e014c14082ed05ca0ce474b82910792330c6338029068e0fa429480bb03423ae45768913020e0e4c3758c5919fd2ebe30c8615198a0a442928c5b05ca3a1a32ccbf500f209b40bb8ba31d7e05cc30e861b0c2e17042dc83390b3e14fc5d78c43180a31540d08d250176196459783e91a392ebe30b8ca919622cbc2ca8ca70a3a2eda136cba31d7e05cc5d78bf504da155c61a80bb18c530d60b9826d0aae30d45fa8baf07ce01ec5d18ebf0cb20684631c33918a9315e12386b70ca63a7a62ac61d0c3617042dc859f0a7e301463b465984b6318a136cc3517ea2ebc02a817307ce01ec5d1828104da3a9462a8c5718ce068404f86810cb21abc62f8bdb0462333463e851f03be085a62fc0550342027c34086590d5e19f4329866b026a018c0038ccd0a3e085a62bc33917e9315675280bb182b0ce4633426d97ea2ebc02a817307ce01ec0bb8ba30502187412b826d04e608c46668bdb0b2a02e4150819d182a33b2136c257186a2ebc0b983e700f605dc5d18ebf0c3a186c30c85c10b720a4412a8525004e3ae462b8c63017631542cf853f18ee165428f826c98af06840d28c54986b2ebc0b983e700f605dc5d18ebf0c32315c61f829104a609542928257004e30e475c80bb186a067c6314c578aae310a628c6b90d8a0a7a621c61d0c3617042dc859f0a7e3144602c5950a3e2eda5d7cebf175e327a5ffc1a5182a315a5d7cebf175e0ce46324baf82e63afc5d18177187a014c1f3807b050202ec0d0809f0cfa194c3618cb10a4f165415145258c3218542e285b9035e0ce416f833682ef3afc6218176831332a42948d1682ef05dc75f81890a4e149465446778ede19da292cebf02e6185c5978524971b02d458fcbdf17fd149e0bb8c0502e60be6294851f1a3906260dc818902ee3afc0b982f918ae14a476a8c5e85f305cc0dc81771d7e0be476a8525994e147465842f982e631ac0dc818918b205dc5d1825b05f11256706872485f3147c292852703c6155c140861d0c2e185412386b70ca61b0c14e857714722e3458f82730416125417c81f9175e14242d68eaf0e4931ae0dc817702e63afc64c85291daa330a0bbc1b91daa05da621c1b90c321854148825304aa0cdc1018cac981b1dbc35c4c0583723b525c4ce950d5d2c6602a8c428dcf186466d8bb68cbf18545178a350aea3b0a32ec03f0111170e30c8615163a15d458c426d8c32185c32f41779d7e32042dc85c10a8e05cc5d1828104da325c75281771802326466180b507d219745ed80730b85197e5c58b1b02ea27622e1c61f0c3a186c2e185b90b620eb41d8859f199a182c66484350b2a2d5448a846b177519760188c8f00ce085c33580150ca61b9c1c74177837206241368c971d4a316475f85b90b82151c0b98ba30502185c30a865d0cbe05dc1e283ed171209745178a3517f715d45184b8999022ffc6068bc918860fa4647465f80e6327232ec6170c2a02ec05a8e2317f509b675f85b90b82151c0dc8189174605cc635826d18b234345ef81778502185c32e8177017602e45e98beb1c5e155c5c4465d87ce0fa468b41779902186430b865d194e317c68b8c430aae1abc58c8b890cb205dc674465d8cbe310c3598c8f0cba2fac3768c048cbf186430b8c571952155c1a68b1917120e3c0bb86ef013e197c3434c8f8d561acc329865d0cd61bb46474d0d9d7e09b4640817317460a0464c8cc317b60fa405c8bdf198a0d341c786e70dda194c32e866b0d66019c003821699ff1964674c681013d09b60dc86190c2a0a44129833704da0b341194ce3813e19f434086530cb219ac3758c8f9a2a019a635cebf0b7217042a38173174601cc6358c9d191d337e3ae86ea99ab0a4465d4c8f80e606e45d18ebf02e6187430d86190c2a0eb41d8859f191e1654666829104a60cdc1368cad859a08d2647c5b90c3616c4305861f0b8610d430e85c10a22186448a8ba516aa2eec2358cc91a56343414882530a0a09b46474c9d990216e42e085470502187c30e861b0b8616c41d683b10b3e10d43058cd50b2a245464e8b5517761b0c2358653195a1aac6214cd5990234746888cb107d20d2465ccc43071e1acc38b86ec993b18645db8b1b04820a7a640c05500ae329a635c0bd1d7e16e42e0854702e62e8c05d8c6b0c3a186c30b86151c46167c5ef8c7718de16542ab8bb698d706e402d86170c2a388c056829118cd310e0f18216980b0d341c74bdf8c2e3a825d1cc4317462f7c05b8c6a97473afc0b98c05037a3b3c62180af19aa00fc64e8cb90c3a17042dc85b1046214fc6748c810a2609cc28f8ba30119336e1208b1a97470f741eb8cdb19c6) (ReplayFast.packedGroup 6 0x3aac3398bfe98a30a64056424784f631441234ca98d1a32a2647c18900c9315e3358bfe811b03040464c53826a018a60ac07904b2078460a4c4d818e076a1a9c35506a6173261cc0b904f600d412c81e1048e30e435d4c478e42134a5f7c0b5007609945f74c43826a32a2170c12d17fd0b6616c85bf05c130e60c4806680d70144035465b80aa196a60ac27b18ad2fbe03a8eb4979f015460a4b8980aa2e223bac07b18991dbe02b8c8e848b01e4122476d84fe0a8a3b2c07b18851d7603a8bce8eb7186472147598342311a3aac1a117dd1d4603a8c528e8f186471f4741809638c239dc5cf1c55019e028806680d30144034406580a2019210ac0550429020603a8080848f01e4123417b80ee05ea1c8c05707210e3e02b838e871b015c1c6439380ae0e4a10dc0550435086602a82188227014c089410d80a60432087c053021d044602981108217014c08543bb80f60eea124c07904910ef603d83bc8c17173c30547338eca1d62394c7650e651c263b287088db31d9436c47238eca1ca200bc75d002d1c2e3ae870a8d171d7434546e58eda30e2328c76d0ca11b4e37286d28e431c8c39047158e461c52381c7230e051bee39186fa8e731d443a047358ea21cd237cc7510df11cae3a8872a8caf1dd432b47378eea1cea397c7750e5d1b8e37187388e2f1c5c39b46a78e8e1a9a32ac76f0ca91aa63b786a88b5b1d6c2d646578eaa16b200bc657002d195632a80168ca3194400b4063816e01440314cad85ee069c142831c8de301543784ca9819e014c75b4179833e05e2600c0491801329e2f68e848db7185436d4c9f8c8e3982598c04b1661184e2e786128a2717442894c9d80ba385a114c05d045118f630a863c860f186418344378ba610da252c6170949048e02d81228253016c094412b80b604aa093c05b024d049602d81248a23174428845198ba2146228ac5d10a29145e2e88516887b174c21e44398ba610e221ac5d3086910ee2e9843a8c1b173c30646118b9e1842307c5cf0c1d0c2630c8308860b18641824c9980ba3802649c6430c59322e2b4862c84db016c0d6814f0245018e136806282f301dc066818b02f132062b682728c1711ec2f7860a8d8b09fc05d829a8d731b1435c406b817201aa604c1b109c6076a1cec05f07391b8626584cd082e1292359c7170dc11abe1448055034e30243578e9c8d3b1a743594c7d8c4a0cfa357c6af0eba1b7a37ac6e30de9196e74e82410cb501fe03a80b504ca00ec03f4c7780520e2a639c02b071531be1cc84568d070a4c2c8421780aa085a04fc683013d31ae03c817298cf31e43354c6585d60b6a631c0c1011d0226060808898870d346214b899712027a378c2831d391ba6374876f0de119f6028809f0cfa1db43358067000e305262fc04901151bae04f8e9b02191a0604f867d0d021db43ae866b0dd60194004838c98bb0b5419b4c5b9c460d0a5efc2c117bd3166160817298ab0fbc0564c5380620202626c0b907ca30fa624c29304a91a1e343809e986b014461a4c4780a204d40864c438aae0ef2600c0a3180130fe0288ce2987b06fc1a14c398cfa027a337c66f0eba1b1c1514c35813e19f43b6866b00cd305675382168ee338e415147578ee21d5c2d64bf580a22fd2604c2f7063930160c486c698030f740454bff80a201aa5fac03500c52fbe09a80b704fa2f7a5f5c051006e01925efc05117b61c5c35982150026001c7594bdb80a219cc3498eba97132e2410c4bd38d1e1a6235fc7170d7d1bbe37186ee8d3b1c5c34e467f8cfe027a58fc2f7013e314c0bc426d84da071a58dcb1f16352f3e02880b100fe01945e4c1890cf1091617b8244976f01e412246dd8ee21b725d7c1ed051e09525d1cb8d118a2a0c0758950971b2e3407480ed133d2e3647280ef11352c7e58f8c3902822f3a58fc139026e2f4a58dcc4d18e604d45f74aed880611ac74146658cca1c0a489ce4b09a922062eb86048ee71ddc387c7710e1d1d8e3b287628d0b1a1404f46ff8ee21bfa373c2e505b91ade17282da8d5706c41a1465f85ca0cfa292c5250c37186c71683428cbb178431a4659836a0cda329c54b1c3d02361ee808c8b631dd43b98e7a8a4b14942d8800b0532194c1d3823a8ca717042dc86150a8616422e1c0c7015916c600582990c2a186c30c8345035e0cdc11385908afb02f432e454781463a4a292c00b053206f430a86190ca50d1e3b686b685f31d74357426d8d4a06263ae866e82ef04d40e3417380a6027c74d81128017062475f826d195205cc5d1817705f21aac64c80790c2e2cbc65383e90b7217042a38b8d187a196430e861b0c320ce463281a10016167c65882410b2a147458d42f98c2e2cbc65383e9187a316c0d7852505222ffc64c8ec1163d06260bb817317460a0475f861700aa062462d852505220be459783c900520d1c75c857d188e30fc1f48529197115f630b8b2f197633cc62e83e9034a3b045ef8c0885f306241368cf683131964136817702e62e8c75f861d0c3617042dc82ed031208c42cf853f05f231245f58d250b2a147c5db891485f308c430b8b2f05f215f432f8bdf192d15f630b8b2f05f21aac48982810afa16542e18241199915f630a8bbd11021b9c2be8bdb187e317c60a41898cb209b40bb8ba31d7e05cc30e861b0b8216e42cf853f0312))) (q (q (ReplayFast.packedGroup 6 0x1d7a7f4c4f50a253f9e2e385bb08ad3f961448bde9fc7205c7f0c3150f9915163268f9e8a8315142dd85409fbf175c3184fdd83be3ee27e2c5f31f89244e48986089fb717d47ac4fd9895218b27ebc76909b306fc26c4e8b802a001c7454fd58ac614427e9c4ed0a0d3f462b58e368be317c4174860c9f9f15ac3164fcd81da10ba71dc3491c753f2e602829e9b63029c02f805b099a36c42654f5980be016c20784568c1f0bbc307463f8bd618fc730460f9f96029c02f805b0c1e18fc26684cb0bde36c620b84568c1f029c3078f590bd613326a4c12f1a9136566ca8135027636426cacd95026236c2348c21b0d22044a7e5cfc9014e11ec26647199e1e1c62623cc470ef93f262f58f889f8f006401185690ada08427decfbd1cad3f1602f805d0b0215123d3c32706851e163d3878489b31c8426c4fc38ad614627e0c05f00ba3efe27a85429f7b1c1438c4fbb80ba016c19682d89cbf10047dd8e5f1cad3eee0768f06863b068c18e4fb984fa2f3a3b7c76f042d3ede2e385cb03ed3ed612a82ad060d3ece4d5846113813ec60ef8faf8516085a7d6c01f004a00ac701843898bb0a5462e4fab814a18ec2c84fa98bee18f20a3c14702493e9e0d4811290d712e44354fa586ba0f0a435c5d90bb617742ea886a9f471ce4389486b8c862b7c5bb832d097a18f42c3886b015a076417283408f631ec47d1889701da266a7d1c0e901de23823d8c8c1129a03ac53f47858f0a1e4c077878c8f4f3e8c3d380ed0f613e8e07580e90fe93e863b087270a0d3e7e30c862c9f3b17643014f9b881e3e662fe85cc9f2f0e741d94f95890e199a7c9c5a905793e4627785069cf3153c7c8872b0a1216842d486051cf20af27c8c6d10ece0af42d286049f1b3e342d385a31f1f3b542ad4f8d9e26125a7c5c5d70c0510962d384250a153e26177860c9f0f13d42884f8589de1c9439b855a9f0715cc279855a9f030dbc1c0802c98ef006c63b474d8e461d327bfc5ed0c1b192c3064d259a4a019a7bec07304793dee0758f5e8db717cc36d4f799c1a18ca2d6c5ad1eef1c0c2144f75877237fa7b9c07308fa0e641d94f718ae218f27b7c48108693db631582749ed717e46374f69895a11c476d4f678636384a7b2c4ef0a113d8e2348f61880610aa735c5e91cd53d7e200845f08553d762f4810708be03ac2228e5f08553a4e018866187ca3a4a0f8c5dd03e10b0e330877883e30b0c30381f10ed53d6e20b84a48ea300c40328bc90ea13d662f7860e9eaf1ccc3bc46118bde11fc3084f559d62042a0f9c1f303ea17327a9c70f0e3613527a8c4cd0dd3028c1fe43bd87ca0d341c986e907793d3e27184cc8ca301540ef86509e9b0f9c1a6852907253d2e0da830103053d262ef86329e8f06c405645b18b621d7a7a2c4ef1c3d3d0e20184989e83153c2868f3f9c3a181279ec4ef0a153cee64c82369e733a942ae4f378b323cd633187669e671d8437f842a9e631c0439f4e399c720e32797cd7b0272358a3b9c77309313cb62f78e609e5709645db4f29809603fa793c53904513c9614880ac9e4719c403240cf8196033c6b24f218caa19b278fc03300c91bae02986ea9e3b013c0164f1b89f617ec2e646b984f60a6c35c8bb69e330fa428e838e849f0c041274f178aba3c5618c823f06093c4e38a877d0e261ce42ba855b0b4218c2788c321055a0c12787ce0d0c61283e5348313141d3c360eb83449e1706fc26a4f0989da1422783c40108b610aa782c64b06893c0e17786129e0312b474e4eff895a10d2081c0d3030503f6081801b01f93bf62ba86329df710d42e385109df310443334ef7882210d277ac64b05e2183a779c7230e7d3bc62548411086d3bbe37f87270a0e169c2144eed88021bfc2144eeb882210ea774c5fd05b93b9e326859e9dcb0df4771c40f08713b8623084d49dbf0df421e4edd85da05ba76dc40f086d3b661c185169daf17f408e82dc9dab1ce43bd86309da715d42af4ed18e36134a767ce4d0c0d3b3626d8ec99c96181a763c37d1c9139ce03b807b1d36100c73987109d8719341a24ec18ec2181a75fc64d0c593aee38d871d0dfe1d8c21585a30c0d3ae627c84f700593ade03d80790abd3ad62c280ac90130bb41a247c58f8a0c544044eb383ce0942757c07b00ea0f3a753c07b00f23a7a752c7630e7d3a863b1860687f70fec0564e9f89de158274ec64f0c593a6e201849c8cb30a4418086589d2f01543768cdf1d5633a400782169d2b02fc0564e93869a3a2e1c78e8798ce019a742c1b10b850c7613f831c9d0700dc721c0b900cd38fe13f86850d660c7271dc037071e38e663380649c63129c25781850036022a01fc03f011538be2b683e2894312847044e2d814a1632715c1a300c5385e0928e0185d604aa29ac1a90582042a123c25903c2091a297c52f0a6a17321adc4ff0b990d661ad83590b992c7e03c8285163d34ae29080691a4b1a8c10b4d1d8582032c37886910215345e20184968297052c07c4d158376048a688c03100c93436322863c9a1312c43164cff864a02b267bc1bd18a133ce239840f0ccd33b61a4838c99c703440954cdb8c76330a66ac19f00c53336335806699930f7c045466f8cde019a662c27d0a3e165471d821699870a642c74cbf804e084265dc63b099d0cee19d862c9973019c35186f09963) (ReplayFast.packedGroup 6 0xc5418687aca0db1ea418887f08abf157c407506b8c2a17d42e65069861a25fa833c5dd12d51d4e01680f90ea5392e26a8e4b0c0541962ba8e0e9d43175c750506385ca0b62830c0d301f13b463878ed0a0bf00a400f80fea0bb0c34583505b854e0af282cc5d715d9415e11382da95db03b45765055862225227f5c4f30bb23faa829c1f503ce144a828c54d206e3e867d08778a09f106c0164f9d8a9a3e727d4c73906323ea2826c3791f0d3a3e2bb854d1d1d412e16e9049836603640c250478b5610aa822c31513c1410e3b18608a0831d843044f319e6210aa81fc31902e20c1a81ec31513a140ee18a89caa0731d2c2cb50378bbe15dc318503582c2076a819c315134940c618a89d4a05f0c544f14b5396b615dc5a9502d862a267a815c5750af62d52814c0ef01da2282813c5750af62b02812c02d056a106c2e650239dde1d82810c0eb15d93a06740842e99c7338c0b6501f9c961822808c57316b13ff642a884c9fb70de428b4fa98ef618ca1c3c387041e145a7d0c76311013e6e2bb8f489f2b06ac0564f8d862a26627c4c20b0a313bce77985089ee3175c70f4f6f8ec2180a7aec20b04ed3d3e149859e94cb299418889529e4f118446e4ebf861a222a757c2ed067d38a66648315061a25d268ec3151389332652f831112953176186831512dd2c7e4a2831114b1298e0df897b86320d0a42ac315061a25ea429c2930b1921462eb85dd14a9213e233845b152d2136531831112a1212623384691191211e2928ebe9073069c58f48218a963e82400c1a91a3906462e48306810303340c8403b8076020232ac0550ca91fce2ba8f8c8fd3174c7cd47e788023d72142c1b11e9d091614282448fcb02ec3b6476587ca1d923f1c4ad1edd1f860db90108fbf06dc7fe47dd9ed23f6a0a3c1ad028d1f6e0dc8c5c8fb3152478447d5852e3c9a39dc0bf19911926324873a8f4b19147d4461185e21842250c1b709411e461e283c308221d4e1a8843a85e714a43b7426b85e61d4c135478b852602b23a9c31506261f2c2b387a485e709ac179855e8e2b0c3418987d88abf0c543e443cf8936199470542f3879e0c4c18a87a50ad60bcc03d80791d4e3b4c43e42f3a04e0bca1e7c30d05e60c4c311807b00f20f3c2b587d9064e407c3b487430e2a3dc42af47158baa17cc2f587c50fd21bde2a68604879f0c34179807b00f20f3c8138560893b16fc3a343cf8c4601ec03c84f309de1f1441f85f3064e18f42b890270abd0bce179856b0ad21272179c2f3109a15b418987e285e70bcc1e786f70aca0c4c3f346f7879e127618987da879f159c2b6885085e7188c18982f30ada213c753873f0ec61c0424e88530a9e0c3430288810bba0f3c32f8820893b182c4248f03090e123c423849b0f210bce31187db0fca3a9c39f87430ec61c0438a82f30fd2153c186860511021f642ea85dd0bb21fac3eb87c5064e0b9411383d1855a0b6a179c3d10fba182c3ef849b0f16123c1798e28893703b47af43d180ee01ec7ca83ff082212743f043cf90720c9c42a426b87a22054135849b100a0f3c3f9856d0faa203c75384ef0e7e408c40043cf8936201403d8075079e1bdc39b87529003098c39185088937126c03d80750ad2203c3f98801204a1d0a71cc5e10c6120061e8881500f601d403c8f831da61f1440e83cf0be61be425b84bf1f121c7c40087fb10321184269449b8ffa01dc03d8e390e26126a71cc6f90e723abc3f98569100a1d4e753880e8d8311cc21a426b84d620541e8c567204109ae03d8079101e09ac1e887c50d82157c7698ea70ac215c440e880509d617cc2b5853f1ca6376a360c3d10f8a09ac40786230e7a1d2c2cc85710aea20742f9863d0ea61fcc2b687d5061e0c9c3f843d184d6203c03d85731c723e0a135c80f00f601d403c9023100a15ac2b487d50fe61b04135830f03f21fc41e887c51f06409e3a1901f8df63aba1e8c5690fe6188c03d807500f213d428a836107a21bdc39b855f1da615c480f881c8d8301ec03a86c1204b1bec1e750238a92153c3e285ed103140863ea83170f511d4e757859b0df61d4a2f6c5ed1f11407e2f983270c793ea61968fa89c731cf43a585988d031a0400180111c7134362fa8d0c9fcb04d47f2501d81721dba80dc3490721338e0948ce302dd1b1612c86c49d170a4c2c5476f9d161dba80cc1bd0c76132a46cc3671e791d7618a8317140117962568436829317942ed85e1177d03ee48688d906ce239a05ec0310eb900fe05e803e80830104068814901f5405e494893306ce24aa80ac1b70205404e27e802c9c1f175c70786309ca707b472950118946132a807c1e504512f4e5e9817a968f117c2318465168d403674e81da9f43176427688619f42181242dc86110b6118442b486188ce1174430500b89da152c7f5cfeb0c093ebe2948faea01312c421d50078ad217442578c938c2a324a802c4030851400e3348630a0031ab410b4fff892613227fec4a303093f6e0538ef11fb6132a7fdc1a91fc9323e64786a48cab01e40f18654832300e40c880f29ff3171c21d4ff78962103c21d4ff59e6a165a7f9c2c10ea93fc63358064810309940404fef8ece18223fcc5db0c0d1ed63fc83150f692c660f18bce90870a0c58c45b18b6222023ffc30d10851eee3dd83150ffd3fb63018feb8cae)) (q (ReplayFast.packedGroup 6 0x44045134d399b2a35446a48d38a35f158c28951ad837a0c1a7ccc617232e3e627adcf5b09993e6620b8f98a3570c6470941b3836604928d4c1b301b2048a8d3c35100593b262eb8ec8940f0c4c1868a069b670c3c1868a029aa7354c6cb8d3d026a364a6a9cb131a9604ec6d94b13825e04c46a942df861a2c4a16dc2df05b606e409251a58146133a8d1c2990b2146866e28d611bc636fc3aa8dd8a33f0f0c252519d8bf6465c2e6519b81ba17328cbc2af232d0236024808ca33306ec0b65197856200b2708c5d71c21400e2eb9002a32b168c21451938bfa106c15885cc9cfb17f473e4681823a0b6202bc0570d01464606a80d70b992b862eb8ae0a31f06c42664b7b8bb22dea889c6051102444a7d0cfa11fbd33fe1918cfea31b0064012805900be0e2c1d9518b8aea39428c0d1811df92396472845d08d623ca872c46511cd2ce65af891d08be2dfa508ca1108ba11ac4534a119422119445248e5967211944724a21942e288422f88b09cab17a420383b91caa439424b4d159a2a115a8c4c4071d812e062eb85db17012bd62eb85dd15e9461e2a5854f15814616277855aa307193c3d351819e2a45328bfc5751e6e3e2a72ac4071ca945f651d81fd159940e6393903895c317842f18ae08ee7178420387730c61399619a8e65060945ee47e8b6588ca2d927d1cfa31c3145de2309176a2f311b4470517788da23ba8bac461166945ce7d0912ea2e317e42e6901389f6404a895c4fd225543b61b090eca2df0dc421d516d8a9e40fe7d090f684b715d412d4e7b8ec21d7c3878e0d207e1262531c64d0ebe1da4706872114c639ea7f7cfef0a1145ae1728ea094c7298c26a4ea18c9a0cfa32ec65d1d421de28b4c57b22992b662ed85dd15b1459e2398edaa2cb17ec11384fb072e150a8b1c64d06851cce15385e30e6545861768ec29d5315d48978ea90ab9096e2a7825aa2bf0bb48aec645067d456e03983b29fdf1cac7f7425b84b61d2c393873d1eca097c8a64e1d9c3a1822760c5dd1d8145663018e1d9c3a3d92476c46b08ba23b286ec46d1e4d3de67bc874887a30ab486e83d0a2af0a9c2f48732a2ab0f9c37983baa2a70bbc19f5151856a436a65fc04b197d3d4e22d90789bff118c7a98dfe993f17bc23d8c9e9de7168c24c459982e2126212dc4ef0b32096c1318ef32299453e2f085750e331c6426a514d89de15725fdc57b17f5452e2b98ac4a293041c2f484071cda439422251479f46156a8a2c3b907990d661ac839c839318640e44e119c22181a7edc5691fb5450e38887130ec61ce430285a10ab94506149913f9a1a13227decfbd09a544f62f9863ca27743946ff51398e221c04802513785de3b0a89ac22b0a853e0e1dc8f82a2670e0428a51318bba3b3a334c5d70cd243da897c5750bc618c2896c23f0ab943ae2fc83990a8641dc14b858c9e6b43ac79a8f9c9ec713d48904e5d81da3d8a24ec49d1cb944662fc9118a25708842a15129987a1352893c1e1002e1aec5db512589ea1452891c2e71dad44861cc9076a23f17ec88c511d8ac63fa288dc5630a3144661cc8542a22f15d42cb5115841a146279ccf390c092d265a4846d11d5444e2ec8ac4a22343fc1824af18bae17742ec8af0a21f101c72b510d89e615cc2ae4a478bba176c523510b8a86442629e82250b19441e54a8a7315463dd45635105a20a22fc2328a8ca20b11b423088bca20743fc18351019162118c51050ff85660ad401650fd87920f8a87dc20d0a29397632283271cba0c24732c2930c7939661dc84071c161a26732849683930c1472c85cc81e703cc34481c8a1f30d441e150f78aea3f7a87ac3b90fe53b467688dfe9e93311c3184f1789e615ec78b8f48a1e7121c78150f188c2311c7ef46c1881e1b02877c5fb044e13d429f50ed87fe10d2875c5770a9a165a826c569209943a615683330609428678883212141439e1a883c6a1cb1c2438850c1a1824382871c5710b3d43868478950a1af186486b50ab8bf613f42e649fba15627ea86fc31712ad43767298304a1b70c2c7208306a1b3174c2b284b10a89435e15687e8a1ab0c4c49a50d39c3a180a868c4f9040a144a867c5f90b991ca639f87290a5940fe81f8e7aa19b158c1ae50cb84a243261928304a18f39347c54f3f9e7e3e42862c171061542de84c8ea9216d3dde7bb872c92670c5449950c3862a24d2860c313062a24da85fc315062e280a85ec0ed085542ee1898930a17324f41898956a16f15ec2ef86309d830a9c3ab8ec0a16b0d9c7775091844e4242859c0eb119542c62d785b30a7942be4f883171289421e843872c92530c5449450ad891e3c0a855c317129d42a618b894ca14f394c788465389da176432950a5854e179c32b50a38bb2293223fc47f1e59422e27a85fb2115428672983d0a13f11ac460507d8bb241f284ec3151511011e0238090a13711742338b64a13313cc2bd855aa12f0c4c495509592a20c4c49b4933862624ca849c2ad06420c1a848c5fb07a1423e18b89fca11b011c045508b844e150a844c0c10115421e381842ea10b08f475dc03f04ed136e75d84da86bb0d741a88510a1070c544e75081862a266a83fc5d720fb152c302507b972e116c5b9507986ce391a83bc5f90a7941d61ab83c2a0e7082c139507188ba26a2837c305036a0612836d06d0f5b) (ReplayFast.packedGroup 6 0x27243178807138e1ffc3e148078a9a270c27a88038a261ffe10587a08f9b0bbc30983b104791f0e326911d0b3e14642c88297075a08da3dfc30d12951e8e20d84568e471c8c3d0c9310626252a3cec309068606ac2e1478d8c9a1aaa391c7bb0f1a27043ce81f9040608243cf89c9110239dc83e854f08b2270c4e3864d0b3e0fb41fc85710b06261c04589c5015a09d411f8ddd229a33fc39f833f22c61c8c17681ab1e7a2364183910306c226645988fac8f3f1eec2f682ef0c96270c19f8345063206bc24a89c70b3e0a642e144959f3612543ec479d84e61e743c489c88f3b09cc13b878d13821eec4408e7720fa153c22c89c3138e3b9c1f6829307f202b401f8c01046e1e6629c83b28f1b18bc10582730f122724440851309ea270c2a689c70d063b9a3c4c5ed05de17c464c82348f0713bc3958739238214223c0c57523560d0a3bfc5670a8918e622e8eed1ced18de02d910301b200b2307c27d2039148e39386ff0a1a0aec21642c38bc60b0c7384447818a016465a438d87ca0d341c641f183e21ed2221c1351b6d07c63d184470c7e1eec291844303e2041c3d0859d9c9a1fe2291c46108c61e820f8c059088e110c02d8d4b1896167415385e90f76029c01080190992148c07f87bf1b2607c43078793239a03c40778e2a8c1f354c7eb8e0a8a4712a4208885d0a46211a2cec44708861e8c3dd80a70f1a18fc40b8e0b0ec21d7c39387050992395c2d384010fea167477b44478c1e116422387a10ff21d84393878d09221e8c031877f095218dc31c477f814e132231bc05f00ba0df431b879909d613b42a1879c8c731044010801901f210ea31bc5d306c20df43cc85070626153c3c4879f0ace38da223c49108b2110c3d187bb014e111c40b8e0b0ec21d7c39387050c6e132472b84110b4e18e42cec36106fa200c2ce85068c73205c3dd81071c161d7c3828e570b5607c418c87690d2a191421d80e5187a050a31bc0a7095213222cec54f0a96204c7e28806888f110c08384470ffd148e2ce87c2888f110c15387a30922191408384590bd21eec0538e0b0ec21d7c3b486cf0daa1c1434a82c50992395c24984a90822102c20483ab0ba6108421d80e50286051415e8447038a1942221c60f0f461eec221878f106a118c7268e0a88870b947dd41c786fa15ac7c34063838e029c26686450c72175403181c70886181c3b4872122521eea054c0a90ace162a221c5f30f7611842218868888f1e0c3c0830d04d612a47cf877e8887017c02c845910b60ecc1b0837d10422192084c4010885018e031860f102d018e0e387bb1036183c4368a630be617dc44188350f7e018c31b8639021214a466682c105da37a2084c5f3110617dc41a82a70baa217c200805d004200643e68f0702021bf46d085230cad018e0e3881b0c1e298c2fb88350f7e04b4436887510be17543dd805f00ba016c2238dd31b7204240318dce8f7f21b443a885f00b6008400c87a101fe124408380ed1b25111e200805f05da1f3478386fd0e0a111c16087bf1bcd1f3607787cc80c7017c02c805d1ab205740b18d9b1b8203bc0788062999b0bb442f805b004200643e6810101de3642531c1c70f45206e879881a90bb028433383fc9037071c4368ccd05ca0bb441a87a1020e1ffe3d087bb014e028402d802100321f3407c81db038203a46c747c380b2017411b801900463b9c8de856304211efe19387fe8f47029c26645ef86fa3f52225c5250c59071e2f781c71fc2205a0e3c1c70bea17e42fe844b0f460c543e147a3838e17f42fc85f5089617d4053847309963bdc1b0837d10420c543df444b8f76029c40d8807089611dc2658ef706c20df4410880288971fb43c6846d1c421d7c706903714c6204a0e3c5ef0baa1eec02d80590042006422581c7102e1fd423387a30f1a03fc6a981bf23911e8e3fa85d500b6016401080190f45071e22585f90baa1eec02d8059004200647f091c7038e21743ce87a3a39206fc0808168838f10fc2ea805b00b2008400c91cb0f4605b407f8793239a119c6d38d5d1b7a03bc0e347a38bea175417687930f46119c80186070aee298c3cf51cb8baa016c02c8021003206fc8e68101239605aa8e6d1c90f25472e0df85d523920bb43c951c988ce3b328e3c7bb1fc2112c2ea805b00b2008400c812d08da03fc3038fd71aa53f862f78fe0a38b0bb40b641c7816e06840e386a503121a3c03280050219333602e80590475194601a865119993c8679080669e673ccc30151c38e4e1cf478491c1a29a07e48dfc23f04e546f62b38ee6a377022c13b4eed9dda1d82880c5631db30df47c34875887e216c42f845b10e90e1e2b68386816b15a476c403b816a00ea786c56b22013bde2548ef6828f03440a34d2780a6349a71fc64f1e19196e0d18e3e8487090c32d51838d6219c40328007042d2b4e56984e523052b4e569831112c946e62f985870c7946de28890d11f0146d61258308a36718f41498e650612037c0c2516583f21432198c331065e02b287dc1d906853f0615882af0bf63f0427a91651f0243ec8cb51b1815616328d7c2dd04560b8a89cc5bd0b7e038a1bac4f706ea144229bc5370b99440627c82070a25414e82982549bbb160c12a4d9589f246ba5bdc11701c505260a48b7a9b0f44e468b4d519b96361c1308ddc9a93)))) (q (q (q (ReplayFast.packedGroup 6 0x474161860d89ca3b72161c0a50ba216dc3108627172a2b94153859f05260a6475a8305173218341614b018ba216dc31085d30c4e375453f859f05260a64182830d1601374605280e508b201cc08d8dcf0ba216dc3108627084e119c6e88ddd172a0e7c2cf8cef05260a6475a82eb1a020c143068b989bbb17441fa89d09baf17446eb8aa89ba317446e880ef1baf0fd455c4dd58ba2174c6ea854d0a9e2d2a6eac5d10ba6374e5a6854b16a9046e08d81b102d137462e8846701de2aa26d7c45915fe36bc6e7c5af0b6a016c02f84569b83173c2e98dbd0a922d7c0778acc9b7b173c2e98b5701de2b0a6ddc9db0a9227926d7c6211d0a202257fc5cf0ba62bfc54b8da1967a03bc4d84aff9b42174457f8daf0a9e2a3c07789aa9b5f2a5407789ae9b432bfc23383f51b412bfe2e885d3166a153c2a58b3b166e0fd459990dd0ba6215c53c830d15fe45842db86210c4e167c6d781af03560c1a6dcc46b11dd36de2e7891701da2b0a6d7c5830b85369e2c1859e91bb174c45e889101de23726d0c5d313522a340778b329b3717ec1714d9189e615cc2a68f389b1b15cc2cb4d5f8c8a0c9c19f4d5d9dde3dba6adc8bf062a22526acc20b1aaf15ac2894d4f8186076a6a5c4b1070610d26a3c645065a0cfa6a2c1b72359312e6258bf49a83153c4e64d3b881e17f408e84569a23174c30b8fd899ab176c72740f3881e3b6c0798434999b3da42568471196b013421a4c538aea157260ac04b166203e40c08306974f15a428c4b798a9215dc2ef8e5096370a4c2e14495892a2482385cb79122e117c5ab46a58512086233dc3bf06bd110e1f482f2886302c403341cf85ca089c11a41cb9c1a1c347798630816712c421e4099813237546fa85291bf5026604c8dd10a3a375a04cc5210a3e37da040c2990b1900e605983ad007210c404081cf037e04b4327804d0332134404c825708860d0c07c81bd0042034c70a8ba704f2067c14d81cb0d4e1b2204cc1cf010200e42188199075a13442218099037e0eb401c84310102073c58d812d009a193c25685d301f2009c40b850f0c59110e2218141026a36ea221c70b1a8d026604c86a50282110a04cc0b300fe2fbc33d80990d4e072a385c1371ab51a966ab81371a891a2e2e98f0088df009c07c41cf89a2066405981cf0d4a062404081bf007210c41d6837d073e34448e2842109a2073c352870b08de0fd444b889d0a9e3c0c44f446f9a9a35842378d5e8297464407c4081837e00e404080f381a201340a540818c9e0d1201cc3ad037e12146298039027a120465a8d52807302cc1d6819918a6108426880f3007206fc24281cf0d4a1a2c04084811829323e172833c982b305465a8d40807313440598c530072066409d8c8f039d314e0df83ad090a0664666803118a6138465a8c151b2636340a08cd498a706846294ccd9ed2138465a8ccd073e34ea666cd3d1a6a04dc2208890996b3da425684e1037610dc20a8124982b12b460a4201861a0802625cc0505352e9e5d38d4f026a36ba60ac4a1086d11be220846e98030d341f2838e974f050409b8d40890b3da4256848502de05a421b82e7037603740954b1193fe0c3450546b9836e060a32ac1e104b21ae2141c2830ca9298e6b78d69182a35b2097c93b06262552079c0cb034204bc0ca803901e5289e0978d70944306ec26541b381b206ca509cb911696119c5d349ef86ae0e72371c51f1f621ad43718550930f3a5c1c78011802200545e747cd8f9a129487c85149253158c77348d980a6015416246558caa4002441c62304e521d62b3827290db0bb475045798af218c2434c0d1024d219608e816c90bf0c544f7485d81723f2c033485b852e403a423ce470cca1fe241ac04f18e6084240dc92913dd205e02782108cbb118432e442f81d610ba403c3211d41200e76484d28fff17642bd86308f9b171c7d284a48e9b1d34455846711491e7e50b8a2708d222c23a6c46d08d6284a391ca111441184e2cb874d0a0d1836588831b15c907f639187ff100607f44e486130c1a271a309c2ef226e3a84309823d035e030c81a460d9386188c177833f06323e6c3bd879f13821834309823d0b760ebc28a41fd8e461f3440189c30e4607f44e385771382205c83e41fd8ace158c49889c1138a152c0fe876120fd200e39188030e461ffc40341fd8e4e3d940fe894a900f271c2f689c9100e27042a788810ece198c88b89c4900f17b44e484f50c5e14541b0837d133218e487589a88fff07e43e689c10ffe270c2f689c90bae200c4e3854f1c3e13bc4e247ff8c461ffc4e388038ace1e823ffc4ed0bbe12542a483191c3e454c4e447cd8ad61e823dfc1d106560cf23cfc5770a9213b42ef87350a5a084c11a47238e461f343df89c103f21e7a3dfc2ef0c1a16ec401472393921ffc4e087bf0e461d7c70685d712ea201c31983190ec21cf440184eb0b920c1489689c4900f15c477389c70aea27123ffc7a1100e271c3ff87230ece204c4e248178ebe38347ef48138aea1e0a403c64d0ffe27242eb87230ebe38343b0873d0b3e15c431983190c9a458c19f80c705da0b940ed895f03563d9c4ba8309047e45344e247ff9392175c391875f1c1a1d8439e87bb0ffe27042a5854f1386271c326859f0ae2160c31989c50632453411f879d12ea0c6c32f895e8fff) (ReplayFast.packedGroup 6 0x1bc435a86ef0882406a348c3ad1afa35ac6bf8691203a086a348cfc51af9086e6b48ddd0dc505ce28f8c511afd003e0d480530582003c674817305f2004c10d400f801a003c348516180f2078c7dc5157a28e073216ac1a10346358c16a8d72a2a7036c8cd5147825a04d40918d629f9709ec12c8c4a9baf375c2674e0183e60952658cd71045635a20a7d01d1ad1046617a8182822b04540a98119029e35c20a9c1551ae104560a98114888f09f46b7414d8c7613842664115829a04546b983a71aee0fa422382991afd04660b782cd1ae6045608e8115023232c40628e009963047408c805b025a0afc04b8bf917ee3f2c698816f059e0b4c1648d6b196235dc1ac851b073e35d45f5866b1d7a1a92658c097013a0fa46bf80ad052635b40f18cb1042944de6b882cf1ad53c761a98f1ca25b01745fc8bf717ea01946b4802f03ca00dc01683531ae944766b882cf1ac543e60dd8124a1d7004c10a50dd84fe35ca869c15f1ae142ce12c829ea1170b3c6b8507f86b235da834c2cb1ae12c6603c8b18a0bb08645c48ebd00063fc281ac52907d2337c17c838f002a3eba814c28b088539066ba877187aa43e2150c09305410c062ca827d06010a862ca827d05420c0600381e31ada0a44223866f1a610a862ca851f04fa1dc410b42538b2a147c150807900ee003c6b68d65198a0c04148825704a50a8613e8055179e0a840ee81e304ae39046b64cb38a3e3494659501d846235c2692c003001e3492805c0930352358c22a81b3025a05345ff8d30a003128c1e44bdf9ac63cbc5ef4ff99fb235c27f0c22b1ae13e961f48d7f19ee18ec7d283f31c593f667ec8d6704da03646b281a71fbf0ce46b94fd9833e35947ebc2ed23513f2e0a88d709f8b16546b74fbb8a520d241f483929ecf06f47b34fb1911e2254233889e9f3711ac2368b408dfb072c37e4d8fa01e08f23cfc139027e05046c74177816e05da3a6c74d0f3d3e1e77788ea9dd3465c77448a5914a3e1c49580ed12453e1e07480eb13e12296452888501de228a7b3c539052e164432086aa9ebb101c6f44f5786923c6279ccd2f1a3614a46574f01809e0e2a3a8c0b10ea10f6602485d10ba60f6268fc04d02010f661a883d898e717442e9801d18e532ce145867c994b329428f85211a3d3296659851d19493bce1eb90749ddf40a485989569c47388c80c83429ddb037c0c14edfa23a08a411b4e0182de38040b44edd844e08ea764c40108ba10aa738c40301d610aa727c37d0d81391e25684811dbd38ae2b58f5c9bef0e648454df5890217926f4c3b9228e125a6f3c5bf0b9214f21d7c3af0a3137766b485051ae9375e2668dc1894e12926dbc5690a21368620383b922ae1cfc2ad416b81ea045c23b816a870712c41c18ff9016929668698f9092df2374126911091bb00b40c0910291130d9c7c843d387a62a1a211d187156a153455c43d386ce29d2154c4a31c6501f603e83d282370a647424105820a046c1728cfa8237368415485d30ba21ec422c85cf11ba108c4b78a5901de227c44485dd054e046c805889894b325bc21385d30ba21ec422c85cf1192046c41088c292df173c23580ed01d6255246ecda10552174c08285b71bba237418a88bb148a04cc236813d14fa33ec6278c75067246a425c83071a0e2a2418d8a5891bb37742e9888f026611b409e899919f6174c4ae85b7189e31d48d4833909720c1c68389a5063625ba154c5d311ba0aa4235899501d229e26d7c1fd13953686176810519f534ae145827d19d5340e0ef827d042d32f6042827698cf319c03443d987b20e2a583c3b315ff03041ee8c5e91af0e7c68742a98b9e2a5c2e785d31b41041622c8aff0ba2173c082811b15ca0aa435b8daf1b6d1ade2e885cf0ba62d5a154cdc104f202ac05284591b9e046c57285af0b6e188431383f50b3e15c475a829305320a5c1828dd7197a0aa446b86b7160d235e2e7846901da2ac2154c5d10b9e174c47488c9122e243c49088d7084613b42ef863105523d5a65ecca1197a078c680839f075a340c5f1813f006634aa6ebc5cf0ba6109c82e8a86960f173c2e98ad716c60c6c5834dc188b2046c5728dc11bae11641fc8de7036218840de83429bcf373c0564dc187ea3702572c5d11bce11ac6f483f515ca2424486c54d121937a6235846711fe152c47e4de78ba2174c6ea83f51686152c8bc8b4096872d0c23688e29b5f36bc55d8549159937762e785d3150e23a407489a291ff119c23588fe9baf17442e785d316ae173c6d78849156137062e885cf0ba61ec45728dc1113e37464d180ed12a92b966ea854f0a962b926dec46708d6240a5abcb4f16be15245ab4daf8ba2173c6db80ed123a15244874ae588d6245208dcdcf0ba216cc2d785d30b6a0e6429e854308ae089c14b81bb0246006c01480ad00e20ecc62a838a820b2bfc2d985af1b5e04141cc82250a8504166d785cf020a046c6de89da8237174408d8dd515ca2ad407789cc95cb37542a7918701de276208dc0730c42189c6e8410595fe36bc082811b15ca01cc31086271b8237462cf829716030bb411d4ae59b5e046c2a485b70c42173c313895513ca167c1498299060a41a2161c5850b3d046e2e885cf0ba62d3c55d80ef13a50416072845900e6046c6e785af0b6a152c2a68b0108ce37446eb8457020a)) (q (ReplayFast.packedGroup 6 0x358c01080bb0582210c6b98f251ad9000e02a8d63019200a41ce843f074a0e9c6988f2f0006026c04b810d1d62086a001cd6f074e34c46be80551ac6008405d9179000606840d48d671ae6031c67b81731afd000e014839d087e01546b183330192092408680030dd5092608782bf00aa358c7978135074235c46b38d75006e092414fcd6b05823f7a124c333193235b403c8c34821f01540878e350ce20e9c6988d6f045a3cbc1d082459d0635d2116d17917fd086e1d2839f1e5e2fac6ba42159c86001c10a410f80aa358c01480bb17f22fdc1168d730436026c0d081a51ace359434880df01c234c4087839d0a5e031c1248d7e821f01546b180c9087e1124797810e843701546b180c9043508b602a8d63019206a410dc10b043634c41d28f2e84371a441d483491acd000e71a80031e45037634c82f903c6024e160821480ab00a406e805521ba35da02ac245043635fc14b8d6b00aa0a4c6b681e306663f9410b4055848a086c6bf82971ad6015406c8d65053235cc1498d6d05ee35bc8bc809300ee0ccc06480290d5a0be434b853b19d10376122821b1afe0a5c6b582931ada078c6b79179053235cc06c8d6501ba036c1998bf917ee146c2978d770d7e1a7410b421b9ade086c6b5822d1a62014406c8d65048a45e404980770666089435e86850d9645e4145c5271af908b606c8d65048a086c6b582951ae60a3c6b682f722f219541168d68829f45e42948fdd029d094e1458d7c843745e4199801b004e094c1f486bd1aee146c1cf83a71aea34c46be85951d06086c33986cb0e2e0a7c2a882570a020842129c05522f2024c06c8d6500ee0ccc34286cb04a635cc1808d310d22359c3f285951af90c06049805501b2359403b833319d200a418090351aed0c0622a839d0a3619f2129d17904a635f2049c245014a03646b283330042024c04d819f034e359c6b98cf70d220a546bf8d311ad60c042218d76860302ec124c1731af9091659782491afe008405d80ad015e14c46b580d91aca0ccc1f382451aee14a41808d67033e261a180c0af0d22110c69842458d3618bc1248d7f07ce008405d80ad015e09146b985311ad60ccc01486c9073a146c6be8fc50afe1d1417c8217060235ba364c0d901b638f234dc0d901b61a6c6bb8e3d076a02ec06c80dd1bad1a6e1248d7f0a6235ac294869a8493092401080bb015a09146b980dd01b600a45fc8bf72346163428d852f1aee1a6c8d58d788d37008405d80ad015e14c46b580d91aca0ccc1f28987033e359c348876f1a610926122863b1ae50916364869b049227bc06c8d65063214c46b580dd01b6009c5fc8bf7048a146c2978d77181a1afe0d38333019200a417b8b190a7705ec1f28493079235e2122c029049227bc06c8d6500ee0ccc0d385311ad6015406d8021017602b48e386850d7e0c6406480270a7635b40f18839062e09128e3d0dd1aee471c1f28d78a38f162c8d5c3f30785437622a839c8d93036c12480d9066614c46b589ef0d921ac418c80271ade0a8c2c9858b0a36210c606c53b1ad927be01080bb13dd092601080bb049227be05780ac8d7b036c06c83e907ce35dc6bc8e3d13dd09266bf80d91aca069c18c85311ad6015406d8333004e14ec6b681e305ee1af41248557165f35e40148021017631541e146bd80ee0ccc06486bd181a1a6c33f817b07d20f9c2498d77165e35e229dc30704a914c684580dd01b6009c5fc8bf7045214c46bb85338a6614ec2e64531804202ec0568531018a34c2298c021017602b40578bf717f2037406d8027045214c46bf83e90a3603646b28077066630fc01080bb015a067c0638d66a1a702ec086843f088213342708d7a822702ec0858113087e11042668d7b09c646ac6b34cbb818e03146b38d31026a2ffa29bc021018a02b2199c3331afe0a046b7433384f2009c199825521a50cce13c8021238e00a400d802717f22fdc87f8cbb0a6208a42c8833321ba35ba298c5310a6d32ee0148021003643fc05d841f01c2106c65d8306a38f111c6b54fb98672359a628c62f1ace068415f80af026a35c41658d7318a20c7c36f818904563ee28cdc0c90306033a7f2c5211af932ce05b814100c91b0e35a8ebd0dde19ac1c7800900d10d2609b8d7a817735bc6be8cb31a621a446b386c31ad6067413e80bb07620e9c1d68d7b1aee35d42908349130e471c35a86ef03760e442208d6299673f9405b919a85170a2c6594fe58d8635ac0ce81bb037a06c46b18fe51ae5471e04e86c31ad6148410c81bb037a358c1608d729fcb3f946b346c38d86466e0d88d668d87466c36181350376358a8bcc0bb0172359c3488d308d8735c411786c28a4f0a0429346c3837a06c48bc8d6685431b9436182a0a3830fa48d6c3a51aed46ae09a919b8d5e34c28bcc0ab1ade312e6988d7304fe02dc7f08d691896095c12c8d6d03da09427dccbf51ad10a862938d6e82e7017c0568f25052a35b46b58d6f00f2078c0b980b905423ee204ac0950a363264869cd6d04f635ba6eec1b90255025604a8661006a32c2628c27f1add1b8e14b858a8d231a44357c22f1ae11a4634883b11af51a4634880590d5e35b41498e848d5f35ac6be83a71aee148434883ad1aea016474280ab053235cc86986e31086358c35a86ef203610fc09481b3057e1abc6b246e38582) (ReplayFast.packedGroup 6 0x35e402f8d6b088e34c41cf8d7501760f9c02a80ad015e031c11d82531ace068c0d0819f1ae6358c6b282cd1fad01566be8d6b0a3e0f9c69880bb014a05cc6b98d6f047645e474182530cd606a475e8d6304320afc7ec40539ad60e7c6ba80531afe35bc6be8d3122f23a0c33986cb0a4d014e1ab805f0176014c62a907480a734c41cf8d751ade3a0c3358ebd05320a4c6b98d6d10861bc428d82c121ba358a007cd671a62014c6b7800f026a025c04d80030176017402f8d6b1aee1d547f983e5057e35cc6bc8bff0c7619c43ef83370d4e033c6b282f522ae134402a40539ace34c46b780531ad6015c698800f01c1015e6b38d3100a635ac05d800f015a18ec02b80610fc235e41f28d770a720fe46614061817618ec00780cf1aca015417a9069066d015e05d8e1480a7003c09a80970136027400180bb0eaa3fcc15f8d730c760cdc17a8053019e359402a84d107f6455c66d86a70a36460a02ac63b0136133480c843f09262f4c3ac40538c7602ec056800317f22fdc17f87df1af20f946bb8053099a113c2978faa80a70fec66d84a10a5d003e14b82991ad63fcc6b940038052000c6bb80611aca003c1f28112801f015c02980dd1ad6000c6bb80551ac60ccc04f8225019235fc294800f1ae60a446b688430d6a1bbc7a68fbb1af20f046ba40c980a603746b580551ac60ccc0648299052635cc6b681a9058231aa04fc05301ba35ac0308d6500aa358c19980c9094635e403d8225013e35fc14c8d730352316204fc22500c235942518d790926014c06e8d6b000635dc02a8d63066614a400783bd1ae6155c1488d6c80a708940018d7700aa358c2208d7b087e008402981a10352359c6b98e85065e0a12029c14f01ba35ac04f8d73000635dc7f280dd1ad601846b280551ac6014c1998027163235b412782571d3235ba04fc0031aee01546b180dd1ad60b04087809f1fca0ccc06e8b891ad5053e0308d650052053a087c0611aca00a4087814f80f6044e8008d78821f03746b580551ac6014c1998ce905f2043c6bf82930de235b2087c0031aee0ccc294821881bb015c1478d6d052e35fc03c83331ade45e402a8d6300a60a546b981a90d0e1bd408786e50d421a143598ce90d1e032405d80dd1ace044c3758759144e08bc6984113835210fc26484cf09a218bc0e68107063d043e0308d65000635dc24984a30eca35e206ec057051e35b403c83331ade45e402a8d6300a60a546b981a90d0e1bd414b8d7f00c235940018d7701ba10fc2208d7b09c60aa47198d7909261d9206ec6911a62015c6b7917900aa358c14a8d7303520a3c6b68079014a0ccc06486eb025a3024797405793de01846b280031aee01546b180530666008405d8e851ace02b40d080c51a6204d402b843f088235ec27084c9094635e403d86e50cd632ea02bc0031aee0ccc02b409f80c23594014802700f201ec6b6809f1af100462948010813f09540c083c880233a5c008839280c3043c6b980210226018402a81712272000c6bb809f07ca35e47d28542813f027c6bf810f1ae618ec6b780dd004202ec8bc80ad00aa358c0d2807702e2014c19980c90052006c33f8697029e0afc19b82f521fe05ec0718493083646920a7c07700c235ac02a8d63034a35bc8bc81130a360ccc5c4410f821e35ba089cd6f021e35cc04f8d7f00423eac67b410f81ba01846b580551ac6008405d80ad018a031c6988ff31acd03768bc809f1afe01846b580551ac606940018d77066603240148299052635cc6b682c105ee037429d821a813f01846b580551ac606940018d77066614a41f4810f1ade45e404f82c1049235ca087c9ef000635dc1f480611ad614a402a8d63034a01dc02983330d0a1a1c75586ef013e35bc0a78faf1a6200540038393020e334204fc0031aee0fa402a8d63034a0ccc03b80611ad614a45c44061844a05c4030810f00aa358c0d28077000635dc199809f1afe35c41178d7d1a62147461f409f80ee01546b181a50666014c0b88061021e027c71a86850d66000c6bb80c9004e0a5c11482bf022618bc31d831f1ae5043e0018d7700aa358c010802701760fa46bf82970b8608a405682b1018a038c698841f083631448d2406182e201540018061021e0a5411280551ac606940018d770192008405d85c3015a359c65d80c50cd634c434681350c76434a112d1791add086e02a8d6300ee069419980530d0a1acc656410f82e2000c02a8d63004202ec0308297015a031c0628d671ade34c4070c1351895018689c8de70a7a171c071400380aa358c029833317f22fdc0018061021e35ac29c8d7f1afa03846b28077034a0a84001810f1ad608944f740e181be0384299410f821e01546b182c1043635cc6b881a11f71086e6b7821b1a620184001851b066645e4692867c84930a446b78d6d22f22c6210dc10f00aa358c10d80bb0006018402a8d630d22359c0d085370a3608941488d6f1ad635b48bc9160843735cc160810d8d5e35aa030c061074e34c2030c10f057e01546b1802700c23cbc09a91c11ae2359c6bf87d5053d0186030809717fd0186064809b00aa358c335868d021a10fc03080bb074a35ec6be8d6f04360fdc06384c9099a05a4778863f1ab6116c23088e8843719cc365866b1d7a025c001821b1ad614e42938d7e8437000c28d810f00aa))) (q (q (ReplayFast.packedGroup 6 0x101c73d40579bb20b046df405588ba41e2029c3610c7100be0de84cc802315ac1058fe8801f018c6d8400d81a60612004c0091bb609846e4400984ca09746e340058092469a001c003057e00bc6b580091ac6031469880111ace04d4006809d000a02bc6b7827b001e35b46bb8c99012a146c6bc8e3b1c81000e0048d63018a34c40088d67026a003400280af000635bc13d827f1ada35cc5ff8f4b0cd632a46b2402f888e0032008c0c70009003e006827f1ae609ec6b682811afe09f46b590691939003600280c7001a03146b3800f1aee014c65880091ac6031469881351ade00140578bf5019219cc3658d6f002200340078d77000a02bc64e828b1afd004615f80111ad600246b18005018a34c40638d670eaa35ba008c005018a34c406380dd1acd003e0048d63000a03141f480c7001e35fa006c00d018a34c40048d63002235c409a8fb8802300340048d63000a02bc0628d311ade00443388673005e1a9c3658d670536068418b8176805f0ce46b8400d9ade001405780c51a6201440048d631ae606a402b8ce905f21b94335800d1ad60b0410a400d801a00246b18d73035203146988051000a02bc02b86e50cd601846ba8055005e00d46b481e5000a029405080c51a62000c114851b005a469c1a78d790eea35da02ac0091ac635cc0d480c51a62014400280af00ae1b94335805480c303146988037000a02bc0628d31000602ec03280c70219015e03b8d6500f635e400187de801b00346b94055818a34c404b8004801b35bc02a80771aca003415f80091ac606a400280c51a62000c05d80c71ace04d408586930d66038202ac2bf0012358c0d48005015e0314698805119d21a3c0048d63000a02bc0628d3100a2000c05d80c71ace35bc621865b02323592004c057001235bc0308d6b04fa015c21f80550cd631e475e8fe5042e00541c84055818a34c400280af000602ec02a82e1024501560628d3100ae001405780a100062fe45fb85fd08a2027c0338bff1ad200dc02a81eb1e3a35d2030c00301760184845812280c3015c004812d000a02bc0628d3118ae015c0968d6f087e001405780c51a6231e46b8815504560e346bd8d691af22fd4067851b2036390202bc003017604ac89b80571aee3f946b7827d018a34c402b8d77000602ec0958125022a0014057876e80af000c05d812502a6000c05d812b024a045409682bf000a02bc0628d3117f22fdc0638d6702de35bc16782cd05a60b246b58d7306b209f40d1851b20b900460628d31045a35ba004c4551aed001600480051aee017c6b781131ad609f40628d3122f2014405d8057015a0a4c6b6807900c233a40c4801080c3015c0028d7700be02ec05682991ae60a4c6b681131ad6069c0d1814f1aca359c37886a32015015e6bf80051aee35bc0898d6b018a34c48bc83a500c235f4363852680ab000c05d812d02460b246b84009800a35dc02f8d6f022635ac13e80c51a6245e405d800900aa015c7978d731e4a35b404d8d7f073e35d401b80650cd635f475e851f1085026e6b781131ad609f48bc80c51a62002402a80571ae600146bb805f19ed015600291ac801300146bb80030176002402a40119d060e7c6ba4009800a35dc00180bb022a11540954005800602ec008809b000a002421f8125022a04aa008c1131ad63f946b7827d018a34c48bc876e8013001402d80bb015a35bc0898d6b04fa03146989179088635fc6be82930a4235b442186b51d7a1bbc33583910012390a002cd6f022635ac13e80c51a6245e46b18d710022146c0b98d7f0ede003c0b18fdf05821a943588ebd1c6a19ac7d380051c85058e2208d7b02c630220b9c0c51a6235bc0898d6b04fa45e422140119ac635bc0898d6b04fa0314698917900a205cc6bf852907d200443e28bcf17121b9400381071fe105ce6b18d6f022635ac13e80c51a6245e405d8d7d0a42183c3ba8d79001e05cc6b688431d7a19ac5ff8e831e5e0eac6ba417396363a2c012815187da0f0a0a7c1a91ac60afc7fc411382260a3c6b682971afe35bc8bc80c51a6235f42ca8fe11ad2091c08885570d8e35e40c487710489044e02e80bb0159044613d90b2821b451c6b340c59ade40740888d7f00b2031405d80ad1ad204346be859504f245e43488d670a3e077c10b8cc505f209643638d6d0fca0a446b9411180b2031405d80ad22f2000c14b8293053235ac6b68d73203a35a411a8a630caa090c15f82c11ac6054409140e183060bd418e40dd81ba0b5415f8d6f22f2000c05d90691ae603846b882cf05a20b1c6b1912d23363d52087c2eb0679038606e82d5057e45e400182f5055a0c7436f86b303122f6c89682d71ac5037609a911c819f08ac6b486730d96033c6b980e11ac60b3c06e40e18cd6033c6b9822b1ad219cc365868d17f22fdc0d480dd057e0b441638111087e110483f40dd993235b406386c51acd033e1158d69015e0b2c64c80c99f9635b204fc035012f02bc033406184fa45e400180bb03120be45ff8215025a3cbc15f812280af358c0d48bde80ab11540924053873e35d41d28d3100be000c05d8d6b088e014c6bf8d6f04763a0c3358ebd00aa35cc02b8d67163635b437882bf058209b46b14057a2f2000c05d81a317be115470b40558176017c14c80ad18aa38541fc8cdb0c760e647a8405380a6) (ReplayFast.packedGroup 6 0x1a3c17c90eb0a6914ce1b384671ab9128e236901f1cfd0bc68118608819f198c2cb4085819e2a4c1788acb0bc20212178c2f1159217ac25188c5091e3bd2251c533155a128c269871d0e120bc456480cf152614dc2f88a4f090e395c2008a828a6f0bc431f8ac889470bc456485eb019e2a4c2998aad08b2118c77a88c48793118466a417b820e05ea178c533155a033c29d8a9283ab30f48e440cf8a662ab4178880d019e128c564846d118a0f242cd86450bea131425f90190a6e161c05681d51ffa183e32287a68a6f162c8d98ffc8793128c564859b07923432251c0cf08b20fee3258f2c819f25440678acb0c8a14cc55682f1158e43847fe83271a1a15c41a181bf09aa1c7c331859707f639a456440cf85e22b1c2518577157e3ff4317859b010a2b242f18a4f05d20ab419080ce894718bc25186110b362b22251c2f1118a14dc3078ac90c26177c25146138a662ab40e087188c1f1c743b18f8b07f6423a29bc533155a39fc4624391872246f223fc5810f490bc64a8853321c214dc7509163037e183c549847f0c9a2ab426a871d0ec61c243fc8ac905d20bc452788c50fce395c5418407048e2a8229bc60f152611fc29990e1155a3ff41908327149e2b2c2f485368c1f14cc8708aad101a327c564860f08b2119c2368a83118a33cc207855b1ffa159c8de83f9011633fc13a916303a22c6a307cffd193e2b2429990e1155a20348de83f9058e33fc56591630bae06fc76645c39cda063c26a459b9596175c042447f8a662ab42308463159242b446240858b8614cc042843f098e184c2cd8ac90c1e2a0c20884a908fd184e4628613090e2b242998aad08c6382c3b487211cfe2542309c533087e2a0c248860f880214cc55688c508c6134c38e87091cae17c452745c3810a42b4564859b8a662ab42bfc4610b3914ee230853a8af3116c2ce453b8a661674556447f9dee199c1b683c3017712940db84cc810b14cc5568acb1526021405d88c508fe2b2429d845908ce2a0c2bc85f9012a2afc55b854b1f4215c48de90e08af302ec4628a93010a11fc564853b08b214cc55684671506103c2ad82ed0a4a103c2e9880d00e605ac11e81eb005a0e541b681cc8ab703dc1bf843888ff191c23f453b810a14cc5568acb21c214de8de85711e9102ee0428533155a2b2c32690e10ace46f42b88e230c6234443be8a830e4211a426940859526021455b8e6915922b1c5658533155a20342848abf017615dc707845908ce11b454188c51dca103c1be80f501ee3ae472445098bf20e6426bc4f522123efa042cac70a6e2afc042854f0bda2b22042cac70a6e2afc54985f90732442c27584d7010a1c9c3a5859a89af14cc8708257155a2b2c405880f010a1c943968e0d0e4215e431a827f09ae068c75640858a66141c284836103f207340428473081e3bdc5108456810b231429990e1155a2a0c0d08a710ada09dc04289510a4a03f40e080eb185a389c6cc453796f22b2a299c4471592137e2458f0289330db421a444787ea20342238acb0c8612e425b84bd15262a842ed840721c20fec30287610e1e12640b88ffd064e0c241a1824b1cc5114679b8604888f0fd422383fb21c1111e42683f5158e3e842bb8abf0b620c64440880d0c9e254418b89fd00220cfc55b82ed0686137c271844708a23bdc778804d02c625ba228c80d1542114421b843502c6090c026910287f72b1c05d854f07f514c61bc8f888a5f089c83144a38bda2afa228c5cb081e018454944478bae25444628a8301fa11ac0758f8b18563ccc22387610b4e29c439381a0889315b47cf44478a4a254418b862d0ada27f2221c5d11f9d0fee0088ab687930c9c7fe43c186ce18e21dec56b20e50ea61d48bbb0af62f021d4c5750aee2ee21d0cbbf178a15cc5e1439b8bf2115a1c9c4f30af614b21c8cea102363b0a1c2cb3f08d623e21acc2930b1d0d5e7bc8596869315dc0624333896210d218fc4f5219d0c7622b80d11a290c0608382c485ef08cc141c2950451078e0f1828285c30ee47d1855a85bb0c841568ed685af07541a242d585561d5a169c4610ff10b4620085db1e650b3631d91a28593058c27f8e5b003a03e2163c4c51d690b0e1bc8ba685530c5c1888a0c854336ac6d18d931a7a365c7f98d9c853f02fc047428b8c9e3e7a142c575229909b6743838c84a7087c73e424985d6088c1948680848f159c6884245808a4222121c0d303560612116c0bf044b0114045421b862a2a6210cc3151565085e23e8c6e842b17d4320863c83bf1c9c3678f930a11073623e915a81b30c8484980d90dcd069e32082c2834b46dc8688eb91f0244520d0c3670a0d067e1c29008830713d4899417b8c12050c34a876882ef13ec1cd853c82e7168c21541638052007c07c415381d603b44a5414f829e03ac0768952829f26840748a8482272d1c089846b08da2cca095c8ff168500260048d851b0209646c1411993ca03a456641158c460cfa089cb4716d62d1c2348b3c821b193c19f410b82162414474845b11ed042e08588ed11bd042e2338f2681c316f42e582dc81bb42642798728819f17ec82b40c98c960cfa062c54909da184a05dcabf0a9a2b1a059c4110bae3bc421d845906c22962057c4771db5027e1bb80b281370df421c85c71fa9025e2b58516812b16ec2de8ec680c3)) (q (ReplayFast.packedGroup 6 0x2d1e589854f16652d0e4358b80967f0c548c34b3d862a2762599cacb0d592cbe15683212096424a481cb2f16d211944814b2f88da118447a4b1b85d611e403981d710c92c4e405854d16262a4a58cc31515792c4e5658ac995922c4a58bc46508ba2382589c94d061a25da587cabd061a2c5a580c36d0d2d2b8e25e837093fb0cb44fe4acb86420b948484ac986220c545304ac7844e447a55fc06f01592ade2368aad8ed21c8473f4aa187321a02549cab515070c544e6480b90162742538c9c1062a2aa2532c62b0869298e0ec834494b30bb471f4a3b86c21b2623886c880bb075c02e476f8ede0f0a515c3271c66458a513c2ed0721283605f834293fb0b9c8ae497b8b1618f24b7c7250e6e4532425c40f10952376315827690f7312413a41c98942061415a81c882270764056400f801e044a3c5c00f0f1521e60078f94909b003c4264419801e10621a7c00f069d14ee007853a8dcb003c3724697801e1a5a373c00f0dcd1b7e00786de8237003c08d4391801e0e42438c00f1e8d215e00790129097003c8b842c7801e0b1a002c00f0009209e0078f1c9047003c4b74817801e46723fac00f11b91fb60078eb88fbb003c81247bb801e2c6a3dac00f22210cc600783308f3b003c75a41a5801e06923c9c00f0f391e3e0078f988f0b003c67f4763801e465a3a9c00f18a91c7600790fe8e37003c8814565801e1d4a299c00f1f0113a60078f2489bb003c74a444b801e3a121edc00f19ed02b600780ac86e3003c70a402d801e00b2150c00f1c0507c62b68e3680c7153c031417b8b4e0682092c76105721d5a07fc3670a6616842d18f770a0d02a685a8f6e814f11ac03140a184aa3124148863c80c742d4820405f88ee3bc202ec2ed0679016e1b8833280b308b407c80fd01ae199a012d1530249008e3998778801f003c5068f02804311940bd40198c9e075c1a0400f801e017402c8b00801f017402c823b1fc60b940078459144e006432784e908f2209c303875f0daa00843fa88570f26208c153897b1cd5008623c8827144e116430387610dfe1e1476487b48033289c22c82e50f76134c38d871d0dfe1d8c30385a30bba1fb43c790bd1045003e02c805d046e008c0f88063001e02847e3856507f9003e05080a703b607c403187850032008407f8dcf001e12fc3dd805f00b20ecc02e805b004a0ff47739019054227f42368792804b0f6c52c402380be01641d9805d046e0b94012801907d6008c1c585d10a1e1374327844a80470fd402f805907660d8402e823703f2008400c80230ba60df4256881714b228ec07c8ef10fba17944138a2b10f202a43298099109621c41dc887a94b3149471b8e9d001d289e2448a26949f18941a241c38386349a51dc0250ada0f0a3bac46b01d61dd2519c5d3095a324a2b2c5650ac6463243fc4a91dd521e643f8f4110f128ae2e385bd00be01742a1484788ba211a513c473090207c2332c7f90cca3b22506c48f08f6122c0f849fd88ce0fd43dd49f988023fb24f7c933215227e24c3c4111c11254649c831513fd209e2ed85dd104d0b5e17682d6920b0a44357437986f236da47fc37d090e398431186251df523e62dd85bd090e3b1a476c48901350b1e1638331042923a64fb846713e11a762ed869c91bf1204256843c8227380c21d410b8226042a462cbb517622eb43f98b86909b1a5c21c48438c8646e220cc2170832413a0b9c6ff02e5114630287610e7a114412c855c87c30f8462f48398bb23642407c311061a2552406ce07173e2dfc22d8b5e90170c5455c47e788ba439220fc181083e038a0dac1b505fe3bb2000c27d0172000442e47df8ba634223eac32706091f0e7ce8ea522191efe0a7889d01de231a3d3c31512590aa6154897f061e24ea3c8cbbf178a15245da477d96c611a45d043a9946628ec2a48a2a87430ea41d046e78ad61b9c7868f808eeb0d9c84381a08edf058c3c842e1880e05d41704765882a03e23accd4b0b8e02d23aac489013d1d162448ef88e5b06dc0c3472980e611f4432434f881e02bc23b86810d2e0d3c21a471f88ce3d8238cc9cb08ce2692384c20b22362bfc13b46f5826e34d2373c6e70a211bc67778f87134a03a454446eb8052007c08046e79d72083c28c46dfa32e1b7a372c203041200b236fc5fd1d123ba229cc53907ea163a364c40f1dfd1afe35f8dd101d603a454346bf91d2227c07788c88d7b2c142a68b028233046448e46b7973e11a45af46b5810e03e2359c233193209c2031c0631eb11ac61d5839f1fcd1abe2df85b70b8a172c70046ad94ca0c3418a897c8d4f1ae425246a38d461a9652d8311128d1a8e18a830d12e11a86587830d15491a762ee85d715c51a6e57085e915ed1a5e07a80f700590e4e2ef8392842f17e410b40d985620362037c2ed00dd05360de814c81270a24049448583ae1212349c5630f85191e05586468ab712242ad45318ada14c2123c64d048d05de2fc81768d2314e4371468f896245ba343c2e51a8d1a166ea86b6886300c4218468188ee34ea33fc2e70f7d19f62398ee4829318040a446718ace09da32dc40f1999195630a80810c350cd619a91b28c8f0cbc8a0463981721982099c133162505262eb81488c6b0abc85546139b1e08ea2f5c0bf18bd166e05f808a8a77012c73a453781f203f40268ef685f3) (ReplayFast.packedGroup 6 0x27ae4ee89eb062e0fd44fb831113da087c4518ab71c4127ae012884a93bb0c541fa876f1b5e2774189830d124e27ac10f888493d71934469ce2108da1da439088d32251277618a80250f1d23562448ef691a70c941918b78915f0c5484b486b85da3df2425c31713d51dbe36d81bd0edd206e18988848f1f0c4c492476f865e2de2384c5db0bba2b72381c5670e111af65ef82728d630cc48d1441f883e27ea32ac0bf04e9087e10f886c8c3b15b43ef45cd90d62bd229fc64f0be60c9c24e84b70c7a07260db81c88a5f174c42540af88ee103c258805b0d2e02ba289c4ad08221dbc252451185763a02223c447061e0c441868922888f0f1c4f68315124d0f1e18b831312810e263228eaf05ae0cc21c0c0c710f10b6e076846b0c0e30f43b085050dfe3f3210fc64d02b30b5c3c2406f82b205741a040258d0e0092029c23d059608da012c2db173e0094037837d08a6014c1c083c7043d02661be8098843f0b6c012837d173e01bc229821e80df00945cf82db07121534037837d08a60e0420f4389973e009416d837d08a62e2a04cc4810fc629942098415188501be01282db00a717f4207837d08e619f47278a651c921f8c31585c9166e0e245fc91ae804b00940378b9f05b6111c2a6805307022a02029c4470a9a009403782db01322a44562805313f5111e0128b9f150a0b6c5cf806f004a2b3c54a821f00a7014c229409980de2e7c1c082da804b111c04c854d00de0b6c01285110a9a0c544ce4511825a238c0a486070ec21bfc1898fcd09360d8450f84538ad63e22012c025088f0264037830d062615345cf82db0702114c20f820b17ed0e0687785fb044e020432a8fc118ca14fa04ccb9f05b602641c0844708d60c4c18683150c3a2762223cb9f070202640378b6116b640ac59d846520050e0604c8025825a01bc5cf82db0ba217ec27a90ef0caa46c401280810a5d02665cf82db171615ac1058519061a0e045fb851111a901be5cf82db1bee162403780990a2617342a688c30d6211ac23c83eb096a111c5628a6f153e15d41dc83c51bf11ac616d8df70a2617342a68a808b9b0b6c5cf8513013237dc2238ac1159e0fac25a8c51216d144e04c82db00de37dc2e6854d06260c3418a8453096a26dc4ee85d715da2854105851288a722bc10584528b9b01bc5cf8315113a173423589a08b9b2e7c16d806f01320c546fb83130b9a22742ec830d0c0e1d843af873d1c1a18745b08b5b0d7a0ab478b461d8bb2181c3af8e0d0ec21cf437f80ed1f9a30f41b081f90a3214542b585c9147a28dc78b8a0a8b9b17445aa8a310c2e129c06cc56b1d39026616d8b9f1bee026410580d9043e0f1e2a689fa81b30b6c04c820b173e37dc5c5854d083d026616d8df701320f1c2a680d913f615ac28c81a502421ac206cc2db1bee0f1c2a6806f025617f4186841f0ad614640d2836108a6144c7e687030ed239dc06c8b1c8a2715ac28c83810a222c0a229c56b0a320e0428888d2883f0c4c86143c7973e01bc5a28b9f05b60b0c04c85c900de0f1c2b58519034a0d840908453150a107c5518c511b0d107e07e841f0d59114e16d83c70ad606940908b9f013217240378df70bfa0c3418a845316aa176406c88d5160a2bb4586445381fa107c4be43c7973e0dbe5c5821f93fe0c5c4a9409985b60b0c6fb85d11ab214541c0836f0f1e02642a6821f062602145378a9f21ea2b1210fc81b146a288c87a8a2e81330b6c2e885130c3a17f428a838106de1d8c2e691930a66087c161878f078e2e7c6ac806f1bee1624625845316aa02645c58c50968b36f45a2846d11cd3146539808507722a8a5c5c31312a12d565608b55177a2e2c82c891498970b6c28a85d10a2618748c98533043e17f41c0836f0ec63b12621c20d040a00b261ec6070ec21bfc3679047057914fe27a85fb0ba230f429f44d7a24a0e7c26b4a658a2a14642e38a648a2315ac7868d570a2216ec06c4c3f814a0ff261ec5fb236202040128d9a981b399c1fe4c0981a60c1a5fcc6c109522fd25fbc07305d608f25cfc2e5173e3a82288c5330fda14425fac1bd09952fae83889988713034407c804b07112f7e846827497b717f42078b8897a7193418c90e31c212cde1ba85110b8e13e442643898a32144c1c487ec966b13e434b43f387e602b258bce5b232123c658b8db91669238e4788b3708ca238a478c46b08ba23c2580c4891de22c0477b4977862a25da470c8fd08ce23825dfc5371de12c4e190916a85b70b6c5df8b1306520cb42c84b13a2d62c4a5dfcb13173e2efa0a5c2c902952efe1728bbe979f076c1a14bbf977e2c4a5e2c437075610ea5dfc64d022a167a353c41109521a9c06984a4977719346d380ac974f028c2654ba1814613325cfc32b06522de23adc9870eb52e262e985cd0c3e10da5c0c5d30c2e10442e64b7f891214fc2a085c709fa13ec1cf884c96f30fe40564b698dfe3d4a5a0d1751681113e2e3844f0a792d8e65a843685b72c4c11382db05ca0e4411a8edd0086084427e8ac685b70b6c5894b3f967e22ec2328a78967f117423588bc870b0e1422e846511d50b6e1728391039e3b7402182e5044e17ec0398211004e0abc16d4865837a02b2124cb3f13b101be172811d08fa01cc124806f10ca07440564b4786da00b2589cb13168e461c2a5854f1679))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2142c3831712ae250c87a89488b1b0df420884a90fc6393c7a8451180da087c0bb80810a9a14441fb858d010a19a428489fa8cd3009434e8755128a255c4a3845d0cd11d5618b831113e627c44f6878508ba193c30387610dfe0d0c76481d71149163632783f7043e0c3418a8313125624d449385090f0a24b41e7888503ae0d0a288c0810a9a05dc036821f187e163420f8f630a8202142c3831712ae252c28889468b0f27cc4fb85111405150618a8313125a24dc6d7851112790926233845d151905de036808101e7153c4f74081843e0dbc036c17701e601b425c821f01e6161c2a7854d00da2a4c23c864f07ee17e41cc885308ae13941a1878501021f6c2a0406d81e6092424083eb004a01b452c8a910eaa161c2a7884711df23bc5478465118123be4778315135523be2328315112d211e4238315010a2a3c5258a6d1182395454e4847931225844e789ab112e39544da458781e6087c2c34843952a119446347558822370477886b581a614da2c3c64f07ee1ab43c28586849303cc1f5864f07ee0924198858789ca0d0a20cc3f706620f0625e884306e1092652c80250d3a09242a788f10f62181c3b086ff07360c545478ec914fd0e6e4cd8ec91355092610f824914e62a5455c8a8507822b3a124c21f18ae40f2079c0f302ef114c57f8e2a81e7087c01282490ba610642078cf3187e05dc30a85f506f638040798bdf0c260bb4581862b1eda030435e4177843e092420c8cf3187e0e6c012858d02ee2f7c30982ed0b0e15342a78a1e8b0f087c405854b173611b448a4419873610642a785870d6a11b45b246b58d6a11841c488fc8d6b0e2447745878832153c2a6839b08b2092410f8f510d6a161c23087551721161e3aa8b6c88330e6c124821f12062ddc1c487551ea10e6e012839b0a9e312c12489c119e60e6c2a7854d043e30fc20785d3083218542fa837b1c022a0c079c64519e6103c23980f2883333cc10f8c3f004a16345418177881e11cc0bb439b843e09244e08cf3187e103c239802508322ae48c385f907320e6c895844b03762e7c265860f0d59106610f8249138233cc61f840f08e6174c20c86150c8a17d41bd8e01207a152c59e80f387320e6c1fe8c0d01823db40794419843e33cc61f840f08e600942c6903d0a962cf40bbc399073605dc51084a911a50dee3228c3f05b70c9c5824249843e180420c82db171609242a6854f11c22b7c5094249843e2e2c4058b450a962b7c12442db883200944e082db0a9a153c4238aa9156a29fc4a68adf0f62136c46042db938210641f7821f1016152c16d8331098a34345b487530b0e461a16dc21f004a202c57a82db155e461c54289530bf20dec62c4adf8bf20dea16dc54b043e2cf42fc831506f6268416d889c9383009456f854f13812da63228b3d23722c1256fc21f004a2b7c5b4821f004a2b7c18a8ecf138d106610f8601187e10642a6854f18ca11645c588e1142605dc1c4858c82ef0e640bb90771fce045c372886a98cb10642a78025108e312e5549131149527064238aa9148e3b3a423cc4b0bba0c5476789c08a2315d48784419843e30fc012851117162d141768073047a08ec1048203201e10641c481170b1a05dc3724511843e211c2884c598f7e231c26dc1c109b5211e32283fd018e0d0c19386ac8a23211c012821f187e163457a851116d33b3c5574511804a087c57a880b0a96181c59e83150ec20e6483b89a1131e1c9c27583670a22142a423c21f1016211c0128adf1016181c18a87611342271c4c78b69135d211e5398a95150a0d9c4234c57862a26844c789af0782279a5bbcb770a962e542308b7086f70e640e6912b06d60dec0168117083131565a6845d16e1312e525831512c1310e557846715092b6e2ed85dd15b52b7e2ed85dd15bd2fe61be845297bf01c41fe4b7796ee11845cd4bbb82de03440b64b9f89522c0446946b586ee12c42b68667013e3be420984150d6a43f2429c5bd0b8e442a3aac4890eaa199c07a84130dca214a5bfc5bd22560a82429c5bd0d2e08847db885316fd01b6039806d075a1f8c3b288de9717381c2a78adc96b311cc7714b5586fa446a5a0c27d10b92cde150849901f200b41b6800e8933122421b848909321a5a58ecc1510fd2776554846714fd1e362ee85d915d1087e1fc821f13ba2c74198878c93bb277410f49eb93d6289e0bf84a493bb0fd42b391bd144e0fb44ee8bbb166e2d045a8c01d040646ea5a0cc490f0a1e3259bc56717be21d20bec02900361ed438d824b02fa02b258ec6410ace2c363ce859e93bb27748de40e3856a106c08f817d01c527ae2e58d44843f087c32089eb0ac60fe40d38331160b112c1a14b038ba618542fa8473081e459c5b1814a842b13143ce821495bb426c5a04ad58bba428a384c5d90e11233e467846b15a92ade095854b11c12a4683a87710765087e1fa821e94632d44235891094472d642358918943f2e4423689089133230c18a8898941f2d642338b9c941706048a849dda346164405589dc91c33e6c470421f843e27ac1fc89290b22468c0558ea105da27724f5c21f13de152c20f49dd8c9a2f3a4cccdb3141d234e2fc839908e6103c18e91668edf11ac4cc430f861e25021e3c317062227b210fc9dd004a19341fa876f13d624fc4918daf061e0f1c10f88d3110d) (ReplayFast.packedGroup 6 0x252226ec315061a25620fac3150f1d069e0b186a6812302442b58277077a004407941918c8a0c9c1a181b109b9060e2b585d1051617ac0e981d90672025c71881908123024488d85631b2a1a4c0d383ad1dbd02461b7818303ea02442e3858d053d171e0488183062a0c4c4929131126102460fa81830fb6024210fc43b12950246036809110a2171c301409183ea060c048806d0ba21804322821f064e12741338eaf01fa12446e68d8b1b5a09a44524267864e17d468684bf0391060e133836e812302440c1804684cf07d4133886b0a2b1f34235829f915e42ba133c06d04ce0a7c86083150626419449e429f84ce07d403685d121820c54189830d124a249c153853f096e12e449a88ab1fd5099e32781f500da1744042881b10a2180c28a8957124645fc3c0826304ce0a7c6c0481b896e206a4fdc85f128527de04285710ae618f42f989fa9037430410f853f064e12e424e84bd148e0614301801b00521d843da86ff0e7a08fc8868a59142a2a7c4a78e710f9907d65aa81f508b2233a3e6c7a1062a206a3d0c8a3062e221a0fac36f03ea01b430485c78ece198c28a9095222e42e228ac75f1c1a42fc18a8b6483eb07d4322841109520df428a87cd10fe17242dd84f9202a399412887d483eb01b40fa86088a331e8421dc317062a27da0fac7690e4229941be85190a2a18ac2e385c9087607d42698a07940e087a5b3c70f220d2d9687b808496c31a6c4c64a6586fa1204532485f862e217a4c9c31513252d7618a8a0296a706dc056490788ce241a59ec273044a029412a491f923e11ac59e491f9446246c41c891e967b288c5ae883916c12cae235891a964b11ac0544a1d8eea11ac2d080a8934f118c73f48a78c061d8437f80a913262c947bd88da86a70d4c1ad459b914e35222c0c6410b02269a0b4c03f0b3605a250dcb2b170e0ee45d6496f92de3d921adc1eb06b5269e2f991210c7a06f426449978c2a07cc05049958c8a0cbc8dc476f9f6211b43b748ab934e265420389969123224423688aa935341ec5a749a7880610044d348ab88ca26a2453c8ab08da118445348ab9156119450d48ad915a119450e4b3b93da0d0a59cc06d139e02a44c6490196ce11944804049809209da581c4bb06e1233e1be8a648afb106c46743838a163cf42768bb8811f08a41418382808f011c2be808f012208dc052801d04512bae5a78469172d06ce0d983068a5b13b42964ae995d615345744af586c240220fac8e903ea436c0068aef8156432a187c30f16712b7e8cc8ce2922f245c8158b5286bf16f42dd835e923b15243c1491796c240445ae47919ba62d7a24ac91d122e125448743c7878e1e42549c54912390f1e1e3854d0a9e2ea2483c46b120d24868c7833c8efb1df449046b78d6e247250ac99d062e2852510c62314412a0e700827094f3028c19b45879b5a161c6b04a63868a046c19f4a4d8c36325c748908c80af37cc02b91a0836706cc16c4a21822a0d1411682fd04e10f8e25883e2943f37146b081351b7d284e7128c4c80cb02e41518c0500c906e60dc834093e301b46f749ed814a02ac0ed49d99f0a3d924e0c23b05060cfa4d7c2f7067d00e66aa80391a6524163278a6286af15d41ab47df8ad21f7a47bc8f716d607044d84903818e0ff240bc411112a0d4425247ed9e36215c40b4383852e18f205ac383016a03d407b87ec8a47092c1b8417b82f6148a47ec4a91c9d103620682879d4e461474f8287224d09261248a7908c229f247ac8f50d2d141e277850721da195a47ac2b3049a23a618590c900192256208919e91232254230889091cf22ec23388be91c70d841ff87e2848309048b448cf9cb641aa3f3c7e7139d1efe3df814f11cd23362f98a4c911736b46b0813b1b8921a644b831511811a6e18a8084889f17e422740ff88ce03fa347c5db0d350bf617e890485d3104c34740c985d203223eec6190fb901460288f2081bb15ec06e433581560cd2385c8e30e15214e5f5846708c22652423c88b08ca25c23f3c06d131a02a44cf47558ada32f235ac01f010e013487e46a787861a9a33dc88110261d9a2f2c5f90732103c2398d148b0f04c46df4513873217e4207831d1dc51446105823c8a130c9c4bd4221934226bc7af889c83ef08840fb41799ec213540bc8f4289f712b44694397a2ee45ea1b5c4fb072e0dac20e867a878f2ecc2a58bbc824f049c43484150bc906e667181b923890206040854d1a810dee77886b50a2507de12681f6830708340c1430f8fce2cec23588f4843f0f1c187892282ef233c233846d119903ce01f8f3a810327642a589d080db03cc036808081e714242f980f30ba618540bb837d1db213d4892862b041a08140079191166d03ce03680f30103144404040f386f601b410f904d01e60dba1bdc509010215341bd85870eaa10644a747558b0e0094284837b0972291c1fb806d0ea9161e284837b010215340368315083243521bdc06d0b0e0dec3edc8e9062e2514233894a8cd329242338a4486f7161c012837b127e44c44a5437b8b0e1424036821f062e0c441bd89ec8b1b119c18a90ba8b0f0c54036821f0a120c34189837b124d15060128aeb0a962bba284c1770a12087c826806d06de14462a6841e8a1301b410f81770a221634040854d0b0e107c28485408b0f02640bb45418a82)) (q (ReplayFast.packedGroup 6 0x263a050ca8508d6231a02ec3f5012201743c686030ece198c40580a1062a27346c689ce8143180c3b3866302022ad202ec3f500ba12b430487610ebe1c9c05b822109721c2400480a11c3a0ae40b640a1862a2b4c4eb89ad096e13b485284071371002625c8709001212f452c864f010a3cfc1b087e311be16f42e58415130e091407c874704e2007405042218c121d7c3b08727095a2bc411083150902090c8ac82f78572141a121c9e31e6a275a110caf10c121d9c33187610e7a021479f836101e612043f188df1dee172c07dc8e9047e0a148868ac481e7213411a40b79c1a1cf439386ad044203cc07d80b684431734256831512ce277c153816d8902141a07dcac1010a3f4c78b83610b961f8a079c4b9096e2d9a05bcacf062a279a02eca590122017430487610dfe02dc3d880f3062a12e41cd40f38f62230453f8f5f09722a3a05bc3f514b2017430487610dfe1d9c33187270ebe03ec05b80f30bb205b20ccc88f0a2222320b6c31501e613b478482b90cae12dc25c88aa816f02dc080cd8d010903ee2e684b90201017652c809115e2017444c886907ea296430187610dfe024441080fb1e6a23ac28888da80bb296457886030ec21bfc048805d08f205b43d8839b062a29fc7af8a8e82db0fd452c805d08f22bc430187610dfe03cc0809051114e42744d241018f7e233c11083150f1d017652c80fd012201743d88dac80bb0fd452c8af10c061d8437f80fd00ba03cc79a86f11b5903ce05b8315133a14444c540b79502139c178405d81fa1efc6d6404784ee03cc13940098012011c01ccd5f088d0026023805d18c6040422c800903ae01cc0b68adf08aa10fc36484b521ce00e46e58dc31bd637b401a80b704d90026080800900b9040602e8047090237ba02ec047112a075c0cc845900e618345dd8101003a0bdc02e404787ea0244023824309d715bc5194243808e0bb40cc84b9142106661fa809110bd011e02383f50b11011e023809107ea066425b864f09d60ce431e85bd0b7e37d4121881689d7193c1fb83310685066625c82ed1422217a023c2ed008e23fc24081990013011c048800909d6133c05581bd022513ae25691670d9212ec32d80f9075a035411b837119320a544fa40098902174c57886010c2e12d477b8ef10bfe0d841d68537046e464464c84eb0012218445641999b1637f46f18dcd05022fbc27281991b8928465088313167d23fe176889587ea024428a885f86de0a7c4f7806305e2217c80b83131285205e3a384468227193c08983428a730a5c29c472985d61ca2347c4a9102d13f6254889483ef13f40fb428985820a22209c43f0d1d016e209805a91f323e447f475b8b961d6a059c4a9016507de15981f685f30ad46044059808a0162144c28905f103762ef80dc941316341898315125d24f649e89f98626437a4fac305088d24f65ae893c887710ec6d740cf8c0a1d9c06786ac920327d43d2832d0c8a12f44808f1121f61e2a4faca6d129a27f446084a3155212e425b8a8f010a396454e49b389de37a24bbc5710b2d256622e89f8926b39343044927862a0c344c0417b8e4e05ea492c0910f6222043b086ff0bae0c5444b899b07362bb425a89b4923f0c5475f4901861a25da479c90108c211b4479440d814a103248bc89b08ca26b2444c9df11122682467cb211d922c8a408c5a7092d103653c834286c71c9c0428f911eca00f41b08363109a0bd488b8aaf12a6233c40880850e7a1c3c6288aa3081a125a467c4a911aa1b0446389a7152922be44087670ace229632690e30f05221e3c08b1f01fe38a2426d1170d5901563c088810ec21bfc2eb8b1f0152015423586a51636206e4438311116d1e3e5428b25118d1e064a1831114ad1a4e4e89117139d14461b39195015113e60c08bbe89cf29bc1b38a8089af2c644ea44778946248a0bdc36702f50f461b3850c875f0a641a14239859e08f211acd8d1589086e0c088168307103c23b884c8257086c4d9410f92e20c5452d40918122043c19084470ad6206c139410f8256043c1be809105ca114c1e884468257043c24488ce821f043c0488601046a04ac5fb8df7021504ae11a810f012218040958bf7021613140c183f903b6323a0c1c5f70c8a2cec4bd412b846a043c048806d030604ac1728693168a16246f889170aee15cc59542358306024403682e5075e08f408a8ebb0469060e04882e700e6144411c90a7088d043e0878459119e02440c1832d0d26139c2fd84d689cf043c0488183065a1a4c18c806d0f1e139c2b58273047e16c448f44e78122060c3c7832100da3a8c1728c6301fa35443c041838122193c32f410f94ca02442e8810f091a13e42b5818304e6139c194905289cf193c1a1861b03a6139c0ec900c89f3024445784f88f0322946d444f9821e02441d7c2e5047a04541d7410f8c9e0244087856b030609cc292844305ca1e0463e809709f23b2a087c091021e22be1908446821f0244087806d012208d6172823518c6394c45741838c9e15ac13b8321067e060c1a143d18c320ab419083d1036616ec3f441b3855a0c847888e53036522be07e8de11b9a362c6d682611149069e0d3887e90370ca419090528fb70c84765478f85ce38fa087c1d7021d044e0e981128f0309dc2f583448d4f08fc41c45c7a1ee28222c6c9f5062e) (ReplayFast.packedGroup 6 0x2cc8c5808481671ab45608085204e0e4c06e87310e6a314439e91c30ef602cc5108f16819f231c46185771ca102a60048aaf014f45b404240a180ba002405080a701520e44176903b08da02de18a88a08153002402e80a1014e10ec18a831310d611b444240a7956611b443588ca81430174028800900c621d4123823f07220bb444087610e7a029c18a8daf08da224c44d84ef0ac20ee4446406380ba002421d886b08da1f3202ec06d0012018c05080091566255c188805d14d202a43118115068a0c840df88511c9502a60508957062e280c0048ab300ba4212050c00901420c544018dae81433e2c3af8e0d014202a45b28a72815302847c587690e421d9c331876100a20024054825706c502a67c587690e42134c21d40a190d60284053c8af0109028600487cd0876430423b8f8b0ec21c9c7b2826904c6318c6c2405d85da182455688ca80a321ac0048091014e009402e805111c2018e18a89351b5d0146004805d062a18043b78051014e009405080630c0200243b780250c121d7c70687670cc602442eb80cf130643dc59c4051814e0174012805080bb029c172802501fa02440548091014e009405b805d05ca0b4407985d7110208843b38321022a204c04240b78012029c172802501222c4c44380fd01531ec46d440a780da029c30080090152024418a876f0c121d9c33180b70d26135a05bc601001202a405383150ede18243af8e0d0ece198c05080b700c7264c03189a4816f002405b80cf8c021dbc88b8063133d029e00480a90122214406780a715522774460894d0f62136c53f40a78a9e2d143df8a85014e29ca067c8510012024430287690e42049c04880a900ba0dec04240a980da033c028c009062a18043b780910c121d8437f873d00a21ec44f7899b085621d484185a7047e01542ae40518c02002418a876f0c121d8437f80fd033201444c9817b13490146048831506260524338803f0ace18243b385d700a222944cf40518c121d8437f82f101520da41b280ed217a1ebc61e840503f634fc6d280b900a10526122829e819f01b44288009012218143b48721019e049e55489dd118239fc4a640cf8c0a1d9c0b68567114a021202ac5712379002652c8009004a024402a890100aa002417280250c9e024419f8319064216c4587405580121a1c02a812700120b94012864f067e0c641908243039e033c2d88926819f02140a49113019e1d9c81386ad0cc608d2121c481095a1b2425d865b1db60db407c80d10dbe0dc202ac0090d0e049c00482e50c9e0cfc18c832100aa073c49386ad061a0c541218e8f12f10b460b6829f062a0c4c28a8245a02e0bc20b6c0f30a2a05b202ac02500aa03ca093c009024e06e61728807088d05b64408761053e42d44fd412785ca193c2b38875067e24145a887da801301b400440fb83ae0bb43278073091a06e2053c3671d01002652c80a700120fd404884fb01f6202c56d86050ebe383436a8127062a225c4b089ab139e0a9c73590f706320f0426b412795b618143af8e0d129a021418890f714c22af4089c327078103ee1228315061a002405384fb01f6265425b8113064e215426e8973108e25c4277918881f7029c0048245062a13ec256869d0c0a1d843af8727024e116407d8916824f002405384fb07ea09140b6869d062a049c4f1896b09de3cfc4718ec0824f18143af8e0d062a049c87b889a824f18143b087270ebe0c542568481024e37346df82b90a0e259408389ac82db0c5425685cd12ce181415387610ebe277c393816c848b0fd400480a705a2106427d8a47010a18143af8e0d0ece198c1e7824508ca43dc465424589f6291c042860505ee091446543cfa22e2a62122c4fb148e021430282f714aa091454c439b93e60c5c4a342d189f6210c54a88c714a209160838481024e36fa05bd0f716c1029e52c8009012202dc0538245062a266c44b8925079e275425c89aa848b1ec453f88c11496253423585dd20420b4454e84b5151d029e1cd830d062a09144ca8113064e247c62e80a712d9091618a82450bae419a122c3150c0a1d843b387270cc6139c24d82450a22267a24dc6050ece198c3b086ff01fa06643f38dad08f2126c288d1171349126e24d80a71309139e15d8f6517190e6e04284ef06f626540898327103608842ee893f148a1dd4521422184422c7c054878086f72144079860505ef15d47fa40f391962a240538a76816f0fd4048805d207a028618a89a1113a029c4c7405d95722a144a98a73143a231a004c05d08b2296404880a1016e0dec08086050ec21cf4004831501e6273c4e689891f0626d2079c315020218143b087270ebe12b422c80f301f70bdc7b240f393ae245c51d88208013028405b81010c0a1d8439e809114b2017422c837b010a002455a8a6d1f062a72004c0b7010a296402e845901420dec1fa81010c0a1d9c33187610e7a1c9c3af84ad00123cfc28380f306c20a9407d843c82032bc425c8708816f028402e8a59016e0c541cd81010bb217744b1439b812223c449284b913a90406302876102020916235817b1119040630287670cc6267c6c6899c816f024456a8085016e18143b386631e7e0404273424398ba11ac48f4221903611ac58f40b7a13e29fa050c05d14b20fd404885cd0c0a1d843af8727101602dc05083151112))) (q (q (ReplayFast.packedGroup 6 0xfb430281930ece2a143c185730ae244f454041938ada0c9c32286050ec21d9c37f870f07da064c0e281d50ae218f468685bf0b5e1d1c71b91c902e212ac0cb8f431e0e2a2a0eac60503a31e0c3b341c5955e1e0c2b885730c7a17cc55541938326252a0c7c56d064e191433486090ece0fb452887830ae215cc466863c81e705b40c580f101e60a7c27781f50bba0a9c18a831312b224c449684671d8212fc201892e81e7063c42585dd016e05b419386450c0a1d9c33180f306de27dc2cb418f816e05b4193864501e213bc067893f1246177470f86050ec2097c39e855d07da27dc4a9416d831602dc17a80f1004224f40b69033019e15b412b84ef00420f2c0bd85dd062a1f443e987191c3e181479f8ec103fe07ec3b0876706ca100c202873d002e0a1c8aa878282db033c01080f1031624f42b680b709de2acc544895710a2387c30281f90ec21d9c37f870f07da2b3c3c18573158a043c0b68aa6821f15b41b583ef0f0a208c0438276816f03c4010818b031e02dc18a82a70bba13bc714830d18ba249c23389591d82043c20184bf12e5063e0c58021016e17740e28e29163e0c443028a690ec21bfc38791c9031e065c7a18f0714ba12fc35241c581e202dc2ee84ef004225044ab8945038a0aac30287610eae100c25f8948838b291c4a0893f128a251c155895881e3008406790c10ada03c42e984b11c6e40bc0424199954e07142308198838b170c0ccccf3153103c686080851ffa0084078902f062a27144cf89650bba064e193864503a903c6067856d004212bc14580f10b6e177430283150ec2278c38784b709721d1c4dc88ab0b3105ee18a896a82f3255c1888a6882db1c7c0a2c1931e8503c65698af2819b11642694021819e22043b3816d00421d843938f6503f20fb4066856d1026062c18a8aaf10d6128c46340cd8bae008479f8361110205b43b380cf0ada204c27787690e421d7c066861907da254c4b382a70cae0ffc07883330ba612c422c8e9d09a6271a078c881004205b43b380cf0ada204c1f687690e42062c4e389a108ce134a066c16d11021d9c067856d0042204c07986ac8043021418a808511021da4390875f0e0a1d8438786ff019e25943e387c9054e05ec4ef8ffd05ea062c4e28021137203344cf84b119e626b4030910f0b960acc24c889a819b175c23384031e861c7c68b8179200a195c06680f106961a6427880168043033c4b289c5054e1f2444087690d2a1d7c38286d50bae066467983770e8a26b448b887f1136041c07280211cae05141628e79038a102c2048650833322044e2816d0ec21bfc4cf8467019e066443581f90412194c4eb836b10460fbc3c24199933e12ac2b6889b171a42f473c83ff03f209cc13b87550f0a093412580870fea02b41df8a2683170fac067417b819e05ec4e28ffd21b2267c233880282f70fc4067416d81e605b486088810ece198c88b895082db0c5c0b641278bae049a0b6c0f311021d9c331816d126e445c49c416d91021d8439385d7062602144a984ef1eca049e2ba845081e70fb406740b789ba02da06ec95315462a1455784670e3e3d0c0c584d4819f01b406e80cf01e6177400481f91c3e0c54277898c81e70c544ad40dd80da0372067c06d019e0c5406ec00903f203cc06e808509de387470f85dd14920e2423688b481bb214406e40f3801207e406e8a4709722142067c06d019e03cc00481f9024e177432986051c3e1d9c277866313c6275c7fe86450be60c9c36d863d12ee277a093c00903f225ac322865312c613742f983270db618f44b289670ae240e47b240f380da24fc2ee800903f203767a28084819f175c00481f900da220470f876109de1c9c367808512ca143482d817b06c203944cf8b5911be26b41e489c481532cf413b405186ce10b201cca7d11aa2a6a004c00901220144322803914e22b241938eaf00da21a42368934807321ac02886870072002405480f302d902a603680510d0e00e404880a9132a17cc3228009019e0c9c0c8863d068609c42b881bf0c1208fc3b087690e7a1c848a684d51a3a0212067ce29019e44c426e40cf9c9a381405bca41062224fa054c5f30c8a111c19386db0c7a0dbc2a7856f093a217c2e98d11039100e602880b700721914054403985da00e205bc0510012180405b816d024e033c06e416d9c5211b40a4c91f1035049e3e6846d0a3102de036812700a2191400480b702920c9c1a189ed0c1206443b482710e4208fc785816d062a270c4e387c3138905b65558aaf0f8602120a4c9351c5102de05b812780da014422383270c8a002430487690e4244a428c40f3932a191416d40dd88b219141938343036227b44bd858b0b7e17d489f874709f2042a067c0510d0e02de2b3804681530bb403989af003a02a2059c02515d10146048805109ae02cc048800900a229c4236886b10d102ce02880910012200c5384063953a017618a89b480a301b402e800900a221ac03140a985da08cc3598c99011609cc31182d681430744265406380c611b405b88ca80c708644e5405190d6028402e806308da014418a889d207e226a031c05100120c540fe405180c6002402e8051015221ac22c9105081e17e40e78399063a144c4698ef10c562e9c1f082768153017402880a100c602a423685d7019e0bb403982330426) (ReplayFast.packedGroup 6 0x1a1c46543f1919241f43b0873d010a13bc03685d91c3e07e41f8857b0aba08fc43a9051118d0fc646488a3001a009444087610e4e1cf40428f6503f20b940c881cf116e090446143e78122082c3e643e386fa12b472384810096035a1f0c8b9079f14c43d043c993c226f41dc8990863f13dc28b428d864a0d0a128c0271415091e2e8831e8387079c0e141c78f0a0c120e1cf4f04a106a60578162829f1b940a2c2771106021c126802c821307640e98995015903fe1cc85f90bca11cc3d140dd88c6453a067c6ad01ba2abc07f8aa3019e2a14621806d0c121d8437f871f0e1e05144a940dd80da03fc06e85d10c32193c1238c5102122b3c2eb80cf150a2a8c20186890c0904260678a8501fe2a8c20184b9092e2a54388845d208503662e880d881ff03fc1e480dc81ff033c07f83eb188503fe03684ab01ba15a42e886ad05163e7c5578645218e2b3a073c24b06460c2206ecab901ba2a540678a8508ba1fe43b086ff01fe2abc783800d057e1da4390875f0e0a176c200881512a61efc0a780e705ce071c56790f10cba13540848445051a0fa40d481c2838f2ae46a3800c81ff037454a80cf150a117455c87f90ec21bfc83c83ce81bb2ae40e38ac120fa1d840678a851572037455780ff038e2b04276872703420f3e1f58a72838f03fc06e8aaf157211e40678a85038e231c2358def05ca00320e3cf7309720d8456785d705f103fe16b8ab881bb033c542846709a22ae4006802501fe182453987610ed21bfc387872106de1ab4788824b01ba13043a940cf838e00240fc83cf1572033c3298b3315810f3e0e383c98012082c1b742f9810a01b479f42a18d0e00320e3c4b10ba60dbc0f88acf00da22043af8e0d010a071c3ff8ac0838f1ab430c808512a61d8418b89ff0962174c39e872700da071c55c800d1f220c8478882ad06c208fc1268e9f076a38bc043800f05420be43f641c792a60c5c0e389fe8247048c06d857c8783011483043bb93a6020444089d485eb108c17a43939f1a29f21aec1af1a9d09262ec835c817702ec263416d849205b21c7c38f121a243a1c7c54b15250e26036836481af03f407c80d7086903c63158625142603f40d780f11d4230321c0cb450d6d0dee6178c2d0c590da6105809086cb0d94561418582fa02b40c291b4842707041094365862a276a1b1c7b1001a1afa1aec5e70bbe2bda1a5c31513790d0618a89d28667311c71c431d9182232c1a488c685ff2abc2a48aa885ef117c22d88be85eb063c55d401d802e33cc8824015803a11ba003c3e90a521b0c7d78015000e319c1c741c5838a2802178c06d1c25084e234821285d30c9c322859f068612742c2838085b70bbc1c842679fb60242107c06d1ee1081e1078207005905de133817715ae11a4573402180421df216cc56306ba0f0a024c04f00910b5e012800c85a304dc09c8d54858b386438986f922890ade2b9891c85570c544e44287873217e418e426980da1812133c17711a1098e17f82b6827b00cc33041339aa61e7c1318133027a350a131c79f0dea34da12fcaef030a436a123c5691c35090e1618090821b090c12382e5021a090a129c3ed0011091e194832b06e1090e1728d4704860cac26642458012062a121c2e5124108d650d88c48467195435e422183d60472109c21309a9086634083950d2d084e7378f60842308fc88641fd895a0d3a0fdc5630bde23b41ba8b3483e71d9c3318d8c83ab15ec04240b5816a02420a3c2d9028e0d020e2ca1701de24ea0d9c73d050906667838e6f134d065e2e582b116c603e421b412f8eba04ba0c9c93b01d222c20c8d0a10bfa06ca064c3210191058e0b182e8831f2b342a48ac28317203c533831512fd05ee0398edc82db2ac44278a86823b07cc139408981120f8a087c04b04210406157825281c3047410b841701c2406422740f384e62ebc11940f18cce1d9404f40cd8542126205bc3ab1bdd02765e484308043241c5a4401791ce11ac2368a7c801b01b401080cf002e174c258809d0ada38dc05b800d0bba05ea006c00d019e02742b680170962174c71b802101e202dc27786051c3e1d843af87690e4e1c8418a82b91396033428340b7819e02742b680170962174c71b800d01e213bc0108ab312ae21443028e1f0ec21d9c3b481f906221c3c3908a6921b22b3c3c18573158a043c0cc409d802e174c01080b7088e24f424e8267062602742ed85dd1409027605b80f1001a033c00b84470626008449e85d3093a099c27786051e7e387c3b08361062a0ae43ab809d125a101c49740b7801a005c2e980f10042033c49e8447093a05c41338a470c0a3cfc3b083610e1e02741cd8e6d141102761938645098621fc77b806f07de2f3a006c0cf002e12c42e980210c9e00342b68e370892249c0bc400d813a005c2e980f1019e111c29f84b7093a040425e800d130e2bd479f409d804224f200bc0f1016e062c0b680f3031e005c067856d09de02742ee8e1f03f20c9c3228190813b0c544ae401784ae0bd427780cf0796064c2ee82a70c0a387c79f87610ebe07fc0fd83650e7a1d5c36a8ea70806101446c8017050e1aec37983bb013a0f9c5db855c8327033c2b683270c8a13bc18a895f08ce3fbc0fc81919d5e09dc1a189ed0321063e06780f30ada02dc0b683270c8a062c078818f0bba)) (q (ReplayFast.packedGroup 6 0x1e8a1f8c1210826106c7b583f1087203f42e9837d0bfa0ac420d80290a4a0d6a21cc1210bfa104c3d183a305ca08f2209c3f108e603f2168ca1f04b70b4412d43f1824211f415891230cfe0ca455f43e789ea16021e6cc7d06ba293a1cdcc21184618b20c9c193140107a657084131705079e0f481e720de39121c2c4a116c6418421b42b98f0a0c1a12dcd4d028236d2028c1a10b4e01420a3c3430c1e2fd200dc0270036396c3ee41258df60f3207bc271175e08da04cc00d13dd018604c8a5900c10266300809902da0c5442940998132003407b846114e203dc230801d01320f9c15385db08b201b413181f9061a18141ba87610d9e0af40728ef106fa049207bc0f708b2098c105812b87360c4c3d341259f5a10e42e58415040e097c3ad81e7219103de04c800d151e0c547d9409980c2116404c80f706423bc41738b2f0b7a31f421b409980c20b9c07b8f1106420264850823f1ca643042fd8147083e193441c836e81ef38a423086a28133018407b82e71e22093463e80cc80c310f40308125087a026403088ee824b11643008397220a098c189820b0b3501860308085062a245a030c43d024a185403084450c8618742e984ad19260034036812b0bb6002413790e90d4504ae30a86430c3a13bc04d8e1e824b0ae4277838500da45b409584650bb60fc447d86051c3e101c0924061889e0ae4030825b087a111425685930a02174c1f5856f05162662030c06d070a10f400682b9088a113c03089f308ca45b44594061895a0c4c18a892d08b211942ed88a911660524302819700c1113e22282b90b26140421e83eb09d50ae615c844591220c5488242b989de180421e845900da12b41fa8b430c0a387c3b0875f0e4e141c15c8356887b10f4478810d001910f63008243167e082c1898722870b10f4300810b096e0e14222806d207e0fd4187443d88b23bc421e8ef70d1e034c02680f8888b10f422c88f311ca12dc77b837d089e111448d846516f9113e5b784651215111603688810ec21c9c77b836100da4594004443d88b23be430083eb021502ce2a0854f0165020621582f501d20204218cdbb13a50b7e16f879116ae00342a68b4a88570e3c48a8909080b153c1b243e792be0c5400e40dd8382037213dc08500da3d920f0c27b03c23caa1f0c0250c09035e06b843c84c71d64048421381d6084a06fc0df04c50f3e2a7859685d7193c87d410185d6040216ec2e705b907de10181f686af033c56641c983921cb218dcf9b15d50bfe239851285ef082c298809085b70094440420f8d06167a0e8c01b22c605f439d887a803b041c558801d155e087c3818aa9001a2c4c6644107803a2abc16d821e8073176437b401d810a041c00e8ab1019238a200ec20f1552041c10f860100da00e42b6867b156627f43d2801d0ae20744304420f843e00445558107043e0ef42f8823f10722ac2083c21f020e2aa41078ab100220ef43538aaa841f087c0838aa9034f0ef41058788820f29240068ab1034e2a34083820f1f922aca107c5cf0c9617a410782f714d613bc2ba8f5d1536329c1f0834915550bde10f856d096207c47cf8ab306ea0c6c1ab420f8a02164c17f85ed1555041e5468393080217a4856809505ee041c10787070889083e1c986ff1ef6252a0d3c00d1cd22ac201ccab100721a1c55985d7079e021201cca6b15620094042820f0f4a11fc2b88aab07ce0d841b38393001207e44b789d9047e0ee47888a9b0072069a107c08509de2ac4559809b041d0f3e5578025079e15c42ba87a515650f9e4108ab087c30d842438ef6879f3fd430243c98ba23f420d5d09306420b9408a833f067a09dc32780bf03562fdc0ed437594be0c544ba42df804a2d5a155c48706ea121c24082df05562ac216fc481090e0f3c16f81d508e611641e483e10c2a191430e848703aa11cc18a89b1132237fc1dc89e087c32a5c52984071f790f26322832d1c660d0a16fc48703aa120416f8ab10382255216fc1d5090211cc243848908b20b7c1f081c10c2a23dc322861d07923b421f0c1bf0c1e121c15442df837e183c243848105bd0f3e243812e86eb0d2c5524369a276443a0eac489090e075418ec31d113d0cce18888a0863b0c5404a41d5890212240ea8d5a844f089c00641d588b201b449a409b83f2002204ac09b012a230204dc09b002d02561e78017012a230404dc3f11f92232204ac3e711923f2400bc01711920fc446083cf07cd005e87980171196025445c809b11820fc418e88c88137026c26f809b119639a4199409b8f9a23241b48095919602541f58332812b0254325860b012b0f2c46483f107c2230200bc09511960fd400b8332812b232c00b809511920fc446083f522024414461806d03a9025647c8487080a230200bc62f193e23241f888c10ba2158c1fa842b08b2005c207809b1d1a2d541ba809511fa14ec06a84cb1a8a206a215c64d193e23241f888c11cee1da439083f5117e158c5e99128866710ac19941d583aa383a199c8c7117622f417b88bf066610b62ba8084885722ec45e82f7117e0ccc2b891bd0f990c76280862f11760d9c18e85ed118510161f88f0311910fee23a83fa87e3180400683f1118602142778405118e11fc465820f03f2073a202c00d080a0214211c06d207d1026257844887e3232400683f1080b) (ReplayFast.packedGroup 6 0x1dc74d87110e023c0c22c8e731cba03bc3c340a98ffa0c543dc40a1809621dc4378107061a0dd47818459019220b408380a110c611d430883930f2e03b473940a19e06116403b9149091e1e5a025c08700963c0c050848f0f0d028618a8f03091e0252025d06d01923c0c050804b08f602a43d487b71cbe1eaa054c07700ea0704075819b0d3e1c0478383150ff5012e02581068143192c050826b1a2102863fb83150f65021e3e783151031012e18a87bc808f012c023800d05b61d843938313001207e413d4047808e0c5c00682db0ec21cf43938313004a175c17c827b010a07e4281812712a643640e789410482253a023c047062e095c189821f128e15e44a2404b854227e2023c00d04ae111c16e82e5032100fe1918b3a803715b40c1400b8092103c2e98cf308e6017c00585f90bca234c07f83990c5618948d480db00361d1c4cb8275007e2c1a00dc0490016017c27d8473081e0a1c77885e501fe047c265400b8036459c02f804b06fe03e406980d500920fec050800d06ca002c124836d06fa0d8467985d30d1e062c474877f0e3608fc1d08319008e00341b287251fa60bd418a8dba808f383439b8633229a2f0a00dc3fb00920284006804b06fe0db42548047003600b40f3818a808f18ac0248cf3008d006e2e9804919e611cc02f804b06fa0db41fd80a1001a002c3158625095a12a4219837f003616fc0fc836504920d8421f825721ce0e0c3928e0d0316038c04381db0d7a0d0c10783190742162431983c70151021e1c187250e6e0d941fc80710742021c11f914d17860d245e0408784661ed41858319235204cc24a401b804e006c0438ba70d79002e025837f06da002c20785d30bea02dc3158221005a0124050800d07f617d4025836d06fa174c00d818a816f012c1bf837d00be174c0669166815313b47e98de51bf61c94397852d0a5609f41c686ed0d96031414e40a1809602842fa8473081e174c024805f06fa02a4262812308ae0e8c32284b906fe21a405b80cd026627b419c897a819b03e406a857c816f103c32285f500960dfc1b6837d001633cc2e9833f068a357c19785eb132e2a0c7b681eb06a6459c06a802c81530fe416340a199e602842b383f91dce1a0c35e40a180960df41fd837f06da017c2398cf301520334778823510d201b40048ac914e211b40508027016e08c44458587067218da066c04b08660fec1be80a919e60dfc1b6805f0016174c07c80d501a613f411a886900da00245648a7106161c6c236826f067602da054c04b06fa017c23984ad09760e141b880e71591021e7658b3b04a9012e22984731e062d64043804b00be2cc402480f901a602a41fc82b9016502a65ac805f010e012c07c84531662012417f85d30afa02a2059c18b015f003456440a9815211cc7818453010e07e45ac80e50092017c17f80af057a416c18a85a90b4a25844b480b31c3d02be5ac805f08e6021c02580f901a2114c781804905fe1b24360800b19e6174c04a82f5015e03c452740af84620ff406382d081531b242398f0316b2017c043804b01f2034422981f900920bfc67980a904620ff406380af062a025417a82d0815f1b4c3b586d10e560eec00683650fb22792054c6c916b2017c00a86c10c4a012417f83cd1381021e360862b19e62d643128049081e1b242398ef70016174c13b822d028e09dc0548225045a17d4206405f80be1b04679847316b223541e280f50c4a103c2ad886b10121b94596839506be115a02fc47319e6021c0048f03031611cc679808700be0db4207855b0e361ed44119049049a23d4066816911b9017e02f808780e60db437282ed02d5017e679847300be002431f83270315017e6798049037a017c043836d037a017c057836d0d2e0934139862302b102be207855b0092459c31582730cb20bf41488337049a2dec01640a183ce00b202fc0a100be3da45fa40a186da03d437240878e9e317c2748270801733cc024800b149a21aa005c4730092185430d85b9081e17142e08b89050e468c0054049881e17f40248bf90202021c23980af009e04742e080a1171104760248bf90202021c05784730bfa103c2e981eb06a63dac0908826815f1b045ac861f00961fa41648473081e02bc7b54101823a021e04381010431021e2398bf9009217f420785d322ce10e45ac8bdb0c56187c1bf84130a5e021a08ecbf9009217f420785d3023a065c3f4819f22ce10e43158086833f065c024811d17f20b243f44197823a186c166800a823b04742e08ac6823b11cc2078f6b024233cc02485fd0ba63c6c31a811d0fda14dc8248b63212618ac054411d88362d62054c11d0151060e25886b4815f048407c40a187e203e2043c4ff06b60472024c0870306028415882af055a11cc5ac8049032d021e0c182b1055e021c05780f91fed065e39480f88307060c15782b1168d060e15782ad010e013c02484750489028615682af0142021c2398048810f103c2b68087033e012c13b4049803e103c5b1862b0092060c7718b310151028615780a108e212b40fe8196814317140d4861d055a0b946a3834f1a22028421e434f85ca351c15782b1055a1714207862b069e159435c81b10dc106a632787630c4a188c15782ad069e06a421ec9ed0d5e08ca21cc36d16b1106e1bf802c88270eac2fe8121073e)))) (q (q (q (ReplayFast.packedGroup 6 0x48656e89a8817b04b431486210c4e2fc463a8c1119f602f40ae819506f5047e5f88751182104765e581351831044e18983a881d703ac0cc4107884a416a06dc5750e7e1de48c040b780220ef41088364815f025418a888e80af12dc02b4091a08a0212037c06f0c1d01ee2b98da080df0c9c8af804b1f9212dc19381d903620614021c029025d00ae1558490805301ec17b844700f600a42e8806f0c8a0c9c24e81c90c7900a6014860f088d00a603d80b7012202bc2fb85f30bea16fc03781d303ae04a4083850f00520f8c07e802b0462010c1028d5f01b500ae2718f96805300ac014825f088d041e03d80af03ae07642e886151c4d036e0c39139005902de03d9007015f16ec03d826700de16fc05787d5088d02be3238eb280f702bc03d8687013101ee193806f0c8a01ec2fa8d0d066a01da03dc06f016e044c03d84c8816f01bc19380b707f201ec0c240b7816e16fc08f87d5097a148a05bc645066a142205ac9d1062a033a03bc645064e1e4c307807b0f7501be03b806f015f1a1c057407780da0c9c32283431d5e1a1c25f806f096e00341cb8adb037e392c538406f80de036c1768d5e80df02d4105806f00ee02dc14f84bf0cca04aa05bc06f00ee12dc32280b70f9a111c14f84bf064e054c09587f90ed213641a140b7841602d203bc4b70c0201da05ac5d10c8a185405b809080df191430a806f0fbe0242037c06f095217443228107064e3e7c2878b1c80df02d408384a90ba219141938f9f0a1e21fc0378ef6820f12a41e4844682031dc405d40e18d7a2d4462440478c822c32010c0250c12018401080470972009444080491279011e0108049004a220434380e1008e041c27a90d7140d011e0708687004201240128609110211b40808aa11166011c48841019bee038634380210092103c2e980250c1211641f085d90baa220451a8b9d008e11b45d4891904c63a3433e81eb0431008601082e70202009430483e10bb2220434380e1141d008608080250c12220430086870041040652c802511020f842ec84b90c12288c08e8acb02010476012888109721824199846b06222692083cb99008e28a2080cb0908d6052201cc039186900be31d802e80c734e40b3831c80af18bc02b405d89063c0a02bc0ff00ba015c0318fc9171d018e07f805d00ae3f24031407b8362183a031c3f507f20b1c51586a080af01ec031892900f6018c1f683f9058e01842b181010662191400481c3211a0fd41f3806d0f3a0ba40838e3303760cf411580571faa17241718ad91d9e38a202bc3ab075a015a083c5bb0bee3f5442d83ab075a37646f08de31b16358412e8031168104062b183f9079246f4786833103a21b9a031c687001a018a03dc687001a2e14551831305ee289202ec0ff1412041c080805d05ee01ea076c0ed187901ee18682a116150176080811d00f6003417b805c823b04042c9811d023f16fc3ea86470be60c9c2c58d45227d04762c983270c8a0cd44bd80110d0e003402e410781fe04047e4834a82033f24552858d0d0e0bdc0068a9c81ff2a9c18a89be81f703ec1308265196d03ee63d825d18fd03d6310834281e3302c660825d19b903be0d687ba81cf32fc79440e388560e0455b831b0a920d92066c6bf004a0d8a062c0c51e0a0334325833f0c920d72066c64b068a3c0c0b080c58be23dfc32586131382087411d40b78956322a054c8f116e501ee25e87a5065a3c44175878a80f327944f0857513d101de25f810a80eb075404f404b93da112a01cc04b015209a4025803900ee01ec03c85a30bba175c05b87ef004a1ff440e87a50ae201d404240b78096175c2ed85dd0b4600e403b807b00f20c3405b882b105220dc40f83271a1a127c2b8806d228620c205bc30d009617643e28acb009600942eb85a3007201dc03d8079108a20f442087a50ae201d68a1849e8073012c05b8075015200e406288328073012c05480cd00721f12066c04b016e003405480cd097e038c00880e70fae0c5c3d540e78096177413440e3809621f40368880819b012c05b800d015203344338e0b05a61e6c07d8872819b0334135801104a20692066c04b016e0034066880501b70bdc22340cd809602dc00680db00960bdc38a40b78152012c01282db019a207430285d90f8a2b2c05b40cd809602a401284bf00c2182205bc30d108901d61f680a9009601d401282db01ce038c06680b70121039e25a810c81c7012c02382e51a8e0e443f540cd8d0e21f203ac0a90096003403a882f018b17740368605009501d602583f90ac6024484681a5005201b403d80750786362205bc07b00ea0fe484682d91b1102a63b080b7019a1cf405480c481b70c3441f40cda0da012c06682f70096158c32680db01c6039c0e1809081cf19342e885631f3e012c06d806d00f601d41ef8d8881c7012c036807b00f2377a06dd0cd02a1033640a83150f9503163e08315100902de3b0855f0e7a01ec03c8ed30ac2443475b85a90f8a15c405b881d062a1f4a05bc6dd00ee01e432285f30c7a0c6419382fb0f5a1fc2054cea70abd0286024810c810f082c0d5404b8096137c043404b809602840438f03215a02a405b80c5090e1e52062c0b7018a0c34781807b090e11ec41d885901920da441240c59e06121c3fb40b79e06116473980b7012a03ac3d440b780f6) (ReplayFast.packedGroup 6 0xc401e80b9004e019c33987170d96012c1d98c8d1a1614140268035007216543488d2c807317442e78bb10222009464c8cc6806b146c3cc85510b2a34b2018c04b004e001c1cf804d00a600c46468bed19ca346401a8e430cd631e43b88d21069a18e478c851b089634b466d8080806300c41cf804b160d00c601c8c73011e02340038027073e013402980b1007602f46438bfd0062027205ec0b10c4e09dc2e885d318ee31cc02985cf006a027460582651a3e00240e28c26813b17442e7863904da146c342822908be2fdc1c7403b800e009c026805319ba31fc01a826d0cc2110428d8c41047208a201cc08f011a001c013839f009a014c2e885cf0ba60f2c1f583dd0ea602c40ce803919ba31fc01a826d0cc210fc4068549024100e6058803b190e2ff41f28031007218e4140827f0a36325466d8c82807700d4721866d0cee00ec60586390a3614742c58c12811f0234003808f07960f541ee8c8919c20274607408f873e012c58385d10ba631dc0038d1f00121dc431382770b9e174c6448ce1181e30a413281c4811b001c0468be907b20f5404740538b6616bc14b853d00a50236025839f160e0234003808f97aa2f745e382650c4e09dc2e885d318ee173c68f8009038a2f2a046c39f17ce0d340038bd517ba013401383cb07ba2f1c01d867919be3c646008bf30a361b8a03fcbd50a0a2f92029c5cf0ba2189c147821d044609cc03683a9011e33ac64a8259199d012e1d2804d004e001c313804b047a014c147827300fd014e2d785b30a7a17442e7862700a60b2c4328c99018209cc0368365075203ec078851d1825014e2d785b30a7a014c03fc5cf00da04ba029c62704ee09cc06081ed19322d4c7da404b809a0a5c025404f800e0bb411e404d800e08da025c007004e013c27085d10b9e174c0de8299005e046c3a9847d089a033400480fd182e047418e4027800e012c01383a5075600f46878bf119ce346c721866b18f2013421f901b19da146c1f48cdb1a5d01360138bf1000e339c64880b9074a346c02585cf0ba613840a684911a5e40a465782950896219406080bd04ca3042013cd2917e2001c013804d19ce32441d98d1b017200d4033866b18f230043b88d22809b009c5f8804b000e0e7c6738c91007a02e4033866b0cda3af433b8d03195e014c6658c390d22013469785571a45014e14a8c9119ce189c0f68865018e030463a82771822093c03f818d18c101366738a911de60f2c01d8c10804f001c013839f007a2fc467380b900ce19b4354866b068e146c0258c9119ce014c11b8c990506332c0ee82590195009e5f880070c5218843138ce719220ecc68d80b9006a009c21f810504da0dec691804d024d009e003851b00960ecc6488ce70c4e014c11b8c9905060a541398ccb004e31cc3a9808d04b237741e581af04b6047a02cc15700b103be0338cb300d202c4634812d027e016460f40e7820a307a04ec09d007502c605c80b11805032e10081e08097012c07a4081991a2fb46828d1918e202e413f81a300ce00e433983e90d9634b43628e8b198d00f60918be5007a2f52025c62109ca3abc025404f8c422c12003c621021e001c11585af0b660e7c2a185cf009e0d9403585890b1616dc7328293014a189c04083fd07ba09d409740818ba2174c31383eb01c220d2035cca51e71013e0878007045616bc2d9804f073e150c093802900da162468d8d2317e2339c6578d2f1a560f9405c82f2800f032c087800701ce01ac0fc85d10b9e174c172813304560204077836501fa042e6138521183903be34285d10b9e0bd4040802915e230f2073c06b000e043c2e885d3074a2fb46728d0b01723a0c33986cb01de30ac11580e71956095c13e829a81df17442e785d3019901ae003810f0ba2173c2e98459076601ac06880cd179503462e980fc80d702bc2e885d3027203bc1158f2901ce034412b8c41187609f403540ef815e050409f81390b9e174c6128c17183208ac19c8c1d01de139408540ef835a04a42e885b70b9e174c1cc80e305ea1a141b283eb0a3e2c9c618830d06ce03bc098c305162904a60128ae5073204a2057c5d10b9e174c215831d07320b5c478406b815e1b1c0c4806b1d0604e462240af81720a6a003c10f0c52174431085d30c4e001c46b8bf119ce00dc05c80af06f608ac657827d1c8619cc36582ed1866039a057c0af01970bb408740af800e0e946948bf1027e235c21385d3015d001e08786290c42189c5f883b31a1e00dc065837b000e313c0aa822b19ce02e468d85d10b6616bc2e785d30a8632bc8148d2f0262332c65c82bf06c504c62e7835901de00a463a813b0639032e2e9815d01f9001e68d8133000e08ac65740078262339c05c8f1f0cd61a3406580070a6a34bc66d8d06826716cc2d79134824f17442e9835107aa0e2a087c10f17c233bc11d8cfb073e33c4093851b0a3a1b8c67e412799de0e7c6788cd3017218a42e886210ba6189c0938f0106a233d409e8c0107361bbc82f8675025a01aa093ccd3017233bc1ea81271d2633d2047c5af0c42173c04783a0821f04ac31485d10c42173c2e9862719a62f8467e8281006e08ec67d81e50b2a3a0c42e866b04ae31e40878f57073633c41d28cf9084e0b7c5a68b5f1dba0032095c62114c5049e67783dd180d048e01b80351909)) (q (ReplayFast.packedGroup 6 0x305413b403d807a010c82680b280870004679803d008617fc77c848106ee21fc3a2861702c6011401a84530ada2c5c3728276806b00f401a8099025d00d602183770e8a3be4240887f002a0de416185690b92083404487e100690116000887f0c2e01140a584cd08a6151a021c001096207c4021404788220ddc43f874509620f5c1e084a480832a5c07489b0807b33cc086403b83e6008201cca2f146e414451c403782e630f201ac20b21b6111a019c4ab0005009e49e844721823c5c20f4013a10229fa003c0010811000e00183151412001c54e81a705ee2a92003c003062a001c5528f03215a121c245847b012a29ec00e80eb1515001e2808027000e004c0064003800626f4017c2ef0189000e4dc8a09000600344da8703137600a421180fe8007009c00380c9137226f40098029000603fa013c30d20a9004e010875f1c1a1d8439e82ad002600a407f89b91e2e2b2c4db4013941200843b0873d0c020c5454e80291e2203fc042823f229a0a142b891bd06ad001e4b9831514b9000e50480210ebe38343b0873d055a3c5c00889b7062a2a7a000c5b50c4e174c2e786210b5e18a400080030026116403983a72162001c0008003074e42c431386210b3e01cc00985cf0ba60c3c385806b045e33f4669859519f5001e21f8457020a01046188c2706f62b940034013806600041d38d29000634b42e78d19216214741c440078a3a0d92001c001025608c400180270b9e174c00386be800704ac001801301a200041d88c2a802700040b280128007001c0688627005e09dc00380270256000431485d10b6618842e785d306f6000c3a68723045e0fd488c83a8805f173c0138007063a04ac00085d10b66174c1178035005e00dc0688c1b0a0a2d3c18d845f07ea02a425c91190b1100de0008459025618a431085d30c4e0dec02c804118ea04dc6274035875a0002017c00108b204ac2e98c2500b2010463681371889000e60d8c1f04ca000a013c571004e01b47d040278c4e04ac000802f0462030c0d8878b04e6057c2e980290ba200d451882d7004e00a4459846b143100d6313812b000200bc11880c303621e2c13980290ba200cc6728c8d198e096451682d71a5100ce1d88000805f000403883db01e9004e0ad8c2a800f01cc000c001000e188431383f907b6167a000c0010026001c31486210c4e16d42cf83f507da0fe401784c1094a2de4548847d03b60eba018d00300da00344898b98805f188462d800707f20854009c0070b5e1884009802f0c7a1614582402f8026001c1fa8621231e0d0a009c00707ea1884313802f0b3d000600080070c42189c2cf83f905262d4a000c0130b6616bc01a85430b9e00045f38bd700762fc2000c5b7000e004c2d985af006a150c3138031059a0c140db85930c52174431085d30b6a00dc1fc83f507da2d4c1d5879d04f2040421f8237106a095c081803910ba00cc60e837b0216000201cc0e719c900de0db85b7000e004c2d985af006a150c01882cd060a00dc2e783f916a609e401c8cdd19ce326c01dc521071100de01980370206309201cc0b9000e164c3374035800e0fe431086270075004e0098bdd000e164c2d785b70c42173c2e986270b3e0fd41fc83a500720f6c5f68bcd17c6011c5eb82e3058205dc096823b05121b1c3f28bd103621eec0ab803517b100ee2cf83db052e2c12009c0070b261884313803907f20e941cf859f00760f6c0098d0119b2311405c81391ff62ffc6518673052e1b2c22587e518d9004e01c83a5073e00ec01e8c410272001c1fc86270c42167c1ed8cd7006e01a4335868d1d7a011c64d85350026024a01ec037000e0fe431386210b3e0f6c05c80670ce600e41d2839f007600f4023c0070c4e18842cf829707f202b47b38006807b00dc0038593007a30ec650813904fe019201ec6cb0172001c2c9827d054500ee00386270c42167c1fc85931a16339474180b90ce60f6c365876d1a0900e622a81bb000e189c1fc83f5008e133201ac801179500c600386210c4e167a013cce71922096466540078ba2173c2e98007004e012c01883b3006a2f745f6807f046e00e43cc839917e6165462a8bb08073001c013804b006200d45f68bdd00fe08dc2e885cf0ba601b45d8859517e60a5c2c78ae3009e038a01ac04b004e00c41d98007007a17442e785d3006a339463f8cd90a0a03bc3398717047a08dc01c806d176200ec02982ed01c5014e2e7806d06ca174425c83c70a7215dc675403b8d0a109c60f85d30dd60e7201cc51b00da154a01ac007046e00d40038031007a02e401380670ce61c5c02583b30ba2173c2e980390a361e641cc803b0b2a325468985050aa604841f580088077146c2aa82270aa100e60038031007a02e401380670ce61b2c293802700da173c2e88035009600c41d980070ba600e401d828f19322fdc0718b03061d00ee2e785d11762189c139917d0d22325201cc027000e173c2e882f50c4e013401c8c95062a0a5c2c7803b005209cc089404d8a92101201cc0270b9e174417a830d007100ee2e785d1193200942184039804e001c2e785d1047a00d4018803d0172019c335834700960ecc2db85d303c200e41478c99004a0b2c5fb82cf162a038c057830707ee04e40a08879186d00e62e885b70b9e333c14b858f005218ec0984035800e) (ReplayFast.packedGroup 6 0x28401f8403001213bc05380490bc644bc7548777047e1c3c3ab82d51e860a948628054814f029c02a83110061029e050803f0aea0ab401882130642424c047912302e21dcc03340878032029c0438048814f44bc3bb873d0125028687a801500c9027e03b8356813b314c78a8efc81370c5403040998302025203fc06f1f9201fc03bc3ed237a02642b383f90d62458c11980e1049601dc34140998c9a159c1fc91bd0b0602b41f680e108960a3204ac56d029d00f600880888013002401e401b8012006a020c0090081024e00480b6812300240c940638012018a03cc00900f1023e004831c811b00240f4408980120d92040c009031d01fe00482a880eb002409740718012062a036c00907a501ae00486be80d3002408c406780122a5a032c00914e90186004899080bf00244e4405b8012279202cc009127501560048a6680930024529403f80122a1a01dc009147d00e60048ad0806f00244f4403180122552014c0091361009e0048968804300244d140198012024200bc00915a210b41ab40138ad20dcc18f400d8822000a004c00d00120bdc014893d00ce4302006c009002e00a400983f50c9a24a42b181fb1db200fc2c84009802e004c0048b13001a017c176848900c227c2006c01700260024589800d0c9a00a401f8019001646f45bc80610ae20a340df8030801b0fd4004c0190052005c30c80130042296425680470d1601b4004826f04123c44005848100761a7403080d70c060db43af87b51c1a0c640068efd00710036014800d09ad008600c8029002600840058027002600540048203001600a458084c6804f003434e83971d9e29c2010c019002e00a40098421001a008402482e5064201643b4833d00b61c840df8b931dc22dba00cc00d13dd005e22382f7001a2b22009c01905ee0034013805511c2005c01484d70f6239dc3b0806507da00240fc803700250196006802700aa238401484d71cee1d7c7068017062a274487b89ce80ab193c02a8017001a420202ac00d004e0154235886880ab01542eb800d004e1ec400c8017187a2b240fc8007001101560068017005240c2013c01905ee009c00c80170052003418a89d50bae29641768daf08ce181c3af8e0d139e43dc1c880b4804f005c006831513360bdc00cc019004e005c18a892a804f0c4c00b4019804e119c00c80290875009e02a8027048607e400b85dd005203b4036893d218245cc1b783f90f9a111c3c2886c804f0194010875f1c1a1d8439e8029088e0ab4565802680cb07d400b401980ca005c0348019088d01a61fa806d03ea0dbc8b990c080cb00a449e401985ca006202ac017001a24ca025c073091a183200bc00d009627bc0328069002e0154178401780ca012c0068a7f00d2193403688810ed21a5403580290632458c757865f1d4206fc3a080170f62292c115846b1b3e0b040a1406980d20212035c065010a094c034c423019d012e17b8085088e0194033856307ea0fb402581a504a212ca033c42306dd0196014893d0052003417b8abc809f12bc02740518b2e445c8a5403b801a1a6c4e74039801a202a012c1cb1e8615d402c400d804a00e4050800c804b003403380210ec21bfc3938025007601441b381a107a2168415d82f8807701a4032803b007201ac010875f1c1a00a40d58af915f643dc57e406b8076009401087610e4e07e47b28b6080d3019c01087610e4e009401d806901360f42034c03b061a0c444a14067804a00ec01087610e4e00240fc8f65205a09ea032c03905ca0e4201dc3ed0072019400680210ec21c9c012856d05ce01cc0bd806703f23d9401d4067835603ca01dc02900760c544ef89e320a2275a032c01507da00a40068025007215b403287bf0de219ec5d1406580ca00ec00680210ec200940ef81f9061a00e42b6831503563ff433d897c80cb00340108761004a00ec0ef81f9061a00a401c83150356260201dc039001a0094010803b019e00a43b087270ada021413d867b03f206ac0bc403b85ca3a84195832907e500e600681b900ca003401c803b15962c4201dc039001a00843b0803b00ca00a451e873d17f6453411f8f11162100ee0328a370073019c0148065001a009428d803b0071019e033830d00d100661908019032101a6032800d00421d7c7068029083e24f456585c680cf00a403280a71405019600680290626019403380850aea15cc5628acb1331019e18980ce80cb0c4c3008357001a00843b38663079d017e02f809880b70324024805b172e108c5cc405b80b62ed45ba80610b39016e01e806d00c2419202cc059010e2d340248b71055a0054594805b0bf603245d8802100c21d843878065095a12040338f750005019e2088b811dee2d8c10d885680cb2e542ce8b7080b703245d282ad176200843b0875f0e7a383478b8029176501665d58bf916b5011e2b684af008d000600081f080a70004224404f80020a2a025c0010a89011e0008e9c808b00040f7404380023c6a01ac0010c5900568798014805717a4180401599e600541f5802b1c5215fc351402b802a062a00dc9690bd226c200ac3eb006a33cc2638029006a00540ea831d00b601d447a812e802b0fac096803506ee12c4679802b086a027c06b85cb082a005400d825e807b0d0455d4035806a0ddc43f87450ada00f41f780470f0a))) (q (q (ReplayFast.packedGroup 6 0x8fc1de801280371fcc20185590035004e00c800b0042009c01b800909de004c201801ba25e008c0504013803201dc03c80370002002427781f90012002c01080270bc6005c15386310eee1c9c36781070ead004601b80270bc63b54142910d007a0022002c07700f200dc28080190c320ab48498f1102e208fc0068029000a1b4436687390e1a0094886804701110036788823f212605c415686190ee638e400080730eee081c39e80510086443404440059e2208fc00582dd0042023c0358469057a16a42d58f3118a500060008325000a189435540058002026405182b90b9601dc1928309003208fc00b82b30b92424c0be80ab000600341da8871011a0d0c3118277000a025c0048e9f0e720c543bd803700f218c2000c013014a092c64082710116007c1918273022a071c00080108027001c00d80130023005c156802d00761c7415985cb007e188c31580110066037c01a403f8b9609cc13b82fd0606020c0198625006b3abc5e740338786000a009c01f0036005c01d8033006a02b4008c0771c5a00642e485bf0b96005c00980090022220c13880bf068606d400183b520ea42dc01f40118b9608fc1818003076a2e8474f800b062a1d0c0308011024900ce315862500662374139808b05fa283201ac01b0b9615b4019802d012a000c1818272805b00cc029856d056a0512009c5c9005a004c1c3871c805b172404b82b3056a172c1de8e2b05fa0c0c2f5800506861894001401b80ee005c02a8017005a006401a8049001213bc18a8acb0096009c00d8029054e036c43586d9011e3aa478a8e6a8097002c565802700961dec897404b8df21ce4142823f190209c4030801100f901262b58fe8808f011c12340358032022401580090ad6177c2ba8f0d1f8614cc1398073047e0c1c7d4910c8057022427985df005601346c6402d8076005a015c74b0e921cf4706809c802300841b3806080030bb4000400b87f6002a006c0930159001e52c800189be004405384df000e026c26f808f001a0b94008802d00ee000432780190082012c01a8049010e110c046800900561b347068315008a44bc01b402b803213bc153831520b6011401b8079005207fc8978f8f1d521ddc3bc877b076e1d5c36c8663081600ac88b854903c5012e26f800d05ca00440168019008201dc1dc8315008a00dc03c85e31e2620447c7404180de01c2018c313062a0162016c315004d001e26f864f0022001c038401189be01d2006c64f09ca0d12000c00101ca137c025806a800301740728f6911be12046fa841500020034176808f21f20eb400882d0801b00b4000c0e51bea00347b4803103a6075c000809e807f14f404440319bea105446f805d1ed20eb4031848521f100b602e80e503a60ce446f837f06da37d44c3871b00e10006016805d0062010402b805d095a000401f404180ba00c418b8090805b017430a84ad005a002406c8074805b017404780e901ca3da40868027054e006c03f806900ae010401686d71cd60c6403a805d00ae12b432780010686018400c810909de01ec044402d854e01740728f69011e0104203875709de0062008c06506fe01d41cf8011005a0db402d83f7095a2dfc3728bc501a6035415c807080b721ac008802d073e016c5bf8df480b700b41fb8aff075a03e406980d5057203da022c05506ad00b6016800b801601d2016c39f06fe00445bf8039073e0db41bf83ab0022016c01a804f086e1dc400180bb01a617cc42b802d008a150a02dc0150dd23ffa01cc07700e90046032801106fa016a008c01100ca00e201dc315006d00e603f803900ee0c4c01d401180ca01d4032837d00120134317801100ee0152032c3ab1e05016e0048081009a015618a805a807f005c02a81750022019403f83570c2a0364042800909de00fc005806705c215cc20c8088807f019401f806d08060b12053c01700e1027e24984ce80071294001409982fe000a04ac3bf0005024e2608002810f12d400140738302000a028c41d0005013e25480028093129c0014047882e000a01ac617000500760d38092802f01bc008c09f00e2007403280350006164c008800900a200fc00c8017080626ca00ec035000600e42b680710032021c027801c806b01c400c80a90c2e01cc03284ab0ada00d402380490132060430b84ab0ada00d41b58094813312ac4f58f5a8093029c008800900720ed48c287390ef60264849912f009102661df8098815301cc032856d00720044004808900320adc05440a78b26005a039c3cb014e01cc03840a780e200e4044801100120144036834880a3019401c85930022002400c801709de002c03385e11eba000c0398f0f009a1d24028407380e600e400880090b26005c00580670bc2006427781f71602029c1da8f8e814f023c20884a9094a00c41c280dd09020072039c011001200e401f806d003201cc03385e10802029c22f816d14b2023a039c593007e0044004806d0bf212d41cc801d015e01cc42481cd22160d5478040af896a007401f807310d62122039c4b5003a0e6420b803f006202bc047847d042e073403982ed022e347c481816e815f39fc737842e814f13bc21485ad0e020a9406d401180ee0d5c00880390112006405380a98ef640da053c20b0ad61ce48df910c81430064043c0a10062021c18880548143) (ReplayFast.packedGroup 2 0xaa006cf11047e38e4006877703660022001c05f00ee01e401b8019004e00440148e390eee1de4393873d002600241429185076a000c87a801b00c20054010400389de00dc00081f90a160d841018209002e1ccc1ff84010042013c0078b3701a6000a009ce390eee1cf400e401180be01dc03c80190022)) (q (ReplayFast.packedGroup 1 0xc0038000800700e40224001803201dc01b807900be000c8498171001a00a400582dd0042023c00b800f001200140fc80010dfa3972007c2ad1596) (ReplayFast.packedGroup 0 0x178075014e01c401883150082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27808 : (runProg 6 (evenMask 217) (s27808,get4 s27808 0) p27808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h90 h96 h100 h104 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u103 := (R u111 (R u104 (R u71 Z2012 71) 104) 111)
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s27808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4287 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),(R Z5206 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u57 Z2086 57),Z6056,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3071⟩,⟨⟨Z270,Z4699,Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z5377 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2279 100),(R Z6360 u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3385⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4885 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1487,Z5545,Z1487,Z1487⟩,⟨Z2560,Z6570,Z2560,Z2560⟩,Z3710⟩,⟨⟨Z644,(R Z4978 u78 78),Z644,Z644⟩,⟨(R u100 Z1754 100),Z5815,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2856,(R Z6957 u116 116),Z2856,Z2856⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),Z5283,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2136,(R Z6130 u28 28),Z2136,Z2136⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z319 71),(R Z4750 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u32 32),(R (R Z5393 u90 90) u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u111 Z2334 111),Z6414,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3469⟩,⟨⟨Z535,Z4903,Z535,Z535⟩,⟨(R u96 Z1580 96),Z5714,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2623,Z6658,Z2623,Z2623⟩,Z3762⟩,⟨⟨(R u7 Z710 7),(R Z5018 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1846 100),Z5852,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2939 57),Z7106,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4407 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5313 u90 90),Z1032,Z1032⟩,⟨Z2198,(R Z6190 u88 88),Z2198,Z2198⟩,(R u126 Z3292 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4793 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1358,(R Z5409 u90 90),Z1358,Z1358⟩,⟨(R u111 Z2440 111),Z6466,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3533⟩,⟨⟨Z564,(R (R Z4938 u78 78) u90 90),Z564,Z564⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5768,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R Z2662 u116 116),Z6748,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3806⟩,⟨⟨Z771,(R Z5036 u78 78),Z771,Z771⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5869 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2958 121),Z7416,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨Z141,Z4594,Z141,Z141⟩,⟨Z1082,(R Z5334 u90 90),Z1082,Z1082⟩,⟨Z2248,(R Z6286 u116 116),Z2248,Z2248⟩,Z3333⟩,⟨⟨(R u65 Z431 65),Z4862,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,Z5479,Z1392,Z1392⟩,⟨(R u111 (R u104 Z2485 104) 111),(R Z6510 u88 88),(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,Z3611⟩,⟨⟨Z590,(R Z4960 u78 78),Z590,Z590⟩,⟨Z1712,Z5787,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6879 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3859⟩,⟨⟨(R u1 Z817 1),(R (R Z5052 u78 78) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1968,(R Z5990 u28 28),Z1968,Z1968⟩,⟨(R u57 Z3030 57),(R Z7683 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4295 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R Z5231 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z2097 57),(R Z6064 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4736 u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u7 Z1146 7),(R Z5381 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2283 100),Z6378,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3413⟩,⟨⟨Z512,Z4889,Z512,Z512⟩,⟨(R Z1497 u94 94),Z5550,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6608,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R Z651 u69 69),(R Z5006 u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1758,(R Z5828 u117 117),Z1758,Z1758⟩,⟨(R (R Z2872 u103 103) u117 117),(R Z7025 u116 116),(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4335,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5297,Z969,Z969⟩,⟨(R (R Z2157 u46 46) u58 58),Z6146,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z328 71),Z4776,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R Z5397 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),Z6428,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3489⟩,⟨⟨Z544,(R Z4926 u78 78),Z544,Z544⟩,⟨(R u96 Z1584 96),Z5740,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2632,(R Z6694 u116 116),Z2632,Z2632⟩,Z3778⟩,⟨⟨(R u7 Z722 7),(R Z5022 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1853 100),Z5856,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2946 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R Z5320 u90 90),Z1049,Z1049⟩,⟨(R u111 Z2220 111),Z6212,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u126 Z3302 126)⟩,⟨⟨Z387,(R Z4797 u90 90),Z387,Z387⟩,⟨Z1370,(R (R Z5413 u90 90) u117 117),Z1370,Z1370⟩,⟨(R u111 (R Z2449 u103 103) 111),Z6480,(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,Z3548⟩,⟨⟨Z574,(R (R Z4944 u78 78) u90 90),Z574,Z574⟩,⟨(R u1 Z1663 1),Z5773,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z6754 u28 28),Z2667,Z2667⟩,Z3826⟩,⟨⟨Z780,(R Z5040 u78 78),Z780,Z780⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5956,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z7520 u88 88) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4107 u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4602,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u30 Z1093 30),(R Z5339 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2255,(R Z6306 u88 88),Z2255,Z2255⟩,Z3341⟩,⟨⟨Z452,Z4866,Z452,Z452⟩,⟨(R u96 Z1427 96),Z5494,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u104 Z2498 104),(R (R Z6528 u88 88) u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3644⟩,⟨⟨Z594,(R Z4964 u78 78),Z594,Z594⟩,⟨Z1732,Z5799,Z1732,Z1732⟩,⟨(R u126 Z2815 126),Z6887,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3863⟩,⟨⟨(R u65 Z845 65),(R Z5056 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1996 7),Z6006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),(R Z7740 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4301 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),Z5268,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2115 121),(R Z6094 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3121 u116 116)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4742 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u71 Z1169 71),(R Z5385 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2291,(R Z6394 u116 116),Z2291,Z2291⟩,Z3427⟩,⟨⟨Z518,Z4893,Z518,Z518⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5566,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2607 u116 116),(R Z6624 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3737⟩,⟨⟨Z657,(R Z5010 u78 78),Z657,Z657⟩,⟨(R Z1789 u36 36),Z5838,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z7043 u28 28),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4355 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),Z5304,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2177,Z6166,Z2177,Z2177⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4782,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z5401 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),(R Z6444 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3503⟩,⟨⟨Z548,(R Z4930 u78 78),Z548,Z548⟩,⟨(R u96 Z1589 96),Z5750,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2652,Z6713,Z2652,Z2652⟩,Z3786⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5027 u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5860,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u121 Z2950 121),(R Z7192 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4543,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5324 u90 90),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u111 Z2228 111),(R Z6228 u116 116),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3317⟩,⟨⟨(R u65 Z415 65),Z4811,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R Z5417 u90 90),Z1376,Z1376⟩,⟨Z2454,Z6492,Z2454,Z2454⟩,Z3568⟩,⟨⟨Z580,(R (R (R Z4948 u78 78) u90 90) u117 117),Z580,Z580⟩,⟨(R u65 Z1692 65),Z5778,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6783 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3830⟩,⟨⟨(R u96 Z790 96),(R Z5044 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5970,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7612,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4117 u78 78)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4626,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5369 u90 90) u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2269,Z6334,Z2269,Z2269⟩,Z3355⟩,⟨⟨Z460,Z4871,Z460,Z460⟩,⟨(R u96 Z1439 96),Z5502,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u57 Z2516 57),(R Z6542 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3663⟩,⟨⟨Z599,(R Z4970 u78 78),Z599,Z599⟩,⟨Z1743,Z5804,Z1743,Z1743⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩,Z3875⟩,⟨⟨(R u65 Z853 65),(R Z5198 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2070 104),(R Z6022 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3048 121),(R (R Z7768 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4307 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),Z5276,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2123 121),Z6110,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z314 7),(R Z4746 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5389 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6404,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3445⟩,⟨⟨Z525,Z4897,Z525,Z525⟩,⟨Z1553,(R Z5577 u117 117),Z1553,Z1553⟩,⟨(R Z2612 u116 116),Z6638,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3758⟩,⟨⟨(R u30 Z666 30),(R Z5014 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1799 100),Z5842,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7080 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4379,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5309 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2186,Z6176,Z2186,Z2186⟩,(R u111 Z3256 111)⟩,⟨⟨(R u7 Z340 7),(R Z4788 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1293 30),(R Z5405 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u111 Z2433 111),(R Z6452 u88 88),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3519⟩,⟨⟨Z555,(R Z4934 u78 78),Z555,Z555⟩,⟨(R u96 Z1638 96),(R Z5757 u117 117),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2658,(R Z6738 u28 28),Z2658,Z2658⟩,Z3800⟩,⟨⟨(R u71 Z748 71),(R (R Z5032 u78 78) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,(R Z5864 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z7220,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4555,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5330 u90 90),Z1077,Z1077⟩,⟨Z2242,Z6248,Z2242,Z2242⟩,Z3322⟩,⟨⟨(R u65 Z424 65),Z4856,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z5473,Z1388,Z1388⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R Z6502 u88 88),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,Z3575⟩,⟨⟨Z585,(R Z4952 u78 78),Z585,Z585⟩,⟨(R u65 Z1700 65),Z5782,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,Z6811,Z2738,Z2738⟩,Z3837⟩,⟨⟨(R u96 Z804 96),(R Z5048 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1957,Z5982,Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z7628 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4674,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5373 u90 90),Z1129,Z1129⟩,⟨(R u100 Z2273 100),Z6348,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3375⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4875,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1464,(R Z5538 u117 117),Z1464,Z1464⟩,⟨(R u121 Z2542 121),(R Z6554 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩,⟨⟨Z620,(R Z4974 u78 78),Z620,Z620⟩,⟨(R u100 Z1750 100),Z5809,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2833,Z6895,Z2833,Z2833⟩,Z3883⟩,⟨⟨Z864,(R Z5202 u90 90),Z864,Z864⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6032,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u121 Z3058 121),Z7839,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4278 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4290 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z891 84),(R Z5207 u90 90),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u57 Z2089 57),(R Z6058 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z285,Z4702,Z285,Z285⟩,⟨(R u7 Z1141 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2280,Z6366,Z2280,Z2280⟩,Z3386⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4886,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1490,Z5546,Z1490,Z1490⟩,⟨Z2570,Z6574,Z2570,Z2570⟩,Z3713⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z5002 u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1755,Z5816,Z1755,Z1755⟩,⟨Z2858,(R Z6980 u116 116),Z2858,Z2858⟩,Z3943⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4330,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),Z5287,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2140,(R Z6132 u28 28),Z2140,Z2140⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z320 71),(R Z4768 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5394 u90 90),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u111 Z2336 111),Z6418,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3470⟩,⟨⟨Z540,(R (R Z4921 u78 78) u90 90),Z540,Z540⟩,⟨(R u96 Z1581 96),Z5722,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2625,(R Z6666 u116 116),Z2625,Z2625⟩,Z3763⟩,⟨⟨(R u7 Z713 7),(R Z5019 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1848 100),(R Z5853 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2940 57),(R Z7124 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4414,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R Z5316 u90 90),Z1038,Z1038⟩,⟨(R Z2210 u47 47),(R Z6192 u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z365 71),(R Z4794 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R Z5410 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2443 111),Z6468,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3545⟩,⟨⟨(R Z569 u28 28),(R (R Z4941 u78 78) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5769,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R Z2663 u116 116),Z6749,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3808⟩,⟨⟨Z773,(R Z5037 u78 78),Z773,Z773⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5871 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4102 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4595,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1087 30),(R (R Z5336 u90 90) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2249,Z6292,Z2249,Z2249⟩,Z3335⟩,⟨⟨Z436,Z4863,Z436,Z436⟩,⟨Z1393,Z5480,Z1393,Z1393⟩,⟨(R u111 Z2487 111),(R Z6512 u88 88),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3613⟩,⟨⟨Z591,(R Z4961 u78 78),Z591,Z591⟩,⟨Z1718,Z5788,Z1718,Z1718⟩,⟨(R u126 Z2809 126),Z6884,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3860⟩,⟨⟨(R u1 Z823 1),(R (R Z5053 u78 78) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1975,Z5994,Z1975,Z1975⟩,⟨(R u57 Z3031 57),(R (R Z7728 u88 88) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4297 u90 90) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z903 84),Z5232,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z2099 57),Z6074,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3118 u116 116)⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z4737 u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1148 7),(R Z5382 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2285 100),Z6380,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3415⟩,⟨⟨Z514,(R Z4890 u117 117),Z514,Z514⟩,⟨(R Z1498 u94 94),Z5560,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6614,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3727⟩,⟨⟨Z653,(R Z5007 u78 78),Z653,Z653⟩,⟨Z1763,Z5829,Z1763,Z1763⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z7032 u116 116),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),Z5301,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6154,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z330 71),Z4777,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5398 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2382 126),Z6434,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3498⟩,⟨⟨Z545,(R Z4927 u78 78),Z545,Z545⟩,⟨(R u96 Z1585 96),Z5741,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2634,(R Z6696 u116 116),Z2634,Z2634⟩,Z3780⟩,⟨⟨(R u71 Z733 71),(R Z5023 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5857 u117 117),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u57 Z2947 57),Z7141,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4530,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R Z5321 u90 90),Z1051,Z1051⟩,⟨(R u111 Z2221 111),Z6218,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u1 Z389 1),(R Z4798 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z5414 u90 90) u117 117),Z1372,Z1372⟩,⟨(R u111 (R Z2451 u103 103) 111),(R Z6486 u116 116),(R u111 (R Z2451 u103 103) 111),(R u111 (R Z2451 u103 103) 111)⟩,Z3550⟩,⟨⟨Z575,(R (R Z4945 u78 78) u90 90),Z575,Z575⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,Z6760,Z2668,Z2668⟩,Z3827⟩,⟨⟨(R Z782 u32 32),(R Z5041 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1924,Z5958,Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4111 u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4610,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1099 u54 54),(R Z5366 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2258,(R Z6308 u88 88),Z2258,Z2258⟩,Z3351⟩,⟨⟨Z453,Z4867,Z453,Z453⟩,⟨(R u84 Z1428 84),Z5496,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2507,(R Z6530 u88 88),Z2507,Z2507⟩,Z3645⟩,⟨⟨Z596,(R Z4965 u78 78),Z596,Z596⟩,⟨(R u100 Z1739 100),Z5800,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2816 126),Z6888,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3864⟩,⟨⟨(R u65 Z847 65),(R Z5193 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6008,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u121 Z3045 121),(R (R Z7752 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4302 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5270,Z917,Z917⟩,⟨(R u121 Z2117 121),Z6098,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u7 Z304 7),(R Z4743 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R Z5386 u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,(R Z6396 u116 116),Z2295,Z2295⟩,Z3428⟩,⟨⟨Z519,(R Z4894 u117 117),Z519,Z519⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5570,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2608 u116 116),Z6626,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3738⟩,⟨⟨(R u30 Z658 30),(R Z5011 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1791,(R Z5839 u117 117),Z1791,Z1791⟩,⟨Z2878,Z7049,Z2878,Z2878⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4359,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5305,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2180,Z6168,Z2180,Z2180⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4783,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R Z5402 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2396 u78 78),Z6446,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3505⟩,⟨⟨Z550,(R Z4931 u78 78),Z550,Z550⟩,⟨Z1592,Z5754,Z1592,Z1592⟩,⟨Z2655,(R Z6729 u116 116),Z2655,Z2655⟩,Z3787⟩,⟨⟨(R u71 Z742 71),(R Z5028 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5861,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u121 Z2951 121),Z7198,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4547,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5325 u90 90),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2230,Z6232,Z2230,Z2230⟩,Z3318⟩,⟨⟨(R u65 Z418 65),Z4821,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,(R Z5427 u117 117),Z1377,Z1377⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R Z6494 u28 28) u88 88),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,Z3570⟩,⟨⟨Z581,(R (R Z4949 u78 78) u90 90),Z581,Z581⟩,⟨(R u65 Z1694 65),(R Z5779 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6789,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3831⟩,⟨⟨(R u96 Z794 96),(R Z5045 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5972,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7614,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4651,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5370 u90 90),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u100 Z2270 100),Z6336,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3357⟩,⟨⟨Z462,(R Z4872 u117 117),Z462,Z462⟩,⟨(R u84 Z1440 84),(R Z5505 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2518 57),(R Z6544 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨Z605,(R Z4971 u78 78),Z605,Z605⟩,⟨Z1744,Z5805,Z1744,Z1744⟩,⟨Z2826,Z6892,Z2826,Z2826⟩,Z3880⟩,⟨⟨(R u65 Z854 65),(R Z5199 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z2072 104),Z6026,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3055 121),(R Z7792 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4310 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,Z5278,Z943,Z943⟩,⟨(R u121 Z2125 121),Z6114,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z4747 u78 78) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5390 u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6406 u88 88),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3446⟩,⟨⟨Z526,(R Z4900 u117 117),Z526,Z526⟩,⟨Z1566,Z5578,Z1566,Z1566⟩,⟨Z2613,(R Z6646 u116 116),Z2613,Z2613⟩,Z3759⟩,⟨⟨(R Z674 u46 46),(R Z5015 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1805,Z5844,Z1805,Z1805⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z7100,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,Z4027⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4383,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5310,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z2187,Z6182,Z2187,Z2187⟩,(R u111 Z3257 111)⟩,⟨⟨(R u7 Z342 7),(R Z4789 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1305 30),(R Z5406 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u111 Z2434 111),(R Z6456 u28 28),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3521⟩,⟨⟨Z557,(R Z4935 u78 78),Z557,Z557⟩,⟨(R u96 Z1639 96),Z5758,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2659,Z6741,Z2659,Z2659⟩,Z3801⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5033 u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1893,Z5866,Z1893,Z1893⟩,⟨(R u121 Z2955 121),(R Z7244 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4094 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4562,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5331 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2243,(R Z6252 u88 88),Z2243,Z2243⟩,Z3324⟩,⟨⟨(R u65 Z427 65),Z4858,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z5475,Z1389,Z1389⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6504 u88 88),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3579⟩,⟨⟨Z586,(R Z4955 u78 78),Z586,Z586⟩,⟨(R u65 Z1701 65),(R Z5783 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6835 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3840⟩,⟨⟨(R Z806 u78 78),(R Z5049 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u104 Z1961 104),Z5984,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3021 57),(R (R Z7641 u88 88) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4678 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5374 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2276 100),Z6354,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3376⟩,⟨⟨(R Z488 u78 78),Z4882,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1473 u61 61),Z5539,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2547 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨Z625,(R (R Z4975 u78 78) u117 117),Z625,Z625⟩,⟨(R u100 Z1751 100),Z5810,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2836,Z6897,Z2836,Z2836⟩,Z3884⟩,⟨⟨Z873,(R Z5203 u90 90),Z873,Z873⟩,⟨(R u104 Z2076 104),Z6044,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3059 121),(R Z7842 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4279 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4291 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),Z5213,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u57 Z2093 57),(R Z6060 u88 88),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z289,(R Z4734 u78 78),Z289,Z289⟩,⟨(R u7 Z1143 7),(R Z5379 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2281,Z6370,Z2281,Z2281⟩,Z3388⟩,⟨⟨Z493,Z4887,Z493,Z493⟩,⟨(R Z1495 u94 94),Z5548,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2576,Z6586,Z2576,Z2576⟩,Z3716⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z5003 u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1756,Z5825,Z1756,Z1756⟩,⟨Z2860,(R (R Z6990 u88 88) u116 116),Z2860,Z2860⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z5289,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2145,Z6138,Z2145,Z2145⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z321 71),Z4774,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5395 u90 90),Z1235,Z1235⟩,⟨Z2346,Z6422,Z2346,Z2346⟩,Z3471⟩,⟨⟨Z541,(R Z4922 u78 78),Z541,Z541⟩,⟨(R u96 Z1582 96),Z5724,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2626,(R Z6668 u116 116),Z2626,Z2626⟩,Z3775⟩,⟨⟨(R u7 Z716 7),(R Z5020 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5854,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u57 Z2941 57),(R (R Z7126 u88 88) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4055 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4419,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5317 u90 90),Z1044,Z1044⟩,⟨(R Z2212 u47 47),Z6202,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4795 u90 90) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1365 u28 28),(R Z5411 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 Z2446 111),Z6472,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3546⟩,⟨⟨(R Z570 u28 28),(R (R Z4942 u78 78) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z5771,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R Z2664 u116 116),Z6750,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3821⟩,⟨⟨Z776,(R (R Z5038 u78 78) u117 117),Z776,Z776⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5872,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2960 121),(R Z7484 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4598,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1088,(R Z5337 u90 90),Z1088,Z1088⟩,⟨Z2252,Z6300,Z2252,Z2252⟩,Z3337⟩,⟨⟨Z440,(R Z4864 u117 117),Z440,Z440⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5488,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u111 (R u104 Z2489 104) 111),(R Z6518 u88 88),(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,Z3620⟩,⟨⟨Z592,(R (R Z4962 u78 78) u117 117),Z592,Z592⟩,⟨Z1720,Z5796,Z1720,Z1720⟩,⟨(R u126 Z2812 126),Z6885,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3861⟩,⟨⟨(R u65 Z840 65),(R Z5054 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z5998,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R (R Z7732 u88 88) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4298 u90 90) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z906 84),Z5233,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2102 57),Z6076,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3119 u116 116)⟩,⟨⟨(R Z296 u69 69),(R Z4740 u78 78),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1149 7),(R Z5383 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2286 100),Z6386,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3422⟩,⟨⟨Z515,Z4891,Z515,Z515⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5563,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6616,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3733⟩,⟨⟨Z654,(R (R Z5008 u78 78) u117 117),Z654,Z654⟩,⟨(R Z1787 u36 36),(R Z5834 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2875 u103 103) u117 117),Z7037,(R (R Z2875 u103 103) u117 117),(R (R Z2875 u103 103) u117 117)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4343,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z999 84),Z5302,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6162 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4778,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨(R u121 Z1274 121),(R (R Z5399 u90 90) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2386 126),Z6436,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3500⟩,⟨⟨Z546,(R Z4928 u78 78),Z546,Z546⟩,⟨(R u96 Z1586 96),Z5744,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2635,Z6698,Z2635,Z2635⟩,Z3782⟩,⟨⟨(R u71 Z736 71),(R (R Z5025 u78 78) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5858 u117 117),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7168 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4531,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z5322 u90 90),Z1054,Z1054⟩,⟨(R u111 Z2222 111),Z6220,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u1 Z392 1),Z4803,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5415 u90 90),Z1373,Z1373⟩,⟨(R u111 (R Z2452 u103 103) 111),(R Z6488 u116 116),(R u111 (R Z2452 u103 103) 111),(R u111 (R Z2452 u103 103) 111)⟩,Z3563⟩,⟨⟨Z577,(R (R Z4946 u78 78) u90 90),Z577,Z577⟩,⟨(R u1 Z1672 1),Z5776,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R Z6762 u116 116),Z2671,Z2671⟩,Z3828⟩,⟨⟨(R Z783 u32 32),(R Z5042 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5962,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R Z7562 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4614,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1108,(R Z5367 u90 90),Z1108,Z1108⟩,⟨Z2261,Z6318,Z2261,Z2261⟩,Z3352⟩,⟨⟨Z456,Z4869,Z456,Z456⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5499 u117 117),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u57 Z2509 57),(R Z6532 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨Z597,(R Z4968 u78 78),Z597,Z597⟩,⟨(R u100 Z1740 100),Z5802,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u126 Z2818 126),Z6889,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R Z5194 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6014,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u121 Z3046 121),(R (R Z7757 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4303 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),Z5272,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u7 Z305 7),(R Z4744 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z5387 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2313,Z6398,Z2313,Z2313⟩,Z3437⟩,⟨⟨Z522,Z4895,Z522,Z522⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5575,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2610 u116 116),Z6628,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3739⟩,⟨⟨Z663,(R Z5012 u78 78),Z663,Z663⟩,⟨(R u100 Z1793 100),Z5840,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2885,(R Z7072 u28 28),Z2885,Z2885⟩,Z4011⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4362,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),Z5306,(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z2183,Z6172,Z2183,Z2183⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4784 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5403 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2428 111),Z6448,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3506⟩,⟨⟨Z551,(R Z4932 u78 78),Z551,Z551⟩,⟨Z1594,Z5755,Z1594,Z1594⟩,⟨Z2656,Z6731,Z2656,Z2656⟩,Z3789⟩,⟨⟨(R u71 Z745 71),(R Z5030 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z7200 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4551,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5326 u90 90),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u111 Z2233 111),Z6236,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3319⟩,⟨⟨(R u65 Z421 65),Z4823,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6496 u28 28) u88 88),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3572⟩,⟨⟨Z582,(R (R Z4950 u78 78) u90 90),Z582,Z582⟩,⟨(R u65 Z1695 65),Z5780,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6791 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3833⟩,⟨⟨(R u96 Z801 96),(R Z5046 u78 78),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u104 Z1951 104),Z5974,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3018,(R Z7621 u116 116),Z3018,Z3018⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5371 u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2271,(R Z6342 u116 116),Z2271,Z2271⟩,Z3359⟩,⟨⟨Z470,Z4873,Z470,Z470⟩,⟨Z1447,Z5507,Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z6546 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩,⟨⟨Z609,(R Z4972 u78 78),Z609,Z609⟩,⟨Z1746,Z5806,Z1746,Z1746⟩,⟨Z2827,Z6893,Z2827,Z2827⟩,Z3881⟩,⟨⟨(R u65 Z856 65),(R Z5200 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6028,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u121 Z3056 121),(R Z7821 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4311 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z944 84),Z5279,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u121 Z2126 121),Z6118,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z316 7),(R Z4748 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5391 u90 90),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6408 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3447⟩,⟨⟨Z529,Z4901,Z529,Z529⟩,⟨(R Z1574 u32 32),Z5580,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2619,(R Z6648 u116 116),Z2619,Z2619⟩,Z3760⟩,⟨⟨Z705,(R Z5016 u78 78),Z705,Z705⟩,⟨(R Z1817 u103 103),Z5846,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u104 Z2907 104),Z7103,(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4391,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5311,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z2188,Z6184,Z2188,Z2188⟩,Z3259⟩,⟨⟨(R u71 Z361 71),(R Z4790 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5407 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u111 Z2437 111),Z6458,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3522⟩,⟨⟨Z559,(R Z4936 u78 78),Z559,Z559⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5759,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R Z2660 u116 116),Z6744,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3803⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5034 u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1897,Z5867,Z1897,Z1897⟩,⟨(R u121 Z2956 121),(R Z7253 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4095 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5332 u90 90),Z1079,Z1079⟩,⟨Z2245,(R Z6256 u28 28),Z2245,Z2245⟩,Z3326⟩,⟨⟨(R u65 Z428 65),Z4859,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,Z5476,Z1390,Z1390⟩,⟨(R u111 (R u104 Z2482 104) 111),(R Z6506 u88 88),(R u111 (R u104 Z2482 104) 111),(R u111 (R u104 Z2482 104) 111)⟩,Z3591⟩,⟨⟨Z588,(R Z4956 u78 78),Z588,Z588⟩,⟨(R u65 Z1704 65),(R Z5785 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6844 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3854⟩,⟨⟨Z811,(R Z5050 u78 78),Z811,Z811⟩,⟨(R u104 Z1963 104),(R Z5986 u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3022 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4215⟩⟩,⟨⟨⟨Z247,Z4691,Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5375 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2277 100),Z6356,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3382⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4883,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1484,Z5541,Z1484,Z1484⟩,⟨(R u121 Z2548 121),(R Z6566 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩,⟨⟨Z637,(R Z4976 u78 78),Z637,Z637⟩,⟨(R u100 Z1752 100),(R Z5813 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2839,(R Z6899 u116 116),Z2839,Z2839⟩,Z3885⟩,⟨⟨Z882,(R (R Z5204 u90 90) u117 117),Z882,Z882⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6046,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z3060 121),(R Z7851 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4283 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4294 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z5228,Z897,Z897⟩,⟨(R u57 Z2095 57),(R Z6062 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z292,(R (R Z4735 u78 78) u90 90),Z292,Z292⟩,⟨(R u7 Z1145 7),(R Z5380 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2282 100),Z6374,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3390⟩,⟨⟨Z503,Z4888,Z503,Z503⟩,⟨(R Z1496 u94 94),Z5549,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6594 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3718⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z5005 u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1757,Z5826,Z1757,Z1757⟩,⟨Z2869,(R (R Z6999 u28 28) u116 116),Z2869,Z2869⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4334,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z5296,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z327 71),Z4775,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5396 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),Z6424,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3472⟩,⟨⟨Z543,(R Z4923 u78 78),Z543,Z543⟩,⟨(R u96 Z1583 96),Z5738,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2631,Z6672,Z2631,Z2631⟩,Z3776⟩,⟨⟨(R u7 Z719 7),(R Z5021 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5855,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u57 Z2945 57),(R Z7133 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4058 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4515,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R Z5318 u90 90),Z1046,Z1046⟩,⟨Z2213,Z6208,Z2213,Z2213⟩,(R u126 Z3301 126)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4796 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1369,(R (R Z5412 u90 90) u117 117),Z1369,Z1369⟩,⟨(R u111 (R Z2448 u103 103) 111),Z6478,(R u111 (R Z2448 u103 103) 111),(R u111 (R Z2448 u103 103) 111)⟩,Z3547⟩,⟨⟨Z573,(R (R Z4943 u78 78) u90 90),Z573,Z573⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨Z2665,(R Z6753 u88 88),Z2665,Z2665⟩,Z3823⟩,⟨⟨(R Z779 u32 32),(R Z5039 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5954,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2961 121),(R Z7510 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4105 u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4599,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u30 Z1090 30),(R Z5338 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2254,Z6304,Z2254,Z2254⟩,Z3339⟩,⟨⟨Z447,Z4865,Z447,Z447⟩,⟨(R u96 Z1426 96),Z5492,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2493,(R (R Z6526 u88 88) u116 116),Z2493,Z2493⟩,Z3642⟩,⟨⟨Z593,(R Z4963 u78 78),Z593,Z593⟩,⟨Z1729,(R Z5798 u117 117),Z1729,Z1729⟩,⟨(R u126 Z2813 126),Z6886,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R Z5055 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),Z6002,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z7734 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4299 u90 90) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,Z5234,Z909,Z909⟩,⟨(R u121 Z2112 121),Z6078,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3120⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z4741 u78 78),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u71 Z1167 71),(R Z5384 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2288 100),Z6388,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3425⟩,⟨⟨Z517,Z4892,Z517,Z517⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5564,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2605,(R Z6622 u116 116),Z2605,Z2605⟩,Z3735⟩,⟨⟨(R u30 Z655 30),(R Z5009 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1788 u36 36),Z5835,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2876 u103 103),Z7038,(R Z2876 u103 103),(R Z2876 u103 103)⟩,Z3990⟩⟩,⟨⟨⟨Z35,Z4347,Z35,Z35⟩,⟨(R u84 Z1004 84),(R Z5303 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6164 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3211⟩,⟨⟨Z334,Z4779,Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5400 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2388 126),(R Z6442 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3501⟩,⟨⟨Z547,(R Z4929 u78 78),Z547,Z547⟩,⟨(R u96 Z1588 96),Z5745,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2651,(R Z6710 u116 116),Z2651,Z2651⟩,Z3784⟩,⟨⟨(R u71 Z739 71),(R Z5026 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1859 100),(R Z5859 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2949 121),Z7184,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4079 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4539 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u69 69),(R (R Z5323 u90 90) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u111 Z2226 111),(R Z6226 u116 116),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u1 Z398 1),Z4806,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5416 u90 90),Z1375,Z1375⟩,⟨(R u111 (R Z2453 u103 103) 111),Z6490,(R u111 (R Z2453 u103 103) 111),(R u111 (R Z2453 u103 103) 111)⟩,Z3564⟩,⟨⟨Z578,(R (R Z4947 u78 78) u90 90),Z578,Z578⟩,⟨(R u65 Z1689 65),Z5777,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,Z6775,Z2677,Z2677⟩,Z3829⟩,⟨⟨(R Z784 u32 32),(R (R Z5043 u78 78) u117 117),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5964,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4623,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1109,(R Z5368 u90 90),Z1109,Z1109⟩,⟨(R Z2264 u36 36),Z6328,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3353⟩,⟨⟨Z459,Z4870,Z459,Z459⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5500,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u57 Z2512 57),(R Z6538 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨Z598,(R Z4969 u78 78),Z598,Z598⟩,⟨(R u100 Z1741 100),(R Z5803 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2821 u117 117),(R Z6890 u88 88),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3868⟩,⟨⟨(R u65 Z851 65),(R Z5197 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6016,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u121 Z3047 121),(R (R Z7764 u28 28) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4306 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),Z5275,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2121 121),Z6102,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z306 7),(R Z4745 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5388 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6400,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3443⟩,⟨⟨Z523,Z4896,Z523,Z523⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5576,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2611,Z6632,Z2611,Z2611⟩,Z3756⟩,⟨⟨(R u30 Z664 30),(R Z5013 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1794 100),Z5841,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7078,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,Z4023⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4367,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5307 u117 117),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z2185,Z6174,Z2185,Z2185⟩,(R u111 Z3254 111)⟩,⟨⟨(R u7 Z339 7),(R Z4785 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1282 u90 90),(R (R Z5404 u90 90) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u111 Z2430 111),(R Z6450 u88 88),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3517⟩,⟨⟨Z553,(R (R Z4933 u78 78) u117 117),Z553,Z553⟩,⟨Z1605,Z5756,Z1605,Z1605⟩,⟨Z2657,Z6733,Z2657,Z2657⟩,Z3799⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5031 u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1877,(R Z5863 u117 117),Z1877,Z1877⟩,⟨(R u121 Z2953 121),Z7211,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4087 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4554,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,(R Z5329 u90 90),Z1076,Z1076⟩,⟨Z2239,Z6244,Z2239,Z2239⟩,Z3321⟩,⟨⟨(R u65 Z422 65),Z4824,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z5471,Z1387,Z1387⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R Z6498 u88 88),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,Z3574⟩,⟨⟨Z584,(R (R Z4951 u78 78) u90 90),Z584,Z584⟩,⟨(R u65 Z1698 65),Z5781,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z6802,Z2735,Z2735⟩,Z3835⟩,⟨⟨(R u96 Z803 96),(R (R Z5047 u78 78) u117 117),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u104 Z1954 104),Z5978,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3019 57),Z7622,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5372 u90 90),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2272,(R Z6344 u116 116),Z2272,Z2272⟩,Z3373⟩,⟨⟨Z481,Z4874,Z481,Z481⟩,⟨Z1461,Z5508,Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z6548 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3671⟩,⟨⟨Z615,(R Z4973 u78 78),Z615,Z615⟩,⟨(R u100 Z1749 100),Z5808,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2830,Z6894,Z2830,Z2830⟩,Z3882⟩,⟨⟨Z859,(R Z5201 u90 90),Z859,Z859⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6030,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u121 Z3057 121),Z7822,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4315,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),Z5280,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2128 121),(R Z6126 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z317 7),(R Z4749 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R Z5392 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6412 u28 28),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3454⟩,⟨⟨Z532,Z4902,Z532,Z532⟩,⟨(R Z1578 u32 32),(R Z5583 u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2620,Z6650,Z2620,Z2620⟩,Z3761⟩,⟨⟨(R u7 Z707 7),(R (R Z5017 u78 78) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5850,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2926 u88 88) u116 116),(R Z7105 u116 116),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4399,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5312,Z1023,Z1023⟩,⟨Z2189,Z6188,Z2189,Z2189⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z362 71),(R Z4792 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z5408 u90 90) u117 117),Z1341,Z1341⟩,⟨(R u111 Z2439 111),Z6464,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3524⟩,⟨⟨Z561,(R (R Z4937 u78 78) u90 90),Z561,Z561⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5760,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R Z2661 u116 116),(R Z6746 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3805⟩,⟨⟨Z758,(R Z5035 u78 78),Z758,Z758⟩,⟨Z1902,Z5868,Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R Z7288 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4098 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5333 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2246,Z6268,Z2246,Z2246⟩,Z3328⟩,⟨⟨(R u65 Z430 65),Z4861,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z5478,Z1391,Z1391⟩,⟨(R u111 Z2484 111),(R Z6508 u88 88),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3609⟩,⟨⟨Z589,(R Z4959 u78 78),Z589,Z589⟩,⟨Z1706,Z5786,Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6867 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3858⟩,⟨⟨(R u1 Z814 1),(R (R Z5051 u78 78) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1965 104),(R Z5988 u88 88),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3029 57),(R Z7676 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4219⟩⟩,⟨⟨⟨Z268,Z4698,Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5376 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2278,(R Z6358 u88 88),Z2278,Z2278⟩,Z3384⟩,⟨⟨(R Z490 u90 90),Z4884,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1485,Z5542,Z1485,Z1485⟩,⟨(R Z2556 u117 117),(R Z6568 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3708⟩,⟨⟨Z641,(R Z4977 u78 78),Z641,Z641⟩,⟨(R u100 Z1753 100),Z5814,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2850,Z6900,Z2850,Z2850⟩,Z3919⟩,⟨⟨Z884,(R Z5205 u90 90),Z884,Z884⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,Z3069,(R Z4286 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27808 ok27808)
