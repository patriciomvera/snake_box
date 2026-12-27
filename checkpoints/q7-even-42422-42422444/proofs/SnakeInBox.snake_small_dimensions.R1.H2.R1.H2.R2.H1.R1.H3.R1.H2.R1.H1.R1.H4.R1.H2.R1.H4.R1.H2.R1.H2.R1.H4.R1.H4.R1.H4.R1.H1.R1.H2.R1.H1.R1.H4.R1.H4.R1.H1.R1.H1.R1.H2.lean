import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s32845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726536) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 963886880570130516) (lf 127005875364007) (lf 127005875364007)) (node (lf 101553901350691461298487312) (lf 999917870841004054) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 62129856716849)) (node (node (lf 385031) (lf 123157517369440) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 981902372551442504) (lf 7449468967) (lf 7449468967)) (node (lf 6510288983) (lf 7674728336952530599984) (lf 6510288983) (lf 6510288983)) (lf 3162391)) (node (node (lf 10256777031044682629126) (lf 102266662355002) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155389082) (lf 7674701293364533772296) (lf 104466155389082) (lf 104466155389082)) (lf 123710025179345) (lf 3473749)) (node (node (lf 14966579355) (lf 7527109346167288709164) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745161) (lf 8560199054298754662412) (lf 57730333745161) (lf 57730333745161)) (lf 62129454243913) (lf 119856969080922))) (node (node (node (lf 2483101701) (lf 1035951066443415563) (lf 2483101701) (lf 2483101701)) (node (lf 792726454291169416) (lf 1053962171652587610) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107619411) (lf 8191147090228696973344) (lf 6107619411) (lf 6107619411)) (lf 811091)) (node (node (lf 1187857) (lf 1008922874964869204) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 8486457149184428113996) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232909840411) (lf 8191327250706466537534) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 85231410240267290920763402) (lf 119858982617178) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228259873) (lf 8560289124092278980616) (lf 4228259873) (lf 4228259873)) (lf 15772475619) (lf 3408225)) (node (node (lf 1008894837821505680) (lf 8486457131592242069548) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128657491869899) (lf 8191075026037589147668) (lf 128657491869899) (lf 128657491869899)) (lf 13355938164155175485482) (lf 12215189639))) (node (node (node (lf 1188989884648439812) (lf 11275534408) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 102816082649251) (lf 116560447045704) (lf 102816082649251) (lf 102816082649251)) (node (lf 119311307415701) (lf 8781541979780278698016) (lf 119311307415701) (lf 119311307415701)) (lf 7449862207)) (node (node (lf 11879456905) (lf 98967322066972) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 8855401042256591503444) (lf 12550840499) (lf 12550840499)) (node (lf 6510338139) (lf 8191291226307494019142) (lf 6510338139) (lf 6510338139)) (lf 3309873)) (node (node (lf 1286173) (lf 963886879764824148) (lf 1286173) (lf 1286173)) (node (lf 125358554316997) (lf 8781316788803793485836) (lf 125358554316997) (lf 125358554316997)) (lf 125909249589412) (lf 3309935)) (node (node (lf 8338730055520019054755) (lf 116560447832148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968211596) (lf 8191291198819703324692) (lf 114362968211596) (lf 114362968211596)) (lf 925741) (lf 12215287819))) (node (node (node (lf 81000834017446539126980612) (lf 1026915283241828396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1053968768856572006) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 8191327237512327004198) (lf 122610110881991) (lf 122610110881991)) (lf 3211529)) (node (node (lf 86321931657363) (lf 8412697168098940895260) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220161190) (lf 8412724223781565628506) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122610245099727) (lf 3260743)) (node (node (lf 87971467526284) (lf 954862088592457772) (lf 87971467526284) (lf 87971467526284)) (node (lf 40136939708425) (lf 7969732107153134878732) (lf 40136939708425) (lf 40136939708425)) (lf 128108608413863) (lf 3383707)) (node (node (lf 1026919682362613922) (lf 116560312827976) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13893198023) (lf 882802288551657494) (lf 13893198023) (lf 13893198023)) (lf 132507192090799) (lf 12214919240)))) (node (node (node (node (lf 155659) (lf 963886877550231636) (lf 155659) (lf 155659)) (node (lf 8486322024707362447494) (lf 1035944474608189524) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 132506252353741) (lf 8191210137324945391642) (lf 132506252353741) (lf 132506252353741)) (lf 13577312605488242360368)) (node (node (lf 81605370723245044590002182) (lf 1026922979823222842) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1008926169741606984) (lf 12819243183) (lf 12819243183)) (node (lf 5973385289) (lf 8781541988576371720240) (lf 5973385289) (lf 5973385289)) (lf 3293463)) (node (node (lf 88520954912905) (lf 117659825143894) (lf 88520954912905) (lf 88520954912905)) (node (lf 516155) (lf 8191237149027105013768) (lf 516155) (lf 516155)) (lf 123710025113761) (lf 3424599)) (node (node (lf 6509830175) (lf 8633913990591875072044) (lf 6509830175) (lf 6509830175)) (node (lf 1663051) (lf 8560262104693537964044) (lf 1663051) (lf 1663051)) (lf 7584161865) (lf 126454038577163))) (node (node (node (lf 1105927) (lf 1053968763756265483) (lf 1105927) (lf 1105927)) (node (lf 1044931881915957384) (lf 1053965470187470944) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14295916691) (lf 7674701306558673305632) (lf 14295916691) (lf 14295916691)) (lf 2023635)) (node (node (lf 5435957261) (lf 1080980469002928212) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 8634040108973627719756) (lf 132503030833321) (lf 132503030833321)) (node (lf 1558295504352788506) (lf 7969885260326791331908) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211559)) (node (node (lf 120407194837147) (lf 128655075639402) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 6051198665889813790732) (lf 5033746499) (lf 5033746499)) (lf 1876069) (lf 3539297)) (node (node (lf 2617548835) (lf 8486466138791496826924) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 7305676346494193844244) (lf 44535388921869) (lf 44535388921869)) (lf 129207851638955) (lf 126455112589414))) (node (node (node (lf 83572548509830) (lf 119858042962010) (lf 83572548509830) (lf 83572548509830)) (node (lf 1053937981860438178) (lf 125356540198984) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 117112082825364) (lf 8781587015776552484896) (lf 117112082825364) (lf 117112082825364)) (lf 210014103650366)) (node (node (lf 14027202705) (lf 918833290499686428) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 8634085149367948017748) (lf 12282388643) (lf 12282388643)) (node (lf 6510338079) (lf 8781623065464292442182) (lf 6510338079) (lf 6510338079)) (lf 3440955)) (node (node (lf 18143888187405) (lf 1008923975550238806) (lf 18143888187405) (lf 18143888187405)) (node (lf 98530627489893313900199942) (lf 936825693675896844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 61029942616103) (lf 3252619)) (node (node (lf 95119098552483) (lf 125356540854372) (lf 95119098552483) (lf 95119098552483)) (node (lf 6376005711) (lf 999883785980035094) (lf 6376005711) (lf 6376005711)) (lf 1957999) (lf 116560313245780))) (node (node (node (lf 112711552966797) (lf 12080840776) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470540) (lf 8412670162993851039802) (lf 96768634470540) (lf 96768634470540)) (node (lf 135804653068487) (lf 7674638261661448142890) (lf 135804653068487) (lf 135804653068487)) (lf 3326217)) (node (node (lf 117108525670547) (lf 100067102228524) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161190) (lf 8855464095949909688410) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1008928926708973726) (lf 3457353)) (node (node (lf 4228128799) (lf 1026919682630516780) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745223) (lf 7010555458514021908492) (lf 57730333745223) (lf 57730333745223)) (lf 135805726941351) (lf 3539327)) (node (node (lf 1324083581831888902) (lf 125356405981256) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 16040714439) (lf 1044931877552914454) (lf 16040714439) (lf 16040714439)) (lf 131407411994799) (lf 119858982346842)))) (node (node (node (node (lf 548883) (lf 1035944469373550603) (lf 548883) (lf 548883)) (node (lf 128104447402149) (lf 1008923976355545174) (lf 128104447402149) (lf 128104447402149)) (node (lf 1080987069898670284) (lf 6494019613846566944800) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175194321)) (node (node (lf 1695889) (lf 123155503644744) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 1053965465221333064) (lf 16040452267) (lf 16040452267)) (node (lf 123709622509721) (lf 8560262124484747264048) (lf 123709622509721) (lf 123709622509721)) (lf 3244315)) (node (node (lf 87971199090824) (lf 126455918166118) (lf 87971199090824) (lf 87971199090824)) (node (lf 105015911309471) (lf 8191246156226359771144) (lf 105015911309471) (lf 105015911309471)) (lf 15101206689) (lf 3440987)) (node (node (lf 88521357631641) (lf 1053936877918814252) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291233317385788735498) (lf 6493947549655459119124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132506789404841) (lf 100066028216348))) (node (node (node (lf 581639) (lf 100066028355612) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1080989266974998628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981902380739747986) (lf 7674728328156437577760) (lf 981902380739747986) (lf 981902380739747986)) (lf 1728691)) (node (node (lf 3288604689) (lf 1080981568514555990) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328744) (lf 8486511192379956658252) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 120410684874907) (lf 7969903274725300846660) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 120407194820755) (lf 125355600674888) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 7010429357724455305228) (lf 55531042054213) (lf 55531042054213)) (lf 6778560549) (lf 3309929)) (node (node (lf 11476967587) (lf 8486511174787770613804) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 7305703368091958116372) (lf 114912724082885) (lf 114912724082885)) (lf 129207784521898) (lf 100067101958188))) (node (node (node (lf 221195) (lf 128654135984234) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 1008918478931624012) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 8560289137286418513952) (lf 52232775720983) (lf 52232775720983)) (lf 3227907)) (node (node (lf 1812127763) (lf 1026919681556774940) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 8486484176279750525014) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054863) (lf 8191327257303536304202) (lf 6376054863) (lf 6376054863)) (lf 3440961)) (node (node (lf 88521223397525) (lf 1053965469382164576) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768159698950) (lf 6272613637970259607564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13208364209916567371814) (lf 3449251)) (node (node (lf 125905692565667) (lf 918836590645182522) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 936836688792256534) (lf 7449731147) (lf 7449731147)) (lf 61030076833839) (lf 125356406268004))) (node (node (node (lf 112161730035853) (lf 119858848268378) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288719403) (lf 8634103149472806371386) (lf 3288719403) (lf 3288719403)) (node (lf 1108004270019068102) (lf 7674737340853250474026) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3260685)) (node (node (lf 117110136316053) (lf 954857690277511212) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371814629402) (lf 8634112177562782056544) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1843297) (lf 3178833)) (node (node (lf 6375596059) (lf 837769597792239660) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874309) (lf 7969786150348663422988) (lf 57729796874309) (lf 57729796874309)) (lf 9076870068535266394278) (lf 126452897726475)) (node (node (lf 10847144907794593103878) (lf 954875283268862028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843434569) (lf 909834881834975254) (lf 62127843434569) (lf 62127843434569)) (lf 1080995317913600174) (lf 126456051843083)))) (node (node (node (node (lf 1335431) (lf 1035945568885194763) (lf 1335431) (lf 1335431)) (node (lf 97318121808009) (lf 1080981570393604182) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080987069898653840) (lf 7231916398394055458848) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16175145137)) (node (node (lf 1433759) (lf 1026932875427872844) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 1053968763756265544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311374647448) (lf 7674728344649111994430) (lf 119311374647448) (lf 119311374647448)) (lf 3375389)) (node (node (lf 118757994471560) (lf 12215189576) (lf 118757994471560) (lf 118757994471560)) (node (lf 105015575691422) (lf 8560226073697495678984) (lf 105015575691422) (lf 105015575691422)) (lf 7181492323) (lf 3277151)) (node (node (lf 123705863938193) (lf 8633995055385167888428) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314800843) (lf 8559982885914686996500) (lf 129207314800843) (lf 129207314800843)) (lf 131957033582760) (lf 1026906486007955484))) (node (node (node (lf 1122313) (lf 1080949682677350428) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 102266795786298) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531272257522401300) (lf 8781532972581023940640) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16577650871)) (node (node (lf 10805715085) (lf 1080987066072694880) (lf 10805715085) (lf 10805715085)) (node (lf 1080961228892078224) (lf 8043744303011894837332) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 120410617757850) (lf 8781587035567761784900) (lf 120410617757850) (lf 120410617757850)) (lf 3309867)) (node (node (lf 981871590655615122) (lf 954875282463555660) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14228750533) (lf 7674512144379207122956) (lf 14228750533) (lf 14228750533)) (lf 125909316706469) (lf 3506539)) (node (node (lf 12013854883) (lf 8855491092258906521644) (lf 12013854883) (lf 12013854883)) (node (lf 114362968260804) (lf 8781442893991406600212) (lf 114362968260804) (lf 114362968260804)) (lf 876621) (lf 1008900883591462956))) (node (node (node (lf 24740957921293) (lf 954857689203769388) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020251173) (lf 1053958873251922004) (lf 3020251173) (lf 3020251173)) (node (lf 12617996333166656897046) (lf 8191291207615796346916) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3482023)) (node (node (lf 12013756563) (lf 837769596718497820) (lf 12013756563) (lf 12013756563)) (node (lf 12148048020) (lf 8486529212276024311894) (lf 12148048020) (lf 12148048020)) (node (lf 123710025195727) (lf 8560289163674697580624) (lf 123710025195727) (lf 123710025195727)) (lf 3195205)) (node (node (lf 720662262378037388) (lf 100067639132204) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035945575865442438) (lf 7305631306099873546252) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 128108608643239) (lf 3187075)) (node (node (lf 125906229469349) (lf 1035930180957028410) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027448523) (lf 1071944679626637334) (lf 14027448523) (lf 14027448523)) (lf 7449927727) (lf 128654941151338))) (node (node (node (lf 647185) (lf 128654941290602) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 963886874261880904) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 8560262121186212380714) (lf 53332287348821) (lf 53332287348821)) (lf 3244303)) (node (node (lf 954862087250813074) (lf 1035922483570327596) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911211163) (lf 7969714090555602108424) (lf 105015911211163) (lf 105015911211163)) (lf 53332287299617) (lf 3342673)) (node (node (lf 10805829787) (lf 1035927981396901932) (lf 10805829787) (lf 10805829787)) (node (lf 57729259970569) (lf 7969876222341210996748) (lf 57729259970569) (lf 57729259970569)) (lf 9076870067985174806694) (lf 12215058567)) (node (node (lf 127005338443943) (lf 1026932877306921036) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750363153) (lf 1071965570347876374) (lf 53331750363153) (lf 53331750363153)) (lf 7584211049) (lf 117656804573256))))) (node (node (node (node (node (lf 155653) (lf 126450682888203) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 981901279079645268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101553901350691461298454544) (lf 7305631313796454940698) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7584161873)) (node (node (lf 385055) (lf 125356540624996) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 1008923970718318664) (lf 7449600047) (lf 7449600047)) (node (lf 5973401673) (lf 7969876242132420296752) (lf 5973401673) (lf 5973401673)) (lf 3211543)) (node (node (lf 1252047976952643590) (lf 12080971848) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 102816283967642) (lf 7305793433487435923464) (lf 102816283967642) (lf 102816283967642)) (lf 15101321433) (lf 3490133)) (node (node (lf 14966841503) (lf 7896044227642150830124) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527527676485877828) (lf 8560226075896518934540) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7047274569) (lf 123155503964256))) (node (node (node (lf 4630585349) (lf 1053965467167572064) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881915957412) (lf 1080983769416859738) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5839151123) (lf 8781442900588476366880) (lf 5839151123) (lf 5839151123)) (lf 811059)) (node (node (lf 1140957193) (lf 1026937273474383956) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 8855392030659290234956) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275530) (lf 8560262132181328658494) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211553)) (node (node (lf 85232590957989897410068490) (lf 123157517500512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 401441) (lf 666609712141336588) (lf 401441) (lf 401441)) (lf 15504007331) (lf 3440993)) (node (node (lf 1008894837821472912) (lf 8634031084182186917932) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1679437) (lf 8560009907512451268628) (lf 1679437) (lf 1679437)) (lf 131407411962059) (lf 11275395144))) (node (node (node (lf 1188989885118226438) (lf 112161461567564) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 129205167055019) (lf 117659958689864) (lf 129205167055019) (lf 129205167055019)) (node (lf 118761551708356) (lf 7969930276531855818784) (lf 118761551708356) (lf 118761551708356)) (lf 25636487262)) (node (node (lf 14026940553) (lf 810742501396021276) (lf 14026940553) (lf 14026940553)) (node (lf 12148170915) (lf 8265123246295321624660) (lf 12148170915) (lf 12148170915)) (node (lf 6510338135) (lf 8560226107782356140102) (lf 6510338135) (lf 6510338135)) (lf 3326257)) (node (node (lf 18143888236565) (lf 1008922876038611028) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 792710503452557324) (lf 1630279) (lf 1630279)) (lf 127558718357668) (lf 3342703)) (node (node (lf 1351717) (lf 117659959459926) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 8781587009179482718228) (lf 1695823) (lf 1695823)) (lf 827469) (lf 12080701512))) (node (node (node (lf 95118293082253) (lf 1080958478770372652) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 1080992565644099690) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653084887) (lf 8560262118987189125158) (lf 135804653084887) (lf 135804653084887)) (lf 3227913)) (node (node (lf 99516071190675) (lf 8486529180390187106332) (lf 99516071190675) (lf 99516071190675)) (node (lf 135252682399922) (lf 8486511200076538052698) (lf 135252682399922) (lf 135252682399922)) (lf 122610245099679) (lf 3293511)) (node (node (lf 1302559) (lf 963869287847215148) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 6494019602851450667020) (lf 48933703852103) (lf 48933703852103)) (lf 131407143526599) (lf 3408255)) (node (node (lf 1026919682631049378) (lf 117659824472136) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14966972619) (lf 891809487940616214) (lf 14966972619) (lf 14966972619)) (lf 132507192058063) (lf 112162400952396)))) (node (node (node (node (lf 286731) (lf 1008922873824018516) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 1053958873117704276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085556881) (lf 7969876230037792391194) (lf 123709085556881) (lf 123709085556881)) (lf 16175194345)) (node (node (lf 1187975) (lf 112160387203144) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1026940568519524424) (lf 16040468655) (lf 16040468655)) (node (lf 6510288969) (lf 7969930285327948841008) (lf 6510288969) (lf 6510288969)) (lf 3326231)) (node (node (lf 119307817394325) (lf 119858848399450) (lf 119307817394325) (lf 119307817394325)) (node (lf 516143) (lf 8560172030501967134728) (lf 516143) (lf 516143)) (lf 15101272273) (lf 3490135)) (node (node (lf 6509830173) (lf 954857684640268332) (lf 6509830173) (lf 6509830173)) (node (lf 58829979623499) (lf 8781623033578455236620) (lf 58829979623499) (lf 58829979623499)) (lf 13282160193960349040712) (lf 131951596986480))) (node (node (node (lf 73735) (lf 1080990361923141643) (lf 73735) (lf 73735)) (node (lf 1044931881915941000) (lf 1080987067951743072) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14698602707) (lf 7969849211738563002400) (lf 14698602707) (lf 14698602707)) (lf 2023603)) (node (node (lf 2214731785) (lf 981902376712224854) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 8855401037858544992332) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 8191246189211708604484) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 102814874558611) (lf 131953610522736) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 6124985642184786214924) (lf 1613893) (lf 1613893)) (lf 6778806309) (lf 3391845)) (node (node (lf 2885984291) (lf 8634040091381441675308) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 8781415872393642328084) (lf 42336231399437) (lf 42336231399437)) (lf 130857656139978) (lf 126455112318987))) (node (node (node (lf 92368641532038) (lf 123156577845344) (lf 92368641532038) (lf 92368641532038)) (node (lf 1053944579064430763) (lf 126456051843144) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 118761551593620) (lf 8191327234213792120864) (lf 118761551593620) (lf 118761551593620)) (lf 1974497)) (node (node (lf 7674638256168252833928) (lf 954862087518715932) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 8486529211176512684116) (lf 12282388627) (lf 12282388627)) (node (lf 6376087639) (lf 8560289158177139441734) (lf 6376087639) (lf 6376087639)) (lf 3522875)) (node (node (lf 1279039888305635348) (lf 1026938374059753558) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 98531217785703672605851654) (lf 1071933684510277644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273252903) (lf 3375481)) (node (node (lf 99517145063587) (lf 126456052482150) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449747535) (lf 792721498568917014) (lf 7449747535) (lf 7449747535)) (lf 7584211051) (lf 117659824873558))) (node (node (node (lf 94568470151309) (lf 112162266873932) (lf 94568470151309) (lf 94568470151309)) (node (lf 95119165653132) (lf 8855392020763685584954) (lf 95119165653132) (lf 95119165653132)) (node (lf 9076798002144061571270) (lf 7969786166841337839658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178765)) (node (node (lf 117110136283283) (lf 837764099965665324) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 8634112174264247173210) (lf 1531963) (lf 1531963)) (lf 1008928926708908190) (lf 3195211)) (node (node (lf 6375612447) (lf 1035926881885274156) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 7231916387398939181068) (lf 48933166964745) (lf 48933166964745)) (lf 131407143297191) (lf 12080701451)) (node (node (lf 10847144907794593103878) (lf 126455917625416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040845519) (lf 1071953475719790614) (lf 16040845519) (lf 16040845519)) (lf 1080995317913796814) (lf 123157517230176)))) (node (node (node (node (lf 548899) (lf 1008923973335646294) (lf 548899) (lf 548899)) (node (lf 97318121824393) (lf 1026938374865059926) (lf 97318121824393) (lf 97318121824393)) (node (lf 1008921229322190992) (lf 7969759139746015428640) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16175194289)) (node (node (lf 1302663) (lf 125354526933064) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 1035953265466703944) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493337) (lf 8781623053369664536624) (lf 123709622493337) (lf 123709622493337)) (lf 3277083)) (node (node (lf 972865490711117960) (lf 128654941421674) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015844192430) (lf 8560181037701221892104) (lf 105015844192430) (lf 105015844192430)) (lf 1013431976446263456) (lf 3473755)) (node (node (lf 123705863954589) (lf 1080958476085690412) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416455883) (lf 7010456383720266088468) (lf 120410416455883) (lf 120410416455883)) (lf 132506789388457) (lf 85770967253020))) (node (node (node (lf 1122439) (lf 963856092365504540) (lf 1122439) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 1053968768722354278) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 7969876233336327274528) (lf 48933972254741) (lf 48933972254741)) (lf 135255098540210)) (node (node (lf 5436088337) (lf 1008926173499752538) (lf 5436088337) (lf 5436088337)) (node (lf 8855234388183685070992) (lf 8634085144969901506636) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122060489244874) (lf 7969930296323065118788) (lf 122060489244874) (lf 122060489244874)) (lf 3162411)) (node (node (lf 120409073901723) (lf 126455112319048) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 7231790286609372577804) (lf 55531042086981) (lf 55531042086981)) (lf 13134550210374361710628) (lf 3391851)) (node (node (lf 12013838499) (lf 8634085127377715462188) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 7674638249566820237332) (lf 114912724082829) (lf 114912724082829)) (lf 1071985919098699946) (lf 954857688062918700))) (node (node (node (lf 352267) (lf 98967590469676) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1080976072969683020) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106488855) (lf 7969759141945038684196) (lf 48934106488855) (lf 48934106488855)) (lf 3252619)) (node (node (lf 10403094675) (lf 1035926880811532316) (lf 10403094675) (lf 10403094675)) (node (lf 12148162724) (lf 8634058128869695373398) (lf 12148162724) (lf 12148162724)) (node (lf 6376054815) (lf 8191327260602071187536) (lf 6376054815) (lf 6376054815)) (lf 3522881)) (node (node (lf 88521223397517) (lf 1035953269895905380) (lf 88521223397517) (lf 88521223397517)) (node (lf 117661570228358) (lf 6493974566855176880140) (lf 117661570228358) (lf 117661570228358)) (lf 13208337187768711561254) (lf 3473785)) (node (node (lf 125906229436579) (lf 954865387664212026) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989319) (lf 972865486348091414) (lf 6375989319) (lf 6375989319)) (lf 7449960527) (lf 126455917895782))) (node (node (node (lf 139275) (lf 123157383151712) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 8855464078357723643962) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568621101254) (lf 8781541985277836836906) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3293453)) (node (node (lf 117110136348821) (lf 963864889532268588) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814563866) (lf 8855473108646722584676) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 53332690018385) (lf 3211601)) (node (node (lf 4228112407) (lf 100067101442092) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 8560081960708442816524) (lf 44535120437257) (lf 44535120437257)) (lf 8781695141208057757862) (lf 11275534471)) (node (node (lf 100616656707747) (lf 963882482523619404) (lf 100616656707747) (lf 100616656707747)) (node (lf 53331750395977) (lf 936856480001851414) (lf 53331750395977) (lf 53331750395977)) (lf 1080995317645164718) (lf 131953610252400)))) (node (node (node (node (lf 1335443) (lf 1053959967663112203) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 1008926175378800730) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728595) (lf 7305703374689027883040) (lf 1728595) (lf 1728595)) (lf 132506789224625)) (node (node (lf 1695903) (lf 1053954473192144972) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 1080990361923141704) (lf 1450033) (lf 1450033)) (node (lf 123159866687640) (lf 7674737351848366751806) (lf 123159866687640) (lf 123159866687640)) (lf 3391773)) (node (node (lf 972865490711117960) (lf 112162401222732) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 860289795624386718) (lf 8191327221019652587528) (lf 860289795624386718) (lf 860289795624386718)) (lf 15504023779) (lf 3318163)) (node (node (lf 123705863905425) (lf 8855355984270085161004) (lf 123705863905425) (lf 123705863905425)) (node (lf 119860593524939) (lf 7231844334202947633172) (lf 119860593524939) (lf 119860593524939)) (lf 131957033566376) (lf 1035913685262712860))) (node (node (node (lf 1188959098322862084) (lf 94569275523116) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102815948431523) (lf 1008908583326974010) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307530437) (lf 7674737335355692335136) (lf 119311307530437) (lf 119311307530437)) (lf 135805122822326)) (node (node (lf 11879456909) (lf 1035953268822163556) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 8265105231896812109908) (lf 1466419) (lf 1466419)) (node (lf 999919527894007962) (lf 8191327254005001420868) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178801)) (node (node (lf 981886983952629915) (lf 963882481718313036) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 15302492357) (lf 7969660049559096819724) (lf 15302492357) (lf 15302492357)) (lf 128108474179749) (lf 3162479)) (node (node (lf 15235080355) (lf 102266796671034) (lf 15235080355) (lf 15235080355)) (node (lf 936861435992506508) (lf 7305793440084505690132) (lf 936861435992506508) (lf 936861435992506508)) (lf 876589) (lf 1035922479140667403))) (node (node (node (lf 24740957888517) (lf 963864888458526764) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055082509) (lf 1026940574022533210) (lf 26941055082509) (lf 26941055082509)) (node (lf 12617969311018801217558) (lf 8781587017975575740452) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3514795)) (node (node (lf 14161240211) (lf 100066027700252) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 8634103164865969160278) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195679) (lf 8560289168072744091736) (lf 123710025195679) (lf 123710025195679)) (lf 3162439)) (node (node (lf 87971467575444) (lf 837768498280611884) (lf 87971467575444) (lf 87971467575444)) (node (lf 44535120453701) (lf 7674566187574735667212) (lf 44535120453701) (lf 44535120453701)) (lf 131407277777095) (lf 3219847)) (node (node (lf 125906229502117) (lf 1053944579466543162) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027448519) (lf 792726996127137814) (lf 14027448519) (lf 14027448519)) (lf 110620845065368920025317422) (lf 128654940913675))) (node (node (node (lf 253963) (lf 131953476173936) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1008922871206674504) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 8781623050071129653290) (lf 48934106603593) (lf 48934106603593)) (lf 3260687)) (node (node (lf 954862087519248530) (lf 1053936882079842348) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 102816351084699) (lf 8191075019440519381000) (lf 102816351084699) (lf 102816351084699)) (lf 1585320401457315920) (lf 3375445)) (node (node (lf 12819112095) (lf 1053942379906416684) (lf 12819112095) (lf 12819112095)) (node (lf 57730333810761) (lf 7674737324360576057356) (lf 57730333810761) (lf 57730333810761)) (lf 1908841) (lf 10201653320)) (node (node (lf 127005875314855) (lf 1035940076561678412) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843385361) (lf 936859778536783894) (lf 62127843385361) (lf 62127843385361)) (lf 7584211025) (lf 119855827861576))))) (node (node (node (node (node (lf 286725) (lf 1035940071326973963) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 1008922876843917396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 123709085573325) (lf 6494019610548032061466) (lf 123709085573325) (lf 123709085573325)) (lf 7584161841)) (node (node (lf 647199) (lf 128655075508330) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1026938369496236104) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 7674737344151785357360) (lf 53332287332425) (lf 53332287332425)) (lf 3227927)) (node (node (lf 1252047977422446598) (lf 112162267005004) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 855786745484361882) (lf 7674728314962298044424) (lf 855786745484361882) (lf 855786745484361882)) (lf 123710025179297) (lf 3539285)) (node (node (lf 999903581619609754) (lf 8264979109117012951084) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 99135754527523827993837576) (lf 8781587004781436207116) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7584161893) (lf 125354527219812))) (node (node (node (lf 1409392645) (lf 1035953267681312868) (lf 1409392645) (lf 1409392645)) (node (lf 8560081976655523119240) (lf 1026943872423198816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14430150867) (lf 7231979448788838760480) (lf 14430150867) (lf 14430150867)) (lf 679987)) (node (node (lf 2214731789) (lf 1035944472729141332) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849705) (lf 8043744298613848326220) (lf 132503030849705) (lf 132503030849705)) (node (lf 1558297154224275482) (lf 8560289153779092930622) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195173)) (node (node (lf 87421711769747) (lf 125356540756068) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926021586976) (lf 5682263784414951669772) (lf 175926021586976) (lf 175926021586976)) (lf 15772442787) (lf 3490145)) (node (node (lf 1008894837687255184) (lf 8043744281021662281772) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 44535388921925) (lf 8781370836397368541204) (lf 44535388921925) (lf 44535388921925)) (lf 131407411962027) (lf 116559507939412))) (node (node (node (lf 92919001391241) (lf 116559508078676) (lf 92919001391241) (lf 92919001391241)) (node (lf 129205167022243) (lf 119858981978184) (lf 129205167022243) (lf 129205167022243)) (node (lf 118761551708308) (lf 8191291205416773091360) (lf 118761551708308) (lf 118761551708308)) (lf 25636487230)) (node (node (lf 11879587985) (lf 100067639001116) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 8855419056655101018196) (lf 12148170899) (lf 12148170899)) (node (lf 53332690001951) (lf 8191327255104513048646) (lf 53332690001951) (lf 53332690001951)) (lf 3359035)) (node (node (lf 18143888236557) (lf 1026937274548125780) (lf 18143888236557) (lf 18143888236557)) (node (lf 47833655337027) (lf 882782497342144524) (lf 47833655337027) (lf 47833655337027)) (lf 1892455) (lf 3457393)) (node (node (lf 1315075282931302404) (lf 119858982715482) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5436465227) (lf 8560262109091584475156) (lf 5436465227) (lf 5436465227)) (lf 827437) (lf 112162266251271))) (node (node (node (lf 112710479126669) (lf 12215287960) (lf 112710479126669) (lf 112710479126669)) (node (lf 792728653582860428) (lf 1026922976333332538) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415303) (lf 7231916403891613597738) (lf 135804250415303) (lf 135804250415303)) (lf 3260681)) (node (node (lf 117108257235091) (lf 8855464061865049227292) (lf 117108257235091) (lf 117108257235091)) (node (lf 135252212596902) (lf 8486529214475047567450) (lf 135252212596902) (lf 135252212596902)) (lf 1008928926708973774) (lf 3342663)) (node (node (lf 2214846491) (lf 981883686356729900) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874311) (lf 7969759128750899150860) (lf 57729796874311) (lf 57729796874311)) (lf 131407143526567) (lf 3441023)) (node (node (lf 1026919682631073957) (lf 119858847760456) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16040714443) (lf 936845484885409814) (lf 16040714443) (lf 16040714443)) (lf 132507192058031) (lf 116560447463508)))) (node (node (node (node (lf 548875) (lf 1026937272333533268) (lf 548875) (lf 548875)) (node (lf 97318121824421) (lf 1080980470881976404) (lf 97318121824421) (lf 97318121824421)) (node (lf 132505178579089) (lf 8191327230915257237530) (lf 132505178579089) (lf 132505178579089)) (lf 132507192074449)) (node (node (lf 1302673) (lf 116558433779784) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1053962166686400584) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509781) (lf 8781587024572645507120) (lf 123709622509781) (lf 123709622509781)) (lf 3162395)) (node (node (lf 119307280490633) (lf 123157383282784) (lf 119307280490633) (lf 119307280490633)) (node (lf 516127) (lf 7674737322161552801800) (lf 516127) (lf 516127)) (lf 123709622460577) (lf 3359067)) (node (node (lf 6509830161) (lf 1026915279751938092) (lf 6509830161) (lf 6509830161)) (node (lf 99739700883462732043010058) (lf 792714901499068436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132506789404901) (lf 92369446821916))) (node (node (node (lf 188423) (lf 92369446961180) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1035953270701211748) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 8191210140623480274976) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 3288473609) (lf 1008923974476496982) (lf 3288473609) (lf 3288473609)) (node (lf 132503030800529) (lf 8634058123372137234508) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610245066907) (lf 8560181070686570725444) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 120407060603027) (lf 116559507521608) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734143692867) (lf 6272559594774731063308) (lf 46734143692867) (lf 46734143692867)) (lf 7047258181) (lf 3457383)) (node (node (lf 2886000675) (lf 8634058105779951190060) (lf 2886000675) (lf 2886000675)) (node (lf 5436448837) (lf 7010555462912068419604) (lf 5436448837) (lf 5436448837)) (lf 130857656139946) (lf 131952670539787))) (node (node (node (lf 92369178402950) (lf 125355601100900) (lf 92369178402950) (lf 92369178402950)) (node (lf 1053944578930204834) (lf 128655075131464) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1761367) (lf 8560262115688654241824) (lf 1761367) (lf 1761367)) (lf 1966304)) (node (node (lf 1204243) (lf 963869286773473308) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 8634103163766457532500) (lf 12550824099) (lf 12550824099)) (node (lf 52232909938719) (lf 8781650087062056714310) (lf 52232909938719) (lf 52232909938719)) (lf 3350935)) (node (node (lf 1279039888305635340) (lf 1053962170847281242) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98531217821732469624815622) (lf 7305604284502109274124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 61029808136231) (lf 3408249)) (node (node (lf 125905424130211) (lf 128655075737706) (lf 125905424130211) (lf 125905424130211)) (node (lf 5302214727) (lf 882793492458504214) (lf 5302214727) (lf 5302214727)) (lf 7584211047) (lf 119858848129114))) (node (node (node (lf 112160656195725) (lf 116560313385044) (lf 112160656195725) (lf 112160656195725)) (node (lf 96768634421388) (lf 8412679170193105797178) (lf 96768634421388) (lf 96768634421388)) (node (lf 999917878962176198) (lf 7969849217236121141290) (lf 999917878962176198) (lf 999917878962176198)) (lf 3195149)) (node (node (lf 99516339658901) (lf 94569274867756) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 8486529217773582450784) (lf 34638576050203) (lf 34638576050203)) (lf 1008928926440472734) (lf 3293515)) (node (node (lf 2080595991) (lf 1053941280394788908) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 7305703363693911605260) (lf 57729259986953) (lf 57729259986953)) (lf 135805189808295) (lf 9060286475)) (node (node (lf 1324114368157466630) (lf 128654940913736) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8781650092566125297862) (lf 882809985133166614) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1080995317913796782) (lf 125356540485732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026938371845161046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289447) (lf 1035945574119817302) (lf 128104984289447) (lf 128104984289447)) (node (lf 1080978823360118928) (lf 8781415878990712094752) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507191877809)) (node (node (lf 1433735) (lf 128653061865544) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1053967664244621384) (lf 16040452263) (lf 16040452263)) (node (lf 123159866687700) (lf 8560289146082511536176) (lf 123159866687700) (lf 123159866687700)) (lf 3293467)) (node (node (lf 118757994471572) (lf 131953476305008) (lf 118757994471572) (lf 118757994471572)) (node (lf 105015844192414) (lf 7969930263337716285448) (lf 105015844192414) (lf 105015844192414)) (lf 1859683) (lf 3490139)) (node (node (lf 88521223381137) (lf 8265060173910305767468) (lf 88521223381137) (lf 88521223381137)) (node (lf 129206509478091) (lf 7305604288900155785236) (lf 129206509478091) (lf 129206509478091)) (lf 131957033582820) (lf 954848891969896476))) (node (node (node (lf 1368199) (lf 1026906487148806172) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 1080990366486626406) (lf 96218878664867) (lf 96218878664867)) (node (lf 1531272257522516036) (lf 8191237162221244547104) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16577781975)) (node (node (lf 5436219409) (lf 1026943870544150624) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 8634103159368411021388) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122060489244826) (lf 8191291225207982391364) (lf 122060489244826) (lf 122060489244826)) (lf 3195179)) (node (node (lf 120409073868947) (lf 128654135607368) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 7305577262904345001996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108474425541) (lf 3441003)) (node (node (lf 15235063971) (lf 8634103141776224976940) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 7969786154746709934100) (lf 112713566560397) (lf 112713566560397)) (lf 925803) (lf 963864887317676076))) (node (node (node (lf 614411) (lf 100067102097452) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1008922876978135124) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 7969786163542802956324) (lf 52232641372183) (lf 52232641372183)) (lf 3318163)) (node (node (lf 12013707411) (lf 1053941279321047068) (lf 12013707411) (lf 12013707411)) (node (lf 12148162708) (lf 8412724221582542372950) (lf 12148162708) (lf 12148162708)) (node (lf 105784551419033653416149022) (lf 8560262142076933308496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567)) (node (node (lf 86322065875085) (lf 1080989266169692260) (lf 86322065875085) (lf 86322065875085)) (node (lf 126457663250566) (lf 7010483400919983849484) (lf 126457663250566) (lf 126457663250566)) (lf 13208364209916567142438) (lf 3506553)) (node (node (lf 99517413531813) (lf 1008908583192756282) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449731143) (lf 999887084514967574) (lf 7449731143) (lf 7449731143)) (lf 7449960495) (lf 126455917625355))) (node (node (node (lf 253969) (lf 125356406407268) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 963882476215304264) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951430) (lf 7674755355251759988778) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162383)) (node (node (lf 810733705035423890) (lf 981879288041783340) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1414162721943142426) (lf 8855491123045232099428) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 53332690018337) (lf 3244369)) (node (node (lf 6375596055) (lf 918834391085056044) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745221) (lf 8781442889593360089100) (lf 57730333745221) (lf 57730333745221)) (lf 9076843046387410583718) (lf 94568201642028)) (node (node (lf 127004935774371) (lf 981896881033134156) (lf 127004935774371) (lf 127004935774371)) (node (lf 62127843418185) (lf 1071964470836232214) (lf 62127843418185) (lf 62127843418185)) (lf 1076488969238724782) (lf 1035930175722176523)))) (node (node (node (node (lf 10872832134) (lf 1035947767908483083) (lf 10872832134) (lf 10872832134)) (node (lf 128104447385737) (lf 1026940573888315482) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167571) (lf 7674638256163890004000) (lf 5839167571) (lf 5839167571)) (lf 16174948529)) (node (node (lf 1695919) (lf 1080976070956417100) (lf 1695919) (lf 1695919)) (node (lf 62125695672337) (lf 1080992560946430024) (lf 62125695672337) (lf 62125695672337)) (node (lf 123159866671256) (lf 7969903271426765963326) (lf 123159866671256) (lf 123159866671256)) (lf 3440925)) (node (node (lf 1269787) (lf 116560447733844) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 8560262102494514708488) (lf 516145) (lf 516145)) (lf 15772459235) (lf 3342687)) (node (node (lf 725166411895472272) (lf 8043735273822407524396) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 128656686547147) (lf 7305631310497920057364) (lf 128656686547147) (lf 128656686547147)) (lf 1925227) (lf 1035913683047514123))) (node (node (node (lf 9740205138888510980100) (lf 12080971928) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 1035930181091246138) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311307530389) (lf 7969885240535582031904) (lf 119311307530389) (lf 119311307530389)) (lf 860249)) (node (node (lf 14026940557) (lf 1080989265095950436) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 8412679184486756958292) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 8560262135479863541828) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 981886983818403986) (lf 1026932876501614668) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15302557893) (lf 8191020978444014092300) (lf 15302557893) (lf 15302557893)) (lf 127558718603460) (lf 3244399)) (node (node (lf 12013887651) (lf 12215287880) (lf 12013887651) (lf 12013887651)) (node (lf 114362968260748) (lf 7674737328758622568468) (lf 114362968260748) (lf 114362968260748)) (lf 925797) (lf 12215287815))) (node (node (node (lf 80999653353768227677749252) (lf 981879286968041516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1053967669344944228) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110882003) (lf 8191327236412815376420) (lf 122610110882003) (lf 122610110882003)) (lf 3383707)) (node (node (lf 945853788618653843) (lf 1026906483658915868) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 135802505322663) (lf 8855464093750886432854) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025162959) (lf 8781650096957661364312) (lf 123710025162959) (lf 123710025162959)) (lf 3211591)) (node (node (lf 87971467575436) (lf 98967589814316) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933166964805) (lf 7969714092754625363980) (lf 48933166964805) (lf 48933166964805)) (lf 131407277777063) (lf 3416479)) (node (node (lf 810742502202319010) (lf 1080966177230815290) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14966989007) (lf 1071950177184858134) (lf 14966989007) (lf 14966989007)) (lf 132507192090855) (lf 131953476034672))) (node (node (node (lf 385035) (lf 102266796441658) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1026937269984591944) (lf 7449468971) (lf 7449468971)) (node (lf 5973401685) (lf 7969849220534656024624) (lf 5973401685) (lf 5973401685)) (lf 3293455)) (node (node (lf 954862087519273109) (lf 1080958479844114476) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 104466155454634) (lf 7231979435594699227144) (lf 104466155454634) (lf 104466155454634)) (lf 1585320401457315872) (lf 3391829)) (node (node (lf 14966595743) (lf 1080963977670688812) (lf 14966595743) (lf 14966595743)) (node (lf 48933703852041) (lf 7969885229540465754124) (lf 48933703852041) (lf 48933703852041)) (lf 7047274597) (lf 116558434197588)) (node (node (lf 100617059360931) (lf 1053954475071193164) (lf 100617059360931) (lf 100617059360931)) (node (lf 101553310987325458780586000) (lf 1044949469739221014) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 62129856913489) (lf 123154362794056))))) (node (node (node (node (node (lf 548869) (lf 1080976068271767563) (lf 548869) (lf 548869)) (node (lf 8486322021408760414342) (lf 1026937275353432148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132505178595533) (lf 7969849208440028119066) (lf 132505178595533) (lf 132505178595533)) (lf 62129454063665)) (node (node (lf 647215) (lf 131953610391664) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 1053959967663112264) (lf 11879702695) (lf 11879702695)) (node (lf 6510288981) (lf 7969885249331675054128) (lf 6510288981) (lf 6510288981)) (lf 3277079)) (node (node (lf 10256777031044682629126) (lf 116560313516116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 7969876220142187741192) (lf 1564735) (lf 1564735)) (lf 15101321425) (lf 3359063)) (node (node (lf 1318945) (lf 8486340038001930223660) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485861384) (lf 8191327223218675843084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7047258185) (lf 126454038847590))) (node (node (node (lf 4630618117) (lf 1035953265466703883) (lf 4630618117) (lf 4630618117)) (node (lf 1044928033423917192) (lf 1035951071677956192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14698586323) (lf 7305766425083811184672) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 3288473613) (lf 1053958871238656084) (lf 3288473613) (lf 3288473613)) (node (lf 97318390276241) (lf 8486466156383682871372) (lf 97318390276241) (lf 97318390276241)) (node (lf 1558297154224209946) (lf 7674737355146901635140) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162407)) (node (node (lf 102815008792731) (lf 126456052383846) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 5903624713299868942348) (lf 4765294659) (lf 4765294659)) (lf 1053968771944571042) (lf 3514795)) (node (node (lf 1335331) (lf 8412679162496524402732) (lf 1335331) (lf 1335331)) (node (lf 5436448843) (lf 6494019607249497178132) (lf 5436448843) (lf 5436448843)) (lf 131407411765419) (lf 117659019567190))) (node (node (node (lf 756688309946753158) (lf 117659019706454) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 837765199746654370) (lf 123157516910664) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 972894631594852500) (lf 8560226086891635212320) (lf 972894631594852500) (lf 972894631594852500)) (lf 25636356158)) (node (node (lf 14027071633) (lf 98966516072476) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 8486511196778003169364) (lf 12550856883) (lf 12550856883)) (node (lf 6510338127) (lf 8560262136579375169606) (lf 6510338127) (lf 6510338127)) (lf 3391803)) (node (node (lf 15944730714125) (lf 981902377785966678) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 909804095509020684) (lf 56630687899719) (lf 56630687899719)) (lf 61029942616135) (lf 3482023)) (node (node (lf 10773348923200854310916) (lf 123157517598816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465223) (lf 855768595756695574) (lf 5436465223) (lf 5436465223)) (lf 630829) (lf 112162266734668))) (node (node (node (lf 112711552868493) (lf 102266662223930) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470564) (lf 7896125300132025040954) (lf 96768634470564) (lf 96768634470564)) (node (lf 122609976631495) (lf 7305703380186586021930) (lf 122609976631495) (lf 122609976631495)) (lf 3293449)) (node (node (lf 99516339626131) (lf 98967590600748) (lf 99516339626131) (lf 99516339626131)) (node (lf 135252682399910) (lf 8634103167064992415834) (lf 135252682399910) (lf 135252682399910)) (lf 8265145767599913156766) (lf 3408201)) (node (node (lf 2214846487) (lf 1008905284121002028) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 8781415867995595816972) (lf 44535120453641) (lf 44535120453641)) (lf 127008828350631) (lf 3506559)) (node (node (lf 1368103) (lf 123157382692936) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 972874282441244694) (lf 14966972615) (lf 14966972615)) (lf 131407411994831) (lf 117659959091286)))) (node (node (node (node (lf 286739) (lf 1035944471588290644) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 981902378591273046) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353681) (lf 8191093047033168429088) (lf 132506252353681) (lf 132506252353681)) (lf 132507192074417)) (node (node (lf 1433745) (lf 117657945423944) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1026943867054456904) (lf 12819226795) (lf 12819226795)) (node (lf 119311441764505) (lf 8191327243009885143088) (lf 119311441764505) (lf 119311441764505)) (lf 3195163)) (node (node (lf 119307817394313) (lf 125356406538340) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911309487) (lf 7969885227341442498568) (lf 105015911309487) (lf 105015911309487)) (lf 15101272225) (lf 3391835)) (node (node (lf 10625756950164884652048) (lf 1035922479140896812) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291179273090748661770) (lf 5903651739295679725588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 128108608659625) (lf 98966516588572))) (node (node (node (lf 319495) (lf 98966516727836) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1053967669210726500) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 8560145022098342395936) (lf 14698569875) (lf 14698569875)) (lf 1859763)) (node (node (lf 5435957257) (lf 1026938372986011734) (lf 5435957257) (lf 5435957257)) (node (lf 797232803100295312) (lf 8855419052257054507084) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610245001371) (lf 8781541999571487998020) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 120409073885339) (lf 117659019165768) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412161093) (lf 6493920523659648335884) (lf 46734412161093) (lf 46734412161093)) (lf 57731139018789) (lf 3228009)) (node (node (lf 11208532131) (lf 8412724198492798189612) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 7231916391796985692180) (lf 44535388872717) (lf 44535388872717)) (lf 130857655943338) (lf 98967589584903))) (node (node (node (lf 106507) (lf 126455112728678) (lf 106507) (lf 106507)) (node (lf 1053944579064422562) (lf 131953610063944) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 52232775721031) (lf 8781623044573571514400) (lf 52232775721031) (lf 52232775721031)) (lf 3187075)) (node (node (lf 1543675923) (lf 1008905283047260188) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8412697199984778100822) (lf 12550824083) (lf 12550824083)) (node (lf 6376087583) (lf 8781587038866296668234) (lf 6376087583) (lf 6376087583)) (lf 3408193)) (node (node (lf 1279038238836817932) (lf 1026943871617892448) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217821735768226848774) (lf 7969687071156861091852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13208364209916567371846) (lf 3424633)) (node (node (lf 99517413499043) (lf 131953610621040) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989323) (lf 891800691847462934) (lf 6375989323) (lf 6375989323)) (lf 7449960551) (lf 123157383012448))) (node (node (node (lf 112161729937549) (lf 117659825012822) (lf 112161729937549) (lf 112161729937549)) (node (lf 1433647) (lf 8486529196882861523002) (lf 1433647) (lf 1433647)) (node (lf 1108007568621101266) (lf 7969876238833885413418) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3244301)) (node (node (lf 117108525703317) (lf 918828893258481708) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414164371814629418) (lf 8634103170363527299168) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1004422578034032798) (lf 3342667)) (node (node (lf 4228112411) (lf 1080962878159061036) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 7674638245168773726220) (lf 48933703852101) (lf 48933703852101)) (lf 9076870068535266394310) (lf 116557292929035)) (node (node (lf 1324114368627269638) (lf 131953475846216) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1712209) (lf 999903577189629974) (lf 1712209) (lf 1712209)) (lf 8855513644349823500462) (lf 126456052113510)))) (node (node (node (node (lf 1204359) (lf 1035945571099918422) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 1053959972629332054) (lf 128104447402121) (lf 128104447402121)) (node (lf 1080987069898670224) (lf 7010555469509138186272) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16175145169)) (node (node (lf 1695879) (lf 1008918476918358092) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1080989262411497544) (lf 16040583343) (lf 16040583343)) (node (lf 1008925627905638552) (lf 7305793463174249873470) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3326235)) (node (node (lf 118757524668552) (lf 102266796572730) (lf 118757524668552) (lf 118757524668552)) (node (lf 105015844126878) (lf 8191291192222633558024) (lf 105015844126878) (lf 105015844126878)) (lf 6913040483) (lf 3539291)) (node (node (lf 123705863938201) (lf 8412634126500250615852) (lf 123705863938201) (lf 123705863938201)) (node (lf 129207314784459) (lf 7674539170375017906196) (lf 129207314784459) (lf 129207314784459)) (lf 128108541542568) (lf 963856091224653852))) (node (node (node (lf 1630343) (lf 1053928084913078300) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 1080992565509881962) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531272257522515988) (lf 8560172043696106668064) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16577781943)) (node (node (lf 9731940489) (lf 1053965468308422752) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026295952) (lf 8855464088253328293964) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122060489179290) (lf 8560226106682844512324) (lf 122060489179290) (lf 122060489179290)) (lf 3244331)) (node (node (lf 837756402579759250) (lf 131952670539848) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125908377247941) (lf 7453151215494289850380) (lf 125908377247941) (lf 125908377247941)) (lf 128108474425509) (lf 3457387)) (node (node (lf 11476983971) (lf 8855464070661142249516) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 8560081965106489327636) (lf 114912724033677) (lf 114912724033677)) (lf 876645) (lf 981879285827190828))) (node (node (node (lf 1155085) (lf 94568201125932) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1026937275487649876) (lf 24741897609229) (lf 24741897609229)) (node (lf 12617996333166656897094) (lf 7674701308757696561188) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3350935)) (node (node (lf 14161191059) (lf 1080962877085319196) (lf 14161191059) (lf 14161191059)) (node (lf 99517749035156) (lf 8486511197877514797142) (lf 99517749035156) (lf 99517749035156)) (node (lf 123710025195735) (lf 8781623070961850581072) (lf 123710025195735) (lf 123710025195735)) (lf 3178821)) (node (node (lf 88521223348365) (lf 1080990365681320038) (lf 88521223348365) (lf 88521223348365)) (node (lf 126458200121478) (lf 7231844329804901122060) (lf 126458200121478) (lf 126458200121478)) (lf 128108608643271) (lf 3539321)) (node (node (lf 125905692598437) (lf 1026922981702271034) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449862223) (lf 1044923081459761174) (lf 7449862223) (lf 7449862223)) (lf 7449927759) (lf 128654940913671))) (node (node (node (lf 385041) (lf 126455918035046) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 1080976068271767624) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 8191327239711350259754) (lf 1777753) (lf 1777753)) (lf 3211535)) (node (node (lf 954848893111279762) (lf 1008900885806055468) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015911276715) (lf 5460866824533992112136) (lf 105015911276715) (lf 105015911276715)) (lf 53332689952801) (lf 3293521)) (node (node (lf 6375858207) (lf 1026920782142144556) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 7969849200743446724620) (lf 48933166948361) (lf 48933166948361)) (lf 9076870068535266164902) (lf 12080840839)) (node (node (lf 100617059377319) (lf 1008918478797406284) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192777) (lf 972886377069330454) (lf 62128917192777) (lf 62128917192777)) (lf 1974385) (lf 116557292929096)))) (node (node (node (node (lf 872488965) (lf 1053962166686400523) (lf 872488965) (lf 872488965)) (node (lf 128104984289417) (lf 1035947773143072858) (lf 128104984289417) (lf 128104984289417)) (node (lf 6107603027) (lf 7969786161343779700768) (lf 6107603027) (lf 6107603027)) (lf 1085498367650955440)) (node (node (lf 927837191354318982) (lf 963886878691082324) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11216124826914795126800) (lf 7896161338824648720460) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 7969930293024530235454) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 50031738724379) (lf 117659959361622) (lf 50031738724379) (lf 50031738724379)) (node (lf 516129) (lf 8781623031379431981064) (lf 516129) (lf 516129)) (lf 15369789603) (lf 3375457)) (node (node (lf 1008894837821505688) (lf 8412670155297269645356) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 128657491853515) (lf 7674566191972782178324) (lf 128657491853515) (lf 128657491853515)) (lf 61030076604459) (lf 12080971911))) (node (node (node (lf 9740205138888510980100) (lf 12215189656) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 112162400469064) (lf 129205167038635) (lf 129205167038635)) (node (lf 117112149942421) (lf 8191246169420499304480) (lf 117112149942421) (lf 117112149942421)) (lf 25233784920)) (node (node (lf 10805715081) (lf 774711505353801756) (lf 10805715081) (lf 10805715081)) (node (lf 12282405043) (lf 8634040113371674230868) (lf 12282405043) (lf 12282405043)) (node (lf 53332690034775) (lf 7969930297422576746566) (lf 53332690034775) (lf 53332690034775)) (lf 3244337)) (node (node (lf 981886983952621714) (lf 1080976072030158924) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125358554316997) (lf 8559955859918876213260) (lf 125358554316997) (lf 125358554316997)) (lf 127558718603428) (lf 3285391)) (node (node (lf 15235113123) (lf 112162401321036) (lf 15235113123) (lf 15235113123)) (node (lf 112713499443340) (lf 8781541973183208931348) (lf 112713499443340) (lf 112713499443340)) (lf 925773) (lf 12215287943))) (node (node (node (lf 81000833945388945089052676) (lf 1008900884732313644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1080989267109216356) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748167) (lf 8560262117887677497380) (lf 119311441748167) (lf 119311441748167)) (lf 3178761)) (node (node (lf 1220629) (lf 8412670146501176623132) (lf 1220629) (lf 1220629)) (node (lf 104465887019174) (lf 8855473100950141190230) (lf 104465887019174) (lf 104465887019174)) (node (lf 123710025162911) (lf 8781695132953935151192) (lf 123710025162911) (lf 123710025162911)) (lf 3227975)) (node (node (lf 86321998758028) (lf 918833291573428268) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259987013) (lf 8560009903114404757516) (lf 57729259987013) (lf 57729259987013)) (lf 135805324288199) (lf 3359103)) (node (node (lf 1026915284316102818) (lf 112162266251336) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 16040730831) (lf 855780690384781334) (lf 16040730831) (lf 16040730831)) (lf 132507192090831) (lf 102266796302394))) (node (node (node (lf 647179) (lf 12215058504) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 1053958868151468104) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 8191210149419573297200) (lf 53332287348809) (lf 53332287348809)) (lf 3326223)) (node (node (lf 1252017190627065862) (lf 12215287976) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 104466155454618) (lf 7305766411889671651336) (lf 104466155454618) (lf 104466155454618)) (lf 1585320401054597152) (lf 3424597)) (node (node (lf 12819095707) (lf 837764093523214380) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 8781541968785162420236) (lf 57729796874249) (lf 57729796874249)) (lf 7584161895) (lf 117657945825366)) (node (node (lf 127005875298467) (lf 1080976072835465292) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901283135817486237712) (lf 1071971067906097174) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129856913457) (lf 125353386082376))))))
set_option maxRecDepth 524288 in
private def p32845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc70046b9806e0f9c23083528d0305bc056802b05da09d470086810eb2197c01580531ba21c6c35c8e3704650d6601b83589cab13ac27689a5885612e23b0c0ad0d5d1bbe26189a48d431b34377468d8eb21a3233ac0b100aa1d8427c86a10ce9394e06780fe9ca30604723404b8066012a727c0d3003939360d781de8cf70a442fa404980660122044c67b01111d861e28760809312440244e4b819239261ed809e9c8f0324722c3dd013d195e32b80609c87087c0254e418056367271fc60107fd38f602981069c771b6c32f4dd59baa04fa71cc68f0db9386e1948e1a9c6f001401d4dc39b8602226d0c2791b4138d60648e309c671b74375c75b0dd538c6142809e807f00ac04486750eb2197c01f80051b491b7e155809e8cf3022433a86790eb21d2432f86df007a001c1a44e2f806a0a1c04f4e2d82de01447144e2b89e2100a714c0d1020d38961e2802b06523892713c02b1c4b0d9c1a54e1f9c3e0222711c6f107fd3886206809e9c3f19e4331803e8cff19fc0444e1d8056040270dc59f0721194e015865291f7167c47d4e198cea02226d2cda503d5245e18489169c2f186c15b4e158056008401d4e13815609cc3574daf89ee100a357c02b1ba21c6c35781e9001e00146d74dd18056199c3448dd09b87370c0f74e118c360aca707c251055d383638d86b88dcb1b3437246578cae0222705c2611c1306c40ee46778cee0222703c1af03b9381604682ae9c07198c3374e0181a203fa117c2ed045d37fe21084bf0949366e01a8d9a9bfb0a2418b4dfb80a608ba6fcc7630d8f1d743634df785260c5a339c6b90e3619ca6fac0bb04c60aba6f9c0bb04c601aa6f8c48913d9195632a86f89bdf0a1c101465b8cb61c0a6cdc2871b3537b620c84fc9bd71d8c387c75d0e1d1d3e3a8874e8cfb19f404446fd8eba1bf26f4c4c30c8d0c6e0bf831a9b7f02e46df4de787be027a6f2c3eb09d5378e05b806a9b63023403546b5846202246d886b48d671d643594dc98a0211c20f8c1ad0a9a07c2355c7490d55198e3a48662820f00b40448dc9020d1d8605a80888d8b1d843624d9f82f6031c28681a28d7b1ad435e829e8cdb1d6c336475f9b3e0a7a32ec65d0ebe191a6ecc053005e06b46ec82310d52371e3ad86b49b87371c35546a7805e376232bc6750eb219aa32ac0890cae19fa327c6a70d5e193c32a865f0dc6370a6f0c6790111194e04486750cf2193c329865f0dbe370e6e1803e9bbf02241a586791bbb1d2436f4ddb8d5e1c6c3714dd9835a07aa6ebc32908aa0d426eac01b049d374e0688dc48d0b00b405680890cea19e432786530cbe1a146e8c03b000603fa35ec75b0d79373e1ec809e9b9b37240444dc59b8a02226e5c7490d0937263428dc78e9219e26e2c67b1a6a03fa360c6550d81370e003834a9b83173c4b54dbf82ae01aa6dec7590d0136ee01680210156367601d80891b3a197a349c73f0d2536ae6d586a69b7305b407f4db7806601226dac7590d4d011e01980468d1f1d6c3474db38362093a36dc7590db536c63ad86768d43193c350818e8d0f1a1c39f86ac9b5f03fc01d8dad8d0236ae3ac865e9b5319543574da785260b92399c75d0e65369635780890caa19f26d1c28f049536860d681e89b3f022435d8d9d8eb219d26cdc1af04050136019804c8e8b00d414981af0409196632c87449b3319146cbccf10c7d36561f783b8862b0f9c2774313862a02641894d9381360c5a6c8c48b07ee16246a84d8f837206ec319465b8cb61d526c6c5830c7d362e08f814a9b1306540b04d8781da36026c2c0c70341360e1a384569b030afc16a4d7f83060c5c04e84ec9afb0b2400e4d779aee13f26bdcd2d003935e616082d49aef1bf43ae87209aeb06546b9c0ef02b535c6212848f1adf03bc2224d6d858235ae07882d48dff1d4437f470d8e1a1d8434c4d6981b218ca6b3c6fb1acb1d843864d638e1a1d843a54d6188ae1bec383c7610e0d357e17f8301059a09226aec01b0a4d356e032819902b9356614782469aaf0a341244d55866e0ee26a9c3970771354631f84fb08331d3c3a887228823104404884189a9f11ec6a6c41d0869352e0d981b10605352617f83030362351e14782489a8b0f841d04d439a862c541b28b0e9a8734ec58c836916193506325859a9a7f0a7c69ec6a70eb21aea69dc37b06c62c4a1aac03706aa18d41a94d39806602fc08480489a6f1b8469ac73f0d0d34ce1aa85570abe18ca698c2c105a534be04b801c9a5b06cc0da863288db18d42368d2b806e0f841aa4d29806e0f841a94d2787c60e8268ec033018e3472692c3eb013d348e06b84309a43189c316846e9a3f02fc0198d1d821e01220d2c08b012606820cfc1a5011a067a68dc0990341346601980c10432012a68bc033043a012a68ac0e3039e0072689c28b0be534461f0839a88e711cc314846c9a1f07642a14d0d87b613a601b835489cb13a404d84e49a1700cc061804a9a1305f428483dd09d5341e01983db06a9341601980c30091340e1d883d9073534061ed835299ff10b431882d319fb074c00e4cfb88ba045267cc1b7048d33de3a6872b8eba1caa67ac1fb05c933ce1c584a899e31d2c677c7610ebd33b606d813899d710a400e4ce983ae076c48a4ce7836e0a341054ce5897e10842514ce388fe0fcc670c3470705) (ReplayFast.packedGroup 6 0x32c44134ee58b0e200a658ccb101a612d2658c7711dc931be382869f01be014402787d501da053c3ce4c139db2207420d842b086e206437e84c318171c8427d4b518f1203c43ea46a58c72123c237443d825e12d2039c0730916200a039c073102210f431f874d0d3631bc658879c887b01cc4088771009e014c7738c0b103a2d4425e84c309ee206421e8427096a12cc22080d3003a1a945b281bd037e18cc31c87f08d4b034c0aa83b500da023404880b9026e0e741228c12887b15ec3b8805100aa013c02986a5087a12d406988030b0e209c772cedf0a792d46039881119621e7463786990d3e33bc3948b50996303cc3ea4c6f81be0144027814e9817014402a84c1094e2de638a870f0ece1c845a8cb5109f91a966378cb116f2302c22180d302aa12c46758ced027a08ec6d843ad8982129a039c3ef01be015402984871db2207403987210e461bf4399874f086e10e431f8621065615ec1d688051aa620a42d085bb0b6e172c2e487bb104e20ac2a1861f04c60f02039c0df090e3b6440e8051009e01cc27b86a50f3a3b9421c8ee70c7e1d3434d814e9dcf0dc44014ee58df633bc5a84ed980a20154254841f16ab1c4437f84368d4b037c35287f509ee121c5aa876316a12d5602880530d8e1bf421b862505e91a9627b8187090e037c097815d16a21d8c37e84370872106c35284b896a30c7c32346a5875a20141cb8069105216ec3dd4073890e037c028804f00a613f425e84c10986207440c842b00e61d3434d86c70dfa053c21b879d0c4a0bd403fced9096901ce24380df00e60034000807f00a2013c31f86a5029e1e7425a812f02520554754804f00a62d443fa830916aa3b8e14783168d4b1a7437f84390c060eb4296837107fe0cd435286f29dc307547494edf8a3e007276ec487086e10d406f832b1db705841e0818707de13fa76cc12f0fe93b5e21384b28dbf0a8c36f4ed58332064c04f4ed381e60b5a768c23f0b593b3e28e853e9d9b0b0417e4ecb81e60b6239ac74f0e693026028804f17df062c0a6440f87ba103c04f44a9883e12a218dc28f05f20c6a5e4c02f0dc637746d48de1001607aa5e3c05507a21c9a0b7c16f02da2fba0b7c16f178e05d4604416f82e605bc0bb8bc89d0b031c7424bef82e205bc5f74ec98cda1b72763c32906da3aea5b4c27705062da2762c17d018e3912761c02d08aa1d6c69b81009d83009401680a51d821d44335cdbd0cd53b060a4805c9d7f14842d54ebd80460d8475dc34b1d7338ec01e4eb789c23ad621584b29d6717f42a385da9c23086c7084eb1855e0ad430782268d470a24157418f80ba1a8c0c74e9781823a5a757c17301fd3ab629d833a9d5710ac26b84b29d53034c0bc8151026d07960f281df05860b52753c0a9004e0ebc0304ea5826e04ec06d84b29d47094c0d586bc9d43149400e4e9f8a4e18ca119cdc7046537466e8868703d13a761ef85f29d3710942214e9982f60c5a74bc21f00953a560d48e151b5607a2749c2bf05a5385e0648e169d230f9c1ac4e8f803e0dcc1d7803d1c06017a746c28b0c260ad2745c51d0a793a26145860f05653a1e04e84129d0b14240d04e83862e3a0618c82c7060539fe14481831c8d34960c18d2481fb03dc07e80d505a539f62ef809e9cf7151427446a38cda1a8a73cc441067939961f58e649cef09cc2a485ff0bb5349614b8d249ceb1a1c0f74e7387ba13b2738c5390c6539be1d7805e9cdb0f6c2094e6b88c20d4a734c03d000e0d2269fc2730a9217fc69f81ea9ccf11540804e238e4e388a732c2970be5398e0738e618396007272fc53906793976331803c9cb70fa42744e53864e0d2a725c2971c870fa404f46bd84e21af41184e2d816e012a713c0d102ca19bc6e580fe9c3b02f41db806e9c3736b401d4e198076384e6d68db89bb70a5c18c4dd9818e104a173c63905c10b7e16f862b05cd375e6ed834a8caf013c32b4dc3805e36926ddc02f1b8534ce01b8d328c9f00c43274daf82ce36ea236c46d08dd08be029822e9a870f246d74d3b80aa386a3aec27f1c5907c601881f08eb70f3c6eb47598af6350a3a8c1671ca51d2601b8e428e8f00dc725474382ce38723a0c1671c251cfe1e38e268e7709e46ec473786fa34ea01dc02b007501060158040807b00ac01e40438056010a090c051024107a601781e880c3013c030423180a608c2091c05102450d36018834c869700c41a5405d809e01721c7c055071d0d26018834886a300c41a8434f80620d3a0f6c02f03d907ae01781ea83df00bc0f74101805a0402081c02d02050416016810481ff00b407f438d80aa0e3202fc04f00bd08ce0298232872301541c847098ea21c2234dc75d0d3500563a480148e5f1d2439747278eb2386236ac7590e751b4e36a86d28d971b54365469f8daa1a7a392c7270e491c5639387148e171c9c38547038e4e1c0a398c7470e6d1cb63a3872c8dd31d1c37446cd8d9a1d0a38ec6cd0e391be636686f88e371c6c3a047198e361cc236cc73f0e311a963ad86d88ca31d6c35240158ca200526d0c02f1b4136e6068802d1b7137be01a8dee9a0300dc6804203806a080a105c0350415081e01a8206840b00d41024209806a08221abc03706ad0d4e01b83529cb3030c68b4ce7806a339a72bc0b71b6d38de0cb864c9c0314742d84dd182de)) (q (ReplayFast.packedGroup 6 0xd9c61f4cc399860df41bf8cc6998732fc1c08cc29f7f1bf421c4fbd8dc2377469a8de1001204027ddc44d09d93ee628d853e904b160c2c388249f6f18b431384709f6b166c2cc8fb38a361502601c6eb0d5115de13f86ae8ae715dc3138572969b059c5914147969a300c0a38b58969b05240a18b4c8fab10943ea4fb18b1a18d47cb4faf872e16aa7d6c06907813eae18486469c5305b47144ebb8026001475d4b2186ce0d945904fa98232045c7d3c0ed03493af61938ebc9f47025c049803709da3e8c2754fa58f061dec23f877e9f4710ac2384fa183d61a1c0804f9f8f0e1dec1a3877e9f3b076c26cc4d905a53e6e01a8f99857e0b927cbc037006a146c2ba4e698cca1b841b38e689f2b001c01e4f93836e3d3c15482489f2309cc6e1464f8c9e07aa7c7c62d0c6207027c6c0d901aa056a7c5c32706ba0d227c4c1a91f0f0a040f54e5d9cba1bd27c2cd2f09d11bb62b08f3a8d2b024404785f48ce70ed41cd44ad895a04fa338cd8f040504861c785db0e361bb202ec2ed04aa01740908003001e19ca02ec6950d263834338822f000a01727c1c4a1024519ce13886729f0305b406881009eff00b40ba867c9efb05cc06780fe9ef7022c00e4f7984f207aa7bbc17302013dd61c98eb69ee7153414ec0550b3e06b46e181eb0e761ac414e86cd0bb53dc60ae816101a604fa7b7c3e50b460e72386c035013d0536252870d02993db62128f6b8c7218ca7b4c6391ecf10ac2598d2b08e93d960bd8f129ec7147411c85ac9ec318e42354f5f872a0ef27aec3c10a16110a7adc2c501d60b5a5f9c4c109452d260348268968b124c3c443ab8df61c1c22c43a987522d241d28b4487530ea41d58bf29eb318bc1694f57891a1fc27aac57b0a7d3d4e20f84369d8f0f347634f518a3618ca603c4c109492dde6038c2b028a2dda7a7c28d036e08127a6cdad01fd3d2e14381af041a08127a4c62108ad3d1e2128f4588de11c47a1c3e709d13d060de81bf0c653cfe31981bf06053cf66728481097e1c3c39084fc9e7706bc10882049c670f3419483511c660e4279cc50509d93cde1e883290a9a0d4279ac54d069d3cce41383a0879f01541e787269e6309fc0bb8de0838b06a40e24f2f9e5e13cc27c8c349e5f32ec27b8c329e5b05fc17c81369e5703140bd809e9e530314793c17d013d3c961f483589e470a1412e8f218362091a023c0bf008d2a6e2c3858515353c7e2bf85830afa2a5a78ec58319be318c2a68cc69e3710ac21e4f1987520e945994eb99d720d226f5cdeb09493c5e01b8472818f031c05c8b389d470f1c1b38eb9069d37ee2cf8ea28ce7095402e86731bf53c562b5820a9c07380c02e4f13851e027a788c5ad1a893c3e06780d116493c3631b86329e17024404785f09e13019c1344f0784e206ac12982309e0b0f542a3834a9e0702440254e9188c23a426e6c1671b9a041215cc2f91ab10ac615c808f056133c667886469e0301a40b04eff883a11e421b4c09883a302277ec4c31df737a477cc4fd1def1c943b34c0988f237a421b8b818dfe1d92415c0ed05a9209e21584b49043034c09b481d860e37a240cc69b0e41204616382e2900b0a3c18c4803884e110a3ddc06904d91eae05e806e8e0b0ed419c44d98c5e1502039c0730e0a204426c8477088a1094401848310311e7626084fc8f13109c22247058e0a13663d5882709b21d343c444d98f56209c387882b0b8a1eec77b881d09b2170c402869b00aa013c3258821100630242c3879d00d20ef430b8b809def014402a83ad0c962082415c7ab104e16f44154ef58c4210d2779c42708913bc616082d69db701a476d4eef83b60b62776c069025e057a6adc51d072e12cc6ad85aa8fab0cdc22447ab8f5601cc3ea4eeb8c7211d2774c2bf0ee13b9e21284469dcb076416c4d5b8b9212f43214c6f8c5a304e19c853c8fe3109422247d58faa1fc40ec82bf05ad20a609787f5872e12e23c4cee50c7d14b619b854080e7037c028804f00e6053c3ce852d0fa901ce03987d48ee318e417140738d320144039881d00aa3594254881101e21e22382c489100514b6076878880ff08fc181407380e6208406f8051009e01fc20d84270856204440c847d086e1bec382870319de1b1434f8755029e18fc3ce8c130fea31bc32285f90ee101fe039882101be01fc259852d0ee3192c415452d8b7e16d46ad44d98b6e170c6ad407f897a14b43b1864700fe0c243fa407f897a14b43b18647060e190c2e484d909b61dc403f82ff095e0bf477387bb047e08dc414809f0b7216d4402882b0812019c1de4ee78b8a16ec41388291db314742d54d5b900a0e5c4144c6f860e04bc03f82fe8a5b136426d8051009e1a6c363814f0f3a304c3fa812f0a59304e028805316a30c24179452d8ee201fc17f8303051e027c76a8d5b02ba201403185c70f7501fe16087d480e7037c028804f00a601cc5a88811090e3b6440e8c1318de1c84391871f0d361b1c37e874f19de10dc21c863f0c4a0cac2bd852d029e0bd403f88270f3a1fd425e853d025e191c317830705fd31be06f807316a220442438c131db2207427d84bd18de1d3434d86c70dfa10dc312807e99630e5c259407f80a2013c029814f05ea01fc3ce4c6f96a22044243807309f612f406f8c131db2207431f857b0f1231bc21c832b1dca) (ReplayFast.packedGroup 6 0x1734322478f82f2027a112c11d044a1e3c61b904d145227542da8a2a93ab28a44ea822d06120bcc36587690c8a173c513851b0b1a14f41d88db2986f1f3c83348a5805a37323c7c225072639c43c7905720b6414c61b9069114a105a62dc54b1b2d22961d886110c3a185c827826d0a7a075c313851b00963d9c69584950226316c4468f1d114941a661b878f20a60e4c82b905b1ce2105c1d886110c3a185c136853d090e075c313851b00963d9c6958495022e21dc78e8868986f1e3c1c990571ce20ec41f7811d045a105c30b904f1862121c61b85b713ae23440c5830909fe0bcc362871e986f28bc4f68587186d1e3e73883b107261e3c8339053011600cc20b861d0c2e413c136853d03ae3f5424a81130ee5419e11d813500391e3e73883931ee61e3c2069054986f235451789ed03160cc461b505f941a16d45054e71a0be0f04258833d1ce2189c3268db39b66418c79190658c3214fa831c26d0a76187a6d9c613052236cc1364e719e82093c04a8285003a09b406c8e70a0bf08ec09a9053003a022c827803320be4186088849ca0bf00cc08987768297062c0a5505d8096044240cc18b09fe20640a545279e82093c29380950c66036400e505b836e0a341275057811e0234127801b026d414e06980faa0a30b7c31d500793c63c7450a4c5b8902227a112c4b1072609841da83b300ce316c11287cf0f1e41342a0862f0c4e401c14682e9138d413651285b714511e3e11b8133013d089662d8261096208943c78c310a8218bc3139007051a0ba44e04f2f9bf2191262dc28f1e5a05fc00b809e9863281c2db8a0a8f1f04d411d813301f600740d08bc0844b098402b82250a861e3c2a04bc1806604443bb478f837e189c317857b096204743c7801d026a04c48038f13051a0ba40d080d30c9a164c0258ba1822221923e8c5cf14691e3e3c78fd50f9611e45f7869da0b21a7239ac7350c7d13d614885f0844b097c258811d045a089400d8135049e0a443e89054886711dc27a84f309f23cbc2198ba089eb2f0465a84f518611f4630f857b18b5089612f87d1044a415408e822d0c3e15ec7b9801d0476316e2438c598c7e1d343638c570b6e2d444eb4c5796a2276a112c25f04c2413c14885f10bea182c112801d1e8218d482884951e5d08960198035044a1e7a3e8c261209a414c62b8179026e08dc3e8809e98af3cb47b9801d0476415c62c8c570c82316a82cc74f0c7d2f062198bc109ea2e7a82bc53113ae2344184818b1851415682a8a2f0b6a28c282ac5bd0b6e28da829d04d20a30a443e8801d1e8217d431b89c9066216dc4f647d18fa20cc43e1504d84be3204826904f82f20682826cf2d19320c846184f738fa216dc3ec412187a204820c7c2711ee5017613a805c814b02940c7502f86c240ba734c0af1cd13cc60178f309d4702bc7514fc9891e3d1a761c1751d853ace1ea8eb29ba309fc6e8476184e61d827c9c28d1f2532b67e48cac9f0705c47c141c58042071279ac3d51e692a6e2be8a9a9cdf02a47374f2b85123caa79cc17d1e7138460648e109d1f02a4747422f84f608ba6a1c0b31a8534ee1e68d3a83e309f40f8475b80621d6a703c20f1c0d011e0878046a00706048014fed9eae3fb202fc02500bd3c5614a8f14a097060c6ed4e8582fa3a123a8c02d0ea11d260608748895b06042564fff8ab23ffa67cc28d19f141262c884e8a08f0cec22150458a9a193a821c12f096d4106097903f896a18c4181503d87d6207e148809e9037015440d8ce5103d40ee0979010a0730b1c17050378036078281ac6790002003475c4ebb9d7607b2819c62f0ae940c6056864ea05f0c9c01180410cbe1b6c6da834b010e07ba816cdad007940ae31882e4a0530b0417f4d9b841a366a327cebb0c9d409e0d481e8a04b0fac0c184eaa04703240628512953317342e58a98a04318dc28d856e998715fc499475999861d627e3c30304ba352239bccc316321cdc58e4cc39f8e330a80fc63905c93c7e2c4893095273c7c5494e03803e380a18ac467062912b606d84aca03b021c04281e920371a1c0825019835209fc0f45017816e01b280ac21b04ba14ec809c1b103bd404621384b4a01f0604410500d8c66402e291801c9b2f365c32150098ab6396a6abc1b71aad380e0518e030075401e7a086330b52093a802c0ab0075400e1f184af09d517b60d7820a8bd717ac04e85eca00308fc1334fff8c4e18b410a8d8f050e0812405cfff101612044044fff890e11f44094f878a9a3e1a7fec35b162d3fee20f84349ff31d3420f8ff09fef140424f84e69feb17742b94ff382ce02c40834ff18dfa10d27f7c7cb068e1f4a5a7c4310c65050e0a48143169d3fb601b8473012e024c3c484ea9fd7124c0ce4fe9812e022c1db84130c9610527f3c1751ccd3f961d88d030f120ce202fc149014a017a7f1c53d1fc318b42244fdf893a126c7eec42508913f6e01b80350c6a15d2200c65508013f660458153076a01b27ebc5cd0a9d3f5601b8fd38c5a189c23a4fd18cb618fa7e7c62b08e93f3605682730e4e041c32f800300753f2e1b48375160532b67e58ca9070232b27e5c37706f2331a7e4c36106da0dac65e4fc786d60d9c1b68cd49f8b06b46e146a784f21a9a74ac2811d293d1e31c8f4696272c4c1ae8b0a9f8700441a84fc1988a))) (q (q (ReplayFast.packedGroup 6 0x3e4c388870f0dfe1c8476e473985ea41541c4864b0d911c560cb88788d9328a484484871f262d54195870f01be1c8476d42f5944216dc50e42e987ca0e820a1c143044a0bd439c905f044a050c17a87390e6a416c6a2822d07121f7436487130e2a0ba428d858f0a8206c412782910af218dc2da892a8d931f744ed8a21023e1b22174c32b157216d420f89dd13de047c24482e88e731c5c12781bf03620e842a084071b651cd63658731849e1c5e04e83a08b4315ec2c689e5143e122439a85a08e2b16d451a89dd0b42047c39c871509511c4e2da8a228d9706fc0d8853e85eb416c11683891862315c2db89d7143a234408f84a90e261c5c39886cb0b420bcc17a8a2d060e0aec4e4863705c1315e4ed8a2111aa3ecc08f87170d96315a7d9c9db1442235408f84a891af121c2448a9088d70c2c32b4143828611ac82f47dd91ae16d446a446b8712050c112908f046e42346a2846b0b6a1f726f8c5890c7d1f761168a230e67107c3ee8ce9139e37c43a686fd0e6610d42d0832b1f6628d26f8c63f0af6408451a8d8d13dd1f7624489ee88d70e243ee8237211a351451b8a2108d618ac3138df121220c1c8498a33122627342c79020a1230bfc08e89130952075c388853f0e9e15ec31f446b847635142359091060e244c8498a330a36163c2b750938b9a15fc6cc509190222732235c47d08d6285c216801ca11f050c82a508d87ca17c2235c47708fa11ac50b4b559f26107c2438b54a1070c1c08e82fe999b132c666507d81920ada803c31105c533361a38ccc957316d446b47d18982130c55c45cb8b961f420a1c225028641f253cc481091629e27c9c41f17e5358e20f8bf3090e358c31f4d67886a115c1ad84fa8eb30074167814d885a18ca0a1c3e5080e026c04880970c9605346a28389028641fa39bc7590e6d233e20f82e99ace12a20a1c1a104be0f04154825d046e420c0258619119e14fc31686270a363e4c483823705d20c1c17c831911a612540a18a11144e279c23e8f1c8287121c7e090070eb2130c60488c70286312a174c2cf05fe414c23a82e9092a422e0898864a1070cac618908921160c644699082a1170cac6189089059e0bfc676908308ea41dc4605089944228a420f8487210f2fcc6b3cd67086941fe11d801c95f716dc4f4414d847608dc6a283890c3e15ec32581a120fe0f0400e814d0b1a164c7168afa95af132c56b4afb919e2bec5018a051412278426090858b9e42062458d9695f72bec183831911a624347e0c487181f18fc6cc874d0b9e1c3c50a8ce5143d2bee16782ff20a641b2467ca2111aa28a44f684c1031623367e08afa829b0b3c02b857b046e23342c8814d05fe0c1c18c88d31862233c60748d3885a3baa467c8cf090e41cc46985cf1b31303e51088d5145228bc4f684c103160cc461a48cd859e098411b908105fe0c1c18c8c31181e037c06b8eeb1226233c8398c091199303e60780dd085a420e83988c0a103015c0a6c11d029941fe1da9063067941f611283a09f9f41f47b28fcf05fd3fc61988ff0a0fb10341e04c0f944223545148a2f0982062c60785311869233e83988ce9e7b28845148f3d142d41ee29e8617078141e66b18d8c9acb359438f5077a0e616dc31c89c8a0e716dc50e8a2520e6284a83ac8cb140a2804839c18b1e7941b6088883c829b41b461885b7143a23440a68a24a0db282c51088d51452053620f818b09820532311c5b714490896311822493a7121c21c4623872601a43119075025204b408e89d320ee41b48358069045a09b41428e31049e3b542059023037e3c041e0847701be0cac19e90730a7e15ec7e884391df541d60af815d096a10bc83a906b018a38c40c880f8a0ef274c3265075a0da09b2839c6c920a941b60d8906ea0d7006404a824e8c4701a411b812f04763bb40ae84b501ae18a431882ff02f6188c00e49d380d20e4c4e9906b13a601a40af815d096a035c83780f9032241a2835c12d025241bc834c01903621b7c13649d380d208dc097823b1dda057425a80d70c5218c47bd82ff1eca05ec311c03520d5089611284b5104e18b4217906d0c46274c82f4efb8b6a28324e9c9d3141628041848c3120de06c429f857b0b1a278450485cf090636623b4c3470a9d188e112906d096a10bc3168629104e188c83445a18a32173c2d04623a0b60e4c11683890ed213d482a906f0c4627660d885408c470cac1a985790b6a277450c8a3513de0c242e786231a9d1da632589d90ed206c42a083b11b670ed46d949d98b6e41344eb88d11426130c23c830903163bea362c3311a9d188e38086fb0e621b142d086230a320bbc4ec5069844a41b425a882720d141be1278095003941a6217862d0836276c46a8a1720de28a4325906920aa06c423e85410a7e0cac2bd90719fa210d2837ca1708f239c650b84c30612062c77c8e70a0db12d421786310c520bfc11d8237003a00d4049906b85ca0c62834c7dd003939c66f48a16986f03ec5e0801c8ed303ec00e81a51781089608e82250c9630dc3b44dcd8b1e0ada3b4c22d20aa1b242da822d19d21da2364c6c903ae244a61bc64b20ce1f763ec85b50fb91da64ee830905e61b2c3b486450b9e28d428d853f0b1e2452364c9db1416315c51b83090d921b2c3a7876913aa28cc28d853f0af627b4244863e93ab) (ReplayFast.packedGroup 6 0x366a856c47d090e2b52854c623207316ec2dc895e933326642db90a8956b18dc81c4999956a17142e18998956b26d42e38ab4a15316ec2dc8996a147150429e859303b942864b6908d8b8e27f2465c3390a81188e4658a0b0c464294465c64b1196428484690ab1219232e311908d2152232c85150a9a142188c465908d215242ac46050a9a142188c85450ab8552075c13350a9a04616e424389bf058e0c0c17e84b1060e42ac3b38de9215142ae0c5872509fa130c854ceeb13e5429e2db89c8a14b16e44f850a39226075c2c99017855208ac80b826ca143188c11d909b0d9d427e28d858d0a7d42762c69020a13710bc09a84b4a1330f641ce509793f216e45174d77898635dc77f509588fa12245435091945e161c4f6508f8c6a15ba846c6231be641b651785c313f9408e1f0839c9be716e42db89f893cb244448985cf0c89232e09784b5207e10bc11d86cf9a5e0e72311c143208210ce2198715211a0c1c32584331a8a0e243118a050d9e280c465818b0982191c3b187670e1e1c9425184fd083611dc7b089c08c47050c2198edb0c463f041814623a11a188c3258143076610cc6a28389023a04e481190530742027418c88d31be609a413583c10c320cac24a8d190e6e27944f38487119d37ce1da8df304ce075c8364df38c3237cc2a1506d9c5a41b2846c14308663b6c83ac2fd1f830b34167801c9d0304e474046238c96188c219871495f70b1c18882fc8c47050c219862306020c0c16387170631188e0a184331a8a0e2408e8139059e0e8417e809d060e0c6446986230d9f41d4501462387420f94203814307122bec3118afb00363f0414d82a903c209ac02b908f03162fbc36783249f83099c30f90370af616447e0508982fe04e2219c143072640fc09a81330866192c61b81a520a62f0261bc6df003a074413344338c9610ca367c69b0d9d0ece1d9861d04d110ce0a1903f07264224219869d8b6e281a219c143072640fc8448623028640fc09a84330032069461b443382860e4c81f81350266423417e9089023a1b7c7848269011e0a5c07d8057076a0ecc827861f086615ec34e8bef211f16dc468508d859a0b1c3df801ca1131f6409a81330dbe099c00e81c912253c2636f8f09013d41de06d8d2f074141c61d883d90886109c1d042258c9608926eac74d0e1e339239ac3d9082d08966ea8225071241c439a50738b06254a6eac2251a8a0e242128dd50e6922d60c588b49bab16dc6ea50718b6e41c217dc2251db608ec17d8069209a23846d9504d99d611147e7c0e900393d76034823b1db633ac11b8d4508e623847d683d9081a027c0938fcf02b92386220801d0256057a17dc23b044a3b6c67582fb11c20cdc2218477209a192c7ae8261003a14b42a182cf0a3615ec17f830720e6172c6cc4ccd8b9e3332839ca37212628ca826c22511c20bec11d8edb19d60cdc2248443046e4134837849a91c32384325905491c308ec1128edb19d62382834c5850b0e27ba62cc3a107b20f02470c225046e08ec17d873511c2413476d907f059e126c567c0e501b9238676d844507420074048809b01ca41a40d085b720e622d44708c59031620d2470c8e1159e062c2618c4aa0e722d42458892a0e341cc4684735844a1cd2826cedb091e41a4826506f81ca0072826c0f5209941a66a282cf11a60e8417f809b0631413600e82cf01b920de0c5883698b313046254735945223545108a2f0982062c39a848b0b0e30c627e8419883218fa17dc23b044a3b6c675822504763b6c61882fa9817393c22242fba0aa089417c82fb1db63164605502382f2068479ec0910741302e3258c0b071216dc6a28dd49ce3130c5674dd591a241cc83b847498b308ec618c3371c9e1122605c64b18152bee5148afb11a9302e1c489cd14522354171863915f7062c79e45278e2a04e2112c427072612d4112906b0a4e01a4096812920de06c411a906904da027c06280c91e023eb422090230c991cd657d89ec8e2736dc114452785ea109c25a82250e2641bc069852708911c4e0df81b10a5a4152293c33720a90bd621384b5044a0e4c82b906b023a08b4389801b0262034c1278e3108920a441d88337076a187c325826d206e164417a85268e27109c25a8225023a08b483781bf03623d04296864b05eb413417a85b713d2122c62c8583139218dc51642f591aa276c4f689cd091618e4738422585f2419c01a82df0f7d050e11281430e260bd403487150e6204fc0af815d1c6e03e2398c01b0e611c5604d83a08d9305fc18b45a18e1e302a17ac2250e260bd461887350b26241a17ac22502861c4c034864b0d920e2417a87dd0b6e289439a859312190bd6116838905ea168439a46c980d20e2436483a10e2a027404d8dd4a0bf006c09f4713828608943894fb38a7609b277dc0e100393b7629e854103ae166238ac71502b91ce60c8809e8e67065407c4713847608dc6a2822d07121ce455c908d1dba1c4c77d85b50e653b76034838914421f645058a37083e1b2476e8fad080a102c288809f024e057276ec32b13da12242c49070957301a43258ab91db7025c1d04db39f5a315e1ec83a08d9328843648a0a95730e8400e8091013604ac0af815d01c2068a4eec74d0eaa1bf43928edc8e7301a41c48c3105ea1ce42db90550fba192c51247dd883e)) (q (ReplayFast.packedGroup 6 0x19724dcc3370739226e166851f0c65225625f85a119c9206e4dc88950982190c27d864709fa0a0c1e5830d0166206c44d85c707e6264244dc89b1ae22aa240dc44d084237fc40d8459005a374a53ac481091629d46b8888a912b122c5438d7111292bd62dd85b512f92ab631b81fb0a36163c2b849b9935a171c55649b59aaa0efc30b853d0a8618b431790371a912336316851f1f9e112240ec5750ae21f561f483528f8b02640c18d5e8f3f130c2408d968e5334b40ee43058c5a0c1234fc4791aed0eb61d685c10b7a26d21d6caf50b8a26e2182c33708923b6c317851f1c9e351a17dc57b0a79015e3258056829f32d46608361162d015e0a7839f029e015c0a183ad145e17144b682fb0e520c143ea869e8e53015c4b68b490552244a367ccef10390eb602b8143029e315c19b8a29075a3eb417d83050d3f112483189cc875b28842608c571baa28cc1c4879f202e1c5c166841b084a0eb450b8a8713da1c246c143059db60c1411d8cea829f192c0a78057145241b402b81432076235421384b5023a426c85086cf0f8a1a7c39488cd1ce3122c4f648cd831613f44e684c32169206630c826c829f206402b8143084e40ec25a87d90726426c0a788cd076a39c485b4a878902122c5434e7182661b7c8338268919b050c02b903b2136109c40c8a290892110c07a848f021a042c69488d513da285c0c584c31199053e3ec8337029e02a41e0806b011e02ec2fa8e710c3d20660a18427096a015c81d83b10892037c838847707de0474514881911a93c2615282209ce33d844b64db3898239c2607c04b02312fbe077849a8e2f315c80b82cd0e2d238631b85230c651c5e19b871708920f040aa83028fbb02ec03547d5866e2fba1d9c6350935015e02b839f0286015c1d9801b0742027404d87d504763a046d98b49055216dc48747d580ae0ecc0a1864b1e1242c41d08407059a0e2419b8dd50e2e147c1e08f9306060bf429e85bb02aa0c1c2bd895d0faa122c60743b38286015c3258edb208e33ac3ee8069209a23841e08449076603bc7ae849a8fbb050c02b904705f616dc76d8ceb0fba2fbc224906313911f7676d8ceb066e112483187dd0741418e16390c301a60c0a823c14300ae3c2480b90b0a06f05542244d478606351c17f50179db60cdc38b901707420b1c3ee5017866e1c5c1d08303025634ba784c14300ae1e7c8584df387e613ea182c63108520c1484483029b8303bc7f14db3866e36ca38bc71713b130de1638f6c91c32384826452780360b3480682fd0c6e0c62182c6310852149c1824ad589962b525f7c3b5074209a4135809d01360aa481b8e808f5f18bc17e479f866e315c1e083a1012201aa235c427208d0bd62c98542844b147c0e6853e829f04cc8338c3680af11ac11285bb02860cdc05484270892037c2218477207612d408e82f51186015c4ae40a98a36163429e40578b761ebc1d1896b1b8236343a680a90d36259c0a7840900ae0f0217ac143084e40ec25a83930266426c17a90ab0f3e30da235c46b028640ec2dc88c888d7050c213903b096a192c8118225023a11aa367d09f03a21b3a3e2cbef0296015c06f8449073a0f641f28d2f20c6147c0e8906488d716e42dd903913ee11ac24589de88d71f144df846b015218fc2bd890503ae405a054c18b0e9a1d2c3aa869b19de1c945f7814b0c86191427f8025015111ae2e485cf213a27ea054c3c9099202a42354225a16237cc0a18427096a04cc81d82251e113dce163830f05f93c261c990a7058e0bf41878f731e11420e1ec907987ca187a219c63720190eb626087110eca0eb48418646828710cc0a18a0a93b327641244dd59a8a0ba485747dd813a026c00e8319059e0bf234ec2a904d9050e219869d214a050c2dd89608d3b10cc34e46239baa18fa219c64b0866188c3ee8d45216e0e7c1d0840707ca0e2483c49d98a3e276283cd0af20f1431e2e2896c8fbb188c3ee839e96f3121419884348867192c311843307122ae45bc8f938b76259a5bcc4871f2613045bc50c5863e13f255cc5bb12c910ce8628623073e050e21986231572050c03481d104d52ad60fd8ab4a18b42c46f987dd8c460e24219814300d22d24154890b0fba243283cca21145228cc4f6848720f23e4a861c2c706062bec09c4e8182723a0418050bf88aa2cf2854c4c30c854106157861e8a9f1d4c396854e8ed314642e787689ea33b7c29f46239ea2188c4b085bb1415359e24589e08e171c943858703083a130c6b34f51a17e3d4431190a921861cce84d8393025e410425a862d0c62352417f8541051e0ed4124815d0e6600647b250c3918616ec46a4f518c963d4285ec2c720b318dc1724f618b2616ec4894f51a17e188c82c85bb145227340c582c7217a28a47a889ed090e28cc6958d8d0eaa1c9427e84c3142e10ac7b050bd8a36427c31b82c71a9212c43195059a17e42a43118967090e062c4ac905907de0ec430b84ff12ba14f4391851b0e9e36344b55059858e188c4b384871ea242f44ae8d2912c6130c27e8cc519a61c8c1b290589ea312542158f690c723d42860c0bb0c3d1cce032815d0e66057a85fc623217142f621590bb8c7211ba85cd0b1216f25b42e28a2ea16b3da450b50b3855a0a9404f50b18b6e16ec4b450a98c4642a485050af8b1a427c2b9861f2042) (q (ReplayFast.packedGroup 6 0x1a8c67e853e8e23130420f82c1090e1bfc38887650f8a191c08e830720511bfe37f8c07086d33c61608ccd9a9234c262cc01d1eba025418c8ecc980f037c16a4bef8e221bfc7fd4bc18606201417f4afb87c60e7255cc32f1a9d2ace215881c8717107c1c58485065e421a0a8c15114eb40e485049e5883e12924d9c15b02be02e403742cd859a352429f49958a363c323e2c41f180d1cce39985b90b762652399cab30b8e26ca351c51f1aed129e24384891121090628f81cd0a810546253824102a20b3429f8d490c6218ac35142cd8c5e147c6a34151894e0544120c2ff06020b347ae41518c9a164c2c684a702a209041958305060e1ccc315863906060a3c18c809b030605ec274847302b611dc06f89c113ca10e2399c3070c9a164c2c68151048214d4253832b060a1a8c20d86310606355c1728afa8d4718cc17b8fc10126025474144a78c9a04bc093812b0f8a129c80184eb012e02741ee83eb1a5e3d441de861f039a37d2253c1510c9a09043e29051024e04bc1958305094e2fbc399862b0c4e18e417e853f06320c1c04a8d77039a29ec53a89131382107c55c44a78c9a0c140a1815104821f1482881270656106c314862d0c6214fc17e8307094e3c5c6bb81cd035e1a8c1de8407081a184404f8571061e2bee53a8a7b94f6121c6b34a7b93ce122450249d994aa122452346a38c6218a43268065076e1a8c30f82e51bb5129e0a8864d04821f14828863105fa0c1c316853f0c52106c195830508ee127422f89d9077a1874308908f14f607342534a7b83ba06bc1728a75938210d44f2c6fb19de27924ecc15502a604440198e2d039a35da3e2c1510c9a090429a86170b26276480183bd02aa054c7168127025e13ac04b8fc10f8a18cc231863921151f1667d87c493b319342c98617060a050c1de8e2d02a60554830811b0f8b214c2dd88788e6704ac44d8f8508e909063998241060618bc16690a28e670c1409781270e6613ac80183dd07711cce09581430772185c29e85430c5a189c7ea8d7a82a30c140a88733025e1f142768393097210bc04b801d0c620c0c365809d1abe15ec53c8307097a26d2399c733208526d6678863e8a4f0f8c276415194f6139418284950c9a149c0a884e5060a19340a184950f7e31646b2415182860b1c82883030256054407c89b5103700cc08c4527860a1254293881b0066022c0498bc1022e068a40dc64d060a12544ec8d648a4f206c53d905109ca0c143268143092a0b1c57d83030a4e40dc53a89b48a4f0c1482882c7060604ac21882fd061e2bec2728143178205844da8d770a4e0edc72b83570e6e21a253dc30514f2125432684e50286163430b860b0b260d5c1de8ccd1c5a1c5c58d8cc519a60d9c4814a7994f6121c53c50518d963d72823cdd314f7411c53d4f5d9eba35da53dcabb090629ea823c47d09122a0a6b2c3050c9a3f046bb801b0a3e10c407c8633208e32d431d8f510d96049c0d782fd0a4e376c04e83530ae531664ec8d23208e35dc07082cd1ea231646b250478b1a18ec44d8d7693b33f046bb801b0a3e10c4319863b13b2427a81bc153034610341de4fb1877a019404f4a758066045a4dac9b5058e31640708a751ea2359608c8d4902aa35dc1de81cd1a1531660c88dbf032a05441de8dd50606101c7894a758c2e164c1de8e2d1b7e04624dacd770a3e26d429f89d9839a045c6aa804a936b185c2c983bd1c5a045a40dc4e510361932120c9d9012a09046bb481b860a050c1dc861d0c2e14f42a1851f03ba129e6bb8033006a08a2182cf93060a129c213903b025e12e41f189b8894f193418283371036129c2128d7110e62fbc4da8a750916405a4dac873137e26d480b4befa13e3ec431a8d2d1aed26d64df83f30b4213ec391874f1b1a21da2d0c4c11389129e1828337073e13945f785a10e2e37fc253811d18b2126c7e08cd10f9a1f641c587c690370b1c2d084250c7230dc44d8d471aee049c04b89b48b430c1419b8bef1bfe129c08e8d4706061b2c2bd881a894f37fc38b8d65202e0fcc2d08a0f142e0e2c25350178b8e25722d0c5a10b8e25926ffc48b0902278a6b2d03913f92fbe4fb85b9145116866ff84bf0b41129e27d8d65094d2aa62218bef08910c161828427207604bc2218449097a12e43e2847701d20f8c276846311362aa27c9c2c1119b03cc16a47178986130450743058c9a0c14212844901e635c438b8873119a14f42bd8425089203cc221847710352336212844901d2147c4668d2f012626d62758fd4903718fc3aa87250e961c1c677874d0e1e40e440d47178e2e26d27b0d0510c653d7604a82489db721cc240886e996b32d417f817b02b5393e48a8589120533ce51b858913d90c1632684e5060a02a4727849b0886112c20d862d0c6203cc29e85411a920d5c2bd860b023a33346e98cf29c9f139418280ef0896112423b841b0c5a18c429e85411a9215ec08e8d6d19e718fc3a6870f19e640e48464cf392da257c6798964999b139450d8a11144e28a466689e6860b26d418280570a5a0b040e980f31a9241dc2244dd59f820bfa6e9c4810916223a6bbcfc1003a04ac6a34d759122120c4564d55832a058405b8112996b056c0af80b903453166077815f1aea01ba62bcc59077d2aa66a3862f0a7a00742bd80950c7e357c543c74b060e) (ReplayFast.packedGroup 6 0x3bc6b886171eb60d5c1f684bd09ca109c25c811d12020c243238df905e53d8e7ae80ef1c5a37ac8358f4f00c640dc0888f6505bd3d6e7ad82d7058600727aec06906712b9e66e8c8f19a233146308b1b19a60f442a680ad15cd37ae836851d1db216b47b1864b0e0a3d3c11e8f5d013634bc7718f5b1bd53f660a981109ebb1c140318e2d0ce63d747ec8ecb0eed3f6604987050ce6109c0778d7109da12d47ec81109ebb109c04f904d025211047ae84b4a0db41b483b861304cd41de148824f0c161b2a836c51d0c1614fa833c12501c206440ac50638c7210b481fc2cb0c65329621084cb1b05314664a8ca506423142797c9210982248a433c8670bba066411e823906021474797860b0c2214f429f81d703b6098472d8205207e413401990518e6e1e8a81fc44102be1b246f54f2f8a3a3cbc60950359222160c4814f7182c2057c0c8813e9e5f182c4334dcd89d211ca3e2c4c10f89219e0cc85a7047214746e681d70a8214fc2c785f307be0fac61688670966109c19c4c2d80d20ef2433c199060208e46e6851d03ae14fc2c785f30136025c2a0823d10ce097c19c8ceb1a5e19340748f710a1e1112561c0ed05b1219e0cc83010472373428e81d70a7e163c2f980970a8208f411685c91586339c749833919d634bc32682cb01d2111424980dd023a30b44334c7f9dd61252561c0910a8234bc19c842901d211143268493158530b61848f2f05e52b0e6db822095770fd467048b3863a0c7c60f48ad9576132c56148ab915622cc26588ac9843308418e83231859308663f831f1841403601890349b9b373480688ff01da20fa70bcd97120e11f44844dcd833208e42d38dcd0a3a14fc70b8541047a414481f50619b320c2443350518596005c2cc833919d6265270bc06904da385c1de503f8a3a373429f8199047208f42cc855d06023be400e500d8a3a373429f8199047216642ae85e706024034031903f0c9a3be404f8ed502b605fc16f500d847209b415b808b201940fe6e6903785b223fa6e6c199047a08e418081db04c2373447f90370be6081404d90399dc60b7a06ac0d501ae18ca81bc6371bb540360b08ed50c993f56048809b03453e4e16582e09ec3012c0ca804c9d0705f42764739832a1ce26edc2cb132a036c06b82e31d3205626e6c1990602076c11e82391b9a376c00e8e831f2d3d760be815a9e7f0574085815e9e1b328c18e8c909d0718dc47f4ddb83b61574741801c9b9b066411e82391a5e17ca0ccc3010a3a16c41f28dcd0a7e075c0ed81d1033217742f082051bb60e6c30982691d06018c00e809f025a10bc25a84e31a4a05f47c68f609d073be447f4ddb8c262d220ccc1990c99373628e85b107ca376c133860f1b99376e0cc853b1bb602a43264ddb8a3a16c41f28ddb0c1617ca6f5c2df11fd376e0cc85e10c9935de18489d49acf0fcc6bb41998a3a16c41f283010c9637340eb81d10332376c6f5839b1ace18dc2f48f971d05359e32583e50736359c2f98095003a04b425a8503209a304a6f5c51d0b620f943258dcd0602075c0cc8ddb03a237ac2f9855d1df23a0c1cd4ef981263b3618b82de9d073b5400e8e83025a018c0ae4e83813e04a426d801d1c8710bc25a4df589be11d26f5c51d0b620f943258dcd03ae17a42cc419980d22d241cb828b056e02340cc8f709b9b09ac29f826700c60a2c6e68d129bb7075c0ed88fe9acf0f94314842f003a02547cb85f28603147411f85ad1ace04bc81f8301052e060c7414d679ace147411f85ad0b6236561f2839a9aef0cbc2428cb29acf147411f85ad00d22d24135828b0c26075c0e882b7011603146b2c01d025605726afc30305fa049c6ed489f8912227a55fd09514fe120c55f4cfb8c6a15c2678c12f09712b9e1b3864e94af023c0468318935b161c2c28936875b0eb432581509317398416948cd899610846f58642914f024427743058816101404f4151860a229c0a8898a914f054418288cd145e3e4c0a88305119a2b344538ae70e2228ba453c9ad058e23341828151114e28ba4d6c151060a2974466c30502a226b4466830502a216ec4308d87216123361828151139223340a883051392054418288a714ad296e85684811579295e52b871114b526b616382c113910c1618282c70b6e0b044e64305935a16dc1828a28999b284424189e698b318d480644a58c4a1292603cd71141526b64d685b7218d2fbe2e28964935b23344d188a70e2216dc2e289ac94b302d430082770ebd268e2e285b713452796383874a933b0d0c2b7498b95de16ec4d749519df2191a4a6c2cf1a8d0eb61d685b50b7616dc4db46ef89821bba455c4c1098622aa47acf3f1a8d229e0978ccc904700dc72147c597de27923dcc46f08e20f9c27542cd812213b20a8c2cd02a11ede57d84b8859b0b340978cf08f03026c20946a387123652182c82b116d0b36166864d02a20c1441186a30b262542182c2cd02a2193418286a30b2616ec47b43058b761ee2166c151060a1e041668a591b0e229a166c78102a20c1416685bb13390b36326830509820b342bd858d0b76262c84289a0859b0b0416686a30256049c00c8c591b0e1df23c0c64d02a21edc38887810b2625323dbc1510c9a1c442dd87b70d46164c47a478185820b34351812b024e006462c8d870f011a8e16082cd0256))))) (q (q (q (ReplayFast.packedGroup 6 0x104c04e83db0ae6408410141bd8172146c2c6909f092a18d40de826301760abc2f282870ae106f605c84950c6a146c2c68fdb093a427c0de81db03a6361c70e861f0bca080c2ba845f08631bbc31941bd8172125431a851b0b1a3f6c84f8f5d03ba006c0d78d7b08be15d20d1cb81087102e632580b90346094470e81bd11f614e40e989870e0a260c2188e01194602ec15780950dde336400e4ca384a23874716861f1cb61cdc2dd8934950f0c2451c49879c3a0cdc079806f1366022c04880bb003a187c09686950736261a4c1c1bd0346094424e80ed130602ec15780950dde20aa4c1c1a304a2387405c81bd11f61c1429c81d30862380430f82d5058a1bbc480cd2f012a17d247dc53f130614740458095012e17d482041bd8172068c1288e1d1c5a06f419b806f012202ec274861f0b921a544bf867311f61e2439b80ef10d123ee23b82e7a06a24041848d98837b02e40d1825111f602ec157809501320274145828705122a1c0ee82e711fe06f453c84ed206a328a173c1b305cd3d662cf81209ba712740708fd901b923ee0d1825101721c144bf8e1d1c5a187c72d88ff1afa3be46e981dd035e23ec766c7371205374e47f853f0a3e3b3247dd01f092902e630c853b11f602e26bac33705e6022c03740b98c9614d40d1825101721c141da806f012226e433988ff084e09440378091011a022c2bd8ef91eda13b425a811d02aa1e2430584770b5a08b431f874d0d8e2d4448040b9817223fa218c24d130a3b6205cc53503460944218833700de022c0468091017223e477c903f1eda3b5c4868717184132766e98d74886314d42bd832b193a00d477c8f5905ba0a4c31986c9062e081404d817b0306006c27484b7086211cc0ad847701be243431f89070cb6274a7accc9d0af60cac7ac8a791eb718fc3a686fd120e10d420e89089eb300d46fbcef90ee1327629d85350af6068c16f83071bee327453c8e17921a368e31f874b19de37a44844c9d84a2385c6d18d7d1939385e76c85b11cb63b8c704c18308e537de24a863905ca35f477c4c9d9df20704475801c91f3023c0468316837b18e46be8ef905c1068e0d18e1d037a02ec03782af066e025404e8287051223e43258c9d0dde260c6c9ccfd19b3039c16a4ccb99962c8466c4c9d89d238b454381dd0366257439b82e785ce23fa636c45d08c634b2173c2e709292a1e29f8f510c4e3e4c47f48f98c3206f2475c639029906f60d18e1d037a187c4758705076a0f940378f6f0ce6022c29f88e701e633f409689b291d706f40d18e1d0c96187c2e489870d2a01bc19b88eb11ee23c447688f90612121c2c18d9893133d6429f49878a3a16c436589858b62178412349838a7e18bc28f82d71303039c00e497f8a3a16c4704853e837b068c19585350a7606f438283b500de022c046809105e626e433988ff1df23db432584270af613b425a811d02aa111430584770b5a08b431f874d0ea61b1c3748b5112fe261c4c2898319c626020dec53b037a23ee7498ac3107d1bbe16182c5003906f60de8f630a7614d40d186ef0a5a192c2bd890d11fe35f477c8e1d1c5a23ec4c48357092a29e47ad8cd3163633141b388ec931335f477c8eb50c72259431984c1085a00740e081fd131211cc3b88d9309d1262623b8771150e18fa47dc8ff097a37dc24a8a791afe385c4c48309193a23ec6364df78c721dc417281831bed3be616490869afb00d404a8ef88ddf14d40d18e2d00de022c047808d012202e418b84e90c9623fc4868339207e35f484190610ddd420e220849b1fb226ca6bec8d31af940fe27584ed1caa04b46becd7d1ed91bbe3778c2095cf026c2744989930e173c4c441bd9ec614ec29a81a31c5a355c126824b037a023c04c809d04de0a4403784e9076e14b432582d311fe243417286290c7213b424a8a7909661bbc5734f638c163b620d1c1a304c214ec13185391ec61c140cc9083137106660cc85ac9ec7068c29c82630a7609840e881db00d238b4700864b11fe40fc19c8f6301de3b3430f8fe9003a3f641658ceb01b93b3681b8ecc9ec7126c3bb904c9d9b3d8c2fa809b1d993d8e14b82de99bf13942138f629947337c651864119b540fe81f842518dd40fe47f8639067235c43bb903f0039421e165801ca10b0f74209506d8bea187a81bc29504092246446848711213f3638b89e69ec7139425c812909da0fac1ee861e853b0a0414e4deb805e3f320d1c0691bd6068c38289b9073e025c04e809b07c6109c1798317096a192c0a98155025a111400e851f0a7e18641338f411ec6126c31c90369ec735c44868c211eb7130c48441a38c96068a179c0f31eb5068e7ae82f303460a8c7b1906d01e61ddc826851f20c93d8e220849b206e18e430c853f0c5e3d8a836c4450c5a4192830c427097205543c441a39bd601a4836806304ce068c7c6c6cb210a187a0d1cdeb04ce41ac7ae82f300c614d48308099046a068c826801d0882126c7c68f6d206d41862bd82671e9e093c0de82d310d223fc486848b1eda0b941ab849b0c5211140aa84b909ca1c5c43b9061198a153463048ad87e613fa3e8c7d111594216743824e85e70bcc13382a31eba03bc30c853f0c5e189c7b1c51f040a0b9481b4df9803a027c0c8812502b50bce6f5806920da08b48358f63013a093c36583390c96) (ReplayFast.packedGroup 6 0x18dc0ff82e4824f049c325871102a226cc7ae4711909202e4093864b18a61c446c489b3107d212609388491eba361c42885bb1075212605c81270c9614743888c130c2e21246c38e93093a210c4258841108a14ec6b34849907e1e845618c551ac51c4628e82c11a6220ac41f877310962114836897f0e2221224d9c9b31d2536260768d890096045a6b1d08f1055314e24e904115860b141608f63072e3dc24bfc2bf025e40a40ae830306223f547a784ed05ca18a421e4127824e192c53d41278c9602e48418c53024e241c486897f07120e5c81a8d63121542960ee90a3835e407a629d083120e243447f80b902a20b1c4bf8d2b072a0e5c62990a3083610747758908a147277481a863ea107239c2e3890481cf427c84680e719f9209e26b882692ff420c4bf4b4581de2d12850c32f12090bce5c082f2a13b17742d648059ec608c41cd81b11009053631a814ca12b1bbc820508f858a3dc2846c51d213e16342ee8f630b5a422e67c8fa2a0bf417c12350798d2a187a820c82b093936260768d889ee303b47b84c55a08233f2629c4eb20062d960c182fe81cf04ac073815e96c30e7c1d0825b880e41e212bc25b18d62dc412b8c5484b72d84129825b16c92d865b0825518a525c61848970a1130c2417850879df23daa841ced90c1a0ef2820c0e7025a057a7f4cf51025a0572559c62915653e8e2b98cfb1a51390e0968e429ed710ac7b54e6f813a39ba747c285051616b23c0c08d0f01381604c8e049cdf02441574e0b804e39ba6d1c17f027d33fe00d81dc98b32e1c58d8cbb1d1e334a453c51d1195201604e824684c704040048726846314742d685b10bbe0e6a0abc28f049d05562cf8230817302e40ab815501e6112431882d482ab055c05c80a9100a098c45388ff058e368c1638e0b06060bf40aa830f08923cec7f448058c96055c05c80a9121a20142a0862d0a3a11240778c58900b02e47058fa3121a055c05c80a918b203bc224863110093166434848b024d201647f8d7d02ae02e4224862919d606bc17242e78a3a0662130c1110935055e05c82e70c96098416082630af6055c6988f9d05aa20ac29b815102aa127430b90290c16201453c8cff1b2620fa402ced9060e20ac24e82d502aa074c7ce880500de022c5c04805a082354c1ca809309d618fc78b874b19de22ac32341578582055c0a98cb520520c0c6c38191100927664ec848b18b1098e325853d04c614740a8506d91d633f2820c98102b50986173864b017202a4453826311fe0b1c1308da38a8241043138f4f05c9098647f82c714f624342bd826105fa0c1c1878f3b203e368a131c30100c601a432580a90a7a150c317851f04c2098c181812b1abd410630c8266914f192c836815085cf192c17344d9811a229a173c0b905ce29ec26c89b31da50b9e17380b9208213640e98b81012a420c1238fa38a3a16b4305853c99ff18a467f8fa31e2d420e1739041017213647ae89b39b0235f44d9504181724104836c51d0a8214f470588eca0c3407c3b8905185260812820c0b90152049a81fc52709713fa631482e49fb70a5c2fa4fd9824a03727c9c4551c513db623b847314f13d8e28e8ed90b6206c44c24f5d91d216ec4944ed3923a122462c4d93857e3daa476c60b0b590b9e32580b91f3a23b428e80b905cd35d67d1801c9abf34bc00e8413012a41b266fc35f161d328e6868e5b0c3d26e621680dc920310bc09687b711f712cc25a839d025a34ba476c0b90a8209840cc81db05cf02a453d812684bf027c0dec4e3025212d2093c2e71226173c48840b98172192c4dc8337037a163412f812702a2387403785dd2181049e2c6909f0c96018c0e8826104c623ec2f285e30606357c093809f0c6e3e5a12fc62b1f2e3f020dec9b9066e02e432581bd02a201bc28e808b011a02447e0825f073616c4476824501e635d467e8ceb1945097e0978427096a2f047b684ec837b26e405c81bd03b60b0476941bd81720c0403189b9066e192c0de825f03a2098413189010c3e3fa42098fc119d6337a480c90106060bf46af812b061e34bc2fa4901859e24047e0425f837a02e4180806313720cdc325853f0c5a18bc313851f19be104c12f826706060bf4151812706320814172425f84be08dc8364cdf9a5e14d60748ca2837b02e44dc864b1c5a15ec29a853b0c32099c7a7823b037a41343bb80ef022d06f60de8477121a23fc7b682df060e368a651c12b01b926e605c864b0e0a26e484f8ca304c2054466cc5dd1db1328e382864b1c023d740a849b98e0a02e43258e2d1eba054470e851d1db226e4160860b0a7e0b5441580e7093a396c8288cfc98b329042438a46937302e43258f5d02a21c14476ced90c1625fa0dec2c711fd02e632581bd04a202e42c6909f036623b431486311f2e364a4d9c0e719f923b6476862b1f2e1bba476c82b132a20fa0dec1bd1366387405c858d213e38b44dc88ed0e6e00dc5c0ccfd0dde33624dcc1bd136602e40d9d09f03ba06cc0d7905911fd26ce05c851b0b1a427c0ed81d11eba41347cb8629170106f605c858d213e06f419b84410876328c70e806f0116023404880bb0c3e17744dc89b318b2077437782d498b3006c0d9813f18b2337c76b4ca3837a10ec05c851b213e076c5c0c8ff1afa261e31b89839df218ca47dc58d0c3e)) (q (ReplayFast.packedGroup 6 0x16843fe84950e723be45aa8117041e0b923fec01d01c210b406e8ef90e7325642dd89cc8b4302e44028593044a0074070853f0c3a039c12683a30bee168424a8a7909ca1ff46aa8117022a083c0a983bd080e34046fc826f0e720c4c14b8b8b119e29e424a8866919f31dc6628cdd19b63184668854b06523d62433c71713063f322d0c0b9100a164c112801d01b6036408e853f0c3a039c12688cf11d6036c06c80e1062618cc433863508c632d430886951d1a0ef40a989c70b42308265ac32b14f6036c06c8cb5076e374c10c861e996b0ef40b083ef030e27044e384ff0e421bf47fd89c4919f0cac1c48d451a4e3db477589c1119e27125b0c42f025a12e4382815e96ab18a431580dc90cf038439cc117022a083c10c81530e711ff6070859316c2086408b4739877a0584203861105321ce2073c8050172164c28e80e70ff70cdc29e40e78172201430e8593044a147429e853f1ec61c141d883950ff625fc00e9067013e1ce415680e68ff70a942f0861e8c3b201405c8593044a054428e853d066e18741cb812f208633c44d28629085e12546ba461d900a02e42c981510a3a14f419b87fb10d2127443287fd006600d401b82290c3a1cda3fec2c70b26147429e8337044a219c00e830f062204ac4758cb517160d5c3fe8ed90bbe18447d847fd8e0a0ec46c48d390e6d1fee0a888050172164c28e853d066e08946af8033006a00dc04587bf04522124746861d092a3b6439b811707121fdc3fe87fb01be2d526afc8671f820074070812b0606057c0ad8065076a3d942ef8ed898df3f0400e80e1025626e2402c0b90b26089440281d7055242ac84f85430a7e09b428e80630c960ce46af8017024e41dc7c648058c96201262cc51b171718dc0fd881c963f02dc037497f9afa1efa402ca75017225fc2c982250a3a14f44028427163e2e2c6be904d003a3be42208c2b825a03725c5c42719e240ec0938c3707323b3258fc97f017220142c9851d0a7e08943df8865209a049c00e80ef1ae23d8c721812d07323ce42768159011a01ba402c5930a3a14fc1128805024e00cc01a809704520e6c3098ed8916722cc63e8323185501765c38c77191e303465080a700b9260e78e8a2692ff29d405c8593136521f616f820d0a7e2066317862705c517960f981c0871715a43194301861221f2179c183062d096e25984b91d6e060404f41438c6e15d2093cfc10715039e02280ca817302e4073812703b634c40ed8818824f039c05c8143024e096c19b82f303a20f0483d861d0c5a1474134844920d63f3a12dc337078210241df830100ae41ec83890030c5e057479f8d9f05fd049e0a180e70172049c84f858d0a36074447f883d0c6e03bc6b88f97103a058412d8ef90402064418b82e28a6f179413445358c6e33ac4c14127828602e429b88ff107a35f4077864b024e057c0b084490322109c214813e824f039c0a180b90a6a066429b801d01d2057c0b0812d12fe02741518dd9073609a430f81270cf525fe364820505bd14de0a180e70172192c47f883d058e03bc0af812b0a6e1124314862d05c60b9429e8541061e3cea29bc83d01de35c40b08f610a6a066400e811708ee40d401a88ff05be0c1c70b45358c323eca1c5cceb0a6a00720ccc51f03a214fa0a1c0e7017223fc0a1909f0b1a146c31b81d11f2e096c0cc8537071609a229bd05b0bca15c21c5d09f03a2163431b8f9704b60a8c1c541998c6e146c0cc82390717376c00e425b858e265400e80db01ae057a0a1c64b0172039c41e838b028623fc6be825b0a6e2c7c1348f4f18a625fa58fc8ff107a0e2c0a185370172039c6be825b054625fc13581d11a3231bc7b8497f8d96093a29bc0b901ce186413685370a7641ea12dc25b163e09b20a1c38b107a23fc073825101720504325830114f6050c1de84071a161874308826904da3d3c0d88237109212544bf8b8b0e7235925c5c7d90b9e1ea20a1c2c702860f8c801815d060606447a7884909d90e2e47f80e701720e2c134826d1e9e06c47ea8b8b049e314e14782de97172e2c76c860b13652e2e1c580e7017209a47ea82390a3a20f432588ff1afa09b40d881411a562e2c6098c530c2e14ec62c87391df6058262cc49514f62434048839900961c5c62c4fd581ce02e41c582691e9e23fc325884914f6241c481903521423d6a766c09309d90e2e47f80e701720e2c40c8f4b0c320ce429e8d678c5e189c1724c6f907a23fc6958b8b18a6125430e86191d990e2e073864b0602243430c8c6f1ace33c448389031216244c1c589048bcb17742f2824e9ee318741de4e2182f204fa6c4c16101f3057406980f89acf2bec0a14d63825a03840af425b83a214740cc823920f63c8c29d801d04b6419c66cc4071c413156165813e98a73bac318906097170f8c801873902b92406480801c84b730b430f825b0b4e19ea58fc51d20c926ce28e8c12903309ac40c853f0d9614740d9497f963e380c5c548cb8a3e232a433c01d02563752424c2c7203d0bce135826d0a820a8c28f851d049d06ce135826d0546093a093c8671db1039e073812701e636043d082f2824f039c05c9083066e049c22480ef1079049e19b862d20f5039e05c81270366192c0738151136620fc2c6882b1b1218ac7cb909481cf146c2c685dd19b2039c01a8fa28e23) (ReplayFast.packedGroup 6 0x385e2ee8e16a1e70c0c0bf82fc94770c2451d482d9096062c41650f181b204da660cc1306812c5e58b836d198143be0ec8df8886f107423e8436a0cb18ac317856e828f051c83250ed8af608a2819c62b206514be594852f166538e63ad8e391f0512ee21584baa1d707545614fe1866e3f842964fd589723f5425950e9a1ce08ec83a50e7803a04d46ea50e5847e4004871c26b017601b2870c51f03a214b286fc1d504cd43468688d308af315e469485aaa1bb085c0884cf799ee14ca86dc1a903d9436632f803a8daf1b6c36b50d7876e01b286ac05709650a9615281f7045124be244892ea1a714842d650d1847e09140ef50cf854e09b2865c57921960b6c31950cd88c234a2865c2930ce1432625583a0a18f035400e50c3884e1114807c4b9201e12ca860c23b060542de0ed8fb8a16b075c29f4443866e110a0a9c153003913ae1f584eaa1630e5c8214b6583022d92856c42b07352f560b6816502e22f52567c427058e04d456750a3884a428631c8470a13b130432150958926112a352c4250d4935866a6841d1ac1423e1568205211b148484e508381a6035c25a507b8bba3afa83bc27f03dd41161ea9044a0e30a44127506b87b60d62833c5931d9d419659a8b9d028a2e524a9d06512aa15fc4a950658afa16144ab5041804200f2747c51d1d1e391a81dc17f05f23a92818c3e307352f161b5836d17893fb66e58eae9fd317042de898c9fb3023404d84149fab060409b4fd387960f545bd4fcf8a72078a7e6c53d03c13ef60db828d04053ece14382b69f632bb42438aca9f4f0f841ac4f9b97920d2c7cbc00d0026370a7c6c4c31067062c4194f619ffe3d2c2a04f598b8216ec2ed4df98a3637e279fc29504113bee07882d89def3be480f4ecd878a0ffa75cc1ff03b93ade0fc809e9d631bbc00e80e305a93a3620e847d1fa210da734c2bf2146418271fc1d9044a0b5c071801c9c5303cc6c04e1f8c5a1edc25a4e178a4215c22efc5df0b5937e62c7853e9bdb07647494ddb99ce088a6ebc2732061374e05a8e3e9b8300ac70f4d9f8ac213a26c4c1dd1af235626bac20f035e080a40dc0c30066060c722480b851a027a3bfc3cd06520d220dfc24b048e06fc2d5466b82da040202fc05f0cd61d423bec0c30a02421227ac5a709e91b9e28e85ac834b1bf437340a3815a00f200fc0a3003e386207ac7831aea12043e5877f034a1e0c6ba848708ee005c40d80f51fda1df23bfcd750c5236243c1848108ee202c6b7877e9b131e0c6ba84870c721f946b887789aeb35d43c187bf0c72130c3e54d75806a1efc31b82df0fa60c1c4da85830f85108e067842308b135961ea81a91305357e1c485aa9aab169c1ce4c5b883a115a409c54d18b51fae261877e8f9f122c6f68d8c8f071e0c40987eb0c723e6c3e74d398b92366266fc0351acd1e0e3c187cf19be34e40858d810fd534e666f844d006633d608880f10929337e3c180330232045c7d387ce996b1bf46a64c2b8c6e3e6a610c56b206d2d866c081e0959300b46e24abf85163ac253fc02d1f79260e2a68dd71f0d25fe35686650076235e00281ea919f39a41b38d350e8600440018eb890cf0144714480589f63bdc32347c58552075411547b983aa0b4a34ec5930a7d187624984448b43075469844eb85163ca2126c18b09f902e655f84d711ae29fc2458ac880bb02e42c9805d01cf07644c4405d8172201402e806903ae1a7202ec64b017220142c982250c3a017419b853d0c5a1124074897f0039017630e897f01ce02e4402861d0b26089402e80a90a7a18bc313824d0b4213ac00e8e4310ca35fc17145a1900a017405480b90b2614f4126851d01ce127462b8e570b4229e44348705995a2c1c66f8b1c8b4314f412684eb893a3eda126cd2b1a1a0ee202ec0e7093a02e44028593044a007402e862d0a3614e41268e43025a3d0c25c870507263edc276817d1fd10936313862d093a3d1453c84e506ae21a44558cdb198a05bc1b28d0519a5049636482e280bb02e42c98225100a039c00e849d00ba10bc721812d09720ec41c9886910ca3be4843812509da0d5c0468db70e6d017605c8593044a039c00e88651df204944758a7900b9049631b8cf480bb187405c8593044a2014073849d0a7e049443484eb003a050424e88651df223ac1ab84e50b26089412688690a7e017447c8db7115605be66d8cc506da2c6a02ec4e510ca164c16f887d02de381c39b83b711560172275c593211a3d8c38283b11a561cdc6db80bf02b9054e77c88ea824b187405c8593044a2014073801d024a14fc24e815310d221945c5835709d60b7c47c86c9054a1c4a275ce0703ee336439b415381b6049424e87b90c722192073c8050172164c07383371b81039e30e897f0172164c11285a10a7a18b431788670172164c2d0853d0c5e18b411280e7100a007407080dd01c202e42c9853d18ae04940a984eb092a0452275c6270c5a02a44c183b9080e34342758fd28b4302e42c982250b4218b431787c510cf00740708c2a8f8b168429c862f0c5a0cac30e80b90b263d4407088cf01ba189c3178867023a27044e387c51389260e6a28d2708e9233e07086270c5e18b423b8a791fb21ee2433c2e505c607dc36447fda17618c43b845a18172164c112801d01c22d8405c8593044a0074070853f01ce))) (q (q (ReplayFast.packedGroup 6 0x94c5964fc3878602d47128b3707ca2d0430084c5898a100a40dd111164d1b3669290be841306bc1078204808f08245958047103601dc041808704e209d413b8105165a2cc45a08d350cca385457b86cd16720d8c3bf834f166e15142d383e51fb5011e37086e51a6a19a487c8103020a2c9c001807500762bdc0238fbb9f762cfa40dc2091656206c57b80ad06d6385432f8dbd0206041400880850691206e40d83c706c602d41a4800d114a2c9c023863d167d206e59c86cd07aa0f4c5a08b3d052a206c57d46cd88ee3e2c5998d0b042e2cfc1b4877f1fca2cda104c2731f8606a48138b41203a1ab43588db51a6a1b9432f90f9020604145938011000601d40b98175069200ec5988b3d1a862bdc14b86cc808f0a6c36a8b41017e00cc1a182950aba085c7a7820504123cec0238b2d05922ca41328b3b04a62c8c22988f308e634943b846d58daa2c8c74b8b2f1f862cac10b9119817e012a7e1c27707aa15340f786ad0d6234d43728fc30205445e3bf86d59646114c36a4fc5815e00f27ddc63d0da935ee2298b229a870d9c1b18af70dab347c59d469384a60a7a262c36707aa1cfc712834f0d262cdc26286d5167934fe109804a8d7f0d9435f4d1d847e015c39ec3e321911afe6948b348bff0c8c59785ff164a01446dd45ff85120a6459682f90d910a660298fc482cb0a042a683d50b92079c1a18e59167e15cc039816506d22cec68f8b27164602c40b38dba82cb396459f816501622c9c68e863d1675059672c8b3f0bfe0a041ea854d1a7e1cf42ed859d018600cc14d8f9b02c60c3459886bf02ca2cf44c183dd06523c4c14c8b369a7f15341ea8ddd0d560d2c0098f8699f7162c59f850915ee345c05f910a8a1302d4140844f86ce411214ccb2f165a09e414c8af7015a41141b08b330762426214cc3d9165e2cb413c81ad0a9a07ac35885c903ce00cc0618e59167e113c59882990642190404f8b2702fa2cf2227c6e50a9a0f542848b3d0d762c9c68e8b3b089e0da41a746bb816205ac69f450987b2060c35d8cfb0dca142468e8d4306d22cea39dc2530e75341e01980c31a49206e1e386cd90362ce235dc271035a152c0f586b10dca060c02985ff0b160f540c78d7b16722cdc05883dd164e14246a1835f1bb20ec4599429d830600cc2a483e70d7634fc05080b501623c4c59c8b27165a142414e8b372006057c74246bb8bfe152413986bb1a0e2cb435386b10d9a176c2ce859f166e39de2578d449a0f0f9c0c180331e2602fc67dcb4d164d1bde03a85490d4e1ac43668cfb0b3a167c59b86f71a891afe1eb8f351a7d05962ff854904e600bc0d3800b002600140d68b2d051e0924127825105f20a7c59286bf1bba198c782803d166a2bdc0b28b3d07ae05c46bd4165806e0a3c1f3818310363c4c59c80bf079629640b28b2699f739dc1e183d507960f5c1e88b3516722cf459b803719f606b4596828f1d8a442a67dcb3d0a9217242bd827303ce07ac7dd8af71a02341c866846719f62cec222852101720e827ddcdb51f2b197c0214d3f8bfe15241398d7b00a601440058b2d164a34fc0f582f9051e0944358824b0d9a16742ed4d7b84e600bc6e1867d0ebe069c0d6871b04a22cb42ed82b91ab2167417b8d468def058c37b83ef1af6031c593816502d63eea6bdc3e1006e15247898b2d035a1a9c69f86ad04a634d45948d0106aa11342158b231af6033408146f7810a2ce42c58b351f2a1bda7ddcb3d095e2c9237bc3e10bfe34441d083a30b3a0ffc73b871b0ded3e5635d84af1eb32cf479ac17516453ace26484029c4701541e2803e8ec31d845914dd3852e2bee18e8b308e5f1abc5914233874608cc59886f382e62c8a119c3e300ea020c0b18e651fb60c5c2fb859d0b4e0bac1ff8b2d04661bca36ac3c70e5e1b543788dd307462bea397c2770c020f1c2ed859d0e5e349a6a1cfbb1e692bee818872f895e1aee592816d16451a4e1948b37064e2ccc0088007001a162c59f82770c0202d41e380310cfe022433e8e230df21b343498e0d0746100c27885b90bb6153459586bb167a40c4801849f164a3ab40918b2905d63c1c5968cf904a2296235dc0b50c02100c13b84f31a862cec5938d1f1b822bda2c5c60104ee02d435d829f0a8e0f1c2c5873d1eb1162e3008277016a1aec14f854706ca1cbc2e2858a8d87083c72646bb8a8e0d9413b8601016a0f1c35f86bb0d86377436a86f91e0a0d3c7598dd308060ca4261859d07462cdc57d8b3c8e332cbc13b8601016a0d9c88b8b3f22323e54360829f04a20c741918b31164e05ec38c4f958dc6199c7ca8f048e3341145958293035e151c38c858b0a520c5c6bc81e2a2332cbc88b80390455445e13b80b506ce41145958601078e08445948021007a199c33486c10df20a7c2e38dd2a22b2cfc889ce9722230c8c597510f87ba443628084eca2170c8c59351098c822cc2883c54d064e0f541a851058c822cf2450c06302c122464488b0706ce32ca448c35b06c22c52253c891094e122c45051038ad6396a880c0f71b0122662e38898a1bf0aa486f4a69861229a251ec30914791196232845f0c6543fe23384691b1d397610485ed04550e960578e5d074943f61938f04a1f70fa42b58358a1f3059c22981049d9b033c56443a5874a3b3287bcf4f1e9609aa87ac1332051) (ReplayFast.packedGroup 6 0x43fc59483590ada36bc6c783d1211e2cda89bcf6515ee03441e58b39226e44ee59491398042386289bc09b012644bc6869135803a3be42b3913391d60d4a897cb311b3644561908b2e81a30344028911382c62b227b2c09b011a024c57b807704fa0a0c13b8b2d16622cbc7b2817f03062c9c5918f0f167a443459480210076197c6de87431fce443e2269122a21b366c1888f22a1f7219c86cc44d06a5432601582810a92370c393800521b13ace14083c307ce0f6c1f08b3d16722cdc1bf80af1d66388a847c5ad21911b360db8b2d035e2ca400c908f0ad606ac3668b34a11f06dc59681af1652113400c8f25166a11542298b3d16760fac69281831c563ce488680caa0af115487d8b34a04f09f45a08271165e06ac7154fdd810e01dc13780c91c5e1d1c1ef83d9166a2d0459b85470652347c8938af69f7709c413e8b2f168203241ef8e2e9d770db42a58eba9f4f0c7c59843a7878e00841bf8fc50cd21be432f86db015e0e9c5a085fd0a8e100c7518e25166e0f8c2618b3c874f0f1c010837f1f8a19a437c80af07ca2cdc30183a707fd3e8610b82150422157457b8b2f16523e1c59a8fa1079e442a7d0c2950be53e1e2ae8e5a9f0317f43008b3f042a2cba781c213042e2cbc2c58b3e9a7b34f4725c0b5221517fe05a8b270bfe152c88a45ff835202d459380b302ce00cc0f686ad1a6a04142ff832308aa0a045978b3d16820304692473b816a2c9c0b38e4b165639d43568d35020a03fc22684550e763c3a73ac1a91f0e409c0f68b4104de09cc1ef912f165d392e05a8b271a1634fe10991109a7b2cbc68fc0c11a7d345e05a9113164d1cee59e8181221d1b6605a9120808f114c02346d58c822d0205fc2130e7502d67dd80b5166a1b5436c40b5817e02d45958749842e012a05ac0b50db32cc43a491188dab1b545a08d171656446410f8b2f0db20f7c85f8b389a2f02fc02582171f751d7e73a8104816b02d436c4749843e1cee18e8b2e8db302fc019817b0db22cd436a8b41052e027a36cc033017e3d945968d171652446410f8b2f04f206a40f486a91b8e3c1c2ce86ad0db240245a0859f166e34ac6948d450b1e02e439d8d1f0f120cf239dcd291a8a10ac24f844d1a5615147ee8b23053a2c9473b8b3d08da05d4087849d09e2135205ac0b51656085c78140b587c20f6c1f383c320122d0405a8749165d02d614080bf1a2e2cdc02a8b3d167202d459481a9164607a46d48f7e8def152c2a48b351c962d02007c173005a002c6f081070d56003a005c00900163e822e9c601016a09bc149828f16562cb467d8b290d4e34f4349452f84de0a1c59581ad053b07ac3438f8081732d041ea83d707a22cd459e8b3708c22cec86984611a8a1fc42e980b8838f2c8c0ba8b3d02da2c940428545089a06b459d852f16620a245978297168218d404e809508e2071c73b8b370b3e1cec5948d2d003a03646998b3f053a1bdc1c08af68a5f09bc0b9901b03d5071e11685e921a506ae029856b166a00c42ae8b3f01420244046808f03562bdc06180bf225a2ce45938b2f078e181c1388253169a1d7a0d5c1ab038615ac59a855d167e1514050809100420db401e8ec70cbe19843338b370d663e9c32886c1165e09c41298f07038e0a7c2ce852f0c0e2ce41d8839c9f4f032459c8fa7078e0f2c59a856b16813e9e0628b2701922ce46de86db0a8a014c82b8b350e7e00447d3808301fe2c8a82bc0c5164e014c2b58b4104fa3e9e6d78b229ef306ac7bc4dab9b5600f2715c0c115ee00840628b2701922ce405081671c560f141e38b37166a3e9c226803b1b5a0412715ce2b20ae2cd2715c0c5164e030457b816700a600ac0648b39014202440468367119e1154820844d167a197c33486630e4e1be4892827d16622d0473285f71c5613b282bc09109d13dae1f283d916822ce42a38b3f042a085c38c8af69e7b0a4c00d80d91e7a18cc475863504153cf6066801b089a0a4c01a856504163cf4081868b0dca396c59a88d31a4a399434a908f0b462cbc59b83230efe2c9c6a180c69e7b05fc16d8293036e0be412785a51ed623ac09f4e6b9b7a04145914d6986da2cfa234c1830b4e12e4277431b85f212b401b818307ce3c4c050831b165e030457b84690ceb1abc595446999f20a9c7de8f4f0c6e0b6c2b3863286370be425683e703063c4c18d8b371a5212bc79e8469027e16a46b4431b9e860be425683e703063c4c18d8e6b16750c6e01682f90cea050482b831b0a42261a72cc44d0502406c8998549167e39648138b28a2670a040f751318022004c7d046f58dc21b8c69a8da90202003e00781ea84c71bd43788dcb04c544be2a2854b0be6183c59f512d8066030404f512b9b722c8a894c36706d62ce42808b3aa24f0db41a58e3b9c76010a892c05304f63782891c353166938d61398279165e38d4596510d87be4432890c31f164d447e01a8e15223b2ca488dc1af0039445e6a18b2706ca445285fc273016a0fac1f28b3d166e442c02a83c70062350c88b8ddd1e6a37827e1c34b0a962cfa1e7cd4300622cbc05a8021007a197c7e18b2b04e614245a083eb07ca2cf459b8f35079d3f0e6a18b2f016a008401e86690df2199c360865f0db63f0c2a28fe516820fac1f28b3d166e1dfc80ec45516453f9659780b504ee1c643008f4f053e)) (q (ReplayFast.packedGroup 6 0x2cc4591817f164a02fc5958db90d120c8c6d48b2f1a32436c59445ed81664482068c0bf1656012459c80af01a2058c13f8dba81a3012459c80af01122cd405f8b2b0136014403e8b2502fe2c8c59890d9001d00fe0248b39015e00fc028800100122c940bf8b23166240b4757403f80922ce4057845f017e2cac0b1803f04fe2cc40bf8b23164a384c02140b380922ce405780bf1656058c05a817b01a22bda057c0af01661ada22fc54501122b9c59a40899646012459c83c7017e2cac0b18089164e02cc22f8455167a060c0c08b31164a3c3c13f80511591117e0248b3901122c9c05983c708be2cc40bf8b2510ce02fc5958273165e117c59880491672022459383c70166233c57b80bf165634642ff8b2888bf012459c8089164e0f1c05988cf0bd902260248b39078e02fc59580b502f205f40bd8af7164a2cf459880af08aa1d72024c04901122bdc05a808d022a36da024c66308be2cbc0448af7017e2cac04d808d1a322ca40d481e903da39d41408545166a2d041ac86150092105a331c08915ee02d459386ad1a6a2c8c6dc8b2502fe3e9a2f6c6d915ed117e044834d9c962bda056c3d30cc62cd2044c0ad166205fc5918b25011234d46dc4089869a2cfc0568b3103062cf40bf817b164e02ac2f68b350cc62c9402880bf165600bc0b186651c2a2ca422f80888cc70f5c8048b4088bf02fc595809904f209cc22f45ed815a2cc40bf8b2500a205ec59380ab03062cf45918f0f069a2cfc05f8b2b02c602641e984551fce37ac7c98d35165e09e43328b2d1c2a114459440ad964602fc595827f02c602b469f8b2701561aba056c6891b5202fc595834d167e058c04c8577203236840568b2908bf2cb4597845184ba38421a6c0bf16560d340558b2702f205ec5918b25166234fc6e886891a6a00146d486652276151483b434d869a02fc595816308a22cd42a5836d1f3609fc59885ed1b5a010a228cafb166e015405f8b2b0e5e2cf41a681630136024c8648b4108a22cec3318e1500762ca400283531a1a18d422f85450ac618cc6e18f911f8209e45978f231659198e02a80bf1656197c3318dbd1e6236bc5984451817e2cac3978b3d0702010c32f86631b7a3cc4598817f16462c942288f0f0cd52bee05f8b2b0e5e15ec04d80991a5634a41aa854515f62ccc0118379007a197c6da86a7165a3d5c6a28f33085604cc7f6cf41049d3d5e29085a70ae12bee6948d2b07621e048118f570a423302397c0bf1656058c0c180d0869b01e404380bf1656058c39740d1966215dc59140bf81a20d346de8afb165e084c05f90571661399e04d808d082d1b3605880ad0d6f2c9c05a8af6817f0d346de86b701a2058c0bf85ed16463c3c59a80bf02022d043668f1495f70c8c18e8b2702f62cc22f6c16302fe060c5918f0f1cce2cf21a6c0d10cbe17b41a68af68bdb03442f68b3f042a08445978b29015a38522f6c0d10bda2cbc1068b29004244ec020836d15f62cd22f6c6b701a2026405680431c2a0db45948b350bda2bee2b58b41017e2c8a35bc0d103f61adc57b8fed041a08445978b3f015a2bec32f804306fe443257dc0d11fda083457d8b2e9fdb1adc57b80d103f62ca40108fed165e085459f913b0cbe36f46d790cca27700ec02080af221b0db459c8d0d166943365988dbd20af448469fc1791a7d3fb635b8af7004202b401d865f15f736f457d8daf82fe34fe89e8b22984302d440d46ed86b22cd235bc0d1069b02d469f8b2681a3308406842598ac20812068cb2302c6026457b82590156034459d90cd020a34d4332804300760e041b58021167e2cd43768b2884b32c9c0bd8b3102fa2cf412c834d0da90966593817b166205e47878b25034e06bc0db8b29165a09641178fed0d6d034657b80ab1b5e2d041a681af1652008401d865f1b7a443459880d10642415a886c16302fe1b3478781009b5f2bdc0558163211e44ec000800300422b24594827704fa36bc597910d165944ee055816322763d3601d80091e9944ee0158163015638646ce8b25050605fc59850cd95ee026459d845108a62cf459a818102fa43345928b27167e02ac376913aa25f008459451158d161b941a74c21811a012a1a6c099040a1574610834d166943ee69b8104a19b060c0be8b2301a22c9a1a6cb3f16460d3422a8b3d030605f459380d11a3e44421a6c09916462cfc102854502c604143458d350dca199469e8af706da0104003834ca0af2cfc82b8b2ea11f0f541eb83d1166a2cf48668b369ecb11541a740bf817e05ec7b28b26817f2cc405f8b31211e2c9c0be9104a11f2cc40688b3f042a44527b2cd3f03062cf41eb817f164a014404d8af701563d947c990fb1669415e046855d1d123d3c1354daf81a22cfc57b80ab013206bc89786ed1e762cd42a2855d16820f5475e8b330a762d82068c0d116822bdc05581631b5e2ca40108e1900762c9432f81811b7a2cf4082844d20ad36be0688b4115ee02ac598908f166a0db46d78043167a197c0c0913f9b7a44f66dc8b24a26f0c8459840d195ee02ac0688b2503024414598508f966215ac7a591149b5f02ac0b1808d01320db422a83d3201a233c141827504f62ce45a08b2f165a1854106818584ba0aca068cf65030a2cd41ea80d0830b061c08e818500a23d9404d85c915ee44dc0dd81af036e) (q (ReplayFast.packedGroup 6 0xc561c4807d002a09bc00d820b1e2a3afa03ec01504de033400b801b007e01f45a0828304fa09dc5988b2d165e416c6ab82f905d609745928b29062a080c10a82a704262cfc04f8af71fba008459c837f074e3f1459a865f07ce0f843468b3d1f062cda18ac01500fa2d0413e8b2d20b60a0c59882f9164a005c7e082eb019a00fc59180dd085e0e4459a83151a8a2cf459b8f830d22372c6dc4391802e005403e8b4104fa2cb482d8fc105062cc417c80dd085a10bc5918277165e355c12e82d704de0e4459b83a11a3a349c04883d9056e2cf459c81fb1f023dac22a8ade8723005c00a807d168209f4596905b1f820a0c59882f901ba10b4217801b19d62c8c5928277165e020c13780cd007e0e241c88b3d09ca391c1de8b3907fe0e2c229850316750e2e1c5810087ff0d6c19c8b328723128422a8ec30ba22b4a03ec0cd00fa0f7c1f483eb07ca2ce459a8b3d166e06ac59184551fce0e2e69b877e83570d9c88b8af680fb0054043807704de005c00d803f013e01f41278b2d04e22cbc8968af7049215142ae85650ad606ac59f8b351652366c4c3912701b62c8c0038e19164909262f782ad040901f61378017002a3f0403e85f5010315941c5407d85d6005413780cd007e10bc06d842d16460e845928b370bea15142b58b351c7213bc59e401584de005c00d803f16560a04139827916822cbc596801500fa092436f85f080fb2cac13c8b2d04fe2cc403e82f9002e3f0400a8281168200fc0408b3d137211a421784ee81032cac13c8b2d05022d042d38b370b3a09fc598807d05f22c941758273165e005400b8f2b164e07d459c80870106033427b84a11f061a5c350871d07221354194844d0faa2cd203ecb2b007e09fc59882791dc62cb200acb2b04fe2cc4137803f062e0a045a083e5166e0fa459a832907d62cf400b81f5167209e45968273165e09fc5988087010201f406682eb1f820be459284a11f061a4434b8ddd0d420e442ce8fc7165206a400a802115ee3a5c88b8fc283eb0a045a0803f07be38d20ddcfbb04f22caa0dcc35721fe2cf40dc81bb08ca2cec0db84e916822cb413e8053015e02441f08b370b66167c0fa874915ed07d627983cb00560df45488eab15322a3420184cf0ca9069e2a4828103d61ac437c8eb280332c8c1e580af0a4615142e4802d0032069c5958287036e07d42b0856d0ce22cb459f805304fa17f433e87270e361bc42ed859d0b3e2cdc1f08f11073a10ac1d186bf07fd069e00c80af034e00fc14084f900a601545968b37050a06c41f08b29225a2bdc0f58db50c2b197c70a44f9850200b41e580af034e369200cc01902ea059c0b98b3d164e2cc41f38f2a853b0a0422a854d0539117e1e583d516721d1c59a4011852a0084057803f042a2cfc1bf84f9007a38bc32f80c5055a1b6c6de8b230bfe004422f85f28bff2c9c0b380fe8bdb0c7c0628b2689f30fa41d38b3488bf15142b5873f16691146057803d06ce0dfc1be8b35167e2cec7ff856108ca0d5a1b4c02f015e368435586f322490c6e142845084c70fa401f8253851644b210fc28b1bcd05963588db50dca197c1a580070081058e10f82130ae5034679a80d082ab2cfc1d38b2881a30d9c05783d5006209f402987270cbe0554068854d16563d2c8208b2881a3014c13e83d5006202bc33f86e506ce03420aac031015e19fc37283670a8a03467b28b22816709f40aa40b187ba030c0688b3b0a02105c058861b184102c605a8b27006602c40598b2e81632cfc0248b3502ca2d042a383d500660f74061803f013e09bc0688b3b0a021df405a8b27169a0a6c058816306be2ccc27683b1089a2cdc591832914fe0d420b2c03307ba030c01f809f01a22cec28080b5164e2d340248b35052a0a445958b2d09da152c353844d20362c8a068c3dd00922cd405a8b271a2e2cfc1b480d1165e058c683913682c7030c0258b3f166a2d042a38b2f0066030c01f809f02c6202c10781f9165a09945948253131d058e59a8b41165e2cac0b2822281a300cc05a8b27016739fc7d3404987ce02d45938033007e3d0c1a9844d08c22cec5918049165615ac2b08b41167e02fc0598b3901863adc68540b3879602ca05fc03f04de09dc06840b382ce00b405784f90bfa0dec1318402809302cc0248b3907ce02d4593803f017e09bc13980d1a25a2cba05fcf430a8a0f9c1a9844d1646059c0568b31015e0a644338b2d06362c92059c0b5164e0f9c1a98b2302ce11347a18545010e1d7a056d01b20ed012605a8b2707ce0d4c5918167089a3d0c2a28033007e030c0248b41013e04141488689165a02266d486a6809302d45938b2302ce396201fc03f15ee02d45938049167a060c7d340499646012459c83c9007e2bdc05a8b27015e022459a80bf1656026c056817f166209fc068854506b234ac2268b3700aa2292056c0bf165600fc57b80ad04e62cbc68c8b2903522c940248b39016a2c9c27b83c901122cd40b1809b1b721a243458da90e3a07b42a283591a56113459b84a109a902b659280511e1e012459c83c9015e444a01fc03f00922ce40578089166a02fc595809b06fa0dfc59d8b3f09d20d4c35c85450ab6113459e8b41164602b4140800f10ce2cc40bf8b24807f012459c803f07922cf40c18b3102fa448201fc45f01662c9c01f8af70bda) (ReplayFast.packedGroup 6 0x2ce4372832908aa06ac1a44123965e048c36680151656119403e8b351646005c01f83c3078e027c59c80c3018e2bdc3a08b2682471b340408b41002a2cac08e8b55164605b403e8b350022033401f809d052e0a445988b2d05da0e44232812307a60f1c24f8b3d167213bc6f2842d1b9102060408b2f0d9a1282040c081013a01f459a801516561534591816d019a00fc1428289165a2cc40d6852f05da0a74226845303e2128459e8b3b0d5202bc3478b391fee048a040c07d166a0054595854d099e128200ac07d166a2c8c0668017003600fc00a8081014202bc3668b39165e0a1c717821f1c8e08141ec8b41167a085459b8b3f0a8e3b0a040c051164605b4008802d023a00541ff807d166a005c00d803f07860f541e98b41167a0a54105809f05960374217842d09b1005608e807d166a005c00d803f08d20a4c279801504060b2c06e842f085a11941e183d3013e136459e4015823a11a414984f3164605b4028807d166a00b4008808116820bac00a83d504222bdc3938615165102060408b3908d20a4c2798b2302da01f459a80cd002e00fc2ae83df167e027c023865f1b7a06ea040c1fb08d20a4c2798545164605b4028807d166a00b400883c7010219fc5a086e50aba2cfc1b28f6520962cf2279c545099f01f459a8b23019a005c01f80a1015e027c59c83dd07b22cf47618b3688d304745aa801b08d22cfc26786cd165e08546f782cb05c5133e2348b3f0aba2d04250c07d166a0f542324469823a01f459a8017007e15ec175829508d20f0c1e3809f1672031c0648b27226e2cba234c07d023a15ec175829502c61196591816d00a21146016801107ff03346e242eb96aa41942b7862d01b909261ed8b3883f338bc59540b985f22cb203ec07d07ce2cf459183c302ea0f6c59c80af019a00441f08b3700aa2b2203ecb23002200fc1a984e9089a15141248b3900fa2bdc05a83ff01862c9c025816703f21d7c595407d81722cbc1a9842d089a13a459180cd05d6118459e8175020234d43668545164600444bf8b2b00fa15ac06c8b41164a0f5c43342eb81722cbc36684e90a8a0d4c0088b3b08a234d4332897f1656158459f8381008502e61248b3909d20d4c00b803f05d6032410f8e3101710926274854506a600440578469167a118459d804915ee1194228837d165e1a2469a82491b52199459588d7007911961a98469167a118459d84511a6a0df4332846488d302bc274854506a610b42268b23002203340ba83c9020e01440058b251656036403e44658d9a010a22fcd9f167d092600d803f05d60a1c717874708be092459c40a3814600140f4445196460334226810285d72c8c06682eb050e0a241428b2b16622cb41a984e9089a15147bb83c58d0e1a9a175cb230022033400b803f013e1d1c89680a1018a2ce457b8b2702ce03fc5648d3500a200043328b25007a036406d837f1a662cfa124c3c516822cdc2b582eb04910e4634886ab035a07a218acd43208a2bda13dc4b50741058e00b803f014202bc04f83df167102fe06380c9103502061ea8f0315ee1c641b382150ca6151c59f407d8ace15b43194015868602d40b1881a80232c8c137807d04f62d0400d80150022082c2f380bf166a020c0668081037700fc7f38101167a113422984ed167614142ff408184de005c01f807d04f62d0400d80150022082c2f3809f0aba2cfc2a280bf166a021c03b868b1a6a1b94332804706ca0d2c7b2834f000e0ca41938b3d089a00f459b8b3309de2bdc25584af0fea0cec6ba8fb8808f2ce40618af706da010a008c27b168202fc59a807d002a021c066803f059600442a2855d0aca179c0408b3f11d610bc59184ef167a3f9c761868b166e1b942d38f65165a0d940dd8b3880230b2c13d8b41017e2cd403e859d002a021c041807704de033400b801b040a0044597827104ea2cb459885a50b4e0b743198b37164633ac06d8329164a0c5457b8217041e2ca4767912b008e1a0c59d86eb0e760cf41c78f1916710c5607f8e191a6a00843328b2900863cec6b44011807e3d2c109821516522bdc59f80111fba2ce213dc0bf166a01f400a808700ee09bc00d85c904ee2cbc13d8b3706523afc1028213042a2bdc59f8547224d09ee1418b3104de00fc18c807d04fa2cb42d48277165e0a0c59885c9017e2cd400a8087010601dc13780cd00360b2c16e8633164610bc06d8b2504f615142b783151a2e2bda18acebd01fe2ccc69a8d03202a199459c8b2906ce410213dc2051e96084c594913915ed02fe03e8015017e2cdc1758b41050609ec59842eb80363c542b585a305960baa13dc26f002e00fc05f8b3707c2027c52b80bf166e0f8403e827d165a16a41659132817f00540418077019a0c54165827b166202fc5918391168209f413b8b2d165e3c8c5948d1f15ee100e0108e1b01fd0e46591856b1e4a10b479e80dc84f70b2c03e8015050609ec5a08b2d0ad61694175c8eb1e4902fe1758083019a2c8c1c88af701fe1a0c34780bf07d20f9c5a08b3d04fa3e0c59682f9164902fe00a80bf168215ac27443ff802e030c7244391862a0b2c01f8391167206ec1ed8b2d05f2037421683528723020c18a80151646033407f8d350cca35e416583890722440c5a0439180fa005400d85c904fa09dc76c8b2d165e08fc22881e3225d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe40238747166a0db403c807d002a3d9401a854b165501f61b686e10dca34d43348fe700060102023caf70d9a2cbc03c828b050e0a145a08b2b165a15243538047166a0db40b2404796461b34597828716560a2c5a0854905122cc40578b3900ea02b42268d00802b00fc05080af16721b34597821f16821d1c04f8b3507b200441948b36802709b415c401186da3c12007c0c9043d003657b8079010a021c007803f001a0a2c723400f806a19d2006cb27165e44dc5938af7001e2cac1e1803f001a004427690250026400c59b83cd166a118459d81130f12129a009c03f078613b4226807900163c3c3a18d350cca447a008caf7078600fc2808305081e2cec0898e650ad615a42ae8b35178a0f34229888f166e42b4238400f80f2021404386ae801b0a543a08b2a801700fc00b8b2300fa2cd400a8b2500160f0c1ea83d3079a0f1c5a08b3d166e2ce4257839b1a12400c5938305052a0a2c5958b2f01621d0457b400b802a2c945918011019a005c01f800b167a048c0078101168207c41f5809f001a2ce40638e51164e3fcc597400d801e002c59e8101168207c40068123164600440668013164e059c083401382022d040058b3d008e2cac03e8b350022005c05a84eb1a862bdc59780130dc61b946d486690145004e03e8b35008e2cac6a1801702022d040058b3d09d62cbc05a8af71bae15145918011005a048c007800d03e219e41f58015164a1dfc1a48b37002612bc119839a8203003c0058b3d002e00545928101165e394459c807d166a011c595854d001a048c591801100a2059c59380b50629040603e8b35008e2cac2a6800b167a003c00681231646004400b805102ce2c9c05a8ec515ee142459c400f8246011c595807d166a2c8c0088103020205545a0854d001e2cc4144828f165e2cb42e986a716721ac43728f37220e2cdc6818b328203048c0238b2b00fa2cd459180cd00ea1b34597828b050a04045a08b2d0d121534044415582462c8c00880cd052e0a445988b2d02e638f2081c12300162cf400a8b251646004406684af166e0154081815516820a5c5988173020d05560818015164a002c59e84af166e127c0918047165601f459a8b23002215340078e331662167c1478b2c8207048c0058b3d1646033403a86cd165e0a2c142810116822cb434186eb0205048e0238b2b00162cf403e8b35164600fc22684531676048c05786cd001a2ce4597809d0a020a2c14284e716822cb42a686a71806040a091c07d166a2c8c2298b3b089a011c595800b167a004400b812302ce2c9c05a816315ee2d040aa8ec51672350c8224155813a3ce2091c44d02462c8c00880cd1592002c59e8015164a005c01f8055166e0f8c25784d9013d048e0058b3d002a2c9401f809d0246015459b84af09dd048e2288b22808f002c59e8047051a2cb414a8b4100a600441438b2f0d9a2c8c0168293166205cc33f86a102060274066803f020e11342774103802a2c9403e8b35093e12bc69d8b36808f002c59e8015164a036c5918011019a005c01f800d0246011c5a081f107d6027c083817316623cf414e84d8808f048c023800b167a003403e8b35164603341758af7119e0d9c59381550a8a0d3c3708d35020505561758af700fa2cd400b801b040a1c647a5821502aa3ca2091c04700162cf40068b23002203340918af7016a2c9c0b382eb168207c456442eb802a2c9406d807d166a005c00d8f03040608144c38559167e347c2c58b2e824701f459a8b2308a62cec226804700162cf40068015164a0044066803f02462b240b38173164e2cc428284e5053b04d418b416387d63ce2091c07d166a0d9c0058b3d002a2c9401f805500022cdc01e83e3095e0e6c33484e707461be427883fc808f002c59e800d002a2c9403e8b35164600b40088017007e2ce476283dd164e027c0b380c315ee048c226845316761404273849f095e2cdc02a83290cee1c9c72086eb0cbe008c010838d008e2ccc59483a31d5a2cfa091c00b167a0054592807d166a2c8c00880cd020e403402a8361166e2ccc2578d02801b005c01f80a1015e027c1ee8b388017002c595812305262c8c0ba807d166a115400a8b2501b6036400880cd00363f9c34586e502c6041c0298055001a2cb459b835105f2151482d820b0b520b74319416380fa2cd400d86cd02c6133c597829d1681048e0058b2b00fa2cd400b801b007e048c05080af0d9a2ce4597821f050e2d04267829d8a8e151459f82150409048e598807d166a03345918fe71b96002c595817508aa00b40088107224a2cb414681f10da9002e0918b2f00fa2cd414e8b410a9a0bac591817508aa004406684cf0016041a175c07d166a2c8c0668285165a0f147f3429d82462cbc591817500fa2cd422a8011019a0a2c0b1810703e30054592801b00a6015459681f1166d048e591817500fa2cd422a8011019a1b340918af7016a2c9c1758b41020e006c0298055165a2cdc14e85a720e10bae3668b2302ea01f459a845500221534028429d802a2c9417c913682471b3409141f187ca169c12781350741048e5918011010305d4357405197923e5c1a84015824602045a0801516562c8c0b68011007e0a2c0b18051225a06ee3578af680a302045a08b2302da014403e8b35005a00441e183e507d60f7c33f8b37167a) (ReplayFast.packedGroup 6 0xfc59c80af06ce01245968e2f165601e401e404980922cdc59a8b39003200fc0fc8015005e2bdc71280890dc5012659c8081009100f600a802f15ee0a1415a825d007a2ca2024c019007e38bc5958b35002a01245a080b509ea2cb205ac3c7005e2bdc1b380af04f2193a058c2850309020600c803f1c5e2cac59c8b35001e2cfc03cc60f16820126140802f15ee02bc2274019966a00540078019013a012459f4019813a025c59f802f15ee00fc10d821516522cac010801916823e243588db50dca197c0238b391c8e0f64089404786ce3f1200cc02f15ee008402083eb16722cf480e8ea2802b003c59f802f15ee0054595801904362ca40108047166a15345a08041157e2ce412883671f8a198432881c4808f151403c802f15ee005459580af1cf60f9c1f48b3d16820a040408b22803300545958545001e2cfc00c8b410a9a2cd402380799a1a2ce2023c00f167e011c14280498c320ada023c0af001e2cfc00c8b41002a2cac2a68b350a8a34ac59b83d100aa0a0459681ad09d23d0c7378b3d04a202cc7068f7f164500663078048802b15140078b3f042a0a1c7a58f4f002a2ce430d826b056500562a2800f167e08547a78b2d007e00545a082870e1a011c59a802f15ee3ffc1b380d1167a0f8c2d88b370b3e085449a4015842a43dc744400f805e2bdc01f80150a8a0064595803500f23d2c5948047166a151c5a0800f02a9011e143802f15ee028c1244019802a00fc2a4854b16822cd41458822802b00540178af7006e2cd41b68801002a00dc01a857b2066416400c403da1b600846d54019802a00dc0178af7166a0db43f04015807a2d042bd802f15ee00fc0588015165615cc0918e31013e2cb4023828900a61a9c59886ab1b6a197c021802f15ee0e0459d86b9211e3cc459e4015816200f45a0803f1c5e0f0c00c8b35016a2ce41ec83dd1fba2cdc59e802f15ee01541b68f35002a194a05ac00b015e059488e4019850e002c01f8747167234bc0ff8018816300bc57b803f016a2cac03c82871e962ca40588165166a1d1c0518b3882d3363c1024165805e2bdc0108ec7166e0f640aac3a7167102d601e8b41005e2bdc01f82810246027c02384e9166a0f5405a4123850200bc57b803f013a0f0c05880b5166a1d1c1f383e116722cf459b85fd06fe388c0d3817102ee06b45928b31165a0be479181a9165102d61b6864e816300bc00a8af6807b00fc145809f007e003c59c802f15ee0f9459b83e9166a389437286690dc636a41e1837f015e02c4595803d005e2bdc0058021223902c60178ebb15ed00be0178b351a2e2cfc05a8b271a7a2cac2a580b1014203040618b2f167209cc1e38365169a3e6a024c28b056d00be0178b4104c63082017c049167200bc685404980922cd468b8b3f0b162cbc06080b08093012404880b1805e012a024c03f00922cac7258b2f018238ba024c049167a44241eb8d17167e02d4593803f0d762cbc144912c805f00cc01f8e4b165e00bc0578b39001e2d04091874705122cc432080b08247392c597803f016a2c9c091912d05123e9a091cb351c962cbc10c8b2904262cac01f8d17167e00cc01780af1672003c5a085491f121ac437283d907ba044e59b8b3d00e71d6c591402f9c962cbc10c8b2904262cac0d480c11a2e2cfc019803f024644b41e1802f03ea0a0413f8b3916822cc413181130dee2cd459b836506520d2c3718da903d900be68b8b3f007e392c5978123225a0f0c1098b2b016a2c9c019802f1682003c13183eb16722cd459e83650a9605ac7cd402f9a2e2cfc01f8e4b165e048c89683c304262cac0178219165202d459385491f121aac0398b4d1bc101ce59f8b2b0a92172402a8073166e0f842b941239c962cbc1098b2b1a2e2cfc05a8b2704de0a2c144828516822cc4596854902d20a641e583d7167202c60588b3c82270f941294103878e0d6c72940cd966a2cac0668b2902062d04284834c819b09cc01880af078633ec5a083e507d62cdc59e8055065206ac066410384e60a6c1f28b3707d62cf40d58055015e0f0c85f8af700420f3c6e0816b164d04065a083e5166e0fac59e81ab0652015401880af078606dc5968271019b3cd46f08ddd203a0d22056cb2f0c0e1b341f483e116822cdc05681af036e2ca46fd8b2c815b002c69740a380fa2cf40578f4b1652008403c83e901462cfc1bf803d0cbe36f41ab844d164605d408240a3842a06e412c407d9d222cec1f3863d08bd01e601f8e2f1e962ca403c8b3f042a3d3c5968e2b164501e659180a101922ce41bf8f4b1652010c32f8dbd018a2c9c7158db9165a2c9418f8f4f036e2cc415382b880ef14742a0404180822cfc03b83ef018e206a03bcb2f07be00fc03b8dd3013e2cec019803715ee045c59a836b0ef501de30683df082e2cbc286910a80eb1d8457b4041967e18341ef80c900ea151474b855d0ab62bdc5958b35082a105c020850b167501061b5902f16660ec459b83cd06520d2c0b286e50d4e19a45968041063644ba03ac3df167e183468940158d9a2cbc0578b39007e00e40238747166a0db403c80771646005422a8b3d1c8e00d4595854b02ca07ba00acb230d9a2cbc0578b39007e00e40238747166a0db403c807500ee005459e8e47006a2cac2a591310dea0d2a00acb230d9a2cbc0578b39007e)) (q (ReplayFast.packedGroup 6 0xae2004c0050002002c13f827916622cb40048b2502c23cb2004cb23000209e45968007011607d459c8273165e00bc57b80a11b72386469a8023004219945998b29008640541bf8b3e800b000400380c5165e09dc5a080831646000c59a80050cbe39ac2268d7b08aa2cec0b18b3c800b001c063802f15ee03145978003166a0d9c05080428007000413b8b4104e62cac0418007014202440178af7001615ac1ac844d223e39ac32f40018002000c59580851646001c050802f0375000e0038003017e2ce2001c003166a0f241e58b3d168215ac03e40039646001c01783c707aa0f4c59c80c71682003459e4001964600ac007802b008e199c360865f0d662c8c0b68b2500120014595800100062cbc00380c700322ca401d8b2d036e004a01dc00701423c1c01e859d0bee18047858b40805700145958001000e02840178af7005600ec6ce40019646001c050802f15ee01ec0008f4c800b00245918007011e00fc024800502da2c94023865f1b6a0c5c6d080b8808f001c5918167164e031c0ba8b3d014200bc57b80431a860df459a86b9167500160238b2f1646001c0508091005e2bdc01587271bc236746f5865f0d560014226804303d60d1c2a286ec80932c8c00380a1005e2bdc03d86ae808f2c8c00380a1005e2bdc0628b2702ce1aba001cb23000e0314593816701922ce40508091005e2bdc01587271b3a197c0018043020e0d9c8874009800e02840178af716462cc40b980090aee2caa004c02f15ee002401dc021165200660d780070116002c00e400996462cc40b9802f15ee00ac00380a11b3a001c045800b00a62cb40048b2903620072004cb31005e2bdc0048b2302e6001c0508402802b079c16f40118bda001e0038b35008e00441f38f5880230044003912280230044595803f000e2cd401b801516623c4c5968019008e2c8c0ba8b3d08ce11840e3809e8033001c2748b34801f059c5934007800e0214023400780222cac00c8b39009200bc57b800f04e607bc6da865f0d621b9402386cd0c9e0dac59d803b000e2d341a88b27089a2c8c0ba8b3d07ba3ce2024c54d0a9601045a04047801e0044595802f00e900661a1800f00222cac139802f15ee1b3401f8509019a0d9c1e38b410c9e15142a58b3f00322cb4148809f164601243b68046809305cc0288b3080330044595802f15ee003c13983c70d9a0d9c327854b167e15142848b4100322cc40248b2300a305d459e860b1cc901260088b2b00a60f1c0178af706ce003c13986cd008f00ac3938f948033004459581ad00a60f1c0178af7001e09cc366802b0de6378435581e8802300441498b31002b0c740074011806a00fc00a8b391b9e2cdc00c80111669006600a8b39006a00fc7244011802a2ce401a803f0022391459e4011802a2ce4007802f15ee00441b68b3f00822d0479a8277079a0154366802f15ee00ac6f08ddd00e609dc366802f15ee00ac5e3865f0a8a3cec70a8b2880230f3402a8015167200d400786cd005e2bdc0088b3f00822d0413b8f350ca637042a280211e762ca2008c329001e1b340178af7007e027c1ef8b411c76004200ac035001e0a6c0178af7007e005459f837f013e02b459a858b16820fac1f28b3d166e3cd4591845507161dfc00186e50cd2011a00ac00f053600bc57b8015166a00642a2855d16821c6413b860100921b340178af7008e001c01180210e7e2ccc59486e30a7606bc36081df04a20a7a024c601078e00bc57b83670d9a197c33486db0df2131200cc015166a003c14d802f15ee00fc79d8b290042011c33386c11fca006410281010e19006600a8b35001e0a6c79d8b29005e2bdc01080470cce1b047f28b410d9a3e842fb803d00322cb201ec2710d25006601a800f053600bc57b803f101644441e78b26802b003c0178af70ac201f459e83c91f0e2d0413b8f351a562cdc02a86851645003e0178af7165e003c59f8019007a2ce400a8b2b050e15840514015807a2ce45978019006e005401f8049165201e459686a70d52371c028809f05160a245a08b3107960da2028c1ad00a22cbc00c809d07c20fa459b8b411c1e02ca03cc051007a2ce45978019006e003c59f802f15ee00fc71880b1202a0f842fb8b33166e008c1b983a4809300f459c8b2f003200dc00a803f0091014601e8b39165e006401b8015001e2cfc01f821b042a2ca459580498092197c6da8f791f122cb45a083e91c6101260178af7015e385201ecb2f003200dc00a800f167e00bc57b803f0082186c1ed8b411c62105c596827d1c5e2cac0d6803d043607ac5948db50042197c8028511164d00f601f800f167e00641ed8e2f165600dc7188b2d035a186c0208b41002a0adc158828904a22cc435386a91b8e02cc1178b37164a34ac5a090d31cee441200cc00f167e00f430d8019165608547d94019801e2cfc01e861b00322cd40178af700922cdc0288b3306c22cd40078b3f003200f430d8049166e01445998327008201e45a0405187621052024cb35001e00f40208b41167e186c00c802f15ee0ca402480ab164e014403cc3d5130635940d68b2906362cb2028c02f15ee0dac20b850d16750126007803d00822d041408b3507aa2cfc30d8019002a00bc57b864f06d6105c59d91290a1a2cf4593816b203a014201ec019166a003c59f802f15ee) (ReplayFast.packedGroup 6 0x16aa1b5c4df21750c865c98b9106422e3a1b4c5b50b7227fa1afc5b500450d661848d8b0cba1a621a6c2390b5d0d2e7a18fb6823f17a475f40bf823e02fa18dcef906350d2618488d8865b072400e431b8c72369c6fb43158dfa3d4a185c5bd13fd0bc6512818b11a10a56215829509650bb652f85b714c50bae15082a7013d0af641b88b6857722e40c58838852b10ac236420b99ce082c14a86e68567075c17a42b18c5618c47f6429f8c5e18ac3188f4120b641c42b8429d8842132c22b4299884212fc31f89e508ad0a3626183f315490a2e23d870a85130f4c7b242818c5a2aca13fc529075906d60da8fce84f3123c8514275806a202a05ec0bd21ad09ce16582e484df0f2c52c418f87aa063a131c6391be9096616488e084a7161c83942499502130c54442338b5616c41f4881e843f0ed419d421585f202340478da320be034c450418d895e349a0c4c35f21f9041e314902a807f00fc448836b06c60d74582403f807e041c1bb836f1619041e653837d160500fe01f8ca880a703c4015402383de28a401180530986285c2608a21139a06243ec8f6913da161c5178913042a2ab2029c1890c7a014c0f78a29020e285c27e871f19de087c323410780a607bc51484fd020e1b3c38f4107889a014c0f78a2909fa1c8c38f874f19de27341298106831307bc514818d142e12042618188845f1d3420f8ff0831b08cc51b81ef1452008c0c6818909822884215822f061243544ed422f83de28a40c68053004606242608a21139a18fc3ab86d30eaa1c941198a371b320c942e48913053613fc1f7861f0b223da20c6c02303de28a42438a0b10f21a944e6418980a607bc6188a2880a70924131826f045e0924131826f0c7e1d34363802303de28a412c8a2f031623540c4818d0fae131c2608a2108563c6c25a85c513b60474184908916a2366415e827d00a509be12c909084c7285c4f681ef1452130c12c8a2f0492161c12fc31f1369096e27d86a3094509660f78a2903162354119805d146d09260f78a290316235443c8481090e301c50b42338bee07bc326414b81be052a10ac42b0c723bac7b38563130d071e2608804804712f40f78a29038e08544e681ef145208cc32387670e4a13f40e381ef1452113427282330c8e1d9c392802313b6093446a87630d8e061c43c82490576422408e815b01be03bc6048a0a849307bc0e3844d09ca08cc32387650ece1c940118d7f0e9e0b8c31b8248804707bc514824d11aa1f64163802302a204bc217907f060508ce183831f061227344ed82330e461d3c129c913156a09265198d8d13d908ce0f784fd1451085623f89ec841b1b9408141c783de28a4738820d142e08544b685c5145e087c0f78a290c8e1d9c392824d038d085650b820d122608cc0f78a290552273410a89b5100a0fbc30f83eb0372424210ac307042908ce50b89ed0af607bc514848b045f26d410fc307139a085618486391022276a106ca3703de28a46c889ec83f307fc0e041f581de046a0f8c4931add07be3258a3703de16fc4fe41ef83e2244c3259055146e17044b680051466180c2fd83a309e21f5c3ed89ed03ea0fc41fd8a0b091237c48498d970e9a1d4c183830d139a0c2418586fd0e1e1cb44ed86770cfe0b1c375871d05fe04740f784d51ff612a4196838e83df00145198d4d068e0cac0f741f183f207c450541f9922607d63258cf313da28dc2e0896d20aa00140eb8a330a5a17343168515088602b42468a1683e3192c67989ed146e17044b69055091237c43a9874b0cb233bc4898005146617344ea831d0c1107be00281d71466150428a8fd683db05fc09d41eb86ae331a0f4c49108e5071e02e88d4807f00fc65f41c58a32173c2a841bb84b60e6412f41b983ae427c767867b215506ae2c990b483530e5c807842f01ed069e2d885ab052217ca0c2c1850906227a0c2c88d08fa223a029c0530d6905de67f80fa82e309140e0416985c60b94149816882db0afc836416b860e12f43fe41659df242920b1ce691d2505567268e92824711e477e4113801618b43fa4107942e276c080c3091bd1034675085b0819b157479f40c79e92154a05fc6470ec61b1c38784a505e102e609b813d030212ca05ac3a917e102ce00d8f51067902c606b801c815f137428983db08e502b624183470a9e3632055c2bf0865028e0698138811318d40fd82e50c6218bc4c340858b6209ac1f286728007000c2c485870b062bca040c54708ad01f6292800a80f72fbc50e4079858e401a03ac5e11cf901ce37782d680ab0afc80f405187c63c9a024cad109862b8a023c2c718a9010e314863105c501061a38554807f22441b98b0e807b00d488d403b8b2638fa017c425088500ae24787f080470b1c009402181c23c0200cc6370c5600644158880803318dc4e34013887a33c45b285268023060c276400f847e16c2006c01d0a4a0914005c3970b6100261dc83bf017a01aa003c62f0c4e0b82002c1d71bf1000e54d8a92800300245958b23005e2bdc0028001000e0284005800f165e032c13b827104ea000c5a08b2d16622cd402081b706da010c006913f0cbd003e0048b2b00022c8c003808b0016003c59690272239003e0088b3100122cac591802f15ee001400380a1001606dc0068b251c320084594820d04ba3622006cf2d1142))) (q (q (ReplayFast.packedGroup 6 0x9540438c70814b083c025808f041200cc02681af0406114471691191a32030c31b8559016a02940a48b6f06462d6a0a4c20f0096023c1048033009a06bc10184512232346405080c30c6e156404180b500620294081804f02922e7c62480cf07aa2b240ba84cf188a083616d847902a613620a4c04f041e012c06180a11a32059c1918c8d17660f547664103821a322c1918c42816b06bc29d83cd03c1029601880830066083c025808f041201340d7820308a215140508d19223238b405280b502920d6c08182890dc234d4106810d06462d72106c57b0002033c07f81731369052605a81af041e38b4101804d2232346402580a1011e08242a28083006202941918b56816b06bc1078e2d0406013488c8d190096028404782090a8a020c01880a5078e00cc22885590c6e013c05a8149021a0c8c5cd80cf159205cc0ba8c25186a0b6c865845d08f213620a4c323186502d608180b50dba14a43368e4d04a23a9a052c0a5021a324c60f8b711906059c027835b094102965b08529014a00045a98b6b041a1d42052c3c7009e02d460c8baf02ce3b32018c033041e012c0478209009a06bc10184510a8a030c68c91191c5a02940188bcb16862f945f3810d16c22e3429d814917c2382c7648102806300cc107804b011e082402681af040611440528545018638b4138810d16c214a429d803117fe2d2c5fa80b5875e009c1ad832702061b5c19a4031841e012c061911900620c8c5e84031814a0f54107804b011e0824019804d035e080c2288271021a2d8429d80a922321804018847f13de0d6c5e6831f17d900c6019820f0096023c104804d035e080c228810d16c214ec0548083014a00c42ac8637018602840488e2d05b6432c23c8153083633ac24a84f107820e6c05a8a7715462abc403840115560d6c7fd84cd075509c6107911906462f4a052cd1917c6083c88c8323179d020e107804b011e0824019804d035e080c22885591a324464716808308aa021c128849f014a041413b8b7f19923104760810d177d04166438c1b16da043423440a597f209dc5f14083841e012c0478209006601340d7820308a2156404180a506a2021e01981af041e080c025808f041218dc70382bf08f201346c3808d19f2021c3198ced05fd029601981af041e012c0478209009a080c22885590c6e020c70382bf08f2361c361853b0186023468c91191c5a11fc8658ced010e1b9c19480a504fa09dc6028b6318d2304463281451c4e382a052c0a5021a3602052cc9304e231ea043c20f009606bc101808f041218dc1eb8d888107021c0418033041e012c0478209009a06bc10184510a8a030c68c91191c5a0944052835d079204141a78323189e04345b08ba50a76033c61c80ff041b0834345434f99ae31245c2810d1d822f0a082c0870106114c082868b0dca0d3c7c58363197214ec22743c9991a308c26a836308650d760528033041e012c0478209009a06bc101845109ce020c2a280c31a3209dc2528453087a0d8c1ae8c810a760f22252c277014a00cc107804b011e082402681af0406114412885590c6e346488c8e2d09d613d41eb84a489eb083c02581af0066023c104804d040611442ac863705b611e406180911c5a04345b082d50a760f041cd85ab0baa244a275c27705062da460b8c7d1d8204345d640a584a2020c275828304ee127c107804b011e0824019804d035e080c22885590c6e346488c8e2d17ce2f7c5e58b43021a432c5c6815319d600940a4849509e2029224fc033041e012c0478209009a06bc10184510ab218dc88c8477093d13ae68c8beb041e446427544f3835e080c22885590c6e13be88c849e89d70c8c5ec44e784a2083c025808f0412013468c91191c5a434c194835109ce09f413b8c1116c631ac760810d174d139e26a827118f62d9c60a810d1d822eaa26acc9316ea308c0868ec117710d4668c83508653083c025808f041215640d782030c6e151406180911a3200cc194835186a22f741388bea86a3346413e827717b50ca6043808308a6041434586e506a20d3c19483631df211e41d08ccf04fa31d222ac455191209f4633445584e209dc639443d887a0412144c17508aa43ec14444cf82ce05cc61444ab895640c2263ccaf075e2dfa262cfb702a512a6675844889430c9c25044a596e2307c7608bb4894300c41ea8dde893f0f5c08a447f8c6e0afc17144798c6611c6217801c8753078428d8fcc816b0ea405a8b47075e2fea234cec11761119e3038ce888cb11f4243894888bf05ec0d04451835e4084227ceb103c111365f28ec116dd10f61ea9114886743e422991148843035c07d411f8a3a047c0d34415887e348a207c1d71bf2147476e4403808a066c06543ff83ae419a1fec525047a16b21f8c23f04d10fa60ea82d887cf11f445443dd87ca35521edc4cb14210d2e1a58d208407012c047820287af00cc86343d3885611ba1e8cd791b020c4a1e7c3131f822f021e6c2bf1b0218cc21f833c879306bc0f080351f7a360400e80eb06790f1603583bc870701a462b41a588f6353c0d28382878708f429285e4876b08f40e043ad888618b429643a7859603721d2c23d0a4a07021ccc4c10c8d0c5618a874c805741bc0154391897a093205fc309017d0e3e2748eea871b10d419580768717130405f436d9a06) (ReplayFast.packedGroup 6 0x3b5214dc0171cc50a2600b8d2484fb005c7284277802e391a138c0171a29090e00b8cfc813f005c04f4227802e33aa106c3331115082604b8ed0840716dc2de8a9c83df107423e86fe83c317142de89928367361c4f441759d4a12da0b9c0ed1e01059e2e285b713210566034826a829318941774139802e14741cb85b1048a11c400b83970a3a16c412280d121cd041600b87f502660e5c6a9840d19b201d412185ae81a3005c3fa8135072e0be40684103847e1ebc00740f587d6395200ec0170039003600b833b0fea04d40064097802e3a8204ac0171315024e00b8e6081171204618405b85f204ea02cc017130100de00b806904d61eec15182ab1e02057c3c78407185a0e541f18393006a06cc7788056806b006c11d8e208067031414282b68053076c4c44017806600a407a801708ee1de43f087a1006a1fb4195833100b21f92019c0290fc203d400b84770ef21e8401a87ed006600dc02c87e500b6170c3f1808b01be10e438185c50b7a1d543d887f31b1a1f142c887ee8117024c045803302220fa40d0806b0a1a0f0202dd0eb02b101660148779002e03d4049808b0066124c24780f1020604443188aa9034100de01480f5002e11dc3bc87e10f4200d43f68e7907d2056201ac095011600d401981d9044e08842c78593056a1fbc7ce83e91b1a0cac77d80df0e9a3efc3f24029802e03d46be8d7901be34c401a82df060e30ac0838cdf1b2611dc0148d6d006e01643fc4037806e1ea440b880f03b2209474640379b1a1d3439586fd006e1e9c21b87a4806f160c0e18ee103b200dc40a8437101900de28b85330b8a0cc43d9402988ee126c3c390930c961e2a00bc0f5002e35f469880290ee63b840ec87750b8a1e12014cd791a6200cc08c8d871ada30ac01a810719be364c04b8029006e12242418808806f1fe423e87f68053037c6158035020e337c6c980370052016640087f70f460764746857d0ffd00de3d38ee103b21ed42e288148053061c06f803505be0c1c61582bf006e00cc01481050f4a203c3b78ee10b060d1c3d98dbf136a36645878b7d00b6016426984d10bb23672082c0350066107421b86ff0e061b443aa83251b1a18fc14d90ed0f51025e01b878d0f261e543cd879703b212241a3833d0f320cc4654401780661de408c8187012e03d404a80930066005c08b819701be03c40828f17097a135c09c831920521e443f483590fbd041606f80f5029204143d081d90f721fb40acc5c50f61052606f80f505a2041601a80330fc21f9c3f287a10906089c21b857b1fa1025e07a8033012e3ea43bc40978f06025c0498037006a041c66f82bf1b2630ac0818fa509da3e7c3f58cc481eb1f0c3df80f500661ddc08c81870ed600d416f8307006e04143e584831afa42f43e98fef0b0636345878bf71b3226d43ab85d90bae134c3698685064903d601a87bf05be0c1c66f87c31afa42f416382e50c7203d423b87d30f96160c6c687771b3226d43a684930b92173c26586fd0f9207bc3e68ab91f5e1f1a0a3c18b0245041601a88491af9040e049808b006620ac0d08cf50231036e7d7862d1961033e23e8d4c816b130c61840a5851e0ac2050d07b07123392043c3371fc5018644d875880bf0b2c3b8404f8a3e06bc29f403184da355a016c71707b6286a012c9ad1e3e2552000c033035e083c0258203011e02441049135035e083c02680331d62083c4818033035e083c101804b011e082400085651a32030c2ae83a90a6a18dc0ee8e2d004a0b1c1f8847906720ba41de4025835e083c7168d190096030c0478209000207740f0855d075214dc2b28251006244640168025009e2e0c5fe8ec1188d013e128804f06461132027cc1d0c0a33a2012c1e103ba0944026804b014202340478d19223238b4027805f17ae2d7c012808700c219bc6e58f7d062e30ba043c3a31981013e0ee825103c2013468c91191c5a013c02fc36508ce04145f1404f809e3b041918b72809f0c8c5f4402d841e38b468c804b011e0824000855d009a00c488c804f023a021c016810d00be2e8c1918bb6805b06bc1078203009a00b402540878096030c68c9119009a040c5cf83231765017e0ac8365028e2302027c1af041e012c061808f041200042ae82030c6e1594018804f0066007431983d701b6017a027c04b11f201340468d19223238b40274083998a334c1b28cda80bf2e545cc8365172d013e459810d064205848784031835e083c101804b08ee0134016c08f041218dc000856509dd009e26c85128003083c026800108ee012c0478209006613ca000c20f009a346488c80a5000204346438323187900060a480a50062083c71681af0406013468c804b011e082431b803308a2156405a80830186028488c8b610152009c5ac8b7f16da00040b38fd30c02033c3d68ac8804f052405280310106083c025808f041200cc02681af040611442ac8637014244640278027173a310406783cb159205cc0ba8c27041a30fa013c149014a00c4016820f1c5a06bc101804d1a32012c04782090c6e00cc2288559016a020c050816700be2efc5dd8bb107960ebc013865704a209540438ba880bf059c02780cf00be2b241e584c682930294018820f0096023c1048033009a06bc10184510ab2030c68c91191c5a32145bd8cbf187604345de8ec104a2)) (q (ReplayFast.packedGroup 6 0x5a2280c1172232045227ec2e505c6013c82844bb805e00940f784950af6150c29e862f0c4e12ec15983c904e607dc000811905c6045c6df817b09f3050c1e044bb810200942bd845d8a7a189c1f1c62f0c5a05a2186c4c3049907be2bd8087866e021c29e80618a3e1132017c02500c2123c0174061804a020402e857b00c207bc112845d08a507be1a781ef0049018601280810c7201742bd834f061a089480f801d03ee1dc4216845d18fe0bcc0c1814307c60fac7ed851d00c10f8e2bd861f055a10f415483e3078911766958d0d19460ab415483c4861b00941a7808103df15ec830814b809e407a0a1c40d080e027a040c0250af618dc28d808102860094054833901020094054851b0c6e01742bd8337092a29e440e834f171607fc22884e50296067c455882d189506ce048809b0341052e01280a9213e18dc2bd851b010220740ff801d066e1254000814781aa045a040c025213e0d3c28d86370101050e40e81ff08450206831803d05c90096012864b010103fe6ae9062810313e404080fe823b0aa4800408188ba0474040850109f235b42c189e8823b14042c184f903660472091c18712a1047631e81430a02160c27c8a850986299428288dc810313e404080ff8a02160c547408181fe13e445184f90a0212ec52d80ff023a22bc43a82c701010476457841d10ea0afc37f87650202222207fc14709f212ec52d80ff157a04746c38a06823b130c46f818b049a254439083070d36281c8148d79023a052a07fc5010b0613e40d982c70a0213e40f784c301022344178824d02461c84391871f061a1bf43848cef01fd07be280858309f22a12040c41d098635e406f81ef1dfe1d9437d90a90e0e02020a3c4f90976296c27c84bb028e29a45038abd1b0e130c27e88de828f14042c184f90366051a282c30909f9051e280858309f2141418488dd028e2a12282c5010b0613e453244f3889e32c41cb82cd078912ee0a1845d8a02160c27c88928287050c280858309f2117442481f313d235e477080e3131a054c2dd80971529050e280858309f22a3c28084f90286160c44941438a02160c27c845d0286299418489e91b0e3ba402a88dd03ee0e2c364831705e62a2c25d8d2b09e5140627c81430a0229bc22e8a2d1a62072c1d188ba8a0313e40a188bb0a0211fc516450189f2050c57688bb06122b2c7d88a2d1b0e238c0c5838b12a2048c57284bd1ed22b6227ec18b12a113e60a1857d0b0e11744f58ee10b8a263a27bcad515c106f621581bc88bb050c129c25308ba094c49841bf837e16ba27acd0b023113ce21584e31dd5116640c856e859b02341664457884e18ca211c2270799062665a876281ff42a421b841d1a9a108c22b845901fe34dc0c444d9928212044a144d78476099a19dc30f0622027a0a1c4d909ae13d401285e306a60cec27b857b09e6050a27ac4d7067613d427bc1ff074513d631b857b0ae213ce29183a289e3089c22244ef8a4618b4222c44d088913b6542847d14f90cee0f0833a89b3135c0f084d903fe0e8c19d44d980aa135e0f089030b0e243a19dc84d0b0e210214dc62d0ace11d20f0c08903c10a0619d8e9a840707ec31b8f9883eb096400e4025804a000a055c19703e9009601281fb0c6e02ac7cc906883c307ec31b82730af6135a075c4cb1f5502ae00180ab01120092055c0ab000502fe075801c8157078431b8add0536239401281fb01562ba426582e5017e0b1c53940ab83c200940fd857b050202ac51841e18006162454285890536009446e84ed1516132c26c80bf023a299416381e100fe080a276c1fb0af60a042c489e9015718dc0fd8273015513662fc88cc8537009426c829b1461136601284d90537360414d8e9289d703a400b44e783861eea26cc58913d1135e2198b8a84e30afc6c0827105a5102620484d5867a3eb2268c0d301ed133e26a887f149226f42678a871472236c48c84d101e20fa426644d1948e0e2c522818b148227640918951148612f4268842b196216dc52644d58c9612a21e9c4d707a5133e2678a4889a3170c51f44cf90fe26f448c90eb099b17144b94249849213042658a82898f01a40ae44c59f7a3e8a254ca490b7a293a252c197022907860f08fe9152d128626589b4893f0cec00b447f81e23602101c2030b6a2a5223ccefb039e0e8a238c08f1a350676048809b033911a67f581a088970cec225446784ce09ac05d82b688bb15f44994017802e12a222ac0172079114e00b84c488a3005c23c444f802e11c20a9c01702a5018600b80608057005c015432d802e0cb2175c01705d5113600b906e8637005c18d43cf802e0f3a119c0170465059600b81648377005c0dd443d802e42ca039c01700e500ee00b803a80a3005c02840b3802e02ca058c017016110ce00b900a8113005c0444431802e3bda200c017086102ae00b80aa80eb005c03a43db802e373a1ebc0171bed0f5600b90e8879b005c4c343cb802e439a1e4c0171dbd0f1e00b8758875f005c74743ab802e41d21d4c0171c7d0e8e00b8eb086cb005c4804363802e31ba093c017024d0d7600b908686b3005c5c0416d802e05b21a8c0170ddd0c1600b8304869f005c77c4335802e3f02199c0171ba90ca600b8f50864f005c6054321802e4132177c0171c610ba600b8f1285b7005c36f42b5802e) (q (ReplayFast.packedGroup 6 0xbb22b5c30321e6028a26bc2a9065a135a2b4c2430651112e0cb8f010926112a2b2c35105a9158e21387b7202115760ed84f486b30a841ac42f785ee20fa2adcfb50a8500ce3dd803302b114de7f0852d01d20f221accecb01e6079217bc88505ee14dc432820306b216dc44145378b6a221a1acc5930a6d0cee113823b1f1d0bde2dd885485db14b419d8fe085370d1c0bf40ab892602aa14cc627053505fe240829880b705fc02d40a585ee0292042c0850b5902b62c180ac837710ac0dd42a186b213d214fc8b51069080e1018ee1053e001417685bd0b6a297214fc591053d09ae03390ce849f09b413582a1049d153e1508222840743bc10182528127024c16c409586a202522a6c5c9133902561d1801b0129149e293844887cf0f9c458454b890e11f450844f79b6613da2a4ca25090e281a2a3c1330a8e12dc3188b648a8f04cc25c45459cba08a2024c04909822b5a29ac1351a8d14be09a894c8a3313d40e582a489eb0d4416942a586a2016416a425384a625dc2db897a84a716ec2e28a5c81cf268c4cf85bb159900a62bd82a509ea039c001802901ce146415280e7000613d42bd80290a69039e27a852f0af6039c1298025123114be12982a50a5d094e27a82a50a6a00942bd85370052094a29bd0df03aa0aa46ed45358b060a940128a610b7625e2297c025149215f4525406d85520acc0eb806d04d913d627a8583054a00944e545278852090a0b3c167131a16ec54a452592fa171c5294505858602fa232c351017e0b52152c5050a4a119401282a503b22462282c5250a0a11940128589054a0764495452589ea14140128589139d146628c8a9d0b76264a28cc5b50b822642152c2a508c9141623280250af6141400290b711fd143648b86448a0b1194012909f0a0a07647ae45098c6a0f1a282c0250e7113f622781310971119601284650952161c2c48a5e8977120c2448abc88cb119427e8025097513f62c3816689eb00944de44f3855213661368e570455119623284d9004a15ec492829f83aa168486f829f05a513660128587099e168448c44bb92ee16ec52e4465804a26f42c38025139102de29c80b688bf2c7c0b042a7854e011411542fb9e9e0bea21dc0d501ed0da61b48022880f146c40e43ff885a083a0f0c259051900f621483a8805f07c45544025804a00f40f0802f0afe1624203402f804a00bc01e83ff03c3078401e44079bda27aa1ffc3ff0b0637b44f743ff9bda28d21dbcecf04ae0ea60e6801c85af089400e4289844e0a2201ec02f007a0b5a19dc51f017d0bee102828704cd0b5e16b8cc3126d0b5e2c4858312ad0aae23284d8807b15ec012803d005e42dc727403d807a0afc15580250a3618dc74981d308a2265416b84151b010aae012803d02db146c0b68e92807b0aac67f80250a360f3401e810685af009428d82fa85570094152c51b1ea90a3628d8422805f192c0174289889a1872132c0750c3d095e28e906280db02f4036401f91562e1c58d8c01003e3032124c0bb05bd05165c38c0d028a312a05dcf4f206e16b2036c06d017641e2109c31105bd020e4f985c712c5020674c82de805f00940178083010215ec11282bf03b2343c16b80bf0671083e31c8f4483df045408b8045209d068e4d885c7156105be27f879d05190206040802f010600942bd816f13be068c85a9016834714740c7c5b9004505be012858313f6171c2dc896b07fe008a05bc43b0c65020e0408083016e11fc040903482d31e046c2410980da09a205bc025010200bc2bd8c13006318bc018402f804a02dc017808102d207640844169804a15ec4c4802f0102042643b858310d102de0178081010721042c1884e8063189c27e402f804a01742bd802f03de12541a780b7044a00740188083022e0454022820f209e041c06e4083804a00bc0f78495016e00c425d857b069e0ea40408357065629e402e80df0842414c0b480450212346410782df060e05bc30f85c9051212d4041416f804a12ec2bd80b7044a00c40b4820f05be3464084804500ba07bc1a783a920a610840eb802f092a02041ab8a790762101c25c8011067635647b18fdb005a30346628cd118c2323c63b8cdd17aa063a0b4c02500ba12ec0f7857b069e02dc1d49053005e125401881d70a72089400e808106ae29e4152811901aa36fc0b7873702d208a430f82dd05fe0ef412383e50bea167427984e50492303458d8c01191e32843408c7682d305a443e416f816e009401781ef092a12ec2bd811901020d5c152805d069e0ea4829842114f20ec47428143097205ec43e816f076212e453c84950492323c18e8ca082df15ec016816e8063009425d857b016e089400e834f075200bc0f784950102017429f8627103209cc1558045042600c422f811480630c1c2bd8ecf06ae0cac0f78a79092a037c08480310c3e172414490830107020c53c84950492312c1918c8e810715ec041864503461f42018c30714f212541db803104ca095c27a858312b913d64d889a1181226a2155c22b023205a6156845e816f0094040802f03de125402e834f02d2140405b817781c6090a05bc50103de15ec0bb905303320aac08c84f5009602dc68c80010c3e023c04682df04d21a5411f8316855715ec238820505be05ec74c81a1028601fc155907882d315ec29f862d0c4e) (ReplayFast.packedGroup 6 0xdec0a9406b858a024c00f864b012a0d6c0018025092e411c31f874d00d635e428c86fd01be067c88084d1189a035c3fa829f0b8a0d4a035c211043a0b7c188830f02860cf41ab803f0bc1007e04a835b0396000c00f837d0a32072c6c080f7037e0eea00fc35b0396000c1be8093012a0d6c1628003004a061424c864b1b0214640d484d109ca092c108821d05be007c47c806a814f07b416f409386b6072c1df851900060d0402a80a7012a0b146bc80df057e134417f83070c9603f404940a7858a0d6c0e5833f068202542ce8003004a17dc1068185093208641148713163e023c0534219858a000c1ad834103960afc16f82e51ab2189c476420d8436086410640a7848e029a1a0c35b03960d041dfc37d00050d061ad80010422000c04a81cb058a00941a081530c960dea1a0c34104190eee6c0815306c2234c281837a841b061424c85d3041a32f212ac3071b3106b603a85ac81c7038c00e40a798c62e2463c8c91014e06b412a86bc8703189c139401f89ca007a1bfc6c905e612d21bec0bf1b010dc6179877086df16f41f342c5812a0b121b0c0d7041d0a5e14b828f0b590d6e74980028577069c15d83df07890b461f581a6828b0b440a2435390ba3d4c42c4301887a187a06dc4bd0b92036a16cc2fd21e60c6216acd2b1cb616aa168c01b1fa90836446820d11250b162b385e310c50b0e39a83be84f7378c6828db705860ef40468091059a10fc410827a8587378c68283c08007146400142bb811e02442f94291808a066c08c41d9962e0dfc5908b1083ab438c13341458b620a442d54003812a000a07ec5c51131024e42c885f1812216a001c003012636dc72b80c3028a167c0ea81d90c9616a419e83c08127024c69881d90006192c44185bd110d024e0a280fd0aca05142e88145067a000c15d85110006192c1898093028a0c0415d80030b52102c07b806b01ae034c2eb8b77030a141c23683be8577024c267803f06de0514001864b0b2a155c2af843a8127051404980fd87d2075407e409385760b541628092857705142e88e79099e051424c82bb0006142c1ad83c107721f741688d2a8577000c32585a8855b0f242a04003800600ea0a2c5f109e9000e00181d507d203f400187b905861192001c5f50006127416c82ad06a20b5407b80d701a61fd40ec833d033e129c15d84e50a0a2f046d888ab028a20c215dc4a7093a0d440ec81cb06fa0dc417f84cf037e0e04682861706c1000e16c81d90bea0cf4156835105aa127407b80d301ae000c5e0808d01362d947338db11b6e0eec23683530951000e2fa82d903960764156835105aa03dc06b80d30fea000c2fc85048007000c2ca82ba86b70c4c180835a837f13a472d8d2b013a06fa156c2d903b2072c2fa833d055a0d4400e82d501a621fc253849d00e2067c1fa8bc1011a026c3c08db706a50fd6189830116ee20c21e8c591211a148483d85dd21150ab616c81d90bea12741e884a70396067c1a8801d05aa0df4069837105fe0ab42674371879e2b9c70442ad87020dc415688b2870317ec1c0821b11650f4616c81d90952067c16c81d90bea072c19e841107a2129c24e83f50a4217e421d85e50702157c01f45e59b6e346452b85ec87a335e41e883010bc917ee68c88b28bf30d441be43f58822000c2ca83f519a917d616c85f1839611922f7c9850b5517b664e849b116514161898c9d09360c042f642bb8626067c1808c2f057616f414f42d985b2141407e45ed89ca22ac65045e58822133c24e84a707ea327a282c2d30a0a0b622f1c5c10b7a21822edc62b0c62060c23a45afa07e12d214cc299029916a62d485c10b7e16f44cb45a98b5226dc2e38ab68b53170c2e2899a8acf17042e288bc87030cf41b74281891a0a021bdc62d012a127410742d186f60b440e5814d0aae159c114437b845615841104375857e16a421d43719cda4214239436f86de0dc41c0837506f62c121b0c705195a3f2c2d7435b8bb60d6c1b083731935176e64c8afd06ce325a1bec521029b053400e43778736069a1b7c37106fa0ddc1b78b1886fb2c2c1be8cb68bab166429f43798916212a125c8ab19b5070612581c086e317541bc837106e62c721bccb1506f23352262c5dd20f61314846435b95fe0d6c58043f58bb622e41fa88968bbf177c1cd40cd9f7a033437345e19126171442b45db87e60fdc44e45d996123ff458842918522091a2ebc8390b7a20d22eaccbd19660dfc58345d3997a2c74382837320d633522e8c1d901fa3b921a9c353007d16ce69783528b5f32b458945a98ace0b922cfc0fd05b101be31c849107a5009e03787ab004d112e077844a85ef2994536876914dd094e096801c8077094c17b85a90b3e1574494897b0076170453145a984a629742d482530b3e169c49445a98b8a25ea2cfc253139901867f080610a59094e17b859f04a615742dd8af5007623a2129c2530b3e16dc49285a786a21ee22cfd0a70b7616d44e7859f12b10bb607882ec8b4710744ee45a1832a22822cfc8ff000a075c2c5c2a92156164c6ed457f80ba19320b9c19702e515ce2b98489090628022b9c9e308fa27822b8c5bb12dd01b6002859300d9152e7168e9704d913b62a58a010902281225dc4bb09d915b68708527844e110a039c1cf00e500ee01d81d90c5e1a72176c3370a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x5240018027045d01ae0c78149004e0a0451288d10432171c4b490e513ae0c2443a838b00d62872140c219004e0a0210cc2190292009c84b42198292009c10c8a2505e215240138149139200944f48419115908660138149121e272419d85c7043243944b4436183e6407a035c48f0f120394035801c8677009c0a48874845f3a4c492421989220a4410c901f03f60d8210cc06f092218c4317836b043242820a4c3df0292170c1178233004a08b61a988c913ee27cc05ac18b016905262e18233029221ac48280891f9105261178a7b0b8624141198025004e27c44fb89df0b6e18fc01181e105ea1d341e982a90d8e1bf44e8826716f20c241168148845f170c43583ed092608bc1198025004e277c4f984830c7e0cec3a5846b13a233bc07589f487db08bc2e18233004a0ed64f889df061627ca117c0270502170c11783b513e108be2e1823310d601bc01289f113ea277c117863e862b0c5431f43df9d2608ca1b0d01f0ee20f7c14981f306c20bcc7c2847287bf407c3b8811505263a6219dc5b706760bd21e9c2f5023a0b121dac48913bd0dde29083cc846708cc00185c3137d0db62de89ce8117130c04543698a421312147c099051e06b219dd0e500450b160f082c486170cc406742f58b8a170c4af42c5946216fc4fc42ad80060132017cd71005d055e2918156853f0acc207428d866e117208fc09d023d085610a805a8373164c0dc41e18b860c2a03bc48b1be5009e27a8027213e010c16281e100ee0da20fec2790ac2407a0f0c027008613d40028905120620f428d8541065614fc114890709123d6c31f874d0eaa152c37e87250872037c08b81110922061c456890c82cf061c08840778a3601dc19f828c8177109c0f04077884e0f32021c4f5004e427c1bd402789ea010c02e819d008601dc0b382c5017615fc02e802681770d3c02e8ecf0a3a166405d82890c9901de19c807709ea07f441e82f506d107f619c8043058a0174326855b0a82189c2a18197055a038486e827282cf059c2bf804282cf13d4325837a804f17ac0cb8d71168a03bc0f8849308520d5c1cf8161004e06a46b9816703fa07cc19d4297853e0bea0fec13f01323f640c0829683d317246af404389ea010c0368368808713d4021883d20ce067643585bf10f50216241886e80870214326808509ea0da40218289058a0d3c76780850b3213d428e80bb06f5021627a806d010a13d402182c51f92192c1a9822920ce24241a7863f0e9633bc0ce8353121a18fc3a58cef121200b46f4831f18610676486851d08ae02c485485c90dce3d3c16f4085810a13d40364085858a010c872808480db01b453a417190063bcc226849a817707cc1da4085a0ce0d3c28e8ecf010a05c400d842901ca02ec06e82df057216c46ca86e682e30d3c00e8171048a07f48798e80810b2b3c00e860b048a1b9a021c4f500860da427a804307ea01b603689130b722412021c4f507ea439403b832b04520f4c02185730c7e02143a986e90ae60ddc4f08a0d13e22aec50440858c7e1d343a58cef0dfa35341b68a1880870f4c03b832b07ea439416284f50452095c32681e90086067443684770c7e196c04243d380ee0cac1fa90e50a3a0b1427a82291196419c16a83ed0176418416f88f90bb63b8c0d64377958216fc54f436d8b7e2a9c6bb8a6684c727dc18688c8833b01dc28e90e504ae010c0f48377033a137428983df06d907a67558827085634ac1318136810b3fec43840438a3a01dc31c849107a6021411c82d503d24284179804287eb13d44538a7487db15cc7ad43e98c9616621f3c9611a9a258a1e4c599006107e611d842282af0b240fc4007a0b614fc0cc8157000d083e212848d041d00c6018853e87770eec292437b86f625bc2e389fe877f24b42418940877717042df897486fb27c47fd89f486f716fc2e0895e86b723cc2e3893a86a737fc6664175872e3ebc00781a707d6026c0ba4341847e021219fc23d07fa38042f3839a858b13d447f803b09ea419c162430f835623fa17fc8f10b8e24e217bc5c112b90aee1cb82bb1f5d0b164e785bf137d0a7e7a781fd08cd0a5e28983ed056904f671b8160812704f409d801b0132091c049427b89123fea125c5c30b8a23ba119c5c3123508a62bd8ecf0051033e2418fd1019d086e4228437108d0866688823280b3073c02c420d891e3b9a103c5210af1080e00190d083db34b474f41d580060d620e5cb1d1c062e220e0c003124906fe16980cd839e1192027c207019a013a080c10111fa171c49f41a9844e18720b3c61d0c5a1752080c5c10b7e23ba07fc305077903f611f856a81cf1b2474c815c8163189c314829706fd02560f9801c8127177c2f7406b847a0752001c5a70005007e058846e8007007c6f68002803f0b1400f85910406000c31b81fb1c2d007e00f8003057e01ac69881cb1af23524069801c80d7024c00f800300d63a4a049c2c50c960b140498003012a007c0738e29057e360413d80bf03e60b9431381cb1e120702073c00308fe025616280950c9629e204ac2c50c96007c001802502ce039c31f874d0ea61d2c37e872d19de025407e85bb05ee26bc08089a681fb2b6c577810114e102562db85c50d8a26aa049c01f133101ae0e580ff0039007e1ad81cb003e35e405f82c50c960d6c0e5800300d6) (ReplayFast.packedGroup 6 0x7dc1394045808a01642948d4080b3084404a8217057e0b4c6c0811d00b201d212fd047004a18fc3a686fd092e44040cf825f136a0c1c16f8205050e22ca12fc0df097a420c0fe87d0849b170c4214217812a06fe15f81be842309c404a41fd9ea610dc4a34095808a20f40228095004a14a410881fd042e165c11fc903120e29ec31f85b70e9a244c37e85210bba3ebc0c7890a84430f5c1a78745203d07f62cb834f03f9084602280250422240c484821d8616241a10bc04500c508460228025023a242448683530986365c2e481bd837a07162db8912837b14841fe8422823b14a40228596812b0114294859a80eb0afc31b910120b2035c2ac863280c7170c482404580c6192c294859501120112031c00300ea29ec03180450c720094294864d012a08440fb81bd058e01e408e877102860c1c4da84bd067a015c1dc41bd812a011432681f303ee0d3c3b88153062e0bcc316809b20923baa04ac431008901d60228003004a01d44348873091619342c882a910ee18fc28b87530e5a02541368e570442079c0fb81f3038a154c0118343023a00741a7837111a50256022863904220d3c172407584f23f242b0843080c7000c04a8a7b00ea0114012825f0b220aa431f874d0dfa085c136826700c6170c0a481bd1ed21384174827505bd05264ef814906f9085e0018a7b004a18fc3a686fd0e56070c109c5c313be05ee0a485330c42145c21a8aa082930cc44f8409580ea01140018d71049901d60228639000601ac0e48211043a093442482df04e600ac07d832502210116022864b000601d4140404580ea3274022809500060094434814910da0cc40bd8591055221dc3dd863f0a2e070c67b417b80060a020a4c49b0c9a0aa408bc7bb03920c8204ac0750006093203ac075008a14a408b817b081214a403a804502f601a42ca863703f6052404a810c82f7045c326861709a9052604c821301ce0b7a08bc06901de3c040c8813d055200dc5a481c90422049c81c4075800601d42c881e0822b03bc2d0408581320ac4172407580ea0114294859501de0214086c0030411021630583fd093d01160018045010a164414040858a521654325810d0006011443b851710d20214012819f093621cc31f874d0ea61d5437e872d0e4a045c08a886d0d8a21ba08bc1e7042e154c1a3883315f20d9c27f411589360d5c43b8869010a082408a800f0291045645584e5198a204c630410d800601141264095840e17a42f38305013e0bac033840280eb000c0fa404582f214a42ca864b000604342948595051e011410882170412000c2b984950a52047403a86290232045c754833d0fea13940168cbb0a62317203ac11d03ee125404a82cb02323a641714045800614a42ca82a9051e0824022862700ea084c1f8823f00ce06b203ac0450c52000c0868573051e0824012863f0e9633bc16f83071afe32c40168646808b09cc001810d0a52165410484950552000c1968221008a03ec08a807507fa007208ac11502f60b7a147c003021a07d601285c307690436086817983f60d3c82c413b884e07d2086c5290b2a192c16885290b2a0aa4001810d0422085c0f9813b0411043600182a902f20884022810d041316dc0114179800608742db802304120cea09dd001044e111400e844d074e04440d98f3902f232c409d4125844e007416580e5024a0e9a086d001021a0b241d2410d844e111408682df1ace007414786c9074d0826305820907023b4219dc1c9089a044416f832588e23a62168c5290b2a000c3258025045b170c11642818b7a21ea137ca2b1432168c506425f80060782126c5c310d5064e0018c2d072a03e40c9824c81f301a407c8f00847b08f40ac424d856a0bac11c8b4880cb0ef42d585b100ca115204bc62d012e04b43fa423385a216aa0efc069006605643dd8f0102ba08e411e80d31ef60ada0e0c1c909d60cb207ac8290c5a0e5c7d790b1025e151c07a407380e6161c0e08073005215f42c385850a52273c4e5908d099e08fc0398587099905261cb90c280e701cc01d852903be0524001883f046609342e2847911d109367698f2f122e26d2119c1df0006192c13741df80e627140ef89c70982080c24589bc8407097c61841df8b7a192c4e74073846614a4039824d007623fc6988203001e01f40ef424d800608cc01d8073001e0b12039c073049a000c137c5bd125509361b68073846600ec19d824d11fe20fc23c827b123a247c74680df00e60e8a126c03b04660e5c83d80031396145c19d864b138e0944294824d138200ec1cb907b1396192c13d8ed7099e270c1a984bd015a0a044da424d890e18fc3aa87570e4a1b4c462824d13761f043de818b09920c2427f8d9904de0c9219dc2c50006171447442c58b8a256206dcd9901b626d2140c349147619040c587ce84f70e5c2158f75134a32c40c0827b077a019c04f8075069909ee308834d028504164b0818f12c900360068104845f25744b0833107cd07a62de85c512dd040e84e81e917e5003e1cb800f020618b406842199446063c50641c1800624620c7c33104f505266bc8203058215aa035c027029201ac0c780031279063e013814900d627e2045ce8d128901ae0c78e930382063c012806b0292009c5098a2505e2022a0e0c0270c960b120c7c027029207044e4406b80d6)) (q (ReplayFast.packedGroup 6 0x4ec1658acf04e60b8c100837e81fb03dc32580fd008a00942e2895d021e25944b589670536258a087c5c50b6e00941a9863f0eaa1c9401780ab008a109c086c02312ce230c1c88cb081fb03dc02285290c6e07ec2c88e17217103de02281e8805f011401780d78b8a239a017c0ab01ae011401280f70c960d4c31f874d0e5603bc01785c512c625744b3896b0a2e0d1c299817f06563bcc4b2402f8c960d4c31f87550e4a1d2c38387530e5a1ba43a6802f0b8a14ac4b1895d12ce25ac6708347015a0fe42a98e95070900be325835301de0cac0178ef3083603f42e2895c81fb1c3c08680fd04b6171425f896281fb284407e8a26821b283c50f80fd805a360a07bc63703f616445c58273086503ae48a85c111cd035e32680ef09261292055c0450092000c12540a58b96008a03fc19701de117c055404985ea011607b8049021a02940228e93039e360415f80030c720a940b1905902a60dd414c85031f6d011602280a500920ab4012810d030a126407b80fd0c96094403f814100d2072a03fc0a50092000c086836f0b6e214402480a5004a18fc3a58cef0e9a1bf407e810d1b02037c15f80032202134406b807f0fea07f42de8a6b158a03ac56040fd814a03f2086c1bf009103de0248e93039e0a940868049014a36040228025037e03dc06b810f1dd20c1c253849d136a12f485d410f833e411c24b85b7057a3132086c0491d26073c15280a500923a4c0e78d810006033407b80d706ee058c12f40fd8092000c12640a584e20122035c637069e0b8a031ce2d0096030c1e04049814a018c31c8049107a011407e81fb00d503f6024887310d2122c41e8045004a21dc28b8d8d0e9a1cac07e886d066216f4299887b038613ca07ec04910d221dc439848b1b1a1d3439585c310d6145c41e802501fa16f443d82a90f76070c086853281fb0124434887710e620f4022882f021e21ec15484d900c60124434887710e6122c6c6874d0e56170c4358025105e043c43d8f47084a145c0e185b70a66008c195827b1fbe0d3c07e8771012b0c6c04a410f891636343aa872507ee062c27f410d86560702035c06b0501018e03180a58c9601241404063809220f402280630c6e07ec035864c80c7012476d8873107a011401288770a2e18fc3a6872b0dfa126c43485c310d6018c436828106620aa4362853309ce0162031c87310ee3b6c43485c310d6126c41e8357198e0d1c2de887b0552045c02cc19f10663132024c045004a14a40248059014a018c248890301ce241c2448331021d018e0528059009200940738063047e01642de891481cf109412c802a814b02943258059009201144848025121a12042618d97136a172418380e7037a241a073c0250c7e1d2c383863718b60d0c22c40a580b224240248045004a1934481821d0c6e124c277881d03fe13c2035ce17041101660bc80498092192c024806b00de00941078059021a02940738d8c814b1224052410d9412122431f80e78b7a1d3437e821880d701243258049008a009403589091206120c31f874d0dfa24441a380e70d8a241a073c49303d501ae012806b0ae618fc3a686fd00b202942de86c5143102962de8a0c80d70124144834f03920f0c10440598b7a27ba024c025009201646b880e7121a018c4838069090e01ac31f874d13ba1cac37e862112060cc429989d30386037c01b406b80b2012407380630442077c0ac806b052e029480f40e780b2012432682a9021a017e5a4805f03ee314a02fc2a90f7607241b182a90f76072403480e700be0072086c04900b235c43268a7b05520114012863f0e9a1bf4086817b03860a9c2e18223029207cc08e81bb06c905ee31f874d0dfa1cac2e1817a821b170c4ef40598092009402c890d00c63f24483848712060cc431f85b70e9a244c39586fd031e2de43108533038601ac18380db121501ae3b882df05920bea02cc0490c720114012805900d61934154810d058e212403c82e303ee050c1838d390c3d043602280490c9a0aa40e2811d0446099c0f9905b021a16940a941c5809216dc011831b00923f24012806b038a04342e481e10222000412a82de83c3012474c83d6838b108404a83d6823b07dc2a7410d87fa0f5c00e842d012b0c5c179809b071d01ae0248fc914f501660248fc9004a01ac0e18a7b0c7e1d3439586fd042501260128049121a2424240863f0e9633bc0e290a91bd2172418383fd10320922024c045004a012402c8095021a08241548b4900d213b41f8823901ce1254786410d809207d204ac059009213b4012863f03c201a42de826e80b3082402484ed008a00942948059092a02541cb800f021a317c298810f867a32f2086c1c9067a0cb427e844f077216bc7398ea4812b0094276804509ca00b466d405989da18fc3aa87250b86098c4f94049821a012432682a9022a03bc02280591e022d240c882390286099202cc0490c9a03bc2948059012902e6095801c812b0aa40228529044607cc24f40598392127a024c209004a08b432682a9008a012421387f5072e32c400780b902620b3473982648093009432682a9008a1394024822b044640040f98059044e0b74222810f005a3142024c4e5004a0d4c31f874b19de1d34395864d055201140e181c9044e1134224832b0a66145c0248c95063a191a02cc125003a) (ReplayFast.packedGroup 6 0x122016c0150c9603ac00a864b06f602c40df802d00fe011401185b5018d01fe00a8095016200b403f8573004a18fc3a58707037e024c2e08a1913de288c6528a34812725744b28963194a25aa03fc09300fd00b61bd80b1012a009400a81bf016a02842b9863f0e961c1c05b8a19018e28d40168a23194a27ba05bc63f0e9a1c3c2e085b50046147409d802d034e25941c4841f0946132c4b140b5892600f2058c02f146217044b440af890637c43a9872d004a0d1c84985cd02c6155204ac015015e1704429409381de0cdc84a406d9f720d3c80f81ff0ac2114a02dc0fb0a0101260738491021d011628e839700160114119811f20860124123402d8a3a0aea00ac02d002a240a016c02d002a279a016c02d00da024c02d801512ba16ec0114093805a01b400a802500ba0d4c4f180b5118d01b600a82f713dd00b600a802f13d1005600a890d005e005451281bd1456164c1128873004a00b404480ab14f6016c049884902a6079c28a806d136216ec578406d8c7e1d4c396806d0aa1024e0178015144a06f4515802d0112025202dc593076d00b60de8015145600bc5128593004a0d4c0ee8357142200b424a8cc7068e289a016c02d005e005451281bd1456164c43980870e6500b600a8a1106a6009431f874d0dfa00bc51281bd145607742c983571d160cac0168495198e0d1c6a68ac6805b00bc00a8a25037a28ac83385931d1614741a981dd06ae01741128873038a072c0f0801d08820d3c05b805b159e139411882b905be00040888169005a076202dc0250c7e1d4c396809301620b7c0f38cf90b5a17240d180411421005607b805b002a122c012863f0e9a1bf406b89130b76239a06bc02f121e017441e86390a3a045c1638849186e1dc43198293120e035c20d858d1e760e3208bc257022e3f2407d831b07ae3a6447c905c822f16340c040f780b603aa06bcecf02963a2a02dc01500b619340bc8593044a122c012863f0ea61d2c3968cef01ae054c28e8a750b26089416381530a3a145431681790c72009417287710636079c18383110c8e07ac25e84c108ea25941a185bb0aa62baa06bc01500b6025432640c78ae2008a036c5cf0045016e00a848b004a00bc31f874b0eaa42e467787250112016c7b484bd00ee26d432189f9060e172440c8fae80b700bc012848b0c7e1d2c67780f7058e1dc418383991439010e31f87550e4a0bc43ce8a1c802b122c012864d0086016c0ee863f0ea61d2c3968cef0e0e24244888de9068e130c1838015018d016e0218059805e243a021c64d0916009406b85930c7e1d2c3aa8cef0086125402c81bb0916016c01185bb12c5016e392811680b3122c272871719b5010e32680d703ba0094245863f0eaa1c943a9872d0b26089402e801d069e077c021805902e206d422b805b089a2b3c03680b105be079c0008cf902221b9c0c385c9115a27ec02089f280b721ac1f9815480b3035c326859303be010c112805d03ba0094245863f0eaa1c9453a823100b211340e5805b05be0004088818702de30c202cc48b0c7e1d2c383887110ee126c652805883bf021c24d803c81af122c012802f0c7e1d5406b8a070516284a06bc025091618fc3aa8725005e035c4fc80770986171c4d340d7805e077c43a90b9084e035a0efc025091600bc27b820283bb18dc2c681df0c6e163484f8eb9080d052e1a7853b029607720f5cf7502863f6c1804095812a07a62c982d683bf07ec20340f78112077a06bc0f70c4e035a0f0c593044a0074113844d03de0e9a0ecc1d91995077e07380950039072e0e6844d044e0e9c1d441c980c2009a0e3c4270e51071619b8241002f113400b41bf8b1e31620dec5f70c9900f61d6803d088506ee74581bb06710436261828b021a1d9c38486470e4643120ddc51d1d9e03dc21783a883170c1c0e34095885a02541eb418984ae00720c0c637211a33e470b417f8cba1bea0bdcc09063e1a7a0b1c3070029055627f8f8d09f50526171905105c905061618410820b0b24082413b81220e5420283c4824b0624854405f8552017a08eccef022f130c8628de8821f0d2c0a9410d890a10742618d82820f135c00e410583920f0a053c0a7074d03de6588faf00161fd4166818108a9035e1a782e503e607dc00e8acf024901260f98106808b32c41cb8232805f00bc0248003008a171441d40af8c9621ea024c02f008a1714429402f805e0114294804900aa01ee00181548093011406b80450092192c0f4404980f6011401780ab0092009453d85b70b8a230c4b3818b0c7e30c43aa84c10e4a2594215810c80f700bc0248529008a02ac0578a7b0b8a25742e28529008a02ac01290b90c7e1d3437e810500f6036c184895a815f039c24880890522065c32580af0b2a373426f81e3013e07dc16f88491bfa088a073c2c906c102ae0738fc8805f00bc02280ab01ee16f42e280030c9623f207ec3bf08fa24ba07bcd870006011401282ab0c7e1d5439285c511e623dc18688be815711fc01740a192c21704506402f805e011401285730c7e1d3437e85730b8a08ba03dc0f504fd00be07b864b01fa24240128903090618fc01780ab008a14a448680a112220d1c0bf807b0eaa1c9421385b70b8a0432050c0fd121a2424012863f0e9a1c3c07b8045021e16dc2e2891301422592087c637084e))) (q (q (ReplayFast.packedGroup 6 0x1c3c6778102803f026404682b6802f031415b4015811e3a1a003c01f002a001c0b68015000e005c02a827100f5007e00a8639000e0afc17280031d261d147744015802a001c010801f01c60afc3884021802a18dc010851b000e0afc00f905903fe00bc2288995082a14f2017c007057e005400f9059004207fc05f82a100e9008600b800704e2001c00a82bf00f6416200bc02f000e000c4264015800e005400b8021003e037c0018031004a03f417f863f0e9a1bf421b835a8063001c00a8031003e074c05f4021802a001c01881d3003e0084071802501be000c0c2863f0e9a1bf410d4021800603c4293828d07d2126a00bc1db1d2500560038003002a007c06f80170c960082018ce93000d0086017894b129e05ec4a2401f9b02001a00bc0070006254c01780151b02037c045894a802b001c15f8d6b000600bc4264007802a005c0308007003e065c010849100de04646078e2d018202340ae8269008e08543b84021802e01840038015003e00bc487805d122a2424018805b0142146c31b819700d200840ae8039058e04bc5a74039832e01aa018c007002e0184017890f002a007c02e8915120624442cc80390b021174483832b0061007e0038061002e00fc00a802f121e0104248851b0c6e01b40e88501003e0f1c18d82f307ad00fe00b864b000e2424481804100b6241c23d803f005e001c487851b002a14f419581990c6e0d3c228890b05c6132c7fd830702fd00fe00389150142005402f801700c2001c481804100b600bc487803f0086016403c80fb00c6046a021c02f002e001c48780410a36005402f82c71206242448a863700fe010c2288063008a242a03fc02f000e243c28d80150a76024c052403f83361444287804b00b201e402185b3007d01e628d86370a7602b411d815680bf010402f8078808b132c2858503077234a40224079805e0184003890f00b601ae28d834f00d60f3447c8711089e348c82e405f80c2005c0038041005e243c287851b0c6e0d3c38880ac80b700bc00b8061000e243c28d8637002a124c05d856d0512074416481ff02ae0cfc0fc82e1010a3b8a020c01700c2001c0208491041e0ffc02d40418082192c00b4041800e0104483891112062424017890f122a166422e832b0b0200c623d8030808300bc00b8061000e243c00a864b007316640cc82888063173420e83471a9a35840d287010df6134c1fd86e90e5a33bc3838385008227542bb845a802f00e42bf8031002e00e43268015213e074402f4031800e00e44868903002e20f40558907090a18e41f1801500fe006c0e8819901f60d741eb854b12160c1c08884c10245005e00380390c9a24244868353002e241c01886370152163428d832b098604942a68d608063001c484890306a6005c4888907021a243200bc0390c9a005400b909f0a36074421140178072005400b81d121c2009a00bc039000e0d4c481883d121a005c043844d120a0fcc018801d069e01e404480ae80f3020403c40178072001c00a83531206243400b890507e6009c29d80a7012a0074057c83d159e0b7c0c5890a814f00e40038017004e14ec113883d010200740728171022200040534017907a0cdc00b40ad803a035428040a58b6a244a03fc63900fd02862df8904812b3d3c1028f61011e0422044cf4f20a20bf2040c471040a0202022c045029d01fe1a7814880f3044482e800111f20b7a030c0071079017e28d834f0299016628d863704e6051c000854b1f7101260cc801c808b17641b383731955010e28f81d10a8100e602c8007808a192c022804300ba010c0128045000e00540178875144a27a46b8805f0916281c4fc863f07e60cbc3a687530eaa1bf4374872508720e1c45680df0072059a021c015008a0aa40038049005e00940038089144a27a4245863f0eaa1c94468863900860e447b3404983ae00140d582b30b2609b428f80bd1946007430f88d307d606e2022c64d002a001c0308005009201141af887a80c30094003864d005e21d451884910112039c516802b140e27a42e68489212605ac6cb4045820a0622003c0450c96009400a8045055201840eb81ab0566164c8559067004e09ac3dd8627000e0cdc2b9849500f232440d08323189901860178a13004a2894240863f0eaa1c9408e874a808b005403f81d7000a01140138061012a15cc05080230b6a2862050c0250c7e1d3437e835f13de28346a6832b0a82145405280ad14690256022801500fe075c01380610c9a15cc0028025020a147414f832b003a18fc010874d0ea61d2c0ba86fd0e5a1c1c04a8a190ae6009404a8a152126173418382df03ce15443108435140102566a68a0913c232945014021832e0082049c00f068101fe0178a3100fe024c82a802f0c6e07ec4f484bb040e172416f83070c8a1d943a78df0812700bc5188a2d142602bc4f4407f82f20114326849309e207cc0178a1313d228c416f8307145a120c8494045833a1934022801503ae21ec03f853706be064c28880f880ff011400a807f030a21a4002887710f616041af80050a3a0a7c0ba832b0c7e21c47fc886c80ff21ec00a800510ee075c01e852d08ee18bc31382e3060e424a022c02f10e900b617c80dc802b00bc00a8095005a1244022890f02ca009c03683ad07fe0f2402e805a808b005401680950112) (ReplayFast.packedGroup 6 0x4d41968017000201e4033854700da027c7b988ff0002151c036800f05b604d403f406d800202742a3800706320f5200bc001001e04d4036400f897218c4860844e80030e4c007800105520b6c0c190f500c10006000800f095e005c6a5801c802f01b41334001802e0e5c007873d072612bc00d82cf07962d9418182e905b608dc033840d04da13e432583cf00f600441ae8639019614e40f68001217901ee32582cf16ca006c1e583cf033e3a0c5678e5f06b9005e0078393095e3bb4263817d05b61eec5a48d4b046e00740a180e9002d003e0079043096e12cc31883d5207601ec151800705b101ee25b909b020e01fc03040798a8e0ef47b880790285003e84d800f00ae0e4c03d813305b601fe1ea801d05f2073c133407b801e015c160909b060601b611d801c800b075c00280070b1501a607681e515850166036805880c70c2406d4021883e0082028c007139d012604b8fae806f01cc4924035800e2952019c0071382000c48e401f81ea054200bc4d5006a005c78084c701a6018c02e80171e02131c06980330f7614dc19480371d2e007411d801e806f1eec1428017098e3c0406983290a6e00dc02e803300d204bc0948fed085612c474b8c2d01fe41f400180f9092a046201bc05d002e3c0426380d30c52189c01a80370f760ca41428049025201441c982eb0b320f342ae88fe80a330b413e84b28093017401a8017098e3c040698037003a08ec3dd83291d2e14dc019801f827e023404d801f0e2a000c616807b01f2142c08c4037802e3c0426380d300c500d600b8f01098e034c03181588067018c11e801c802f15fc00b80690a220b9c7af82390569005e0348081032206540428049077a01440af803303a2075c031812b025a01fc398809d1692017400b403380d2057c1de81590f7600dc1778033072600d405c824e80a30174040810b032a01a40428049077a3eb4070806302b2007411a805103221eec17783e108e60e4c1c48337032e3db400389cf0062271c4e2804507ee2252042c0ed1ddd0126024800701090126040805d00d20124070813c810b02040cb805d07de06540c8818700d202140ac87bb0a6e0a1413b83db02820cac01889c7138229ec27f87210dfa353c7fd80451d6a2712042c0690a76018c6b183828103017402c800303b600ca03fc253074101ee20b8c2c80f308dc1344075826a0072038c51d072e10ac09c814480df001c492406d80060092035c2c105b10196001805f800e246202dc0071381013600389c8808b001c4e14031800e26f2015c44d1de5005600a864b00560e7c1cd8ecf013a024404d83e50462187c791825d1a32011415783330366000c051887d174100ae00a802b0c3e3dbc29f8031009a109c02d81d30802090c05f8b5480b70054015861f1ede01341ee83e5073a1774018800707561724325830f202212f402d86490ece1c944e389bf00ee405a02dca87147a28ec2c19080809b0054015861f1ede304a018c007002a00ac30f8f6f0a7e12c402f864b20060f941ce85dd0c76304c02e8295091e00c403881ab107d00c632580150056017430f83e5073a17747b7853f0962017c31d8c1307ba400c14a848f033e016c018804c80b714fc065883f035a04c41d4402b80ca009c015864b2006016c72183a900c639bc4d9839c80c7074400e405b804e016c154806280b70194013802b00d601b4410864b13660e740d9805b1cdd01b609883a91c0901ae03280270056192c801909b048626cc02b4065804e00ac325900300ca426c12183a900c101960138f230c261b9c1ce8065039a07447374065804e3c8c01586130dce0e7404d80910962192c8018327003a23ec234908300b639bc031c1db00c3001c47f405b9a32000c08880588057016c29f802b00b7147470f402b8c260ccc79186e70ac6304a00ac64b21323a2c76783d90736016c28e8cc11bb2104c21390110186017c00a81af003a0c9c069802b041604441d9402b86ba098200ac00721323a2c1ec851d1d9e0e6c660842700b6404402f83551fea18ec84c8e8b07b21474767839b1982109c02d901100be18ac3c0805d002a006c0d882fd026d005684c851d1d163b3c1ec839b1982109c02d901100be18d420980c9018600540158545107d017e3198d2d01b2007202dc3d90c96104c0618e8b1d9e0f641cd851d00b6192c739835d002a33041d784ab00be118c63683c708c210040308063216a23fa031c575002a15140e340618a3a19c410581ab07a1017e1ec8e8b0736147466087890c2214742d686cb017e113402c405b87b20e6c26d8780804b001c41f401981e603bc02c40138a52004c0148025211a161c2678245024d004e02a80070bba41ec02f806100260f44154861f07b200643dd83b10381006632580030826045402c401380c2000c290805f00b641ec1c485dd0c9601646b88d290c7e15bc832874d0c5200643878013138a33944e140618a42131402fc59111fe20fc23c835880b7423423b805b0b220c8447f81b11d95016e23b85210bba41ec8468321036e3e8a02cc00710c90156003803a808f001c4e5404580ba010e0d881e30006404a020c4810c4500fe07a8397105242c42a3862d0a0e0192005c0050a3a002c7d7839702ea08e474e8c2c807303bc0cb81608063000c432402f81de4252010c74d0e96)) (q (ReplayFast.packedGroup 5 0x7340eb851d20f617741e8801d0a1234a4018801e80070184000c009005a000c2ae805509ea004c01280010066122431f874b19de004402e864b003214342e486e71e42023c238804b02ee044200cc00909ea000c01281d301c635e2008c003002200242ae85c111d1000600180250026002427a81d30aba089c6b682ed122e0404001802501e213d40e98055000214ec0158447041a005c23b84a10035004e02a8003001200b42bd858900020042004c0350012004c00180408027000c009807300b205cc034400980b200640168035006e037c2c38073007600cc2448009062a005c01f8063137500de0098073032e0b1478080098b860022017c009000600da00cc03500e6006401a801300e600ec02c849303e200e40cb802f089618b410f8e1d02b616c40d48513048a12b201ac04d000601ba018c335213604d41e58b65079d005e00b800700062482016c00700ca26f2000c55d000e000c1b48000802b122401840018c96017c000848b09060de4244894900a600d2000c007124e017c003803b1d1613d40e9851d05aa013c00085c91e3a1b9c2d5801d06a201240218cc1002a02fc113802c8093001c01d851d09ea074c32587fb07461272000c64b00be23a449389230b8e160c245891b1b2e36647978001122d00c62458034803f02a468190ae8027004c00f805b0062161c0248045000e007c018803b0026016c00784870b7a01442e285c30c7e00243a686fd031e005c06d827b000225c200fc0130006007c02b848900bd015e003807300b22b0c0e180130006007c02f8587066218fc3a6872b0dfa3bd429940498b0e0c2a009c00700e6004c0ea80cd1d9501062e180368027001c03980591ae200ec2ce800f008a004c24084c30f3e18fc2e487550e4a26f403b80090082012400b4041890218fc3aa8725098601dc3a587070f3e26d4141829d008232946c883450241004e00380730afa1614023801300a1010e76c8313002900de003891a803f001c48e401b800e247a00bc00713890046003892a801f001c4e3400d8a5a009a004c007137d000600680010c96007c0038009072e00ea006c00f084e0cdc0068054801f003c0088001002e07a419e400f801e091422780d107950046008833c802f006c29740118022000409c8335002e02cc29a8328802f0cd400081391a9204d400b40118002192c00f861700220f14047800700c201ac698853b008500463258001003e0e5c00880571a6214ec01b4011872e0e4c0c680110856138c1cb818d066a23d431c8bc0802300441994037800e00da00bc56900c1003e089807d00e9000600b80010a8e01b416d8267001e) (q (ReplayFast.packedGroup 3 0x1474325800f1382256401080cf0b8e005c4e18071137d00362ce803a801700ec000800b00a216fc017400b801a000c004800b016a0162005c0090026000c000802d00161224019400b8c7e1d3437e800b00a217044ac400b8016005c14f832b1ff600ca006c01900060024016800d08ee122c00a803d0b7e2942006c0030012003400d8026801b003400480190a3a004c000802d001e00cc1fb863f004235443a58017098633bc6ad842b0089003600c80090a3a000c00681d7003a07142e08854803b000c004851d001a006e0eb83ba803300040284013800200b42c48051001200a40008229005a160c00180470023) (ReplayFast.packedGroup 2 0xe0004016800b0c96000c245800e800700ec004800b0c9600040018005001a003c2c98059010e0724009802d0a3a3a2c195801105aa18fc3a987550dd21c94023802f19c601dc04184bd091e11ca006c0030012002c002859300260004016805d001a008c745832b0c7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32845 : (runProg 6 (evenMask 217) (s32845,get4 s32845 0) p32845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h60 h63 h64 h66 h69 h75 h94 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u60 (R u57 Z3019 57) 60) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s32845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4494 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R Z5373 u26 26),Z961,Z961⟩,⟨Z2054,(R Z7287 u75 75),Z2054,Z2054⟩,Z2888⟩,⟨⟨(R u7 Z312 7),(R (R Z4806 u12 12) u27 27),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R Z5672 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u60 Z2248 60),Z7707,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3422⟩,⟨⟨(R Z515 u12 12),(R (R Z5074 u20 20) u26 26),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6851,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2485,Z3712⟩,⟨⟨(R u71 Z746 71),Z5224,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1838,Z7025,Z1838,Z1838⟩,Z2672,(R Z4018 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4655,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1017 u92 92),(R Z5393 u26 26),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2095 57),Z7441,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z334,(R Z4861 u12 12),Z334,Z334⟩,⟨Z1209,Z5712,Z1209,Z1209⟩,⟨Z2310,Z7791,Z2310,Z2310⟩,Z3469⟩,⟨⟨Z620,(R (R Z5094 u20 20) u27 27),Z620,Z620⟩,⟨(R u32 Z1614 32),Z6881,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u121 Z2544 121),Z3759⟩,⟨⟨(R Z808 u96 96),Z5272,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7079,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z2745 u61 61),(R (R Z4130 u20 20) u27 27)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4756 u12 12) u20 20) u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1060,(R (R Z5444 u27 27) u100 100),Z1060,Z1060⟩,⟨Z2177,Z7473,Z2177,Z2177⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z366 71),(R (R Z4905 u20 20) u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),Z5758,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2404 63),Z7824,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3550⟩,⟨⟨Z652,(R Z5148 u20 20),Z652,Z652⟩,⟨(R (R Z1764 u66 66) u100 100),Z6900,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R (R Z2611 u118 118) u122 122),Z3824⟩,⟨⟨Z859,(R (R Z5317 u26 26) u27 27),Z859,Z859⟩,⟨(R (R Z1976 u110 110) u118 118),Z7164,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 (R u54 Z2787 54) 62),(R (R Z4255 u26 26) u27 27)⟩⟩,⟨⟨⟨Z270,(R Z4778 u12 12),Z270,Z270⟩,⟨Z1108,(R Z5499 u27 27),Z1108,Z1108⟩,⟨Z2220,Z7627,Z2220,Z2220⟩,Z3352⟩,⟨⟨Z467,Z5030,Z467,Z467⟩,⟨(R Z1389 u92 92),Z5817,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2438,Z3647⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5198 u26 26),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1822,Z6955,Z1822,Z1822⟩,Z2649,Z3881⟩,⟨⟨(R Z914 u66 66),(R (R Z5353 u26 26) u100 100),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u71 Z2016 71),(R Z7240 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2855,(R (R Z4322 u27 27) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4554,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z968,(R Z5377 u26 26),Z968,Z968⟩,⟨Z2070,Z7367,Z2070,Z2070⟩,(R Z2903 u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z4820 u12 12),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5680 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u60 Z2256 60),Z7717,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3428⟩,⟨⟨Z583,(R (R Z5079 u20 20) u26 26),Z583,Z583⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6860,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2489,Z3719⟩,⟨⟨(R u32 Z768 32),Z5231,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1871,Z7032,Z1871,Z1871⟩,(R u60 Z2683 60),(R Z4031 u12 12)⟩⟩,⟨⟨⟨Z88,Z4695,Z88,Z88⟩,⟨(R Z1021 u92 92),(R Z5399 u26 26),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2119 121),Z7456,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z338 7),(R Z4865 u12 12),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1221,Z5721,Z1221,Z1221⟩,⟨(R (R Z2320 u46 46) u61 61),Z7799,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3500⟩,⟨⟨Z629,(R (R Z5098 u20 20) u27 27),Z629,Z629⟩,⟨(R u1 Z1672 1),Z6887,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2560,Z3764⟩,⟨⟨(R u1 Z814 1),Z5280,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,Z7111,Z1928,Z1928⟩,Z2764,(R Z4170 u20 20)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z4760 u12 12) u20 20),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z1072 u69 69),(R (R Z5448 u27 27) u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7482,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4941 u26 26),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z5770,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2411 63),Z7829,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3593⟩,⟨⟨Z663,(R Z5158 u20 20),Z663,Z663⟩,⟨Z1787,(R Z6912 u75 75),Z1787,Z1787⟩,Z2620,Z3854⟩,⟨⟨Z891,(R (R Z5321 u26 26) u27 27),Z891,Z891⟩,⟨(R u7 Z1986 7),(R Z7185 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2825,(R Z4274 u26 26)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4787 u12 12) u26 26) u100 100),Z293,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),Z5545,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2232,Z7638,Z2232,Z2232⟩,Z3359⟩,⟨⟨Z473,(R (R Z5058 u20 20) u27 27),Z473,Z473⟩,⟨(R Z1393 u75 75),Z5825,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R Z2450 u127 127),Z3656⟩,⟨⟨(R u7 Z713 7),(R Z5202 u26 26),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1826,Z6983,Z1826,Z1826⟩,Z2657,Z3886⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R (R Z5357 u26 26) u100 100),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u71 Z2022 71),(R Z7246 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2864,(R Z4338 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4571,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,(R Z5383 u26 26),Z1000,Z1000⟩,⟨(R Z2077 u100 100),Z7423,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u128 Z2912 128)⟩,⟨⟨(R u71 Z322 71),(R (R Z4842 u12 12) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5689 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2275,Z7728,Z2275,Z2275⟩,Z3445⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z5083 u20 20) u26 26),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨Z1591,Z6866,Z1591,Z1591⟩,(R u128 Z2500 128),Z3737⟩,⟨⟨Z785,(R Z5254 u100 100),Z785,Z785⟩,⟨Z1897,Z7057,Z1897,Z1897⟩,Z2699,(R Z4062 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4736 u12 12) u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z5405 u26 26),Z1046,Z1046⟩,⟨(R Z2131 u97 97),Z7463,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z342 7),(R Z4873 u12 12),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1230 u96 96),Z5733,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2339,Z7804,Z2339,Z2339⟩,Z3506⟩,⟨⟨Z638,(R (R Z5132 u20 20) u100 100),Z638,Z638⟩,⟨Z1726,Z6892,Z1726,Z1726⟩,(R u54 Z2579 54),Z3799⟩,⟨⟨(R u65 Z843 65),Z5293,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,Z7121,Z1951,Z1951⟩,(R (R Z2770 u118 118) u125 125),(R Z4194 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4764 u12 12) u20 20),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5457 u27 27),Z1076,Z1076⟩,⟨Z2196,Z7486,Z2196,Z2196⟩,Z3321⟩,⟨⟨(R u1 Z398 1),(R Z4946 u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z5791,Z1322,Z1322⟩,⟨(R u63 Z2418 63),Z7837,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3616⟩,⟨⟨Z679,(R Z5174 u20 20),Z679,Z679⟩,⟨Z1791,Z6934,Z1791,Z1791⟩,(R Z2635 u59 59),Z3861⟩,⟨⟨Z897,(R Z5329 u26 26),Z897,Z897⟩,⟨(R u7 Z1993 7),(R Z7197 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2838,(R Z4290 u26 26)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4791 u12 12) u26 26),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z1132 7),Z5573,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2239 u75 75),Z7668,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3376⟩,⟨⟨Z482,(R Z5063 u20 20),Z482,Z482⟩,⟨(R (R Z1470 u30 30) u61 61),Z5843,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2454,Z3689⟩,⟨⟨(R u7 Z720 7),(R Z5208 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1830,Z6988,Z1830,Z1830⟩,Z2661,Z3955⟩,⟨⟨(R Z943 u27 27),(R Z5363 u26 26),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2036,(R Z7266 u75 75),Z2036,Z2036⟩,(R Z2875 u127 127),(R Z4351 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4603,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,(R Z5387 u26 26),Z1008,Z1008⟩,⟨(R Z2082 u100 100),Z7436,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u128 Z2922 128)⟩,⟨⟨(R u71 Z330 71),(R Z4853 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R Z5698 u100 100),Z1177,Z1177⟩,⟨(R (R Z2292 u100 100) u124 124),Z7771,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3451⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R (R (R Z5090 u20 20) u27 27) u100 100),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6876,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u57 Z2518 57),Z3754⟩,⟨⟨Z799,Z5264,Z799,Z799⟩,⟨Z1911,Z7066,Z1911,Z1911⟩,(R (R Z2717 u100 100) u124 124),Z4098⟩⟩,⟨⟨⟨Z141,(R Z4748 u12 12),Z141,Z141⟩,⟨Z1053,(R (R Z5419 u27 27) u100 100),Z1053,Z1053⟩,⟨(R (R Z2162 u46 46) u58 58),Z7467,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z362 71),(R Z4886 u12 12),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1234 u96 96),Z5753,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7811,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3524⟩,⟨⟨(R Z647 u69 69),(R Z5138 u20 20),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z6896,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,Z2596,Z3808⟩,⟨⟨(R u65 Z851 65),Z5307,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7127,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 (R u54 Z2780 54) 62),Z4226⟩⟩,⟨⟨⟨Z261,(R Z4774 u12 12),Z261,Z261⟩,⟨(R u54 Z1083 54),(R Z5469 u27 27),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z2212 u59 59),Z7558,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3335⟩,⟨⟨(R u65 Z430 65),(R Z4952 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5802,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2429,Z7846,Z2429,Z2429⟩,Z3633⟩,⟨⟨(R Z699 u94 94),(R (R Z5193 u26 26) u27 27),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1817 u97 97),Z6939,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2643,Z3866⟩,⟨⟨Z905,(R Z5335 u26 26),Z905,Z905⟩,⟨(R u71 Z2007 71),(R Z7201 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 Z2843 63),(R Z4298 u26 26)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4795 u12 12) u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5663 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,Z7683,Z2243,Z2243⟩,Z3385⟩,⟨⟨(R Z490 u66 66),(R Z5068 u20 20),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1487,Z6789,Z1487,Z1487⟩,Z2472,Z3696⟩,⟨⟨(R u71 Z733 71),(R Z5217 u27 27),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1834,Z7012,Z1834,Z1834⟩,Z2665,(R (R Z3990 u12 12) u27 27)⟩,⟨⟨Z950,(R Z5367 u26 26),Z950,Z950⟩,⟨Z2048,(R Z7277 u75 75),Z2048,Z2048⟩,(R u54 Z2879 54),(R Z4478 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4495 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z964,(R Z5374 u26 26),Z964,Z964⟩,⟨Z2055,Z7300,Z2055,Z2055⟩,(R u54 Z2890 54)⟩,⟨⟨(R u7 Z314 7),(R (R Z4807 u12 12) u27 27),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z5673 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u60 Z2250 60),Z7708,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3424⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R (R Z5076 u20 20) u26 26) u100 100),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6856,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u128 Z2486 128),Z3713⟩,⟨⟨(R u71 Z751 71),Z5226,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1839,Z7029,Z1839,Z1839⟩,(R u60 Z2674 60),(R Z4022 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4658,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1018 u92 92),(R Z5394 u26 26),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z2099 57),Z7443,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z335 7),(R Z4862 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,Z5714,Z1212,Z1212⟩,⟨(R (R Z2316 u46 46) u61 61),Z7792,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3470⟩,⟨⟨Z625,(R (R Z5095 u20 20) u27 27),Z625,Z625⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6884 u75 75),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u121 Z2548 121),Z3760⟩,⟨⟨(R Z809 u96 96),Z5273,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1924,Z7080,Z1924,Z1924⟩,Z2757,(R (R Z4142 u20 20) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4757 u12 12) u20 20),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1064,(R (R Z5445 u27 27) u100 100),Z1064,Z1064⟩,⟨(R (R Z2183 u110 110) u122 122),Z7479,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4921 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),Z5761,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2407 63),Z7825,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3551⟩,⟨⟨Z653,(R Z5150 u20 20),Z653,Z653⟩,⟨Z1765,(R Z6906 u75 75),Z1765,Z1765⟩,(R (R Z2612 u118 118) u122 122),Z3825⟩,⟨⟨Z864,(R (R Z5318 u26 26) u27 27),Z864,Z864⟩,⟨Z1977,Z7166,Z1977,Z1977⟩,(R u62 (R u54 Z2789 54) 62),(R (R Z4266 u26 26) u100 100)⟩⟩,⟨⟨⟨Z287,(R Z4781 u12 12),Z287,Z287⟩,⟨Z1114,(R Z5503 u27 27),Z1114,Z1114⟩,⟨Z2221,Z7628,Z2221,Z2221⟩,Z3353⟩,⟨⟨Z469,Z5042,Z469,Z469⟩,⟨(R (R Z1390 u75 75) u92 92),Z5818,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2440,Z3649⟩,⟨⟨Z705,(R Z5199 u26 26),Z705,Z705⟩,⟨Z1823,Z6971,Z1823,Z1823⟩,Z2651,Z3882⟩,⟨⟨(R Z915 u66 66),(R (R Z5354 u26 26) u100 100),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u71 Z2018 71),(R Z7241 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2857,(R Z4326 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4562,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R Z5378 u26 26),Z969,Z969⟩,⟨Z2071,Z7373,Z2071,Z2071⟩,(R u128 Z2909 128)⟩,⟨⟨(R u71 Z319 71),(R (R Z4838 u12 12) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5681 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u60 Z2259 60),Z7723,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3430⟩,⟨⟨Z585,(R (R Z5080 u20 20) u26 26),Z585,Z585⟩,⟨(R u63 (R u32 Z1562 32) 63),Z6861,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,(R u128 Z2497 128),Z3722⟩,⟨⟨(R u32 Z774 32),(R Z5248 u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1879,Z7033,Z1879,Z1879⟩,(R Z2689 u20 20),(R Z4038 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4699,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1022 u92 92),(R Z5400 u26 26),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2121 121),Z7457,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z339 7),(R Z4868 u12 12),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,Z5722,Z1224,Z1224⟩,⟨Z2332,Z7800,Z2332,Z2332⟩,Z3501⟩,⟨⟨Z631,(R (R Z5099 u20 20) u27 27),Z631,Z631⟩,⟨Z1712,Z6888,Z1712,Z1712⟩,(R u54 Z2567 54),Z3776⟩,⟨⟨(R u1 Z817 1),Z5281,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,Z7117,Z1931,Z1931⟩,(R (R Z2766 u118 118) u125 125),(R Z4171 u20 20)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z4761 u12 12) u20 20),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R Z1073 u69 69),(R (R Z5449 u27 27) u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7483,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z386,(R Z4942 u26 26),Z386,Z386⟩,⟨(R u121 Z1277 121),Z5774,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2413 63),Z7830,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3596⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5159 u20 20),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1788,(R Z6916 u75 75),Z1788,Z1788⟩,Z2623,Z3858⟩,⟨⟨Z892,(R (R Z5322 u26 26) u27 27),Z892,Z892⟩,⟨(R u7 Z1987 7),(R Z7191 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 Z2827 63),(R Z4278 u26 26)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4788 u12 12) u26 26),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5548,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2236,Z7639,Z2236,Z2236⟩,Z3372⟩,⟨⟨Z476,(R Z5059 u20 20),Z476,Z476⟩,⟨Z1447,Z5828,Z1447,Z1447⟩,(R Z2451 u127 127),Z3663⟩,⟨⟨(R u7 Z714 7),(R Z5203 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,Z6984,Z1827,Z1827⟩,Z2658,(R Z3911 u26 26)⟩,⟨⟨(R Z940 u20 20),(R (R Z5358 u26 26) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2023 71),(R Z7247 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2872 u127 127),(R Z4342 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4594,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1002,(R Z5384 u26 26),Z1002,Z1002⟩,⟨(R Z2078 u100 100),Z7430,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u128 Z2913 128)⟩,⟨⟨(R u71 Z327 71),(R (R Z4843 u12 12) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5693 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2281,Z7729,Z2281,Z2281⟩,Z3446⟩,⟨⟨(R Z594 u75 75),(R (R Z5084 u20 20) u26 26),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6867,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R Z2502 u110 110),Z3738⟩,⟨⟨Z788,(R Z5255 u100 100),Z788,Z788⟩,⟨Z1899,Z7059,Z1899,Z1899⟩,Z2705,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4742 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R Z5408 u26 26),Z1049,Z1049⟩,⟨Z2151,Z7464,Z2151,Z2151⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z343 7),(R Z4876 u12 12),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1231,Z5734,Z1231,Z1231⟩,⟨(R (R Z2342 u110 110) u125 125),Z7808,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3517⟩,⟨⟨Z641,(R (R Z5133 u20 20) u100 100),Z641,Z641⟩,⟨Z1729,Z6893,Z1729,Z1729⟩,(R Z2584 u58 58),Z3803⟩,⟨⟨(R u65 Z845 65),Z5294,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,Z7123,Z1954,Z1954⟩,(R Z2771 u125 125),Z4214⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4768 u12 12) u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5461 u27 27),Z1077,Z1077⟩,⟨Z2198,Z7508,Z2198,Z2198⟩,Z3322⟩,⟨⟨(R u65 Z418 65),(R Z4947 u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5792,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2420 63),Z7843,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3619⟩,⟨⟨Z680,(R Z5178 u20 20),Z680,Z680⟩,⟨(R (R Z1813 u97 97) u100 100),Z6935,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R Z2637 u59 59),Z3862⟩,⟨⟨Z899,(R Z5330 u26 26),Z899,Z899⟩,⟨(R u7 Z1995 7),(R Z7198 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z2839 63),(R Z4294 u26 26)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4792 u12 12) u26 26),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5574,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2240 u75 75),Z7672,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3378⟩,⟨⟨Z485,(R Z5064 u20 20),Z485,Z485⟩,⟨(R (R Z1471 u30 30) u61 61),Z5854,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2459,Z3690⟩,⟨⟨(R u7 Z722 7),(R (R Z5210 u27 27) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,Z6990,Z1831,Z1831⟩,Z2662,(R (R Z3978 u12 12) u20 20)⟩,⟨⟨Z945,(R Z5364 u26 26),Z945,Z945⟩,⟨Z2041,(R Z7267 u75 75),Z2041,Z2041⟩,(R Z2876 u127 127),(R Z4358 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4607,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,(R Z5390 u26 26),Z1009,Z1009⟩,⟨Z2083,Z7437,Z2083,Z2083⟩,Z2923⟩,⟨⟨(R u71 Z331 71),(R Z4855 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5699 u100 100),Z1182,Z1182⟩,⟨(R (R Z2293 u100 100) u124 124),Z7777,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3452⟩,⟨⟨(R Z598 u92 92),(R (R Z5091 u20 20) u27 27),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1605 u127 127),Z6878,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2535 121),Z3756⟩,⟨⟨Z802,Z5265,Z802,Z802⟩,⟨(R (R Z1919 u69 69) u97 97),Z7074,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z2718 u100 100) u124 124),Z4102⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4751 u12 12) u20 20),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1054,(R Z5424 u27 27),Z1054,Z1054⟩,⟨Z2164,Z7469,Z2164,Z2164⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R u71 Z363 71),(R Z4889 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5754,Z1235,Z1235⟩,⟨(R Z2347 u125 125),Z7812,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3545⟩,⟨⟨(R Z649 u69 69),(R Z5139 u20 20),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z6897,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,Z2602,Z3818⟩,⟨⟨(R u65 Z853 65),(R (R Z5313 u26 26) u27 27),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1973 u118 118),Z7145,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u62 (R u54 Z2781 54) 62),Z4235⟩⟩,⟨⟨⟨Z264,(R Z4775 u12 12),Z264,Z264⟩,⟨Z1088,(R Z5482 u27 27),Z1088,Z1088⟩,⟨(R Z2213 u59 59),Z7560,(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3337⟩,⟨⟨(R u65 Z431 65),(R (R Z4954 u27 27) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,Z5803,Z1378,Z1378⟩,⟨Z2431,Z7849,Z2431,Z2431⟩,Z3642⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5194 u26 26),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1819,Z6941,Z1819,Z1819⟩,Z2645,Z3868⟩,⟨⟨Z908,(R Z5336 u26 26),Z908,Z908⟩,⟨(R u71 Z2010 71),(R Z7227 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2848,(R Z4299 u26 26)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4796 u12 12) u26 26),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z5665 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,Z7684,Z2244,Z2244⟩,Z3386⟩,⟨⟨(R Z491 u66 66),(R Z5069 u20 20),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1490,Z6790,Z1490,Z1490⟩,(R (R Z2475 u46 46) u64 64),Z3707⟩,⟨⟨(R u71 Z739 71),(R Z5218 u27 27),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1835,Z7017,Z1835,Z1835⟩,Z2666,(R (R Z4002 u12 12) u100 100)⟩,⟨⟨Z952,(R Z5368 u26 26),Z952,Z952⟩,⟨Z2049,(R Z7278 u75 75),Z2049,Z2049⟩,(R u54 Z2881 54),(R Z4482 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4535,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z966,(R Z5375 u26 26),Z966,Z966⟩,⟨Z2058,Z7332,Z2058,Z2058⟩,(R u54 Z2891 54)⟩,⟨⟨(R u7 Z315 7),(R (R Z4809 u12 12) u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5674 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,Z7713,Z2253,Z2253⟩,Z3425⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5077 u20 20) u26 26),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1499 u125 125),Z6858,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2487,Z3715⟩,⟨⟨(R Z754 u75 75),Z5228,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1842,Z7030,Z1842,Z1842⟩,(R u60 Z2677 60),(R Z4026 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,(R Z5397 u26 26),Z1019,Z1019⟩,⟨(R u121 Z2112 121),Z7453,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z336 7),(R Z4863 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1215,Z5717,Z1215,Z1215⟩,⟨(R (R Z2318 u46 46) u61 61),Z7794,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3489⟩,⟨⟨Z626,(R (R Z5096 u20 20) u27 27),Z626,Z626⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6885,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u121 Z2551 121),Z3762⟩,⟨⟨(R Z810 u96 96),Z5277,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1925,Z7081,Z1925,Z1925⟩,Z2758,(R Z4150 u20 20)⟩⟩,⟨⟨⟨Z184,(R (R Z4758 u12 12) u20 20),Z184,Z184⟩,⟨Z1067,(R (R Z5446 u27 27) u100 100),Z1067,Z1067⟩,⟨(R (R Z2185 u110 110) u122 122),Z7480,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z4937 u26 26) u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),Z5765,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2408,Z7827,Z2408,Z2408⟩,Z3589⟩,⟨⟨Z654,(R Z5151 u20 20),Z654,Z654⟩,⟨Z1767,(R Z6909 u75 75),Z1767,Z1767⟩,Z2613,Z3829⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5319 u26 26) u27 27),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u7 Z1981 7),Z7168,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4269 u26 26)⟩⟩,⟨⟨⟨Z288,(R (R (R Z4784 u12 12) u26 26) u27 27),Z288,Z288⟩,⟨(R Z1123 u94 94),(R Z5526 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2223,Z7635,Z2223,Z2223⟩,Z3355⟩,⟨⟨Z470,Z5044,Z470,Z470⟩,⟨(R (R Z1391 u75 75) u92 92),Z5823,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R Z2448 u127 127),Z3651⟩,⟨⟨(R u7 Z707 7),(R Z5200 u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1824,Z6978,Z1824,Z1824⟩,Z2652,Z3883⟩,⟨⟨(R Z916 u66 66),(R (R Z5355 u26 26) u100 100),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u71 Z2019 71),(R Z7243 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2858,(R Z4330 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z997,(R Z5379 u26 26),Z997,Z997⟩,⟨Z2072,Z7392,Z2072,Z2072⟩,Z2910⟩,⟨⟨(R u71 Z320 71),(R (R Z4839 u12 12) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5683 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2269,Z7726,Z2269,Z2269⟩,Z3441⟩,⟨⟨Z587,(R (R Z5081 u20 20) u26 26),Z587,Z587⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6864,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,Z2498,Z3733⟩,⟨⟨(R u32 Z778 32),(R Z5252 u100 100),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1893,(R Z7042 u75 75),Z1893,Z1893⟩,Z2693,(R Z4050 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4733 u12 12) u20 20),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5403 u26 26),Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z7458,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z340 7),(R Z4869 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1227,Z5728,Z1227,Z1227⟩,⟨Z2334,Z7801,Z2334,Z2334⟩,Z3503⟩,⟨⟨Z632,(R (R Z5128 u20 20) u100 100),Z632,Z632⟩,⟨Z1714,Z6889,Z1714,Z1714⟩,(R u54 Z2572 54),Z3789⟩,⟨⟨(R u1 Z823 1),Z5288,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u54 Z1936 54),Z7119,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R (R Z2767 u118 118) u125 125),(R Z4179 u20 20)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R (R Z4762 u12 12) u20 20),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R Z1074 u69 69),(R (R Z5450 u27 27) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2189,Z7484,Z2189,Z2189⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z387,(R Z4943 u26 26),Z387,Z387⟩,⟨(R u121 Z1279 121),Z5775,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2414,Z7831,Z2414,Z2414⟩,Z3613⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5168 u20 20),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1789,Z6925,Z1789,Z1789⟩,Z2632,Z3859⟩,⟨⟨Z894,(R (R Z5323 u26 26) u27 27),Z894,Z894⟩,⟨(R u7 Z1990 7),(R Z7194 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z2830 63),(R Z4282 u26 26)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4789 u12 12) u26 26),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5553,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2237 u75 75),Z7656,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3373⟩,⟨⟨Z478,(R (R Z5061 u20 20) u100 100),Z478,Z478⟩,⟨Z1461,Z5838,Z1461,Z1461⟩,(R Z2452 u127 127),Z3668⟩,⟨⟨(R u7 Z716 7),(R Z5204 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,Z6985,Z1828,Z1828⟩,Z2659,(R Z3927 u100 100)⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R (R Z5359 u26 26) u100 100),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z2024,(R Z7257 u75 75),Z2024,Z2024⟩,(R Z2873 u127 127),(R Z4346 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4598,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R Z5385 u26 26),Z1003,Z1003⟩,⟨(R Z2079 u100 100),Z7433,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2914⟩,⟨⟨(R u71 Z328 71),(R (R Z4845 u12 12) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5694 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7730,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3447⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5085 u20 20) u26 26),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6874,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2507,Z3739⟩,⟨⟨Z795,Z5261,Z795,Z795⟩,⟨Z1900,Z7061,Z1900,Z1900⟩,(R (R Z2713 u100 100) u124 124),Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4745 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1050,(R Z5409 u26 26),Z1050,Z1050⟩,⟨(R (R Z2157 u46 46) u58 58),Z7465,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z344 7),(R Z4883 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1232 u96 96),Z5739,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7809,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3519⟩,⟨⟨Z644,(R (R Z5134 u20 20) u100 100),Z644,Z644⟩,⟨Z1735,Z6894,Z1735,Z1735⟩,Z2589,Z3805⟩,⟨⟨(R u65 Z847 65),Z5299,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,Z7124,Z1957,Z1957⟩,(R u62 (R u54 Z2774 54) 62),Z4218⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4769 u12 12) u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5466 u27 27),Z1079,Z1079⟩,⟨Z2207,Z7518,Z2207,Z2207⟩,Z3326⟩,⟨⟨(R u65 Z421 65),(R Z4948 u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5796,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2423,Z7844,Z2423,Z2423⟩,Z3620⟩,⟨⟨Z683,(R Z5180 u20 20),Z683,Z683⟩,⟨(R (R Z1814 u97 97) u100 100),Z6937,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R Z2638 u59 59),Z3863⟩,⟨⟨Z901,(R Z5333 u26 26),Z901,Z901⟩,⟨(R u7 Z1996 7),(R Z7199 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z2840 63),(R Z4295 u26 26)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4793 u12 12) u26 26),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5654 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2241 u75 75),Z7673,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3382⟩,⟨⟨(R Z487 u66 66),(R Z5065 u20 20),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5857,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2461,Z3691⟩,⟨⟨(R u7 Z723 7),(R Z5211 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1832,Z6991,Z1832,Z1832⟩,Z2663,(R Z3982 u12 12)⟩,⟨⟨Z947,(R Z5365 u26 26),Z947,Z947⟩,⟨Z2042,(R Z7271 u75 75),Z2042,Z2042⟩,(R Z2877 u127 127),Z4403⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z4631,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1012,(R Z5391 u26 26),Z1012,Z1012⟩,⟨(R u57 Z2086 57),Z7439,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 Z2924 128)⟩,⟨⟨(R u71 Z332 71),(R Z4856 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1198,(R Z5702 u100 100),Z1198,Z1198⟩,⟨(R (R Z2294 u100 100) u124 124),Z7783,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3454⟩,⟨⟨Z599,(R (R Z5092 u20 20) u27 27),Z599,Z599⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6879,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u121 Z2538 121),Z3757⟩,⟨⟨(R Z805 u96 96),Z5269,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7075,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2719,Z4103⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4752 u12 12) u20 20) u26 26),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1056,(R Z5426 u27 27),Z1056,Z1056⟩,⟨Z2166,Z7470,Z2166,Z2166⟩,(R u60 (R u28 Z3091 28) 60)⟩,⟨⟨(R u71 Z364 71),(R Z4891 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),Z5755,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,Z7813,Z2401,Z2401⟩,Z3546⟩,⟨⟨(R Z650 u69 69),(R Z5142 u20 20),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z6898,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,(R (R Z2607 u118 118) u122 122),Z3821⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5315 u26 26) u27 27) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7153,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 (R u54 Z2783 54) 62),(R (R Z4253 u26 26) u27 27)⟩⟩,⟨⟨⟨Z268,(R Z4776 u12 12),Z268,Z268⟩,⟨Z1103,(R Z5495 u27 27),Z1103,Z1103⟩,⟨Z2216,Z7561,Z2216,Z2216⟩,Z3341⟩,⟨⟨(R Z436 u75 75),(R Z4996 u100 100),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1385,Z5804,Z1385,Z1385⟩,⟨Z2432,Z7850,Z2432,Z2432⟩,Z3644⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5196 u26 26) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1820,Z6942,Z1820,Z1820⟩,Z2646,Z3875⟩,⟨⟨(R Z911 u66 66),(R Z5337 u26 26),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u71 Z2012 71),(R Z7237 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2852,(R Z4302 u26 26)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4799 u12 12) u27 27),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5666 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u60 Z2245 60),Z7701,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3388⟩,⟨⟨(R Z492 u66 66),(R Z5070 u20 20),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6848,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2477 u46 46) u64 64),Z3708⟩,⟨⟨(R u71 Z740 71),(R Z5219 u27 27),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1836,Z7018,Z1836,Z1836⟩,(R u60 Z2668 60),(R Z4010 u12 12)⟩,⟨⟨Z954,(R Z5369 u26 26),Z954,Z954⟩,⟨Z2052,(R Z7285 u75 75),Z2052,Z2052⟩,Z2884,(R Z4486 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4543,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z967,(R Z5376 u26 26),Z967,Z967⟩,⟨Z2059,Z7366,Z2059,Z2059⟩,Z2897⟩,⟨⟨(R u7 Z316 7),(R (R Z4810 u12 12) u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5676 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u60 Z2254 60),Z7714,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3427⟩,⟨⟨(R Z519 u27 27),(R (R Z5078 u20 20) u26 26),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1553,Z6859,Z1553,Z1553⟩,(R u128 Z2488 128),Z3716⟩,⟨⟨Z758,Z5230,Z758,Z758⟩,⟨Z1844,Z7031,Z1844,Z1844⟩,(R u60 Z2680 60),(R Z4030 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1020 u92 92),(R Z5398 u26 26),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2115 121),Z7454,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z337 7),(R Z4864 u12 12),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1220,Z5720,Z1220,Z1220⟩,⟨(R (R Z2319 u46 46) u61 61),Z7798,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z628,(R (R Z5097 u20 20) u27 27),Z628,Z628⟩,⟨(R u1 Z1663 1),Z6886,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2556 u97 97),Z3763⟩,⟨⟨Z811,Z5279,Z811,Z811⟩,⟨(R u54 Z1927 54),Z7107,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2761,(R Z4154 u20 20)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4759 u12 12) u20 20),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1070 u69 69),(R (R Z5447 u27 27) u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2186 u122 122),Z7481,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z4940 u26 26) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),Z5769,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u63 Z2409 63),Z7828,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3591⟩,⟨⟨Z657,(R Z5157 u20 20),Z657,Z657⟩,⟨Z1773,(R Z6911 u75 75),Z1773,Z1773⟩,Z2619,Z3830⟩,⟨⟨(R Z887 u20 20),(R (R Z5320 u26 26) u27 27),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1984 7),(R Z7179 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4270 u26 26)⟩⟩,⟨⟨⟨Z289,(R (R Z4785 u12 12) u26 26),Z289,Z289⟩,⟨(R (R Z1124 u94 94) u118 118),Z5533,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2226,Z7636,Z2226,Z2226⟩,Z3357⟩,⟨⟨Z472,(R (R Z5057 u20 20) u26 26),Z472,Z472⟩,⟨(R (R Z1392 u75 75) u92 92),Z5824,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2449,Z3653⟩,⟨⟨(R u7 Z710 7),(R Z5201 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z6981,Z1825,Z1825⟩,Z2655,Z3885⟩,⟨⟨Z917,(R (R Z5356 u26 26) u100 100),Z917,Z917⟩,⟨(R u71 Z2021 71),(R Z7244 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2863,(R Z4334 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,(R Z5382 u26 26),Z999,Z999⟩,⟨Z2076,Z7408,Z2076,Z2076⟩,Z2911⟩,⟨⟨(R u71 Z321 71),(R (R Z4840 u12 12) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5687 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2272,Z7727,Z2272,Z2272⟩,Z3443⟩,⟨⟨Z590,(R (R Z5082 u20 20) u26 26),Z590,Z590⟩,⟨Z1590,Z6865,Z1590,Z1590⟩,(R u128 Z2499 128),Z3735⟩,⟨⟨(R Z780 u12 12),(R Z5253 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1894,Z7053,Z1894,Z1894⟩,Z2696,(R Z4058 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4735 u12 12) u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5404 u26 26),Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z7459,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z341 7),(R Z4870 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1229 u96 96),Z5729,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2336,Z7802,Z2336,Z2336⟩,Z3505⟩,⟨⟨Z635,(R (R Z5129 u20 20) u100 100),Z635,Z635⟩,⟨Z1723,Z6890,Z1723,Z1723⟩,Z2576,Z3795⟩,⟨⟨(R u65 Z840 65),Z5292,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,Z7120,Z1937,Z1937⟩,(R (R Z2769 u118 118) u125 125),(R Z4189 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4763 u12 12) u20 20),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u69 69),(R (R Z5451 u27 27) u100 100),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2194,Z7485,Z2194,Z2194⟩,Z3318⟩,⟨⟨(R u1 Z389 1),(R Z4945 u26 26),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5790,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2417 63),Z7836,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3615⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5172 u20 20),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1790,Z6928,Z1790,Z1790⟩,(R Z2634 u59 59),Z3860⟩,⟨⟨Z895,(R (R Z5324 u26 26) u27 27),Z895,Z895⟩,⟨(R u7 Z1992 7),(R Z7195 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z2836 63),(R Z4286 u26 26)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4790 u12 12) u26 26),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1129,Z5572,Z1129,Z1129⟩,⟨(R Z2238 u75 75),Z7663,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3375⟩,⟨⟨Z479,(R Z5062 u20 20),Z479,Z479⟩,⟨(R (R Z1469 u30 30) u61 61),Z5839,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2453 u127 127),Z3670⟩,⟨⟨(R u7 Z719 7),(R Z5205 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,Z6987,Z1829,Z1829⟩,Z2660,Z3935⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R (R Z5360 u26 26) u100 100),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z2030,(R Z7262 u75 75),Z2030,Z2030⟩,Z2874,(R Z4350 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,(R Z5386 u26 26),Z1006,Z1006⟩,⟨(R Z2081 u100 100),Z7435,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u128 Z2921 128)⟩,⟨⟨(R u71 Z329 71),(R Z4852 u12 12),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z5695 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2291 u124 124),Z7769,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3449⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R Z5088 u20 20) u27 27),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6875,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u57 Z2509 57),Z3741⟩,⟨⟨Z797,Z5262,Z797,Z797⟩,⟨Z1905,Z7063,Z1905,Z1905⟩,(R (R Z2716 u100 100) u124 124),Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4747 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R Z5412 u26 26),Z1051,Z1051⟩,⟨(R (R Z2159 u46 46) u58 58),Z7466,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z361 71),(R Z4885 u12 12),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1233 u96 96),Z5740,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7810,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3521⟩,⟨⟨(R Z646 u69 69),(R (R Z5135 u20 20) u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1755,Z6895,Z1755,Z1755⟩,Z2590,Z3806⟩,⟨⟨(R u65 Z849 65),Z5300,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z7126,Z1963,Z1963⟩,(R u62 (R u54 Z2777 54) 62),Z4222⟩⟩,⟨⟨⟨Z247,(R (R Z4772 u12 12) u100 100),Z247,Z247⟩,⟨Z1082,(R Z5467 u27 27),Z1082,Z1082⟩,⟨(R Z2210 u59 59),Z7534,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3328⟩,⟨⟨(R u65 Z422 65),(R Z4949 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5797,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2428,Z7845,Z2428,Z2428⟩,Z3632⟩,⟨⟨Z689,(R Z5184 u20 20),Z689,Z689⟩,⟨(R (R Z1815 u97 97) u100 100),Z6938,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2642,Z3864⟩,⟨⟨Z903,(R Z5334 u26 26),Z903,Z903⟩,⟨(R u7 Z1997 7),(R Z7200 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2842 63),(R Z4297 u26 26)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4794 u12 12) u26 26),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z5660 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z7682,Z2242,Z2242⟩,Z3384⟩,⟨⟨(R Z488 u66 66),(R Z5066 u20 20),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1484,Z6713,Z1484,Z1484⟩,Z2463,Z3694⟩,⟨⟨(R u7 Z725 7),(R Z5216 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,Z7005,Z1833,Z1833⟩,Z2664,(R (R Z3986 u12 12) u26 26)⟩,⟨⟨Z948,(R Z5366 u26 26),Z948,Z948⟩,⟨Z2047,(R Z7274 u75 75),Z2047,Z2047⟩,Z2878,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1015,(R Z5392 u26 26),Z1015,Z1015⟩,⟨(R u57 Z2089 57),Z7440,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2927 u118 118)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4859 u12 12),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1205 u20 20),Z5708,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,Z7787,Z2295,Z2295⟩,Z3458⟩,⟨⟨Z609,(R (R Z5093 u20 20) u27 27),Z609,Z609⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6880,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u121 Z2542 121),Z3758⟩,⟨⟨(R Z807 u96 96),Z5271,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7077,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2735,(R (R Z4126 u20 20) u26 26)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4753 u12 12) u20 20) u27 27),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1058,(R (R Z5443 u27 27) u100 100),Z1058,Z1058⟩,⟨Z2171,Z7471,Z2171,Z2171⟩,(R (R u60 (R (R Z3092 u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4904 u20 20),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1265 121),Z5757,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2402,Z7823,Z2402,Z2402⟩,Z3547⟩,⟨⟨(R Z651 u69 69),(R Z5145 u20 20),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6899,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R (R Z2608 u118 118) u122 122),Z3823⟩,⟨⟨(R u65 Z856 65),(R (R Z5316 u26 26) u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7157,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 (R u54 Z2786 54) 62),(R (R Z4254 u26 26) u27 27)⟩⟩,⟨⟨⟨Z269,(R Z4777 u12 12),Z269,Z269⟩,⟨Z1105,(R Z5496 u27 27),Z1105,Z1105⟩,⟨Z2217,Z7562,Z2217,Z2217⟩,Z3351⟩,⟨⟨Z440,Z5015,Z440,Z440⟩,⟨(R (R Z1388 u75 75) u92 92),Z5808,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2434,Z7851,Z2434,Z2434⟩,Z3645⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5197 u26 26),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1821,Z6944,Z1821,Z1821⟩,Z2647,Z3880⟩,⟨⟨(R Z913 u66 66),(R (R Z5352 u26 26) u100 100),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u71 Z2013 71),(R Z7239 u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2854,(R Z4314 u27 27)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R (R Z4801 u12 12) u27 27) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),(R Z5668 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,Z7702,Z2247,Z2247⟩,Z3390⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R Z5073 u20 20) u26 26) u27 27),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6849,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z3710⟩,⟨⟨(R u71 Z745 71),(R Z5223 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,Z7021,Z1837,Z1837⟩,(R u60 Z2671 60),(R Z4014 u12 12)⟩,⟨⟨Z958,(R Z5370 u26 26),Z958,Z958⟩,⟨Z2053,(R Z7286 u75 75),Z2053,Z2053⟩,Z2885,(R Z4490 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32845 ok32845)
