import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s23452 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 737308) (lf 155653) (lf 155653)) (node (lf 12148170915) (lf 131948912394330) (lf 12148170915) (lf 12148170915)) (node (lf 2040025) (lf 8191102048734865047574) (lf 2040025) (lf 2040025)) (lf 3350935)) (node (node (lf 80999653353768227677749252) (lf 1080958476085968940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 17248542897) (lf 1130514566540247052) (lf 17248542897) (lf 17248542897)) (node (lf 1892455) (lf 7969786166841337839658) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 50029725442067) (lf 7896125297933001785398) (lf 50029725442067) (lf 50029725442067)) (node (lf 14564335753) (lf 1130512369530224682) (lf 14564335753) (lf 14564335753)) (lf 7315497005) (lf 1105948)) (node (node (lf 860199) (lf 1117004865827717196) (lf 860199) (lf 860199)) (node (lf 12396716465226540220432) (lf 7969741112153366380552) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2056371) (lf 1138778))) (node (node (node (lf 1597575) (lf 7527082324569524437036) (lf 1597575) (lf 1597575)) (node (lf 1499191) (lf 9150621013826612281444) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 8191102050933888303130) (lf 6510321741) (lf 6510321741)) (lf 3326223)) (node (node (lf 5435957261) (lf 837768493180338228) (lf 5435957261) (lf 5435957261)) (node (lf 1613893) (lf 1130494776001740822) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 8781695125257353756746) (lf 135805726941351) (lf 135805726941351)) (lf 3375461)) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 1130512370872401982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16108085454) (lf 837769595577647158)) (node (node (lf 90068884478223274941366282) (lf 9150548947436481200212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 963886882651390098) (lf 6051198665889813790732) (lf 963886882651390098) (lf 963886882651390098)) (lf 8121147447) (lf 954857684640038940))) (node (node (node (lf 4630683653) (lf 8855274919476792344620) (lf 4630683653) (lf 4630683653)) (node (lf 8120623157) (lf 137999045009434) (lf 8120623157) (lf 8120623157)) (node (lf 14967029966) (lf 8560036937906308562980) (lf 14967029966) (lf 14967029966)) (lf 3309867)) (node (node (lf 7748434236364146507923) (lf 8855392017465150701620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840311429) (lf 1130512368456482842) (lf 125907840311429) (lf 125907840311429)) (lf 7584161893) (lf 3342703)) (node (node (lf 3557138469) (lf 112162668904506) (lf 3557138469) (lf 3557138469)) (node (lf 121509793849485) (lf 1130522267282505802) (lf 121509793849485) (lf 121509793849485)) (lf 132507057856721) (lf 1035930178205564986)) (node (node (lf 97318390292645) (lf 1080980466318524500) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470535) (lf 7969732107153134878732) (lf 52232641470535) (lf 52232641470535)) (lf 1153058410315284712) (lf 1116991671687872540))) (node (node (node (lf 1368199) (lf 117659287601196) (lf 1368199) (lf 1368199)) (node (lf 1126002723126591642) (lf 1130514566271811592) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 59930162274341) (lf 8191210143922015158310) (lf 59930162274341) (lf 59930162274341)) (lf 3195205)) (node (node (lf 12282159251) (lf 125356405981236) (lf 12282159251) (lf 12282159251)) (node (lf 127008023044291) (lf 1130496976098770982) (lf 127008023044291) (lf 127008023044291)) (lf 59930564976683) (lf 3219847)) (node (node (lf 6912663591) (lf 1035930175990972474) (lf 6912663591) (lf 6912663591)) (node (lf 7449731143) (lf 6124994647185017716744) (lf 7449731143) (lf 7449731143)) (lf 1007667) (lf 116557561462868)) (node (node (lf 4228243499) (lf 9150611998930776129622) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061472918) (lf 6493992585651732906004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056413) (lf 112156226453532)))) (node (node (node (node (lf 286739) (lf 131948912312348) (lf 286739) (lf 286739)) (node (lf 12282388627) (lf 16107044954) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 7969849206241004863510) (lf 52232909840411) (lf 52232909840411)) (lf 3383707)) (node (node (lf 112711552835717) (lf 131952938975276) (lf 112711552835717) (lf 112711552835717)) (node (lf 1597507) (lf 1130534357749841932) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 8560262124484747264048) (lf 61029808365639) (lf 61029808365639)) (lf 3539285)) (node (node (lf 85232590831888008332066826) (lf 8855355989767643299894) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 972891882010476680) (lf 1130525563669954602) (lf 972891882010476680) (lf 972891882010476680)) (lf 15906676941) (lf 954857688331354156)) (node (node (lf 7046832165) (lf 13690994764) (lf 7046832165) (lf 7046832165)) (node (lf 16174948559) (lf 6494019600652427411464) (lf 16174948559) (lf 16174948559)) (lf 9224480056518695862450) (lf 1138784))) (node (node (node (lf 1335443) (lf 8486313016404165951532) (lf 1335443) (lf 1335443)) (node (lf 3691307031) (lf 9150666049822886068324) (lf 3691307031) (lf 3691307031)) (node (lf 6241755165) (lf 8781415875692177211418) (lf 6241755165) (lf 6241755165)) (lf 3211543)) (node (node (lf 1204243) (lf 102266661453876) (lf 1204243) (lf 1204243)) (node (lf 14295802051) (lf 1130512368188047382) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 8560289168072744091736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506533)) (node (node (lf 2886000675) (lf 12214599734) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532298) (lf 1130525565012131902) (lf 113263389532298) (lf 113263389532298)) (lf 62129856946257) (lf 963870384875814966)) (node (node (lf 94569476931722) (lf 1026937269984690260) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974726248130400632852) (lf 7010429357724455305228) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130775) (lf 1080958476085461020))) (node (node (node (lf 10000375941) (lf 918828888426643500) (lf 10000375941) (lf 10000375941)) (node (lf 34638710399019) (lf 138001460928574) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401457348688) (lf 8560081973902582349860) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309873)) (node (node (lf 10182836931262867980292) (lf 8486466143189543338036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 56630687883331) (lf 1130531060154433562) (lf 56630687883331) (lf 56630687883331)) (lf 132506789404901) (lf 3482023)) (node (node (lf 99517413499043) (lf 116560715481146) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854109071898132620) (lf 1130525566220091472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9445818464107210014928) (lf 12483354682)) (node (node (lf 130304007577765) (lf 131955623329876) (lf 130304007577765) (lf 130304007577765)) (node (lf 65427317907479) (lf 8560036924712169029644) (lf 65427317907479) (lf 65427317907479)) (lf 2056315) (lf 954863182198259740))) (node (node (node (lf 1122437) (lf 1116987273641672748) (lf 1122437) (lf 1122437)) (node (lf 4094074925) (lf 1130531058946473992) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076771388835266596) (lf 7453376409769309945894) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260743)) (node (node (lf 963870385950048390) (lf 12080463924) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13356277897) (lf 1130512369261789222) (lf 13356277897) (lf 13356277897)) (lf 109412288176133265261609034) (lf 3441021)) (node (node (lf 126455045701766) (lf 1080966172667363386) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966989007) (lf 7969687068957837836296) (lf 14966989007) (lf 14966989007)) (lf 111830139851395718072385586) (lf 1117009265149542484)) (node (node (lf 7449600047) (lf 126458199326806) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 7674611227969055965204) (lf 66526426882133) (lf 66526426882133)) (lf 1153058959936815324) (lf 963886874261880860)))) (node (node (node (node (lf 1106053) (lf 1080990361923141660) (lf 1106053) (lf 1106053)) (node (lf 3557187605) (lf 1117019159478976608) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825608357357895706) (lf 8560199059796312801302) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195149)) (node (node (lf 112161729912970) (lf 7896026217641687826484) (lf 112161729912970) (lf 112161729912970)) (node (lf 6644359235) (lf 1130500273425743892) (lf 6644359235) (lf 6644359235)) (node (lf 108203214782563847118798886) (lf 8560199086184591867974) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139)) (node (node (lf 102264984453258) (lf 954863183003811894) (lf 102264984453258) (lf 102264984453258)) (node (lf 1044953874766004360) (lf 1130511270421233712) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 62129856929895) (lf 1080958477897957420)) (node (node (lf 401417) (lf 1080976068272013388) (lf 401417) (lf 401417)) (node (lf 5839167571) (lf 8560081958509419560968) (lf 5839167571) (lf 5839167571)) (lf 958517) (lf 1080990363735162982))) (node (node (node (lf 1089541) (lf 6863008545114027376684) (lf 1089541) (lf 1089541)) (node (lf 105015642742935) (lf 15435907174) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 8781559990880253329434) (lf 53332690034775) (lf 53332690034775)) (lf 3162395)) (node (node (lf 10134659219) (lf 8412634130898297126964) (lf 10134659219) (lf 10134659219)) (node (lf 14295867589) (lf 1130531059885998102) (lf 14295867589) (lf 14295867589)) (lf 9076870067985174806694) (lf 3457383)) (node (node (lf 11476967587) (lf 8855473083357955145782) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 1130525565414785092) (lf 44535388921925) (lf 44535388921925)) (lf 62129454063665) (lf 1035927978913873974)) (node (node (lf 1417261) (lf 1117009263874277460) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406084) (lf 7674512144379207122956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577650871) (lf 918833285130780700))) (node (node (node (lf 13221666949) (lf 8855355984270085161004) (lf 13221666949) (lf 13221666949)) (node (lf 34638576115739) (lf 1130488177992351752) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 7305703377987562766374) (lf 7181475939) (lf 7181475939)) (lf 3359035)) (node (node (lf 14295408773) (lf 98962489688116) (lf 14295408773) (lf 14295408773)) (node (lf 12027736550504854511622) (lf 1130500274499485732) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16175145191) (lf 3252619)) (node (node (lf 125906229502117) (lf 117660227125306) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465227) (lf 1044953869060997208) (lf 5436465227) (lf 5436465227)) (lf 9445818464106941382832) (lf 112159515033676)) (node (node (lf 1062946280693907596) (lf 1117010363385856086) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976631495) (lf 8560054939110678544396) (lf 122609976631495) (lf 122609976631495)) (lf 2056379) (lf 102261024309276))) (node (node (node (lf 614411) (lf 11543511084) (lf 614411) (lf 614411)) (node (lf 34638576148511) (lf 1130485979237498892) (lf 34638576148511) (lf 34638576148511)) (node (lf 130307766132901) (lf 8781559997477323096102) (lf 130307766132901) (lf 130307766132901)) (lf 3244363)) (node (node (lf 1777815) (lf 7527109351664846848054) (lf 1777815) (lf 1777815)) (node (lf 15637995657) (lf 1130522264866586662) (lf 15637995657) (lf 15637995657)) (lf 7315742821) (lf 3383707)) (node (node (lf 3288653861) (lf 136351925076026) (lf 3288653861) (lf 3288653861)) (node (lf 16040714443) (lf 7969732104954111623176) (lf 16040714443) (lf 16040714443)) (lf 2007251) (lf 117657073090646)) (node (node (lf 11216124826914795126800) (lf 131955757547606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564384981) (lf 8560226080294565445652) (lf 14564384981) (lf 14564384981)) (lf 3187075) (lf 116555346771996)))) (node (node (node (node (lf 1597573) (lf 868380) (lf 1597573) (lf 1597573)) (node (lf 134152566751396) (lf 1117024657037197408) (lf 134152566751396) (lf 134152566751396)) (node (lf 6241869909) (lf 8560289131788860375062) (lf 6241869909) (lf 6241869909)) (lf 3211535)) (node (node (lf 1695879) (lf 8855256909476329340980) (lf 1695879) (lf 1695879)) (node (lf 13624729795) (lf 1130531059751780372) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 8560262136579375169606) (lf 131407277777063) (lf 131407277777063)) (lf 3408225)) (node (node (lf 10478164998020038557708) (lf 963870382258569270) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 58829979639883) (lf 1130525564072607792) (lf 58829979639883) (lf 58829979639883)) (lf 13503521126143398363182) (lf 1080962875944468532)) (node (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 8191246156226359771144) (lf 14295916739) (lf 14295916739)) (lf 2007221) (lf 1138794))) (node (node (node (lf 4630585349) (lf 7822257251347178405932) (lf 4630585349) (lf 4630585349)) (node (lf 1107986125593821334) (lf 1117024657037197418) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967029966) (lf 6494001601647080685604) (lf 14967029966) (lf 14967029966)) (lf 3227943)) (node (node (lf 10403111059) (lf 112162266251316) (lf 10403111059) (lf 10403111059)) (node (lf 14295801989) (lf 1130496975293464602) (lf 14295801989) (lf 14295801989)) (lf 66528037642343) (lf 3441003)) (node (node (lf 12013854883) (lf 131953610063926) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 1130525565549002822) (lf 44535388872717) (lf 44535388872717)) (lf 13577312604388730732592) (lf 12214919222)) (node (node (lf 26941055082509) (lf 125358553464916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 8781316788803793485836) (lf 1761367) (lf 1761367)) (lf 8121032793) (lf 98962489376796))) (node (node (node (lf 319495) (lf 954857686116761644) (lf 319495) (lf 319495)) (node (lf 94905178115550791936065562) (lf 1130500272620437512) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15369789603) (lf 8191147093527231856678) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 10256777031044682629126) (lf 1080962874132398132) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15503777987) (lf 1130517866685792292) (lf 15503777987) (lf 15503777987)) (lf 16712081641) (lf 3449251)) (node (node (lf 1026919682631049378) (lf 1116994970223116346) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5302214727) (lf 1071978764957499486) (lf 5302214727) (lf 5302214727)) (lf 974947) (lf 963886877550231636)) (node (node (lf 3288719399) (lf 1080981565830070358) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571270) (lf 8781695091172493295628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 761917) (lf 1080966172666970140))) (node (node (node (lf 1663115) (lf 1035922479409578028) (lf 1663115) (lf 1663115)) (node (lf 11732412989545260630046) (lf 1130496974353940492) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074085041039229092) (lf 8781587019075087368230) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211601)) (node (node (lf 1777801) (lf 837769593363054646) (lf 1777801) (lf 1777801)) (node (lf 15638143173) (lf 1130534359494672422) (lf 15638143173) (lf 15638143173)) (lf 7584194637) (lf 102263909990428)) (node (node (lf 401447) (lf 116561923440716) (lf 401447) (lf 401447)) (node (lf 8781650092566125297862) (lf 6494001586253917896712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023635) (lf 14362435670)) (node (node (lf 3959857203) (lf 786522) (lf 3959857203) (lf 3959857203)) (node (lf 16711885015) (lf 7010501420816051503126) (lf 16711885015) (lf 16711885015)) (lf 3252619) (lf 14362001436))))) (node (node (node (node (node (lf 548869) (lf 125351037239324) (lf 548869) (lf 548869)) (node (lf 12148170899) (lf 136347495776346) (lf 12148170899) (lf 12148170899)) (node (lf 52233044189211) (lf 8560036930209727168534) (lf 52233044189211) (lf 52233044189211)) (lf 3449251)) (node (node (lf 81000833945388945089052676) (lf 1116987273641803820) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2105535) (lf 1130517865075179532) (lf 2105535) (lf 2105535)) (node (lf 61029942616135) (lf 8560081977201117233194) (lf 61029942616135) (lf 61029942616135)) (lf 3424597)) (node (node (lf 50031738724379) (lf 918834385582129206) (lf 50031738724379) (lf 50031738724379)) (node (lf 15638077577) (lf 1130514568553513002) (lf 15638077577) (lf 15638077577)) (lf 16175177957) (lf 1138716)) (node (node (lf 7046750217) (lf 13690945612) (lf 7046750217) (lf 7046750217)) (node (lf 101553901350691461298487312) (lf 8191102041038283653128) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1859795) (lf 136348502524000))) (node (node (node (lf 1204363) (lf 7822230229749414133804) (lf 1204363) (lf 1204363)) (node (lf 3691405335) (lf 126459138850916) (lf 3691405335) (lf 3691405335)) (node (lf 6510321693) (lf 8560036932408750424090) (lf 6510321693) (lf 6510321693)) (lf 3178773)) (node (node (lf 3288473609) (lf 837768493851426868) (lf 3288473609) (lf 3288473609)) (node (lf 55531042086981) (lf 1130496975025029142) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 8560262142076933308496) (lf 131407143297191) (lf 131407143297191)) (lf 3391845)) (node (node (lf 6375596055) (lf 1035927976699183158) (lf 6375596055) (lf 6375596055)) (node (lf 113813212455107) (lf 1130514569895690302) (lf 113813212455107) (lf 113813212455107)) (lf 131957436235982) (lf 918834388870463542)) (node (node (lf 90068884532267570048622602) (lf 117661971955796) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 6124985642184786214924) (lf 1744981) (lf 1744981)) (lf 7986798679) (lf 1026915279751708700))) (node (node (node (lf 9463472261) (lf 9150422824656682041388) (lf 9463472261) (lf 9463472261)) (node (lf 991287) (lf 137999850315814) (lf 991287) (lf 991287)) (node (lf 53332690051153) (lf 7969759141945038684196) (lf 53332690051153) (lf 53332690051153)) (lf 3391789)) (node (node (lf 1220629) (lf 9150539922645040398388) (lf 1220629) (lf 1220629)) (node (lf 125908377182341) (lf 1130514567479771162) (lf 125908377182341) (lf 125908377182341)) (lf 8121032805) (lf 3408241)) (node (node (lf 6778363941) (lf 7896161328929044070458) (lf 6778363941) (lf 6778363941)) (node (lf 8707854109071898132676) (lf 1130525565817438282) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057856689) (lf 102263910383674)) (node (node (lf 97318390292621) (lf 1117009263874359380) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470487) (lf 8191093036038052151308) (lf 52232641470487) (lf 52232641470487)) (lf 1153058410315284696) (lf 12080021532))) (node (node (node (lf 1630343) (lf 1035922479141044268) (lf 1630343) (lf 1630343)) (node (lf 4094124085) (lf 1130517864806744072) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076773038304280644) (lf 8560145025396877279270) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162439)) (node (node (lf 14429642899) (lf 8855473082258443518004) (lf 14429642899) (lf 14429642899)) (node (lf 8486466157489704943750) (lf 1130500274633703462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61030076801099) (lf 3375485)) (node (node (lf 88859811120685952352403462) (lf 8855473085556978401338) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 6493929528659879837704) (lf 7449862223) (lf 7449862223)) (lf 811091) (lf 116557561544788)) (node (node (lf 7449468971) (lf 125358687682646) (lf 7449468971) (lf 7449468971)) (node (lf 9076798001593970114710) (lf 6494001592850987663380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105581) (lf 112156629106716)))) (node (node (node (node (lf 548883) (lf 136347495694364) (lf 548883) (lf 548883)) (node (lf 12550824099) (lf 16643981402) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 8191210135125922136086) (lf 50033349713947) (lf 50033349713947)) (lf 3178761)) (node (node (lf 94567463469188) (lf 136350985551916) (lf 94567463469188) (lf 94567463469188)) (node (lf 4765294659) (lf 1130488178797658132) (lf 4765294659) (lf 4765294659)) (node (lf 65428391780423) (lf 8781623053369664536624) (lf 65428391780423) (lf 65428391780423)) (lf 3277145)) (node (node (lf 85232590957989897410068490) (lf 9150503894947532996662) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1044949476048404616) (lf 1130531061228175402) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 15906676909) (lf 94567328858156)) (node (node (lf 303113) (lf 1026932872340865100) (lf 303113) (lf 303113)) (node (lf 16174948557) (lf 7453277314084833198088) (lf 16174948557) (lf 16174948557)) (lf 991349) (lf 1080989264223535204))) (node (node (node (lf 1597587) (lf 810742498040643628) (lf 1597587) (lf 1597587)) (node (lf 34638307581975) (lf 131956697071716) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 8560181047596826542106) (lf 14832804045) (lf 14832804045)) (lf 3227927)) (node (node (lf 1543675923) (lf 7822338320538517733428) (lf 1543675923) (lf 1543675923)) (node (lf 15369543875) (lf 1130514567211335702) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 8781695132953935151192) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359079)) (node (node (lf 3422904355) (lf 8855464076158700388406) (lf 3422904355) (lf 3422904355)) (node (lf 112163810721930) (lf 1130531062570352702) (lf 112163810721930) (lf 112163810721930)) (lf 62129856913489) (lf 100064886997046)) (node (node (lf 102266125508746) (lf 1035944469373648980) (lf 102266125508746) (lf 102266125508746)) (node (lf 102762974726246480931749908) (lf 7231790286609372577804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130743) (lf 1116987273641295900))) (node (node (node (lf 11074117765) (lf 8412634126500250615852) (lf 11074117765) (lf 11074117765)) (node (lf 34638710399003) (lf 138002266234954) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401323098192) (lf 8560289139485441769508) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391797)) (node (node (lf 12147925139) (lf 8855401024664405458996) (lf 12147925139) (lf 12147925139)) (node (lf 12027664488512300269574) (lf 1130534358689366042) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 136904835916005) (lf 3359091)) (node (node (lf 125905692565667) (lf 963872580879171642) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854107422429315212) (lf 1130531063778312272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445818464107210014896) (lf 12483387450)) (node (node (lf 130303739076749) (lf 136353669906516) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748167) (lf 8781397853597086302220) (lf 119311441748167) (lf 119311441748167)) (lf 1007723) (lf 100062001020956))) (node (node (node (lf 106507) (lf 1026915279752134700) (lf 106507) (lf 106507)) (node (lf 4094074909) (lf 1130534357481406472) (lf 4094074909) (lf 4094074909)) (node (lf 107598678076773038304034852) (lf 7969885243834116915238) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3293511)) (node (node (lf 1237141) (lf 9150666023434607001652) (lf 1237141) (lf 1237141)) (node (lf 15638077639) (lf 1130514568285077542) (lf 15638077639) (lf 15638077639)) (lf 109412288176133265261609002) (lf 3473789)) (node (node (lf 1035927981061849222) (lf 12483117114) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 8781343808202534502408) (lf 16040730831) (lf 16040730831)) (lf 2023669) (lf 14228185172)) (node (node (lf 1450033) (lf 1117010363385987158) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 8781415872393642328084) (lf 66526963769431) (lf 66526963769431)) (lf 17249018097) (lf 116554675683356)))) (node (node (node (node (lf 1138821) (lf 1117019159478976540) (lf 1138821) (lf 1138821)) (node (lf 3557072917) (lf 15435874400) (lf 3557072917) (lf 3557072917)) (node (lf 104576584816600607743361050) (lf 8560226081394077073430) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244301)) (node (node (lf 647185) (lf 819754094268170292) (lf 647185) (lf 647185)) (node (lf 13624713411) (lf 1130507970007253012) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 8781560015069509140550) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277151)) (node (node (lf 102264984453258) (lf 8855392018564662329398) (lf 102264984453258) (lf 102264984453258)) (node (lf 1663051) (lf 1130512369932877872) (lf 1663051) (lf 1663051)) (lf 62129856897103) (lf 1116987274916986924)) (node (node (lf 860209) (lf 1117004865827848268) (lf 860209) (lf 860209)) (node (lf 6107603027) (lf 8781442887394336833544) (lf 6107603027) (lf 6107603027)) (lf 2040053) (lf 15436144742))) (node (node (node (lf 872488965) (lf 7527091331768779194412) (lf 872488965) (lf 872488965)) (node (lf 855784546461073558) (lf 9150666050922397696102) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 105784551419033653416149022) (lf 8191327230915257237530) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163)) (node (node (lf 10403094675) (lf 918833287144243252) (lf 10403094675) (lf 10403094675)) (node (lf 15369609413) (lf 1130534358420930582) (lf 15369609413) (lf 15369609413)) (lf 1908841) (lf 3309929)) (node (node (lf 12013838499) (lf 126456051843126) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 1130534361507938372) (lf 44535388921869) (lf 44535388921869)) (lf 13577312605488510992464) (lf 100064887128118)) (node (node (lf 26941055131685) (lf 14227865684) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406036) (lf 7969660049559096819724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1117028512710705334) (lf 954862082686615580))) (node (node (node (lf 13221798021) (lf 9150503889449974857772) (lf 13221798021) (lf 13221798021)) (node (lf 34638576050203) (lf 1130493675550572552) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 7453277330577507614758) (lf 7181492323) (lf 7181492323)) (lf 3522875)) (node (node (lf 14295670933) (lf 12080332852) (lf 14295670933) (lf 14295670933)) (node (lf 98531217821735768159698950) (lf 1130507971080994852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712016103) (lf 3375481)) (node (node (lf 125905692565637) (lf 102261695660090) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 1130531064315183192) (lf 5436465223) (lf 5436465223)) (lf 9445818463007429755056) (lf 1080976070084001868)) (node (node (lf 1062944631225090188) (lf 14362034262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118211661586583) (lf 7969786150348663422988) (lf 118211661586583) (lf 118211661586583)) (lf 1007725) (lf 1026922976333217820))) (node (node (node (lf 1155211) (lf 1026915280154820652) (lf 1155211) (lf 1155211)) (node (lf 11732412989545260630046) (lf 1130488178260787212) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474179749) (lf 7969930279830390702118) (lf 128108474179749) (lf 128108474179749)) (lf 3293515)) (node (node (lf 14563860617) (lf 7896044233139708969014) (lf 14563860617) (lf 14563860617)) (node (lf 14564335813) (lf 1130525563401519142) (lf 14564335813) (lf 14564335813)) (lf 7315742797) (lf 94567328481308)) (node (node (lf 319525) (lf 954875277631717452) (lf 319525) (lf 319525)) (node (lf 14966972615) (lf 8191093033839028895752) (lf 14966972615) (lf 14966972615)) (lf 2007219) (lf 1117010364392734806)) (node (node (lf 16174686381) (lf 136353804124246) (lf 16174686381) (lf 16174686381)) (node (lf 14564384981) (lf 8191048005539336503318) (lf 14564384981) (lf 14564384981)) (lf 3195139) (lf 1080980466318344220)))) (node (node (node (node (lf 1138823) (lf 1117024657037197340) (lf 1138823) (lf 1138823)) (node (lf 134152566751380) (lf 16107044960) (lf 134152566751380) (lf 134152566751380)) (node (lf 6241869901) (lf 8781695096670051434518) (lf 6241869901) (lf 6241869901)) (lf 3244303)) (node (node (lf 13825556614) (lf 9150404814656219037748) (lf 13825556614) (lf 13825556614)) (node (lf 14161600707) (lf 1130534358286712852) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 8560289158177139441734) (lf 128108608413863) (lf 128108608413863)) (lf 3440993)) (node (node (lf 2080595991) (lf 8486466144289054965814) (lf 2080595991) (lf 2080595991)) (node (lf 58829979607107) (lf 1130531061630828592) (lf 58829979607107) (lf 58829979607107)) (lf 13503516619794991923246) (lf 12080701492)) (node (node (lf 58827831877675) (lf 8412679184486756958292) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 8191327221019652587528) (lf 14295916691) (lf 14295916691)) (lf 2023543) (lf 16644104312))) (node (node (node (lf 1409392645) (lf 8412553061706957799468) (lf 1409392645) (lf 1409392645)) (node (lf 1107989974220062870) (lf 16107044970) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827030) (lf 7010510435711887654948) (lf 1827030) (lf 1827030)) (lf 3260711)) (node (node (lf 12013723795) (lf 7896161325630509187124) (lf 12013723795) (lf 12013723795)) (node (lf 15369543813) (lf 1130500273828397082) (lf 15369543813) (lf 15369543813)) (lf 7584161895) (lf 3457387)) (node (node (lf 15235080355) (lf 136351656640566) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939107644646129676) (lf 1130531063107223622) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507192074449) (lf 12214951990)) (node (node (lf 90673421238059478307651620) (lf 8855473099850629562452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232775721031) (lf 8559964867118130970636) (lf 52232775721031) (lf 52232775721031)) (lf 13872496543863466164312) (lf 1035926877187244060))) (node (node (node (lf 581639) (lf 8855392013067104190508) (lf 581639) (lf 581639)) (node (lf 1126004372998078634) (lf 1130507969201946632) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007363) (lf 8560081975002093977638) (lf 15504007363) (lf 15504007363)) (lf 3326271)) (node (node (lf 10256777044238822162438) (lf 12080382004) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14430101703) (lf 1130525563267301412) (lf 14430101703) (lf 14430101703)) (lf 1117024664621465828) (lf 3473785)) (node (node (lf 1026915284114751620) (lf 12483035194) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1130534363252768862) (lf 6375989323) (lf 6375989323)) (lf 974931) (lf 963886877818667092)) (node (node (lf 4228259887) (lf 1117010363385905238) (lf 4228259887) (lf 4228259887)) (node (lf 8191327264458147414166) (lf 8559964871516177481748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020074998952721350716) (lf 1116994970222805020))) (node (node (node (lf 1155085) (lf 8855473077860397006892) (lf 1155085) (lf 1155085)) (node (lf 12819325111) (lf 1130500272888872972) (lf 12819325111) (lf 12819325111)) (node (lf 9003056068993060733092) (lf 8191327237512327004198) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244369)) (node (node (lf 118757323341960) (lf 9150422830154240180278) (lf 118757323341960) (lf 118757323341960)) (node (lf 14564237449) (lf 1130500274902138922) (lf 14564237449) (lf 14564237449)) (lf 7584194605) (lf 116557561364508)) (node (node (lf 3288653833) (lf 963882476483821644) (lf 3288653833) (lf 3288653833)) (node (lf 1712209) (lf 7010510420318724866056) (lf 1712209) (lf 1712209)) (lf 2023603) (lf 9329000538)) (node (node (lf 3959873587) (lf 15301640282) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 8560027923010472411158) (lf 16711885013) (lf 16711885013)) (lf 3260675) (lf 125351037190172))))) (node (node (node (node (node (lf 155659) (lf 126450683084828) (lf 155659) (lf 155659)) (node (lf 12550856883) (lf 868442) (lf 12550856883) (lf 12550856883)) (node (lf 51133398212635) (lf 8560054944608236683286) (lf 51133398212635) (lf 51133398212635)) (lf 3482023)) (node (node (lf 81000834017446539126980612) (lf 11543593004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2105521) (lf 1130525561656688652) (lf 2105521) (lf 2105521)) (node (lf 61029942616103) (lf 8560145030894435418160) (lf 61029942616103) (lf 61029942616103)) (lf 3473749)) (node (node (lf 50031738740763) (lf 918834385984782390) (lf 50031738740763) (lf 50031738740763)) (node (lf 15638143113) (lf 1130517867088445482) (lf 15638143113) (lf 15638143113)) (lf 16175177933) (lf 819749699509993516)) (node (node (lf 401445) (lf 112157300359244) (lf 401445) (lf 401445)) (node (lf 12396716473473078771728) (lf 8560036922513145774088) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1859763) (lf 136348770959456))) (node (node (node (lf 1335435) (lf 7896017206044386557996) (lf 1335435) (lf 1335435)) (node (lf 4228309031) (lf 1080989262411546724) (lf 4228309031) (lf 4228309031)) (node (lf 6241820749) (lf 7453250302382673575962) (lf 6241820749) (lf 6241820749)) (lf 3227925)) (node (node (lf 5435957257) (lf 8855274923874838855732) (lf 5435957257) (lf 5435957257)) (node (lf 11953940561512599404548) (lf 1130500273559961622) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135805189808295) (lf 8781623070961850581072) (lf 135805189808295) (lf 135805189808295)) (lf 3424613)) (node (node (lf 6375858207) (lf 100062672404534) (lf 6375858207) (lf 6375858207)) (node (lf 927853687049044106) (lf 1130517868430622782) (lf 927853687049044106) (lf 927853687049044106)) (lf 16040902862) (lf 954863185621057590)) (node (node (lf 90068884532267569981440010) (lf 1117009263874228308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734814781461) (lf 6272559594774731063308) (lf 46734814781461) (lf 46734814781461)) (lf 7986798647) (lf 1035922479140667420))) (node (node (node (lf 11074084997) (lf 102266124582956) (lf 11074084997) (lf 11074084997)) (node (lf 991285) (lf 138000118751274) (lf 991285) (lf 991285)) (node (lf 53332690018385) (lf 8560054952304818077732) (lf 53332690018385) (lf 53332690018385)) (lf 3457325)) (node (node (lf 46731190509587) (lf 116560312827956) (lf 46731190509587) (lf 46731190509587)) (node (lf 8412670172895966150788) (lf 1130517866014703642) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8121098345) (lf 3441009)) (node (node (lf 6778429477) (lf 954865382027067450) (lf 6778429477) (lf 6778429477)) (node (lf 8117504253868195217548) (lf 1130531063375659082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 141303419314353) (lf 1080966174479351866)) (node (node (lf 95119232770189) (lf 14227947604) (lf 95119232770189) (lf 95119232770189)) (node (lf 65427317907527) (lf 8560027917512914272268) (lf 65427317907527) (lf 65427317907527)) (lf 1121531563521933528) (lf 837769590141796380))) (node (node (node (lf 1122313) (lf 94565114265644) (lf 1122313) (lf 1122313)) (node (lf 4094124077) (lf 1130522262853320712) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076773038304280612) (lf 7969876236634862157862) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211591)) (node (node (lf 14429905047) (lf 9150620987438333214772) (lf 14429905047) (lf 14429905047)) (node (lf 14564253893) (lf 1130507971215212582) (lf 14564253893) (lf 14564253893)) (lf 61030076801067) (lf 3391869)) (node (node (lf 127005875298467) (lf 9150620990736868098106) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 7969669054559328321544) (lf 14027448523) (lf 14027448523)) (lf 811059) (lf 1080980468130512980)) (node (node (lf 4228243495) (lf 8855473100950141190230) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 8560036929110215540756) (lf 1777753) (lf 1777753)) (lf 2105565) (lf 1117004865827602460)))) (node (node (node (node (lf 548899) (lf 786460) (lf 548899) (lf 548899)) (node (lf 12550824083) (lf 1117018059967332448) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 8560145016600784257046) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211529)) (node (node (lf 112159649513604) (lf 6863008549512073887796) (lf 112159649513604) (lf 112159649513604)) (node (lf 5033730115) (lf 1130494775867523092) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 8781695110963702595632) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 10403070090) (lf 112162400469046) (lf 10403070090) (lf 10403070090)) (node (lf 1044953874094915720) (lf 1130534359763107882) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 15906480301) (lf 1035922481624170540)) (node (node (lf 860197) (lf 8855464088253328293964) (lf 860197) (lf 860197)) (node (lf 131955422773452) (lf 7969786148149640167432) (lf 131955422773452) (lf 131955422773452)) (lf 958565) (lf 15301959780))) (node (node (node (lf 1597603) (lf 9150395803058917769260) (lf 1597603) (lf 1597603)) (node (lf 105015642841255) (lf 136354743648356) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832795852) (lf 7674755346455666966554) (lf 14832795852) (lf 14832795852)) (lf 3277079)) (node (node (lf 1812111379) (lf 7896125296833490157620) (lf 1812111379) (lf 1812111379)) (node (lf 117111747289283) (lf 1130517865746268182) (lf 117111747289283) (lf 117111747289283)) (lf 9076843046387410583718) (lf 3408231)) (node (node (lf 6644129827) (lf 125356540198966) (lf 6644129827) (lf 6644129827)) (node (lf 113263322349706) (lf 1130534361105285182) (lf 113263322349706) (lf 113263322349706)) (lf 62129856913457) (lf 100064887046198)) (node (node (lf 837764100167843978) (lf 116555346870356) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974726248130400518164) (lf 7305577262904345001996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577781975) (lf 11543085084))) (node (node (node (lf 13221601413) (lf 8486421102795223040044) (lf 13221601413) (lf 13221601413)) (node (lf 33539064422427) (lf 1130480481410842632) (lf 33539064422427) (lf 33539064422427)) (node (lf 1859683) (lf 6494019617145101828134) (lf 1859683) (lf 1859683)) (lf 3424565)) (node (node (lf 14295408787) (lf 9150548929844295155764) (lf 14295408787) (lf 14295408787)) (node (lf 12027736546106338197510) (lf 1130494776941264932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15638257893) (lf 3391859)) (node (node (lf 125906229436579) (lf 963872581281824826) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854109071898083468) (lf 1130534362313244752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8892402629997261095088) (lf 954875280517398604)) (node (node (lf 792728653582860428) (lf 1026938369496268886) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441748119) (lf 7453250294686092181516) (lf 119311441748119) (lf 119311441748119)) (lf 1007707) (lf 12214255644))) (node (node (node (lf 221195) (lf 94565114314796) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 1103463281961631756) (lf 4094009373) (lf 4094009373)) (node (lf 128108474425541) (lf 8191246172719034187814) (lf 128108474425541) (lf 128108474425541)) (lf 3342663)) (node (node (lf 10134659209) (lf 131953475846196) (lf 10134659209) (lf 10134659209)) (node (lf 14027382921) (lf 1130517866820010022) (lf 14027382921) (lf 14027382921)) (lf 1941613) (lf 3506557)) (node (node (lf 126456052375686) (lf 9150666026733141884986) (lf 126456052375686) (lf 126456052375686)) (node (lf 13893198023) (lf 6125057697579801018376) (lf 13893198023) (lf 13893198023)) (lf 2056437) (lf 14228217940)) (node (node (lf 7583703085) (lf 14362165334) (lf 7583703085) (lf 7583703085)) (node (lf 66526963769429) (lf 8560181044298291658772) (lf 66526963769429) (lf 66526963769429)) (lf 2105593) (lf 1026937269984591900)))) (node (node (node (node (lf 1204357) (lf 15435874332) (lf 1204357) (lf 1204357)) (node (lf 93091568025196665124454420) (lf 136347495776352) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810525) (lf 8191327228716233981974) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 81605370723245044590002182) (lf 8412535051706494795828) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 14161584323) (lf 1130512368053829652) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 8560226107782356140102) (lf 128108608643239) (lf 128108608643239)) (lf 3318163)) (node (node (lf 15944730714125) (lf 116560447045686) (lf 15944730714125) (lf 15944730714125)) (node (lf 50032947060803) (lf 1130514568956166192) (lf 50032947060803) (lf 50032947060803)) (lf 62129856897071) (lf 819754097556504628)) (node (node (lf 7046832137) (lf 13691076684) (lf 7046832137) (lf 7046832137)) (node (lf 6107619411) (lf 8560145008904202862600) (lf 6107619411) (lf 6107619411)) (lf 2007269) (lf 15435874315))) (node (node (node (lf 1409359877) (lf 8855256905078282829868) (lf 1409359877) (lf 1409359877)) (node (lf 1107989974220161190) (lf 131956831289446) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12913153249393756454942) (lf 8560262112390119358490) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293467)) (node (node (lf 12013707411) (lf 8855355988668131672116) (lf 12013707411) (lf 12013707411)) (node (lf 13758931077) (lf 1130493676758532122) (lf 13758931077) (lf 13758931077)) (lf 62129454243941) (lf 3359083)) (node (node (lf 15235063971) (lf 12214681654) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 1130514570432561222) (lf 42336231399437) (lf 42336231399437)) (lf 13577312605488510992432) (lf 1080963975456096310)) (node (node (lf 26941055131661) (lf 1026937270387376212) (lf 26941055131661) (lf 26941055131661)) (node (lf 9002984002601856041108) (lf 8191020978444014092300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2039929) (lf 963869282075574300))) (node (node (node (lf 73735) (lf 112161729380396) (lf 73735) (lf 73735)) (node (lf 32439015923739) (lf 1130494775062216712) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 7674638259462424887334) (lf 15504023779) (lf 15504023779)) (lf 3211583)) (node (node (lf 954862087049461892) (lf 1026919677798645812) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 13893165251) (lf 1130512369127571492) (lf 13893165251) (lf 13893165251)) (lf 16175145189) (lf 3408249)) (node (node (lf 125906229436549) (lf 1080966172667232314) (lf 125906229436549) (lf 125906229436549)) (node (lf 6376005711) (lf 1130534362850115672) (lf 6376005711) (lf 6376005711)) (lf 974965) (lf 1117004867103031372)) (node (node (lf 1062946280693858444) (lf 1026938369496318038) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653068487) (lf 8560081960708442816524) (lf 135804653068487) (lf 135804653068487)) (lf 893021) (lf 1035930175722176540))) (node (node (node (lf 1269899) (lf 9150611975841031946284) (lf 1269899) (lf 1269899)) (node (lf 1432179320012783646) (lf 1130493675819008012) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 130307497435301) (lf 8191291208715307974694) (lf 130307497435301) (lf 130307497435301)) (lf 3490125)) (node (node (lf 1220745) (lf 837769592289312822) (lf 1220745) (lf 1220745)) (node (lf 15638077637) (lf 1044926381270302758) (lf 15638077637) (lf 15638077637)) (lf 7315742765) (lf 100064618266652)) (node (node (lf 2617548809) (lf 954875278302806092) (lf 2617548809) (lf 2617548809)) (node (lf 16040714439) (lf 8560027915313891016712) (lf 16040714439) (lf 16040714439)) (lf 2056439) (lf 1117010364661170262)) (node (node (lf 16107577516) (lf 125351037239386) (lf 16107577516) (lf 16107577516)) (node (lf 16711885015) (lf 8559982887014198624278) (lf 16711885015) (lf 16711885015)) (lf 3219847) (lf 1117009263874179100)))) (node (node (node (node (lf 1204359) (lf 16107044892) (lf 1204359) (lf 1204359)) (node (lf 1098977826827436180) (lf 16643981408) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241869853) (lf 6494001596149522546714) (lf 6241869853) (lf 6241869853)) (lf 3260687)) (node (node (lf 1140957193) (lf 100067638165556) (lf 1140957193) (lf 1140957193)) (node (lf 15235342531) (lf 1130488178931875862) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 8560226109981379395658) (lf 131407143526567) (lf 131407143526567)) (lf 3490145)) (node (node (lf 4228112411) (lf 8855401025763917086774) (lf 4228112411) (lf 4228112411)) (node (lf 99739700883462732043010058) (lf 1130534360165761072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507192058063) (lf 12080734260)) (node (node (lf 58827831894059) (lf 963886875604074580) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134467) (lf 5534689831825006821388) (lf 14430134467) (lf 14430134467)) (lf 8121147495) (lf 16644137080))) (node (node (node (lf 2483134469) (lf 8486340038001930223660) (lf 2483134469) (lf 2483134469)) (node (lf 9076653868811560468630) (lf 16643981418) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827022) (lf 7969741127546529169444) (lf 1827022) (lf 1827022)) (lf 3195179)) (node (node (lf 14161207443) (lf 954862083492184116) (lf 14161207443) (lf 14161207443)) (node (lf 125908377247941) (lf 1130507970409906202) (lf 125908377247941) (lf 125908377247941)) (lf 8121032807) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 918836584605384762) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 1130534361642156102) (lf 114912724082829) (lf 114912724082829)) (lf 132507192074417) (lf 918836587893719098)) (node (node (lf 90673421238057828838834188) (lf 9150621005030519259220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232775720983) (lf 6272586616372495335436) (lf 52232775720983) (lf 52232775720983)) (lf 136905775456473) (lf 98963160465436))) (node (node (node (lf 1122439) (lf 9150539918246993887276) (lf 1122439) (lf 1122439)) (node (lf 1126004372998078618) (lf 1130511267736879112) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 8781442903887011250214) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 10256777044239291965446) (lf 8855464075059188760628) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15503843527) (lf 1044925281758674980) (lf 15503843527) (lf 15503843527)) (lf 61030211084363) (lf 3506553)) (node (node (lf 1026919682161262724) (lf 9150611983537613340730) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449731147) (lf 1130534363923857512) (lf 7449731147) (lf 7449731147)) (lf 1007715) (lf 116557561413716)) (node (node (lf 7449485359) (lf 14362083414) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571222) (lf 8559982885914686996500) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105595) (lf 12482723868))) (node (node (node (lf 24740152582149) (lf 9150620983040286703660) (lf 24740152582149) (lf 24740152582149)) (node (lf 12819316918) (lf 1130507969470382092) (lf 12819316918) (lf 12819316918)) (node (lf 9003074083391570215076) (lf 8560289140584953397286) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342673)) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (node (lf 15637979273) (lf 1130507971483648042) (lf 15637979273) (lf 15637979273)) (lf 7315693645) (lf 9328918556)) (node (node (lf 7046832167) (lf 9150548943038434689100) (lf 7046832167) (lf 7046832167)) (node (lf 62128917192781) (lf 7453232278088559411208) (lf 62128917192781) (lf 62128917192781)) (lf 2056419) (lf 131950724382810)) (node (node (lf 12282405043) (lf 126450951569498) (lf 12282405043) (lf 12282405043)) (node (lf 1777877) (lf 6494001593950499291158) (lf 1777877) (lf 1777877)) (lf 3285391) (lf 7114276892))))) (node (node (node (node (node (lf 548875) (lf 7114326044) (lf 548875) (lf 548875)) (node (lf 12282388643) (lf 1117024657037197402) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 8560081966206000955414) (lf 52232909905947) (lf 52232909905947)) (lf 3514795)) (node (node (lf 81000834017453136398098442) (lf 9150666019036560490540) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 17181425840) (lf 1130531059214909452) (lf 17181425840) (lf 17181425840)) (node (lf 57731273252903) (lf 7969930285327948841008) (lf 57731273252903) (lf 57731273252903)) (lf 3490133)) (node (node (lf 85231410240267290920763402) (lf 8486421108292781178934) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1044953874766020804) (lf 1130522265135022122) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 16175177901) (lf 837764098019508268)) (node (node (lf 3288637449) (lf 1117004865827766348) (lf 3288637449) (lf 3288637449)) (node (lf 14027448525) (lf 8781397851398063046664) (lf 14027448525) (lf 14027448525)) (lf 1728691) (lf 1106016))) (node (node (node (lf 1597579) (lf 810742497369554988) (lf 1597579) (lf 1597579)) (node (lf 4228309015) (lf 1117018059967381604) (lf 4228309015) (lf 4228309015)) (node (lf 6241820701) (lf 7969759136447480545306) (lf 6241820701) (lf 6241820701)) (lf 3162391)) (node (node (lf 5436219409) (lf 9150422829054728552500) (lf 5436219409) (lf 5436219409)) (node (lf 13758931139) (lf 1130507970141470742) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 8781695128555888640080) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457381)) (node (node (lf 1335331) (lf 12214550582) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 1130522266477199422) (lf 927853687049044106) (lf 927853687049044106)) (lf 1974385) (lf 954863185889493046)) (node (node (lf 102815948431523) (lf 14227816532) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974726248130400632900) (lf 6493920523659648335884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130791) (lf 94565113888796))) (node (node (node (lf 13221568645) (lf 7822338316140471222316) (lf 13221568645) (lf 13221568645)) (node (lf 1531963) (lf 138000521404464) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348696) (lf 7969786163542802956324) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522861)) (node (node (lf 46732801187861) (lf 963869282746941492) (lf 46732801187861) (lf 46732801187861)) (node (lf 1630279) (lf 1130525562596212762) (lf 1630279) (lf 1630279)) (lf 13282196226605860044900) (lf 3457393)) (node (node (lf 55528894341157) (lf 9150539925943575281722) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707800064226900869260) (lf 1130534361910591562) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132506789224625) (lf 1116994971498381370)) (node (node (lf 97318390243469) (lf 9150666041026793046100) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 6494001588452941152268) (lf 52232641372183) (lf 52232641372183)) (lf 1153058410180968664) (lf 918834384642424860))) (node (node (node (lf 1188959098322862084) (lf 1080958476085837868) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4094124061) (lf 1130525561388253192) (lf 4094124061) (lf 4094124061)) (node (lf 107598678058756990325784612) (lf 8191237165519779430438) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3227975)) (node (node (lf 118209782145171) (lf 126455917625396) (lf 118209782145171) (lf 118209782145171)) (node (lf 15637995717) (lf 1130511269750145062) (lf 15637995717) (lf 15637995717)) (lf 61030076604459) (lf 3416479)) (node (node (lf 100066766635142) (lf 126456320278586) (lf 100066766635142) (lf 100066766635142)) (node (lf 14027448519) (lf 8191029983444245594120) (lf 14027448519) (lf 14027448519)) (lf 679987) (lf 1117009264881107028)) (node (node (lf 7449468967) (lf 9150621006130030886998) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 6494019607249497178132) (lf 53332287348821) (lf 53332287348821)) (lf 1941725) (lf 13690830876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301640220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 15301640288) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 8560181045397803286550) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178765)) (node (node (lf 918828891447050372) (lf 7822239241346715402292) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 5033746499) (lf 1130496974890811412) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 8781695121958818873412) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835)) (node (node (lf 12483518602) (lf 7896161326730020814902) (lf 12483518602) (lf 12483518602)) (node (lf 1044953874766020744) (lf 1130507971886301232) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1957999) (lf 94567328989228)) (node (node (lf 7046733833) (lf 126457528238156) (lf 7046733833) (lf 7046733833)) (node (lf 1728595) (lf 8191147077034557440008) (lf 1728595) (lf 1728595)) (lf 958549) (lf 126453166194790))) (node (node (node (lf 7158066364012550996100) (lf 98967589650476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617327796375) (lf 1117019159479009382) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 7969903251635556663322) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 1812127763) (lf 918833286473154612) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182403) (lf 1130525562327777302) (lf 125908377182403) (lf 125908377182403)) (lf 9076870068535266164902) (lf 3424615)) (node (node (lf 11208532131) (lf 1035927976967716918) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1130512371275055172) (lf 1679437) (lf 1679437)) (lf 62129856716849) (lf 1026920779927552054)) (node (node (lf 102266058326154) (lf 1080980466318442580) (lf 102266058326154) (lf 102266058326154)) (node (lf 121510330785989) (lf 7453151215494289850380) (lf 121510330785989) (lf 121510330785989)) (lf 16577781943) (lf 819754091852234780))) (node (node (node (lf 11074183301) (lf 918828889097732140) (lf 11074183301) (lf 11074183301)) (node (lf 34638576115755) (lf 1130485978969063432) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913040483) (lf 7231916401692590342182) (lf 6913040483) (lf 6913040483)) (lf 3522869)) (node (node (lf 12147925125) (lf 117659824472116) (lf 12147925125) (lf 12147925125)) (node (lf 12027736550504384708614) (lf 1130496975964553252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 136905372803303) (lf 3424627)) (node (node (lf 99517413499013) (lf 9150548933142830039098) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 1130525566756962392) (lf 1695823) (lf 1695823)) (lf 9445818464107209818288) (lf 112159514902604)) (node (node (lf 1062946280693907620) (lf 117654858448982) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804250415303) (lf 7969759128750899150860) (lf 135804250415303) (lf 135804250415303)) (lf 1007675) (lf 954865381221548060))) (node (node (node (lf 352267) (lf 1116987273641721900) (lf 352267) (lf 352267)) (node (lf 1564735) (lf 1130484879725854732) (lf 1564735) (lf 1564735)) (node (lf 128108474425509) (lf 8560199068592405823526) (lf 128108474425509) (lf 128108474425509)) (lf 3195211)) (node (node (lf 1237129) (lf 136351522422836) (lf 1237129) (lf 1237129)) (node (lf 15638143175) (lf 972868787232243750) (lf 15638143175) (lf 15638143175)) (lf 7584194667) (lf 3539325)) (node (node (lf 1035927981061849222) (lf 131953878499386) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 6493992579054663139336) (lf 14966972619) (lf 14966972619)) (lf 2007267) (lf 117656804655190)) (node (node (lf 7583703057) (lf 9150666042126304673878) (lf 7583703057) (lf 7583703057)) (node (lf 1549304248956297302) (lf 7674755343157132083220) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 2105585) (lf 1035944469373550620)))) (node (node (node (node (lf 1335429) (lf 136347495776284) (lf 1335429) (lf 1335429)) (node (lf 99517816152213) (lf 868448) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321755) (lf 8560262110191096102934) (lf 6510321755) (lf 6510321755)) (lf 3162383)) (node (node (lf 1695883) (lf 8486322028001467220020) (lf 1695883) (lf 1695883)) (node (lf 15235326147) (lf 1130514567077117972) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777095) (lf 8781587036667273412678) (lf 131407277777095) (lf 131407277777095)) (lf 3342687)) (node (node (lf 33537051025429) (lf 963870381855916086) (lf 33537051025429) (lf 33537051025429)) (node (lf 58829979623499) (lf 1130517867491098672) (lf 58829979623499) (lf 58829979623499)) (lf 13503521126143666798638) (lf 1026919680415924276)) (node (node (lf 860169) (lf 9150666036628746534988) (lf 860169) (lf 860169)) (node (lf 14430150867) (lf 7969885227341442498568) (lf 14430150867) (lf 14430150867)) (lf 2007253) (lf 131950724382826))) (node (node (node (lf 2483101701) (lf 100067101294636) (lf 2483101701) (lf 2483101701)) (node (lf 1107989974220161174) (lf 136354877866086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12913148743045081579550) (lf 8781623041275036631066) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490077)) (node (node (lf 14161191059) (lf 9150503893848021368884) (lf 14161191059) (lf 14161191059)) (node (lf 15369674949) (lf 1130494776270176282) (lf 15369674949) (lf 15369674949)) (lf 7047274597) (lf 3391851)) (node (node (lf 11476983971) (lf 9150666024534118629430) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162629) (lf 1130517868967493702) (lf 59928820162629) (lf 59928820162629)) (lf 13577312605488510795824) (lf 1116992772206690358)) (node (node (lf 24741897609229) (lf 9150611997831264501844) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834291348) (lf 8559955859918876213260) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8121147481) (lf 98962086723612))) (node (node (node (lf 188423) (lf 8412670155297269645356) (lf 188423) (lf 188423)) (node (lf 94905178124558541550665770) (lf 1130496974085505032) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15369789635) (lf 7969786164642314584102) (lf 15369789635) (lf 15369789635)) (lf 3244351)) (node (node (lf 10256632915856606773254) (lf 1035926877187604532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14430036163) (lf 1130514568150859812) (lf 14430036163) (lf 14430036163)) (lf 16712016101) (lf 3424633)) (node (node (lf 810742502000967812) (lf 12482986042) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7449747535) (lf 1130531064717836382) (lf 7449747535) (lf 7449747535)) (lf 1007735) (lf 13691347020)) (node (node (lf 3288719403) (lf 117654858498134) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 8560181039900245147660) (lf 122609976533143) (lf 122609976533143)) (lf 892989) (lf 102261695397916))) (node (node (node (lf 1400971) (lf 125355869110316) (lf 1400971) (lf 1400971)) (node (lf 1432179319744348190) (lf 1130494775330652172) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 9003074085041039229124) (lf 8560226090190170095654) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178833)) (node (node (lf 1777813) (lf 8486340043499488362550) (lf 1777813) (lf 1777813)) (node (lf 14027366537) (lf 1130531060959739942) (lf 14027366537) (lf 14027366537)) (lf 7584194661) (lf 100064886702108)) (node (node (lf 7046750245) (lf 9150539935839179931724) (lf 7046750245) (lf 7046750245)) (node (lf 16040845519) (lf 6272640657369000624136) (lf 16040845519) (lf 16040845519)) (lf 2023651) (lf 14362402902)) (node (node (lf 1466419) (lf 136347495694426) (lf 1466419) (lf 1466419)) (node (lf 1777879) (lf 6125057705276382412822) (lf 1777879) (lf 1777879)) (lf 3227907) (lf 117654187327516)))) (node (node (node (node (lf 1335431) (lf 16643981340) (lf 1335431) (lf 1335431)) (node (lf 134152566636692) (lf 8855473108646722584676) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510321749) (lf 7969741122048971030554) (lf 6510321749) (lf 6510321749)) (lf 3293455)) (node (node (lf 3288473613) (lf 7896044232040197341236) (lf 3288473613) (lf 3288473613)) (node (lf 8338874188302428700867) (lf 1130493676490096662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 8560262138778398425162) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)) (node (node (lf 6375596059) (lf 9150548930943806783542) (lf 6375596059) (lf 6375596059)) (node (lf 99740291179273090748661770) (lf 1130511271360757822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16108085478) (lf 837769590141796359)) (node (node (lf 90067113590792198824411146) (lf 8855401042256591503444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134419) (lf 5682263784414951669772) (lf 14430134419) (lf 14430134419)) (lf 8121147479) (lf 819749693805658140))) (node (node (node (lf 2483200005) (lf 837764095804915756) (lf 2483200005) (lf 2483200005)) (node (lf 450613) (lf 136355548954736) (lf 450613) (lf 450613)) (node (lf 14967029966) (lf 8191102056431446442020) (lf 14967029966) (lf 14967029966)) (lf 3260715)) (node (node (lf 14161240211) (lf 8486457135990288580660) (lf 14161240211) (lf 14161240211)) (node (lf 117111747289221) (lf 1130511268944838682) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642341) (lf 3309935)) (node (node (lf 1351717) (lf 9150503897146556252218) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 1130517869235929162) (lf 112713566560397) (lf 112713566560397)) (lf 132507191877809) (lf 102263910252602)) (node (node (lf 90673421238059478307602444) (lf 126458065109076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48934106488855) (lf 8781343810401557757964) (lf 48934106488855) (lf 48934106488855)) (lf 9445854497302812360920) (lf 1080962874132037660))) (node (node (node (lf 1237127) (lf 116559775957036) (lf 1237127) (lf 1237127)) (node (lf 1126004372998013082) (lf 1130512367248523272) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 7969849215037097885734) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 9150611980239078457396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15503909063) (lf 1130534359360454692) (lf 15503909063) (lf 15503909063)) (lf 61030211084331) (lf 3187075)) (node (node (lf 1026919682631049348) (lf 125356808634426) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6375989319) (lf 5460866824533992112136) (lf 6375989319) (lf 6375989319)) (lf 1007699) (lf 116557293027412)) (node (node (lf 3154468903) (lf 8486529212276024311894) (lf 3154468903) (lf 3154468903)) (node (lf 9076770979996205891734) (lf 8781343814799604269076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056429) (lf 954875276826345500))) (node (node (node (lf 42334217805837) (lf 126455380754476) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564849) (lf 1130512367516958732) (lf 1564849) (lf 1564849)) (node (lf 9003074085041038983332) (lf 8781695105466144456742) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375445)) (node (node (lf 32437673631771) (lf 7822338321638029361206) (lf 32437673631771) (lf 32437673631771)) (node (lf 15638143185) (lf 1130511270018580522) (lf 15638143185) (lf 15638143185)) (lf 7315693613) (lf 131950724382748)) (node (node (lf 319497) (lf 117661435084876) (lf 319497) (lf 319497)) (node (lf 12396644407632502292496) (lf 7674593206973476683784) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056403) (lf 1106010)) (node (node (lf 12550840499) (lf 15435874394) (lf 12550840499) (lf 12550840499)) (node (lf 16711885013) (lf 7969741119849947774998) (lf 16711885013) (lf 16711885013)) (lf 3318163) (lf 136347495645212))))))
set_option maxRecDepth 524288 in
private def p23452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x346658585b9160d344e02c805b15d1343e14782cc90ff01cc43f4a91851e0f1c1694a87805206ba1ebc3d7088118a61ae83610bfb2c5466b8b1282bf01d40af45f599ae2ce204fc5fd1a0a33ec17985d10bea2bec53c81dd00d6027c13e822104622a8c2ff8629150e21dc6874a8780ae330a314c35706c62c1465d8b088bff02a40578cf7157117d62fa82f30bfa341403085d104fa0884118862914e217fc0d98a75025e05a4543819114992a1e2ef857d0aea15b40228d1d02b6129c17484768bff015c0f1806f152217fc5418191149a064c1818a868bff029c1ab85fe83e307c404a4a91823621dc53946298c521c2e0308d23032606145588a9f025e011468e81688c530184314809f036a078c03785d11522026c385870702061bca548c0af0236015c1a78cc28c53018443b81911a26294455a812f02d2011469445f585e617f403085d114f609f411082310bea2a9402b81e300de32ec58b80a106ae21dc55d8d15015e330a2fcc5f90c56035a2facaa503c601bc58c83630bea21dc55d45f58246015c05786290c5617d42fc81150c362a4404a809d01ea2962314c12300ae035a2fac6290c5617d42fc86330c36042404a840901422c5458b807906ca026a661ccc30129345e31586d10c35330e30e8cd101ad19260c8819314d117f6684812f009601cc683806105e6174413e809b044208c41a788771a2e06c468d81690902349c694864915f62a940f18057015e330c24d8d1d1626296406b862b0c5a17e42fe861b0cd202540528b17059a0d941478b14998715f42ba8cc28c9315f42ba864919870b742534649825e126c68e8d230322015c1a7857f0aea297c52b864906ca0da46618a6107c6299c27383c7139d19260ee8d1914c617fe04a852f03e3187c0f885ff0c9134a655d81910326294468e8ac89a4f15f42ba8d151a420dcc2538d1d1a46046c692c19114a1348e0c88a4e9a43347c56381231539347e08d811f155d34762c0856d01ea133410d815c9a3701b40378ab89a33029c0518a629a2f04bc02585810ada21a410d81569a2b2aec08d8aa49a1f2ae408d8aa290d301cc4344d099a1e010c6844d13830a2aea43cc8790c1534461e380de9a1f177c0398d07039e022a684cd0915a206445294d09830a062c52c4d078ba2343a179c5df0ba20bcc68380731a12343413f81cf1a1f04dc0d74d0d9a122b7c0b98af89a13341c17981c7163a34240bc8af89a13341c17981c7163a06446848a6a9a17046c06b4d099a0e012c02e80730b0215f42ba856d025e026c0b480f505ba086c25384cd02b9341e179827f1a0b177c2e881d103aa340e03b8131035d0bce67d8b0d04fe2c7417981b5151201cc0d98adf0be3012c045433d865e335c19f833d167a2ccc5a6828b0be22d6c680c36f0879198e36f86628be30d4c02d811f012a185c30d85f10bf219dc333837f08620b2a67ec22104f921de2e8810f80ea043a369c5810aea017c03082390da50bce17988770ba216042ba856d04fa33f410c821b009e056c0978af9047205fc0768a6a99fb0564417814515bd33ee2e88cf380ee06aa43fc33d06511ade37386b682bf174443f415982b2005c0af487f8172044a43cc6df0c2d21a6024808a90c70d7c1ad884d967a335c5a346d38ba209f2363c0610c1304bc0b342f385e617742ba856d0b82135c179460380c204bc0b442f385e6180c44546058c0a1b1a301ccf3110a12cc1f2830509aa1334535888910fe13bc2ce84530b761b4c36b86090c061aac362849102f614d2179ccf30bbe17742be856d08ee21a4426886305e61522426cb5d0ada177c2be84770aea12e442682e5094d218e388888110ce0acc1558cfb10a12136386887910c60acc1558cfb109921a62be856d0bbe21a423b4cf399e633f267fc019005a055a67eccfd09ae222a67ec5df0bba15f42ba856d08ee16fc434c2b30556220c434871310a633ee1958317168d33ce5aa8cf315f216e45ae84d502f207d458e4cf98bc215fc2b682b7076133de2e88cf580ea044a679cb550b722d7403085df0afa15b42668169025e11f456f82fd031629aa678c5b101ca081c11b4cef8b2e0ac421583b099db04e409d858899d70fec2e146078c0e1b72674c0e50471192e373864a99cf16640fe821a99c7176c2248ce30dc9337e2d58cde99cb111c2c783910d361a0c1d44ce38dce1a62670c59703fe034c10d43f58b520fd466fc5ed19bb164c2e146cf8d9e15a2341c6d90d05133e2c984cf0b4e1702346c6f10d19193636c864c99b71b5c36c869a99b3098403b813103510c9614c832499af01e41b68299065933562cc821884c317441304cd38cd2334635e862c999f07fc10c4ccd812e02640174ccb8b1a11ac664c5db0d4a1b643744135826604d42c44cc78a9233161bb809a8b8f17b42e345c58b4e171210bc02b052a0a5c06a82170b11330e65d8cbc9983164c2e34cbf8ba225aa1f0c0cb029200ba192c07906da0c921edc3e10af20f6a65eca610812299a65dc369087915c61ce839f0b0e15c410c8cb982aa0534017440d8836173418b84f3081a176c3468cb78de21b8a65ac6d50d471b9c3514cb3837632c62ed86450d921baa657c5cd08360c5c2094cad882e103a4ecc0bf0219267e4cf89af07d227624cfc3eb07da267a1cdc399073600ba2ddc58b0b75) (q (ReplayFast.packedGroup 6 0xd5404a86170c32186c36f86e10da219dc319863d0cce18e4083800d0a42149429384811c222cd42518aeb045604a40b1400d967e0d5404b809906ea2cd40068e03033d37c62048deb1be201e41b880210659218e2048d9f0bbe174402f886306d6148429f8e151be62c0c58a809b00e62a040e881b50e0d385603b809a90c7017c6cf8df103c237bc4314e1395d237f60bd8b1290c7102408f806d00aa2cfc0528355012a185c30d86df0da219dc33388630a42149429384811c222cd425184971bf938461aa80a500aa0e1421882d090c701b42048b3f014a047c02a8355012a186c36886670c321b8431e86330c2e1b7c305805f012e0dd459a800d033e380c08380018002019a006c055024e003409482cd10c62baa701c5e10bbe06c4701808b012201341a14e038bc2177c2e88349150201fc4a04d9f9b3e380c594827f03222c62707c0791be9383658a81951689367e6cf8e0b80f20dc46fac32d0042026a6cfcd9f08122c8c13f81911629367e20485d104a637d400f801b004202640d78d9e9c1309f4703c23102fe2bca702c27f1631380e2e882531612380603b8dff9a0e06bc579813102ea2b6a6fecb4503062baa6fdc5d1164609f41188df982fe2baa6fbc5d100ee06bc0168371065937d61298df09be701e404d4df1881237ac6f7c0791bdb0dc404d4deb8ba22c0c6f4c0771bcb341c6f24de786d615f42ba80771a0e1484292853b095937960d78aeb0262378e0ba8ad69bc32d6c1e38ab29b7b15fc2ba82c707c62ca45538b2d164a29f41e3887f1b7a273a6dcc57f0aea0b1c1f18db89bbf2a1443f8b489bbb2a2443f8b4c9b272ca45928a7d0812364a6edcb0914f22c14204887f1605376657d853f1609375e6c48b229bab2aa45808b21015e094c0854dd3879236826e8c0551b9f000c0334dcd8ba2372e12989568c43188404a4dc984a6371e2e88d9c9b8b2abc2048aaa9b872d6c204884c8bef1b442fb4dbb9af636ea6d9c0551b6537065908b2919ae10245914dbf9a9210245844dbd89ce2c8a6ddcafd03c62cb26dccaa3161236de1e389d29b6b17444ab825315462c241e384369b67025430e86bd0cb209d26d8c32f065136be197837e9b5b0f143654dab859a36a6240816d044209ca6d3c01702d136962bf842f0aea0b1c1f185d112ae254420483c71555368e69288891595368627383209af707846bd4d9f865a2c0a6cec4e712d5366e13686ca87930784129800b001a042c18d81a4878702bc20484e309ba042c0848435086e094421183c907861b2a6ccccd71685365e1e38d3e9a5334a459e8359168d365630b80949b2721fc5914d919afa076c57e4d8f9636125c5894d8d99ae2c826c5cd8b03ce07a45724d8b95f2079459645f58bea2d0a6c4c4e71409361e12982748d9b139c57e45698dce1b342b44d858252094c0d8819e9b070ee421d4d81961a06b456f4d7f80aa019a6bec1e103ae2c3a251c4a30a4935ee0f48b0c9af3089c5914d77844e2bf2431c48102d10d8e1b188629aeb1a543204d738a7a147a568c5d115a2340c57d4d719ae22b2a0d6c131035935c61298b0c9adf197433641c380e617440e181aa9adb34c404a4d6b95f6094c5874d6980ee341a0d6c5d100ee07040d64d67815e035a6b2c253033d358e20b83950862103a6b0c431141d356e037819e9a4b21dc0884a8b8a3a15f42ba85dd0bbe129c1b385488223044455d8d5b151603d46924d5f83222aea088c27f022216042ba82371ab603ac54546158cba18526adc1111ab609146b08d5e8be301cc0e385f09ac316042ba80f901e2294411b819104fe2aea6afc0c30bc215b42ba85dd0afe0ecc2e18d5d9386031c40b4d5b818616042b6821b11d135662ed86d50dce1b926abc5750afe0f8c07883d890f3025443c80669aab14fc29046078c0e1a1a088c11112691a3e373868e822304441218a3c82231e64502856d0b0215d42ee85d1047e170c47483f9043627b421d8a17019610c40888ac68daf1b6436b4d53957a057c55346818dce1a026a8cb2306ba2cb2690c5dd050d342603a85d1006a2a4c0598110997b0dac29d852091132ae42738ac283e307ac0f8809f05e617742ef81790326064457b8a550606153c576852f111107c62c085750ba209f40f8823902f206440778a548e1732f452841f18ba209f43698cfb0462354428f852502d2149c1a7836b06ee00a40978cf71a3634842e8827d046207ac3858d0900ae06145678a7515b2075c05081f09aa307ac2ba857f094612646a983e30e16354443083c703262cea6a9c5dd0bbe32ec1bb85530a4135460c98b569a9f0dac04d4d1183ae076457045ff80ae2c2458085ff02463442566c18715993536292852109a2154a6a5c51f0a4a149c1a781f09a932c0c66b8b009a8f04a424681629a8b035c5514d4394c2335c52f4d4186ba0d845758cd715d134fe02b80951a2e037a328c6f10ca134f6242848d167534ee114892e9a7317442c08575047209f269bcaeb091a2cd2308c6e10c2132de55b8ac3091a335c56046cb8ad2176c65b86ca9a6b2cdc1eb8b489a671b8431e43d786e60f5a4b1c10512c534c630b86df0c1d34be026808e9a5b01cc021808a9a5717444b3487f86ca21fa694c35d06c22cd2300c66d012a18043104d278c360252691c095059a186c68ec6d10ccd) (ReplayFast.packedGroup 6 0x151c13c8657165a078c03c8363023e01b402a80950c2e186c30f86df0da21a5430786770cce1afc126809f161e37042018b250522364a201c52f067a145a126c00d06c601b408f80870a8e09e432b8b2d03c6015404a861b0da2199c30b86df0cee34bc126848919ae17444b58ddd067b01e402a82550a22256a12ac07900aa291a126cd2f00da047c0f18403080e0954126833d091309fc592433d99ae377402a80950c2e1b7c33b861b0da2199c03c833d09161224294895b870a0e04218832f05960a2419545298ada15d42e485dd0a2214a4365858b0b1e28f467589c4867b015404a861b0da2199c30f86950d7e172419e827f1491195e08f806d04a607840308cd700f2259c052809b06ca2cdc67e895b0cae199a67ec0a500f2018404d8365090205a4097818b15b1256e1b180550ba20b44218895a948f367c1688289086236bc195496786c607846d94291836a0d946d88d8684f3151c13c8291014602740528d9304fe376a148c087001a09e459681e30aea151c66b857d096201e41b1811f00da015404a861b0da218e467e8e13052209bc6fa429186c601b408f8b2d03c6015404a861f0d2a1afc30d86d10cce185c36f86770806101c2e485d11c02123470889670a3605ec2778255049a291c1484e0183222b8a67ec00d06c6021c13c8b2d0aea151c66b857d0962174467e89671bba12347004cfd80da047c0f18055012a100c2038255049a380467e8ddc9c0309fc5724cfd8c3e1a5435f861b0da218e433381e300aa17242e88129091a0cf40b18cfd149137d60f180550ba22bb45928129091a09f411081629bbb09fc5904279801a15d42a38cd70afa12c4043811f00da174412981e104f2259c6978ddd014a38026eec3631b6534be1b28e0e84f309e404e80a51bb909e657c81e106c6015404a861d0d7a196413c426f86ca37d2043c00d010e09bc6b48de915f92cc6572817b161d09be6f2800d010e2cb42a3826f1662362c0ee81e704fe2b8a598c0790ba206bc016832b065e0cb41b28131035606c42ba8cd70afa12c41b1811f00da015404a86170dbe183c6c38b31038634ba700caed091a2cda596c2f3165937960bf8ae09bb729ec43f8b169a5f17742ef85d10a9e34bc081896b12ce14444b74dad95f22b7e0bd8b1c810f151c006826f010e35a46df8403080e28c66b4836300da047c02a8d7b012a187435e8659146209d66b48d7b04e928c66b4836300da047c02a8d7b012a187c34a86bf0c3a1af432c861b0da2199c5868a450b920944125833d0902018428cc16d04ef088413b433d8a362b7c28c426f80f21744051809d014a376c0d7801f01360d9458b81c31505021e006826f1b1615d42a38cd70afa12c403c8363023e01b402a85dd0bbe174404a86170dbe183c19e8a31035606bc0d8802d02620cb41958365065e021c081896b12ce14444b7854f03862cc46c3c0330109021e19781b100aa025430b86df0c1e15d42be84b10bba177c0438b310386153c697c81d1032144440a4b3194ee05d453a4a31801a0d8c036811f04de362c02a80950c3e1a5435f861b0da2199c2ba854719ae15f42588403080e17242e88dbf148a2b842468a3112ce1464128824b15bf13bc148c0551b3e0b441488dac867b01e403685d1161a06ac0d781b1005a04c41958adf065e0cf401b8085151109e611282788a8f00342048d871bca00342048b471b0e2c0c0f18b3106c6047c03680551a5e0254051809d162a2a0413f8b2304a6151c0fa81c703162b5a2a3c367166a17442a38a8b168a120c4b34d2f801a10246c38b031a5e2c8c0bf8de915d534be30e86bd0cb234ba6c3c4091b0d2cc6204800d1662361c6f2cb031bf201846f28b231bd309fc04f4de58ba2094c3a5809a9b0f17446f44b3188122cfc052800d168e0d8c08f806d00aa17441bc82c716622c0c0f180950c36187436886bd0c5619646c38dc104fa08840bf8aeb0462359c6e24d87881234be5a381e3023e361a598c097081217446f2400d9c162cc41b5800d0a4214fc29d8b19032a2d5a598c00d169217445988d2f1612380408e8d1f1c122ca2702cb1902f62bca700c525090200345a18e051652385c7008d0f86a201546874e058a4a12041a880a500da01540f080950c32186c37086d10c6618f433383c91b3e380659c84a3092e2bcc0c18b569b3f01541664d2f801a17447004b31801a2d0c5a485d1012e0dd459c8d2f165209f46ff8b091662381c68f4b31801a2d0c1478351014a367c03680551c2e0b34240851f0a4e38141a880950c2e186436f86e10cee18f45984e1796860d44052806d00aa199c368861b012a38160eb8e049a5f00341ba8b39051e025c1a880a51b3e01b402a811d1bfe2c240f080950c2e186430d86df0dc21b4433b863d0cce0b34240851f0a4e2cc61c0832f062e0cc419981a316622a140d88d2e9bff17446ff4a7b8146027453d4e0d95f605ec57046578da2195c13a4e03812a185c36f8dfb8cee0e026f9caed1be305ec58b4da5962a05ec575400d881237c46d28e0f1b4a1494290800d08122c8c6fd827f0bba177c2a984991a7136966cf800d08120dd41b88b351bf63692006c409001a37c61b58e0f06d6148429f853b1c19218e2e88077035e007c70a400d9c1637c40f088630812047c6cf806d00aa371459f80af014a))) (q (ReplayFast.packedGroup 6 0x121c57983c71541041e5ab83c7156100ce08e800d00da002c147810b04a637aa006c00d020e00cc05180a519fa09fc6cd4d8f96420f5c55380af023629e604a8d1701b1125e2ee85df0a4214942a984b3092e29e46c74dc78882256c16f85249a570a241478ad7167d33f665d8b2495bf08c413e4033801a00cc21e448999761222126c361058e11041dc8055049a0a241478ad71a6e0b4256bc07906591b4e369809a849b0d8456b4033820e00341b9837700662c841268b13013e29e60bd8ae8849b041c00683731bba00ce083800d06ee0da40198b25049a2c5c04f894182f62bb2126c107001a0da42448033820e00341bb8b2d06de0da42ee85df006609342a78941013e2c8c58784e70a5e28ea4a0c00d06ee09340838b2d0066078c1b7834f00da01542e88da509ce250404a810512d5250630d86d10cce079e02a81e6849b041c006836f12820934083800d06ee2cb46e38032849b00341b78107049a250613f8b22849b0d3c0368107001a0ddc596803303c6015408280950c361b4433381e7851e2b7a019c00d06ee041c01981e71ad2027c57e41e7801a0ddc0198107165a0dbc1b9834f0afa15d42588e0d02020414695848d12ce2b8a080c24d00f707740f38ae28067041c0198d6914f100ce083800d06ee2cb41b7837306d215f42ba84b10066250403d8ddf020e09fc53e407b8bc2177c03d8333069204024a0cd371a5504062e889408067041c006834f00da04140818cfd006604046efc1c314f309fc57e4101820e00341bb8b2d06de0d3c53c810114ed33f6083800d06ee2cb41b7834f16062bac080c1e7020100ce019828f0666020c30986d10cce33f26edc22b09ce23e26d9c36906e62cda083c00d020e10f26d7c0610135041e006836f020d366e65d8b169b2732ec541ca8303862c1269acb0d03862a224adc57d0aea376a083c107014a0274051800d06d2360c59f8b171506070c6e48b04820f00346808106891717742ef837b06ae2134205cddf0a41101611588fc820f003408382d3869e10f20d2c57d0aea14842928a751b65041e16981e1023a00340368055012a186c368862b020e06946e48b3507ae0dcc6c98aaa834b041c0d2412d825611041dc8055025a02bc06c41a5801a04ac21e41a39a6a2ab2096cb3d07ae2aca043c11d00da021a095c37306ee2cf2083c2d303c2041c129806100da047402a80950c3a1af432c861b0da2199c30b86df0c1637444ad41079b5e0b4c0f0806d023a015404a86190dc219bc31e86331bf2143c2ba82c70afa12c412981e1023a01b42e485d1081610141e484e7063e06944b081a30a020024094812d0256122c0838a431b35377e29284990aa536be0068daf148e2d1a6edc5210a4a36ce29e84ac9b5f0b4c0f0806d023a015404a861b0da2199c30c86e10c7a18cc00683c919f9360e1b48377169933f602a8adf9b060b2a169c00d1a02003456f82d306ae0d7465d8b3e85a72b7c0f4811d001a01b402a80950c36187436886bd0cce18ac32c82d31ad22c0c28c8b0107ae0dcc6c98aa28a330a3c28c8ad780aa2b5a28ccd6900c207a41b48b051a1e120428c42d395be07a408e800d19d60404169800d023a07a40368055012a186c368862b19fa36a602a8ae907ae0dcc5508d93888202bc1dc80d899fb01dc2e881af003e29d46fe42d383d20474126cda500da09341698ae295af11041dc82ca85a701dc2e881af02622b32126c28f00aa025430d86d10cce123468782d3077211041b48df0820301dc0368055012a00342e881ad038606ac0d781b1003e049c0808a75049a2cd253ac3730135093630c86e10be6185c36f860f00da015456a8a7f006e0932080c06d00aa025430c86e10be6185c36f860f14ea00dc0ba8aeb14ee0a3c0804a758c321b842f986170dbe183c036805515ae29d41478033020304040404ceb83d201b408e8055012a186c368866716062b8467e8b0107ae0dcc6758aa299fb0154147848d05a6343c1dc8b0506d2110256fc00d148e2c3403b8d0715f2292456f4ceb888202bc11583b91a7d292658680771a0e2be40ba8d80948f0ddc21e45178a2e2cd458083511bce2cda28bc2c706b20d4c5818de7167d0c560ed81e515c509e61bb844107720474036857d0aea07ac29085250a7a12b403183d7013601dc5818ae11bb22a8c0f28351010f02bc1158d3e801b00340438279062a195c59482918522145a32bca4700da04741298656948f02740528dde92cf17742ef85d106f614bc2a7896e8caf335c5ad8b3906c2078c02a80950c2e1b7c305861b0da2199c32b861d0d7a196413a495b9b52367a32bcb5b16720d8402a8af3091a151e6e782cc862b021c13c8b0900f237fa13cc00d010e2d6c5a182790146027458c8a8504fe2ca40e183148a530bac2544407891a258213cc00d010e2d0c13c8b29080e145e6f48af2880f021c148c27f052109e6006808716b609e46b483159b922c2213cc00d010e2d6c1ae806d023a01540f480950c321b8431e8af304f22c2427382530252069213cc08715e600345ad835d00da047402a81e9012a09e4148c17b163109e603b86190dc217cc30b86df0c1e021c03680550ba2070c0d581af150a06c40938033049b361c0408315020304040074087801a151c04382790cae093404e80a51bd2364a126c087001a) (q (ReplayFast.packedGroup 6 0xf241268dcb16120dcc580424d9ad201b42e485d112ae281421a8253049611146a48a4507862c1c0788aa281ff04b40018d69001a1744126811d03462bf4596836f1646139c4a980ff0ff909360018d69025a36ec006806d00aa025412686190dc219bc29f8b29165a0dbc591828f166514fe0018d69025a36ec0368055012a187435e86590c361b4433386190dc218cc1268061001a1464129810b001636aa28ccd6916120dbc30e86bd0cb2186c36886671ad2292428c8b02849b04b4001806100da093429f848102d204bc0c58ad28a7f015404a861b0da2199c30b86df0c16151a126c06d00aa025400685d11b96187435e86930006003421b84350782110c518412d800635a400685d106ee0dd40d1812d1642372c58041a3823a047c594412d80da01541268095000604b40f081a30a3e14f429f41a383c2126429f412d800635a40d18d69093204b2126c0031ad20dc401984810a3e14f412683630a7f065c5954363801a3732126c371006612040d1c51f0a7a04b60cb8b0a8067186c36886670c321b843198d0f1b3e00cc591400384fe0034001812d164a068c1a78d551aa209346c641a3800604b40d182d399fa2ca20d1c003025a2c94006811f03463554596824d1642018c66b82799646026c03b86cd0ef509365968d8915c9068e001812d164a2b94036805506ca0d9c1b58b231642362c596828f091a348a096c003001a04b4169834f03460d8c5ad836106ba366452141a3869e256c2908cd70a7e2d241ad8b3e825b0474001800d00da015456c8ceb04f2362c04a861b0da2199c315812d049a36a456c800319d604740368055001a09e46c580950c361b44333862b025a093422083b9085e021c65d81a2825b11041dc8055153e04b2675c00d0afa15d41b4837306ee360c6d98db515d92b660068ad90efe2d52578c00d16a92b66001800d0ba233ac6c58af10c2a0d9c576895704a62c140d6817515b12bc608e806d00aa025430e86bd0d2600342be8575058e12c46c78af315da2be421b89ff0776120c57882ff15ed363e0068d87001a17446e58a4899d70474001806d00aa0dc41b58375167e2bb459b828f03ca025430d86d10cce0b340f3c481090e147c29e8b4a8007000c0f3834f06a60d5c1a88dc71099079e0f38ae500060034036805519d611046e383b91b162cb46c78d898afa15d41638db499d70034036837306ee0dbc5908b2d164612341478d0f16662cbe3328ad58dc219ba0f3c003001a079c1a7835306ae0d4413c884c83cf000c0f3843c84f317444ad806319ae29d413c835584a61cfa0f3c11d000601b402a837306ee0dbc6c580950c361b44333835515d2079c575435580da047402a80950c321b84337863d0c660ddc1b9836f001a0d5459a8b2f15aa0c721aac06d023a015404a86190dc218cc30b86df0c1600341aa825300030004085435580da047402a80950c361b443338a4919d612340d68d0f1bc5000e001817f15c90b261aa83510be9000e00182c9001a3616521806316ab1e0404d4a438ba2255c3bf82531c2a2c02001c2c9001a01b402a8097069e290c5948b21023e335c1ba8b231b162cb404a86170c321b7c370860f0cde2ccc0018b551b122bf25aac5d1038606ac53e81b106660212599cda1063a2bf419981c314f9290e1a782c9001a01b402a811d16aa362c04a86190c3a1b8435e86330d26185466b817f14850f2630c86e10c7a18cc08e806d109a29241e48b32948704741a7806d0b9217445218af315d62be44ab8a05086a092c22283c31bb92cce30c86e10cde0d3c04b800d00da213418e832f06620ccc5998a89009a023230ac00d0ba22ba44ab82530c292d5608e834f012e01b42e8837106ea2cd457481e5012a185c30c86df0dc2183c319863d0cde2cbc18e800307922c040e181ab14fe06c40424b2f83ca025c036832f06620ccc5978a7f038601345808d85011d2b5608e806d079218565808175035a2b52164c00d0afa15d4163861512b612c41648ae51b0e2cb2164c2c70c2a256c6c5835300da015408e80950c361b443338a9f1c1e186c36886670c321b843378575058e15f42588353001a01b41648d9f16aa34dc246831d1b420ccc53bcae1038629da5aac61b0da2199c1a9800d0aea0b1c2be84b10592367c30c86e10cde01b45ad8b4715f20eec18e848716aa0cc45ae82f916650b2616489fe953f0b1c16582d105120a3c56b8d37168d1856163800d0afa15d430a8b2915ca047c54f8b2d1b6b12c46c3c48d13fd2a7e1a9800d00da01541b88b23051e2a7c6878481090e147c29e8b2a953f199433386e10da219bc30d831d012a0ccc0ef8a9b94fa070c57e461586a601b402a811d0c2a362c04a86170c361b7c368860b0cce361c54f80eb00ce000c01a8d9f153612345464a9f80da047402a80950c3a1af43498097001a36d46ff81ad078e2a7c0ba8aa09b0f186c36886670c2e1b7c305835300aa373c1654615823a0d4c03680550c2a361c04a81e515e60f1c1dd8ddd954203c45784d878c2a0dc41a982c706f6019430c861b0dc21b4431986670066367c240851f0a7a041c336c0f1061d18561b8811d012e0d4c03680550ba2366c04a81e103ca37ac570828f038606ac1658a77036219b419986151b0d366e02a86190c361b8436886330cce00cc1654107820e) (ReplayFast.packedGroup 6 0x342ee85df01fa0bac2a540fd940a15f42ba8a090a220bac25489fe8003000c587811d00f600342058d69000101ee0048003162e0dac00685d1021500060008afa8013000c1bd8009069e0d4c1ab8351109a122c24b403384a608ac47a4009832200cc001819d0012027c6868e1300f601b407e805515c60c8404a811f1a2a0f5c58c43218c321b84337848919ae2c54006806d1b420a340c18b1105ce2c6a004c37b000617742ef819d0a9e00341908101033a0e146b48dbb00da0154006803306f6000c2ee85df0a9e0c841e1811d012a1864370863d0c6603f400443c3965a2c8457e852f19ae17fa004cb0d1ae200221c2c321001a06741bd80030bba177c2a786388643000c00683c3000601dc6838ae3033212220cec03306f6000c0c88b1306ea128c24b410b90c60e12019c37b000600342be85750bba177c16383210a9e00cc04f8d0d096204046c38ae280670dec00185dd0bbe0c842a7800d129635a41e18033023a042a019c321129635a46dd800d00060dec2ee85df0a9e0f0c019806d00aa025430b86190dbe1b8433b866f033a2cb457e852f07921df41c08db116450676190894b1ad236ec0368055012a1864370863d0c660034001837b0bba177c2a783c3033a094c004494b80060c84006837b0bba177c2a7840b0c730404524440b858e15d42be84b115c6361c58e432180660dec00185dd0bbe353207fc5dd0bbe102a000c06d00aa000c6be80950c321b8431986170dbe182c0cc800d1ad60002019c37b000600342ee85df01fe35a4019809f0a9e0f0c190811d03462cb457e836f0a5e17fe59184e714010c86006800301fe35a4019809f06f617742ef854f078636ec0368055012a186437086330c7a0c840048253021704045964009801a01b42e8810b12aa00240f6819e878717441c2cd6b12ad0c861bd85dd0bbe153c57d819d961a04062978a08806703fc2e883770066068c56f8d1e80670dc41bb80ff1ad20b1c001800d00aa15d42e8857f006609f4110823107c6040419081d703b2273c0ce894a8643000c0368055012a186c36886670c560f0c0c881d996320f1c5524101858e2c245818aa3051e17fc1e3862f1ade0b2a019c37106ee03fc04c809706f6000c03680550bba177c0808d7d012a185c01986df090219dc28f8da70a4e154c1c28381065e07645a18333011a2a120ecc44506c62c9c591833105f22c7a080c37106ee03fc6b4837b0006003403680550bba177c57e8b0915f62c0c0ed828f012a18640198d9b0dc212041dd866f0a3e2c1c18e855306620be457f40ff858e0dec001800d0afa15d42ee85df03b2153c25880ff023a047c5968a090a5e2b8c58c8a31091a0dbc4fe84e71b4903fe00181d900f601b402a85d1012a040430d86d10c7203fc13e8d0d0442351c70040ff8006076403d80ff020101ee6c5807b1a19040600180970ba20dec0ec8e0d035e00b4163806d00aa025430b86df0cee28c41908379020229260bd8af886430cac19783810a5e36b20ecc00306ee076408f8e0483b3000c0ec8199064234440ef8ae2864307641b88003148637e40368055012a186c36886670c321b84337800d051e343c1908481148b352c0cd824c948705fc57141d98ba2025c001806d1c1a06bc0988a43148a07645664a45800628c2521c0970ba238340d581b106e2015404a861b0da2199c5188d4b090205ec6878aea94632b8c244c17515a103fe00183631661000e006800300c203fc1a78b5485230d3c1a9843d059103fe07f8291023a09fc24481a2852309fc14880ff000635a4030800d0cae2d5213ccb25165a34bc13c46578a3237342a3cb2506ce2c82271c4e3169a0d9c59e4519960a0d9c58044e386d60dd459b429181fe000c00685d109c609f411885190a8e0bcc32b8a31087a0a422a3c5211aaa14f40cb8b4a8a33138c00185d104fa08c411080ff1ad2003403680550a320bcc32b8a3105220da41b78b05167e078c2a34a31858e15d42bf842f0d9b0f8c6db465789c6000c2e8827d046203fc6b4800d00da01545568aa31a5e078c5558547812a0f2456a86188a330b1c03685750afe0ddc1b587fd07c62c14556824d015e0f1c4e7819d1a7d138e07f80031ad2003403680550a32151c6dd80950c321b843378a310cae01b402a80031ad203fc28c85471b76138a2a3c1eb00aa14842928d551bb212045928d2b03c2348a28cc0ff000635a403680550d9a1ff46dd80950a322c941b48b288a331864370866f01fe1ff40018d69001a01b428c854706d20dbc6c183c9167d1ff61bb836b16911b3607f80031ad2003403680550d9a36ec04a86190dc219bc3fe8a3195fa2c945968d2f07922c8a3fec06d00aa138e04a800d0ba2372c30e86bd0d261864370866f01fe000c6b4800d00da17242e88a49160a291421b8d2f12ae281421a83c507822c0c128824b09c61374147831d08421b2a366c5d106d62c946e58b048caf1864370866f000635a421e8547801a01b45ad8b090cae0f245a1453f86661d3a07fc00301fe018457840ff84fe03fa1e4c28f1b410f0e165800b051e037c555424d8ba2255a096c1f3011d03fe07f812d023a068c1b98b20825b03fc0018d69025a00341268afd16422cb466b8dd6849b000c6b4812d1b7601b402a80950c3a1af434986190dc218cc07f800d0ba2)))) (q (q (ReplayFast.packedGroup 6 0x469280550ba22b045658cd711122b0c0d681c3035601c455a8a730362025401b83331a62021201ac0a5069e025c02a800301fa2a5c037803510f1041e03d8877020d095611b8166849f139c55142498456035a0f4cb0d091a2b820f3c22b1265041e052834f0002349402a85c914822b2c0f481071ad2346c55c888909ca137c1b7800d158e025430b861b0c3a1b7c36886bd0cee199c32c8693067a09d421a84370492093c22183c507821b2a083c00115960b1c692857d0aea12c455b848d03ce22241b7810713fd079e00081a5835a05d455a410780022b2c55b848d058e15d42be84b103d202941bd834f00aa00341bc8ac70f2a025430b861b0dbe1b4433b866704a901ee00085d10642102c03d8abd00ea044c00e809b0002354c55e8d0900aa0d3c1b8837706ea2c8c5948b21051e0d8a03dc3210002174408381a5020e01ec1908001025a36bc083895b00c6026a096c5e10bbe01d4039807914e60d2429f8ac2820f01ec19080010aea15fc1bb8375025a041c56287fd02be1b34556412d80020ddc0068375069e026404b8321081601542e8819d158201bc0f0815f0226025455480a90c361b4431580d7092e08ac574410780020ddc1ba837100f615d42bf810715862d0c0af86cd1555041e0838d6900020ddc006834f0132025c190840b00aa1744096815f022600a4054816f0902343c001866903c21af45848aa30c5a0f0a0b7c5810aea08dc0b7412d820e35a40008377001a0d3c04b832108162ae40f0800900060cbc198833309022afc539851f009a04b2083c00106ee00341b8834f012e0c8420585d1020e2bac07e8ac3168607940378278820f00041bb800d069e025c2e881e702be044c01481af020e0784164c1e515c1041e14780710642102c02a8003012a120430d851f0da214f433381070595079e0008377001a0d3c190840b156e07940018481090e147c29e8ac880f70c8420580010ba201ec55e80750226007404d80011aa62af46848d2500aa0d3c1b8837706ea2c8c5948385164101ee190840b000217440f3807b034b2b1407fc0750226007404d407b8642102c0f3800100f603fc2518ac100ea36ba07fc3210816079c0008d250bc2177c4ad8cd701fe01d40398ac306920c5c3ab40ff8642102c0f3895b19ae018c03d852101fe0784037800100aa069400682c9012a185c36f86771bf2149c190840b0002349418b838080f70c8420581e70a42149c292848101fe0784037800100aa0d4c21e800d012a01ec30b861b0dbe1b4433b86671c220e045638b43065e01d4194440b8002029443b8ac483cf00041bb800d06ea0dc41a78099012e03fc0f0806f064201542e880950c361b4431581e7092e122456287fd02be044c2058aac892f000402a85d11582057c0898aa9005202a406b848b8442059a244c00100aa174403d8ac31686057c0898aab081702a41e1c3c701b1079e07f806f03c200041bb800d069e015404a86190dc217cc1ba8371012e0c841e1829115da079c59f43c380de000469280550ba22b045748b35022604a418d80a90166003c01a8a94852300041bb800d06e20d3c04b85d100f62b0c5a18aeb04f3057c0898aab015208ac6cb40ff8642000413c80ff1ad22c1455c829100ea36bc0008ab902be2a8c2e88075022602cc54780351a4a01541b8837706ea03f4584819d070b0c6c1b1c3c700ce0b2c331860a86430dac6aa40938002174455e8afd00ea024a07fc0ff12b6018c70a8de481ff09e4000809706e20ddc1ba80ff033a03f400681e503cd09e604e80a51505079e038834f0002015404a861b0da2199c03d8ac50ffa079c0af8a911559067600085d11582024c58040ff8002174455b809315c103f600085d115862c0c049ca87022501ee0008d25062e0022006c121024a2abc0af8ac6801301c402a8003012a120430b851f0dbe149c6fd400380aa01c43008d0e8003000405180a50006002453d8b1700e603f41b586d2801309fc001c06d001a00040498009000603fc59680a5033a018413c85470146027403d8d2f16460f2433886d10cce33f46de828f1652015416580f107762c9a0cec009001a0004051809d014a000c03d80ff14fa2cb4572887f1646139c085800d0002028c04e80a500f6060c1758b2a82172b94596857d0aea12c4590848d13f903fe1b18009801a0004051809d014a000c03d80ff14f62c7457d80731a0e2b8c2058b13021627fc24280088217000405180ff00060294006809d00f629ec0398afb1a0e102c0858b1281ff003400080a3013a029403d8d93153603fc0308d6916aa0d9c32b8db91612355c07889d307762c1a07fc001013a29dc0018d35001a03fc6c48d8481ff003400080a3013a0294001807b0afa15d41b384b11b0e185203dc5d1162e2c946e58a8280130bac58d400380060dac6aa8d2080070004052809d01462c5c592836315050006001800100f60024179809f033a05ec6a040098002000c0328009197a382c65d8649162a0d6c58c400980060024000834f162e03fc4a0419d8c522c72000c1910001042e2be85750a5101ee0018d208003000c000807b01fb027c521407b8012000c58b8cbd032e2c6a000c00900062c5c006806d00aa2c3c08e807b163a07a404a86190dc218cc31e866f00022c4c2fe80fd1ad2374c57d40fd963a) (q (ReplayFast.packedGroup 6 0x21c06f862d0d7a17ec31f800f033e00c403e81b101162a22049c067006616042ba8037047a15f4258809316462b945908b2d154e12342738d3a812715d4019857d0962019c6d18581006e08f42e8825301262bac5558b471a6e08ac47b409380ce00cc6d185810aea00dc11e8093087a0da412980a30ba2041c07e88f4820f15d42be84b1020e044e1138aa0820f17441158aa9156601ec20340fd8aea15f425885e10bbe174447c88f709ce0c5c57c8b3d11e2121c1a182fd16b9028e00085d114aa293c6ed8a6a80cf00cc6d185810aea00dc11e8afd15c22a8c1158067058e028c054c3730879028e6df892680cf15f42ba8b01096207a449940338b0215d401b823d000217842ef83210066044455e8ac314a22adc54e8ac500ba08ac0338375013601cc051812c80cf2adc54e822b0aea15fc0048ac107c602a45634033806e019c0198063058e0dd429280fd05be110207ec3210b0215d411e85e10bbe026c039834901fa2c8c6e08b250a7e29f207ec5d104a61c8439f87430e7a371418b822b15d500ce2c08575047a15fc00483e3006603f45918ae516422ca455383c7081208a448b40fd8afe15d400483e306421744129824d1b8a03f45758b35168608ac1e388f281fb15fc2ba83e30bc2177c2e88dc508122bcc59c822b11f223cc18b83bf11e22d3c17d8342806716042ba823d0002174452a8a4f14b61c2c0194067864216042ba823d000217842ef8a5715fa2c0c5708aa300ba08ac0338375013601cc399872b01470d2418b872280cf2a8c2ba857f00122c041f18b09078e102448b4037806e019c6d180ef0145024e12985d11b3a024c5ad40a3800215f42ba85d114aa296c5308a6b04a6139c4a9870b07ae12c42038a5e80cf00dc02f800100ce256c04d83d701de294400085d10e160d5452d40678002019c0778a5080cf0ddc00080a300ce03bc53340a3800203bc5304067806e03bc033409388123732033c409000217446e58a5a806f00040778a56806b00d40f081df15c900d61648afc80130ddc4ad400190ee00046af827f0002002443b8abc801300dc0008009006a35a404980d700ce3404006406799ae01e4189800100aa15d42ee85df0ba215fc033884d0bfa2b046a480a302be044c037802b065a0cac1a7836506de0cbc04a8b370a9e17d41f186170a5e040436f89f10cee10c41c1406780ce21dc07e40ff8a5e0e0207ec00100aa2aec54e8d1b1596028c1b080950c2e186c30f86df0da21a5433b86670d7e03f456b828905960ee41e38441158d019e000805502be2aec68d8acb01460d8404a86170c36187c36f86d10d2a182c33b86670d7e03f456b8293157e00e403340fd80022b2c1b08abb014617742ef836506de2b142a78ac70806040206bc0611bdd02a61e389208013002401a8d6910ee067203dc24f156500d601b88770069002600485d101fe002401b8001157601ec2928499032a2b2203dc037006b000455d817b156d002601b800100aa174404b8099069e0dac1bb837508160034004815f022600a405481af012600d45898b35155201c404a861b0da218ac0bd80d709162ba201ac0370ba2025c0048113005206bc04980b302be00041bb800d06d6026403d816f0902126401a40939afa364457d4035806a2d2c0ca8b1680f700dc1b58df31b4a0a3c1a78037062a00041bb800d06d6102c02a85d1012e00240898029035e057c05480b301fa01bc04a861b0da2199c692803505220b2c2408a4503b100260008377001a0dac2058375069e025c02a8abb15862b1456081db00e20024001832f06620ccc2408abf14e6013404781b11a9500de0008d2500aa174403d8037157a354c596807502263424015809300de078c2738b23065a0d3c1b2836f08162ca409188788127024c01bc07b006e041c6b481a5033a01e46d74107806e00042e88249020e01e466b832d158200ac089410780f600dc0d28106849300dc21e857500f615f416384b11b1600dc0008055001a09241898079065a00ac1448cf7159632dc1b082cd0f2a199c368861b012a0274205887f14e5092603d8037034a15d42be82c7096200045658ab7033a123403b8793013506962e880fe833b00046d14037806e067404c807b1ad206940af85d1012e044c01485810aea09520d2c0011a4a2b145658d2f111106760008037034a003404b807b1a4a17446c5819d09c609d40af8113005202a40d7851909ce092466b8d2f166d0926124840b06ce2cd213acac506ce2b020d2c097000234942e883691b060dbc5628b3f0226139c01481af160906762ba807b0afa0b1c2588037000215fc0ce8d2f169a2b145768b49091a057c55683e3078e27a20cec07b10ee041e0008d2515962adc0d28888806f0d3c04c809700f6000402a85d1014a041c0ce800d04ea35a46bd803702be044c01480a902de09e41898cd71a922aa4037809502ce186c11085f884f30dec16e837884eb0004083819d001a01ec6c58274833b026404b80011a4a04ac53a836f033a139c59a4275814a0d3c04b80550ba200dc0af8113005202a40d782490626335c6a48ae9155201bc1158cc284930d3c0008d2500aa03f403780950c361b44315827509ce2bac1248aaa84eb0154559824915f103f61a7809700aa03f45708aa300e208ac04a8d171a8900de052834f012e) (ReplayFast.packedGroup 6 0x1840068d69023a00f401f85810aea01ec2ef800f03a6010c077823702ce049c0b68073011a36bc197834f05ba021a01fc00114c23724535403d801235a4000856d0b0215d42e88a5700f62b3c0778aa301ea015c0578d771ace086411b8a8f0c4e00fc10986df111a224c31181030191003e0fa80610b0215d4077823702ce05b401284d1151636ba006c0091ad200042b685810aea17742e88067001a2d145308b0304a603bc55580f91682170c6bc82370b7223ea006c009001a0c8403085810aea003c01e8059010a010c077807d046e0cbc0b38127010f15d42bf80f907be094c0f0811d001235a468d843b1a5a06c46b2863d0c821b8434a86550c6a19cc13980871baa0a3c18e4087844e3712042c3210bc2177c1a480671ad201842ef807b03a607d403e8017002605a4545809a80fb15f42b680670bbe01ec23c800d064201842f085810aea15fc077823701f203d40b383b3060e00b4162407b80c216042ba860901de08da02cc25300b2019c0008a69031a17c45294067893235ca02cc0010642298c2f085df0ba229341a483330e7a24f438583771b5d00f600480011ad2295c0068b0100c215b42c085750bba15fc0778aa301f235dc58385c307be08dc1df816d123e126468c403781c2030201ac12f02b500c616f83de801f0d641a88b36801b0dd425140099a4200042f085df0ba200c403b81c3035e007c004800d1586294455b8acb14e6026c00782c700ce0bc416e827506922b241998485131d003e006800915962adc55e85810afa15d42588ac1091a003c11e81e71539003e2ba80090afa12c40068acb156e2b0c55e85d1006201dc0d7801f038617842c085df006e022c11a8349044a028a006c0090ba200c403b81af003e00042ee85df001a296c596809b001e0b1c53a806705e237042a38549165614ac504400f806206640068a9b035a2b4c01e8ae500b200246a88b2d164601b46c585d100ee06bc0938b21051e123401a8aa7015e046c00785f30dc218643328095152202841694035800203bc52d400d80da00242e8803100ee06bc00f81ab0362070c0d681990b0215d42ee85df023a00341638a7500ce00d4077809b047a0b74178854900f62d145758b47167e14ac2428a3480f717742ef85490bc20d2403e8085010e01ec1158a0915da14ac57b4087812624d42888938810b2be41158b4d1a6a370c1998902806b000401a8a6080cf0d9c04d4035800229ac1ae8a5500b200d2006c11d00da00246c585d1006201dc0d7801f038617842c0857d0aea177c69484b100ce08f4006842f01160d240428a4b15d62aac5a38d37167e2a041158923125e23dc48380a10496021c1ca840c810b177c2f081c3069201dc2e881ab036206bc2ba857d0962344c0938199010a028c08985df0bc20d241158aad14e22aa4199848d131d028e0e181990126037c53b80a315d9024e049892281bf123459b8a7f01470ccc4864093925e0c5c483408580da2acc5a68d351b022cf40578084801b16042ba806d023a019c11e80090afa12c40068aeb15562d1c69b81e6801b17440188077035e007c0d681c3035606c4004806d023a00342ba857d0962026c1bc83030afe019c1f18581047a17842b685c90bba024c03d82f7070e0c041d8824d0b7e09441258a0513fe274c4fc8983141620044d3859d08a6108c279858b07221b2a049c5750afa12c40498af915d22bcc57b84090906248a049c57f0aea0f8c0498923122e34f46f08b3c812710245ad8d3d126500366948d130002298401a808b0019019e0048d291a2617440188077035e007c0d581b1038606b401b808b01de019a045c369013500de00485d1006201dc0d78037001b15d42be84b1000229545358a5f0e16361a004c5d1006201dc0d781c3000217842c085750bbe15fc190834910c60ddc1ba8009158e2b0455e8ac314a22adc5628a73006e0ccc11e8a9d07c608ac1e38900801300c4431837506ee177c2f081c306420d242e88077035e066400085750afe002452d8b23164a2a6c5948b21006e0ccc2048aa707c60f1c4bd400980da0034190803100ee17440d581b1035e070c0d681991a26002428b8067006e022c5758aab166a2cfc5408b4303ca08ac05783c7014234fa045c0090aea160411e8d1300da177c2f081c306420d242e88077035e049c0d581b1035a06642be807d015e022c20481f30a3e12b449380f505fa08ac5468ae714ee2bb408a83390fc1022e5a48b3915b62a14042c28f007a0ccc0508085001e17dc309407d8bbe17841a48dc5155a29c4199898280cf000401a8a60806f00a400f85810aea15fc11a80e901e60f6201ac00114aa298c5298a4d03ca00f419980a1006735b404240318afa15d42e88031001a368c08e811b03462c8c5728afd165a2a9c1eb84e709622c84085848d020a2582006c035157a04840068033153900d608e811b03462a9c019c3d7001100c601a8d1b0b0215d401b823d0066368c033809300622c8c5728b2d154e139c11480af025201640008a5b058e24946e0837308820ee406f862d0d7a18ec0b1848505e22caa018c5810aea08f42e8825300622bac2028aaa806316042ba823d006a0b1c0188225022501ee2048dc504562bca018c2530ba21c7c39088f511f20c64204807b09ce0c6c0578af916b604ac09484410772))) (q (ReplayFast.packedGroup 6 0x1cea019c0730bce01dc0e881eb0362099c20a858b0b9e01e403a8c3118520c6418b84e104e6181401980eb17bd00ce03b8075185207840398bbf007603bc5b58055013a16e4019853504e21cd232fc02301d201d4330865f01e230da330c07900ea03c4617465f80ee01d427383f7184d197632286550cb3040c3c0456b8ad6118a12bc2570ca9194e2f3807300ee07cc0e842578b8a095c322464f8c9e1e5c27d870e8c9f13bc27a871084af105432782670b16173c07581c3027e194c12b8273065a197c32c84510cb9197e121872e8cb3130c202425783ee054432c82570cbb090c399465984861c1212bc58b0b9e095a329c2430ca5195e012815a8ca71ccc32884f10e0a054439741f783ee07ec0fc81d90e29193e12182450e29171601185c507ee03a22e2c653004603a407585c50c8a01d407786550206090c3278b69004a01d40bf8167183d195612186f68ca7090c395465189ea1cca327c72707da1cb2303c6070751192630282728b27164c12f46478bfe0e9a2aec58b0b761b5435182790aba1012322c721004603a41fa82430e8d190e09b81688c83180c09781670b5e055c13f81fd03b203ac11b404d809a023a12bc4f5033609d432882568c7f1a3c34c84468c7b053c06781c28c7718ec5c8817f18b518ee0c9817903222e1231cc4f70c3110d622884348c6f0ccc1988baa81070ccc041463588120c72319c385052118c605580af173d18b602b8a788c5716bc2c4462984321424285808e8c4f0d8424182cc8c4b09ec10281a48c471004128461f915209a4422461d84d61f722ecc5d907ce339230dc22717fd186622784048c2f0e441f383a88c2b0ca4350461381a60762307c2b30455182613986050a710f0e1e186c28c03161410c45ff86c60a422fec5a919b917ee20b84468bf307fc13045f78d021a8c2038563074d17d626a822a8be707fc10e45e583fe07622edc5b107c517261cb81e68b8f0adc0f445c5872e08f22e1c2bd043117062d880e5046d16fe2cc85e88b271a0c1d4456d88b2115c017456b865609d22a3c56b0bd1104e20c84128a7f35642dd452983fe069228cc6d70d71104e1c984128a2f01cc04d44eb802a055a274c04d011913962cc859502b9138e021808c899f14341a5429d82b2056c10081d885370a7414d8588894707f466a4497850a17a2245c53d03e9122602f809a85030a042f4447f87e20e5c67743c185160b2a064c08101920f04309447d8672020a23dc42b0479072e0e585e888f300a400a8478848f091c13e4479817607640ab447786ce01f214bc38b0aa50a5614b82950b1108ee2f58cc084670a0c2f4406b846615ec11d403380d600ca10bc051042d000e1ac800287c3033c1f0446b814a0dfa234c1eb12cd0f2603883c888cf17bc267446586a6367a000c0010e15118e2e584ea8887172c27444118b9a104221bc58d08cd10d62c68468834301bc0d0410980da0422167c05b059d0b3602d82cc810301ac040431f80e20c7a165c05b05950b4602d82d081b3015c06c40db80ae036a06ec05701b90c76038831c810701ac04142158b2208521d6c58f07590eae2c783aa8753163c1d442578b9e095a209c5cd0825103e2e6840e881b173465642598b9e09621d3c58f074d102e2c6846a880f163423144058b1a1192201c6d90d9d0f5e36c86ae878b1b6435242798dce09e21e1c6e70c850f063688624876f1b7c6ca43b58cbe194a1d9c65f0c9d0ec632f8646870b1a7c34e43838d3e1a421b1c69f0d0d0d7634f867486ab1a7c31b43498d921aea19ec6c90d610cb636486a686571bc435a43298de21aaa193c65d0d810c8632e86968637197433e43158d2a1afa180c6950d650b8e35e868a85a71b8433042c98dde176a148c6ed0bb509e637285da84eb1b8c2ed42738dd6176a12fc6e90bb5097605780571a15096e2e68d6284ab164c2e242518b26171a047c073011d093e2ca8478843b166410e416780c2059a126c079064d092e03c832a82d701840b5416980c205a20b6c06102d906be03b81ae835301dc0d442498ba2097211ec597076503a602f80e8811b01cc046409180e60242115c59508ed087e2ca847e8437165423d42198b2a11f20f4c597076d079e2cb83b483b7165c1d841d98b32086a0e1c599043d06b62c985c08357174412f41a58ba2096a0d1c07513b1043603a810c833f0c4c02c419d8002350a0b7c599199d058e0008a6a82bf0004533412d80022992095c00114c504760008a608227000452f411180022972085c00114b1041e0008a5681fb000452a40df8002293a060c0011499028e0008a50812b000452d4093800229a2043c6c90c89021628681ce80fb018c171406782f2019a03dc5e5050d019e0bf8b8a80b309fc004403d807a044201fc001149e08a452a403d940a32fc0818818801f0e2c1a1400d8c1e1b7c318400990ee348400680091ad2368c0008a5100ce2b2403d818d1569003600680091a42000452d807b15a601842ef8d69001e074c02180f51526084c2c0857501de08dc0b6856d0432177407c85c3164e2a9c03985e10afe07cc0468daf070e0b741a18b2107be0bf41df88cb16561314466400d9a4200246b48d1b001a36ec08e803d007e003c0d880610b0215d4077823702ce049c6b2863d0dc21954129805904e635e455540598012) (q (ReplayFast.packedGroup 6 0x13cc27a88529247220c28089928dd309ec374491f856e240a3b6c5090ed9245e09a81569017081440545a78b9a2812269c4d30b4d09562698254920f28e427d88829103051c665464d8c9a26442808880909f0a4c125464d89f213ec42745658c9a159410a48c384d21eaa405c8c303491ffe3ff89f7083a202a3ffc41708461ffa468c1a904c11ede3db87b9083a23423dbc41708461eda29fc58b0a7d240e2818455099208aa480c59d131d20362d685888d7b16bc35e47e78fce2624214880c8fcf108421187e691f723ec45784290f7123ee21084230f611ae628386b88cdf19bc26fc4df0d5123e61c889d091ef090441b48f58832107c46848f38832107c4fc488991121aa2478c41f0f9523361f688d6919716bc11c46478b1e191a2b3c5670429230e35986e8914b05845e548a38992218c18e86cb0d8d224e1f483ed13a90d76278835c90e713d427988208493081413d82489097212c27f84fd109d212e439850113150d7627a84f310950cee03f829106ba0cea3f1c4d5049d1f7e3f188930fbe10843f54893884610a44b947e3884a107c21387e28097012c046488d8fea10a44bb488986c60eb243cc4d10639218e22a84c9049d2136330822a8bd717ac26c8cc0902b17fc1d64801941a0f9c4f047fd8b5a129a3fbc393072227323f0c3e90fed1f461f489d68edf172c22884f10c73332420245198c7214643b747bf888e336c2dd47bd802e06ba3ccc01902b91e5607286e48e3f099c45446eb8e3e1baa3c4c17309211df61b186a88ef30e7c017476f897219c23b6c2b309c11d7e11b80b9817204322b3c56707511d6625f85348eaf09ac40f43ab86c60eaa3a5c26b10291d1e1cf85888bb70e7c07385da8e77029c70147038bde1c0a399c511137d1cbe2dd859f119d0b06160872d82a60862395c81b018e271a393c58b0b1e230a391c455099a093a35cc1f30d711c86131826b0fa11c7e131826b0fad1c563df826711491c2e2778a288e0b1b542dd461d84c61872381c1f3050d1bde09b81ae8de328e427b8a268ddf01f418346eb9146099c3de46c18b9623a2001c0a5000510d627884348cc701cc36042978a0a0a5a234c50f08d10f261ac83c88c7313bc33144b5896a18e230bc41f0c2d01b603680711586335c560806f157235a455b8df7159615f42ba86ea8ddb017c010809915ae018469c8008892b12542b743f98a020fe2375c48d09621e520dec14703791ba610282348dcf0fc40ed46e587ee0f6a371c4b7028613fc30c46e1805200540ae46df825e05aa203c4f7080d1b6636e8670859f161c11c428b85160b3a369c7f904ce254221ac2a308691b4636886d309f213dc4c546d38da2289427e89908da313bc27984f113191b3e42c84fb13811b36135826d1059168e2d1859f146d1b2e2d78455094d1b2613081c119b11b0602e8cc48d7f04c40ad46bd8b120a5435dc45d005d1ae62f7854e8d6b098413e46b3826e06a2358c49902d915be2bb856f0afa160c357cced02d11aae27e84068d4f1a9c3af83eb0eb11a9e1f683e90edd18ce1c68308886718cc225408182460f1c06c40418c220202006c04100190c8621983210c5d067e0cf811c84af106412b40058cd234746688d27000a0362352c45109e21012348c455049d19d62c1857707bd18363488b84895f113c20344ab8bde19d218ec4af0aee12aa169c28f06390a96281822a807300e46bf82a505a61832201c403088d1a7e0ae85a98a1617a20d6c5a903591a76030805d173605fc63d417182e205d45c6469b80c6017c1cb83de8d2f1004031806100be017434a83db0d2e2e6c5b38b83173208a41df8cdf0e511a5e200869500be018c1ed806102fe31ec6368c01077e1dda34ac09908791a4e2d581ac8d2305c45c8468b8a160544300c60119a91a26030805f03fa08e2201c4030d351a1e285821e88fb1154256410980c204240c8818b18710426030805d16f206145b6400d8142047c08a840908fa0034084467d85260932084c0ad022a04222a8cced02cd15362a685e30aa119de0308169004a026a33ac5d10bd119c62ce85ba88ef0c3423b831087f70fec677466f88a2101a333c51f05e5138622a84e08cc7144422984428cc30aac15d802e8cbf030c0e1465d878a1b122d3c5a7035b17b40d6465980e601dc285815103a50ffe2f683ff19b9194e2738c5c8c8b089c61d441388261d2a270c4cd0455104e27084130f39138632284e10b521de2322c3b90e7600cc04b802500ea10e427085a702d6194c322878102061c0a32acc0b04523182329c78108621e22328c2fd03b519165f9822918411716012816689c317b42008cdc89bf0d8c1d344dd8a0617a2138c50104e1104e121873a8823161466a43f989e61c3a0fdc07300ee07cc0fd431988a21012138c4f50ea1095e1c983a883ef0ecc34440338066008c074825703ee0fe43ce42578bda1e720fbc02301d200cc0fb41fb8a0e074202ac4b300a907de2fe879c83c309cc196840680ab0dec1874033806619142e2865504ce105407581f70cb2090c2c585cf0e0a194416483b504b2066c3cc40338b8a194c2e280770c8a095c32a8267082a162c2e7809700f201d4290865d0f021e6432f803300aa309426f829107061044209876d08561e241c68445185901562e784dd09ce0b241da825903f6) (ReplayFast.packedGroup 6 0xc72559c1570b0a093a311c4b30c452abe2fc84128c47188c3ce438180ee1892050c0a106660e02556cb7709ce2e1a555c20d082517e603b80750bf11d16388879703361d12554c50904551fb6211841f0fd91cb628582c30e592a9e04681d2868f11640a583468eb313dc3ac4aa5996a12d2551c2ef07c5235616d83de815702ac06d486b91aa050c4134773828a050443541e1889e0782353c6a70ee509660fc819b04b112462d284908e0b1b1c0b3813919a906ee13281ba8bef17dc3824aa184023352348c50b02a21a4254fc50b049d294621582bd03b51976528802e8817197420546bd949a1af2306ca9f0c1a2dd254fca9f02f605d46244a9f9882061c62d411f8236047c60c4a9d872e2a6e2d880e507bd023e2f381d08087010c0474a9786ee148254ac509043d2a4e03b8d4e8c7715e431d4a91825e08c40b34a8f951e064c0c6818118712a3e5478173030a316a547cc4902f23102510c42b03d112162428c6f192212346504485890a31a42418c70890b121c2428c92943f287c5104a338282050c46f4a1f897a130c2628a1e922f011448b4a21946628a425d8a20946712dc2608a32951b24dc11f88ea8b8b171404d40a390ee028a545c22517ed2a26022815d02ae142c115436d826e059a14cc36d053201f2543c159006a2a160fe804f03b1125624a860304310a4e149895a9507141c0e74a8185ba12222fdc4310bf529fe527802f0196076253ec1fd14b7296c4d24a79897e13dc3bfc58d0aba15642ab86388eef034c1fe81e68e9310ac1a645c3873e0f7a228c26704f10d26228832d0692170c20244ab8a0e12aa07fc0a701fd1c6e676816a8e03017404546e986b20a3c165469b856e142c27043ff87fe091438d43ff8f36100402f805d01f61a6c3bb85ab0f0e1ba41f583ff0f351ba604c843f0b56018402f8a4918f6305411487390dd229e438087491866040c3bf4a7b8b621dda53cc01d14f209ec67a4a7980c2017c035425b8206096a2d5c71b048a16ac38d4a77856e17d22d5c79b0b5608fc39c4a75844e08946004a7381aa03ea34dc01d002203521f8c3f10d35181e30385ba8b87170c09f8199039d152e28385ef03e6152a531c40119bd1e0e2d786888ecf0adc27043b987721a9c3b383e70f052636673815c8b8713c44c6400f8856003a160c50d05810d1e28485c280af142c531400580ae00121a2c3470bce0d1251cc2df07ee0c3a4c9ca73147213e44c94a7389de13cc4cb4a71835e074a1a5c07300f20d2a073c0e7047129465268a5094d7038411c474f88ae0abc1154419883210943a74a698b620f7a533c5850aee08da532c5af0959092e125800894c711640a5824e948311643f1497b8b6225ea2d1c5a3148129860ab8a5b825e22220ddc19b037503060858a5b0181255e2e685cf12ad1d1e2d6874694bf01d403b8260911b223420f8425130d1f8e28187e294bb29746408bd3036e311a52eca5d036606e45e74a5d978206d46214a5b99f607c40da810694b3066c65944eb805213aa52bc24511b5196e1328263105d0c9e193865a81b302ac06c4a5583e60752529c58304311c9e2c88726934b05a444449a194a6222a47cc9a111f226924d3c5af149a1622479c9a711e5294e51e819b12e129462d88746882310441274a4f8402080c0174a4d840e08240174a4b98a20f1c5fe4a498f0e1dfc2188776948b16c41cf82090b11290e072806a8c77161c11a40b78c76065c0c9818116f102d605a80b70b111cde3cd84bd0f251cc639884bd0e6d29062ce89e894630044010805d00c60b141844a258022008402e8063058a0c32440c2691101280e07a83089403167c4f849fd8af633724fcc5af095127de0a3888a881f103c13a49a187260e544d0499b87d6266a4f0c243113921861f5886090a3172c20d885093bb16b42c486bb88b61aea007c5050562003a4ecc3e913b9275e278831893ab091441748f791ee20ba444c5b119d120361ce845b101910d615188890869220e27f84f11105216627f84f110b10c662dd8cb5063126460a3899091e723cc4d949d1878a12d24b0c9611435269e20f8417134d273e26c86229383050c4c8c145105d263e504825b13e1263622884628cbb197429c484b88a61694288849182c212421c3c38701350d761ae884a93170a6c03e476f8b1a1dba4c4c2a30cdd02a61ee80a907bd26161ce82d7053d260e0f6853492f70e742c449758d0625d41d4440f8d1a103a4bac0c303b125ce288898e92cf0aec10d49618a22284a4adc36f04991ff622a87fc8beb140c2fa486d8b5a21b24aac2df061d22ce22a821a8ffb0b7c3fe48638a06218a439c503043d21b616f84ac908f211c28084f310b1211e4ba84f5108d20ae43988b3105510361c9840c8c57165422a862a8b4f172c2d3484990da13cc27a884890db2614280886c8db30d8c36c46cf8d9e13bc27a885a92a716b421e83d106ee12c24a8c41f083227da105c59d11cd069610581a49297105c4d2494180be017407d493d8b421674499492f88a61444231492591a610c4467489984862262459c5011165083603a80770355082e105820d005d219e2e685cb1405214613a868d195d1b9e1cb86e688670df4219464d8c9a13cc27a84ef10a121964328a0109ea219a432c4ef09f62192483c90709ea13bc44349239246))))) (q (q (q (ReplayFast.packedGroup 6 0x2e94273831f05de0bc41738bb316be2eac31b8445051a060c235431f825e2e845db800b031e2d7a0bac373176a0d3c1e782ef05e20b9c5d98b5f175618dc222828d08d619e40ba8ad517420c7c09884e717490d8620c81f4845f0f041bd8baf06760d441bf406f80de04941e8406f86c2078c037844d076e123411743b780de078c1b0805b078218846b783b70c16106a226c05b078218846b783b70c16120420dcdd108c90c560fa835306de0fbc5d78d0f0cd60c5420c8ba503c6139c28d44198382049a1f7c48100162d7c165822f845e2e8a165c00b07a9001600282ca82432e8c09083d582fe2d7a1e0c0a505290ce624d816885c7065c5af40dd99a60372166c3c705a10a560058b5e851f07040fa428b86ea01f2117c603024f062c5d040db80c208bc2c48295017a0e6c1d04047851e0b32005c0db175a04840238bb7031a064c5d08ba7008a04bc30186c70c82002c4c681c917620bdc27040db81de048406d8047176e000402e818d1742011430186c7094a08dc16c8a4c82432e8c1e7804785e22eb402383d517722ea40938ba705fa122c1828bab17660fbc5d1822501de2e741df8121067218bc6b7828b07820d3c17143ef8a7a1264358817d19be142c26d43d584fe049c5d340db87aa2edc1788bad01b609fc5d343d584fe064c5d34339877e0372180c52f0e7508c65ce823117510b8e24084870a4614f45db424782fe2e8a093c0db02f22e8a07fcd6f0781036e0238bb90932180c0c28ba0808f011c0778b9d05c62e9c0bc8ba303ba0d8417e8bab078219943348d1d1a66334433d80db0442089c1b68ba9174a1b1c0b38ba1024e06cc1238d5a81b7017406d80dd0c62048c03a8bb50e02026c5d8836f067203fa171c04706c20bf45d583c10cd23344171822707a10b8e06e82c782420f42023c3d5077e0c145d9400b801603e45d9400b80160b1c1f284b306f60c1a005c00100ba011c171828f175e37b402383531772120c00583ef05a1002e171800b0cd233440c0818d01de2e8c5d08b9d0d8e0efc11080da85c70b8c5dc84830c4e14ac33583010b7206040c684c717462e8422f86c7025e2632171c35305c60b2c1f7c3bf07ab03bc5ce42e38002017404d866905c60ddc5da83bb088a16e41f743d184fe2ea21e7c181176d0f2e1e783cb0b110eae1e883d519d90e4e445887107da217a19dc33917de0cd45d8433986720cc45d743178b2a16640ddc12f02b9062602982c4830719e456a831e80a3014406a417d8c86180c0e941778c5a001400582ca810f021c620819716d9021e0c5818d1709009e53a865480371834013818300361834013818316dd009e3068189031e05dc5bc401b82fa2db2000c0270002006c28187810c46162c25981fb010e1d3456180d30dfa06ec387870d0de61c1c384879102060e4c2798850837700040fd84b30036140c043874d1586034c37d86fd004e1e042e686230b160eac27a84190e8206ec37c89030e7a0a8418b833a875700040fd801b0e9a2b0c06986fb0dfa030c01387810b9a188c2c587630f1e1d741c9890304e20a4415083aa8833188c00081fb0966006c281808708261d3456180d30df61bf4251813f0f0217342c584f503262962043c013004a17e45598a5e804f12f4311401b8c46130c55f841b0e2d00063c587810dde000400d832f15961e5c18b80270e8a1bfa013c7110eca01e40398023002617e438c80d50dfe01fc55b401b80361d443b680268037006c3a9876d0e69006e000864f0dde188c25984b910aa106400d80870376297c2c28a7283771db43a040878966188c3bd813f0f0217342c58265033609d4139832b010e06ec2968463089a29ce1598aa88ef70acc54a4419882a1dec20c48558c4612e438687918eda2152013c6230f2e12e43c7401b8c4613143a940018a161bbc3c084b30e6a0004270809700360b943c880270b89000628584e10cb2025c55a8001004f148436540018cb2142c2708ab5012e01e40138023002601d417482df07422b04220800114e608bc3154ac18b5e115404b852109512ad60118013004a059c3c882e905be03a45394791812e2ad239ac623098a12f43c846ef812e01dc012807509660af456087350a160ff415b838d0dde2b1c270858504c2269420947358e6a2b2e26286228e6b2b0415e87810c461c6437f80750e8a092439a4ac181a62b0a37ec5f90dfa1be413286f2957f004c0128aaf157e2b02219c42108651dc62e785cb0e851d863b083e907da1dc23b0c75b07d61d82563c21b15120c4239ac2410e692b161be844a823309a403f80c702312aee1c883e907511d16388874515761d4a15ec50905792b0e6738aae9583056c2514abb80f201cc03b807500fe2f345de831702061d0a3aec38b15751bf62fc826d04ce2afc38346fb8df6109c21187608df71bec20f86fc8ddf0adc04b8027057a0e3427086ee857b10ac15e834a8dcf0adc373474d8e3a106e122862287f3004c012815c84e309c41fc8854883310643ae841b0e991e2e3c58622957f188c0fd86590f172afc262878a957f130c3114abd89ea064c0dd4abb80f201cc15983448bff185c2c785fe957306dc0da8be0956f031c5d7419580e601dc0e88073002601dc012850b02ba07320c1c183032a063c61c477b8a120acc1a5473f8e7e066c3bd4ab58a42) (q (ReplayFast.packedGroup 6 0x2eec02380a7007606d408a80410cc9016e155811b0d8e04bc0b4849d0016036417480a10156011418b805d0cc2016c54880bd0012269a02dc66102d21274240835300b62ac46088c07180a29142048071008e029c0eb8bf51a3a349c08f83770881046e097811a81b303d409780d90237059c097860b02d10366363837105661832005c0f5025e011430186c7131a182c15582b30886011417d80a101b21b1c07a812f131a0adc15982ab0016180c305849d0d26071c174831700ba09fc077805903062eec60889a707560ccc3b0875481b303bc60b40ab81de303a050c12f02ce03d417d82e905ee0114097822101422fc46518c95077e02ac4c6862f056635bc3748c9d06e21b2c0b440a1825e05a417d805d090202841a980d90c5e35bc31082cd05a20efc0d98ca881b3182c24e822101ea0bec0228317025e017412e898d01b202ac1df8b53081230d206cca9908122f72050c60b093a088407a82fb05d2011418b812f00ba2cec5f6898d05560acc2048c2b0886046c12e862f063632441a88c9901b20ef405040d99932324406c80a19936198c54b8bd70a4e0282204c2ab00ea198405f89a681b3102422280d88c430d4c310460b8b5e03d417d82e9008a1b2c30584a7006a179c286858308b608f4162462185a2011c1df8c9e8c17182c306c12f008a2632305c6cb08aa0ba411541df84ce098c3e041a18b9e25c2094c12903be06822fbca4b18b10dc61b8867c8bc71334365444386e2093219bc07719890cc619b83310885173611486448b8f08a4606452d8a5a2f9c5f5852f17d10d5e136883886030d5c180452d9572000a064cca50a5a321a056c0ad022a0322169c2d3165e1ba22e2c88310ea13d45134037841200da09cc3fd027116e62c684f7063d14e61be85388b530fb412b44f385be1292277c4ef09e622d22d1c0571099164e45487dd018e25222a2c4f7116914ee07186748a4728ec2788a2a8a3715ec1ef42158486244a0fbc1f70429137638a826304d61f62265c26b04ce227a264c7210f721c8413388a086bf0334068802e86b3038435e40318b5a00c2166c35f05990b4e1ac82d288330ff420c40c19a0a0302263c1f3150512961f98a9c893f16d42d1449b8a0e29520f8ce0b197a1bb46a78001168a01d45648cbb16ae10242e8827f163601cc2ef8a9303a207c439f8b0a893313c44c4443589e219ba190c4250869083e107899081b30c8406c42cf8af20b3a245c5030a3a0b74451434f8bda0d3a241c42105460fb42fb446b87fa171a232c421158908ee200823a88a3041410c444d82d2180c22c824e8837165426e441981a20ae40f3440f88aa2a5c25343ef89ae06b209ec16502790f562c7859287a30aa40ed4103883a040c20743cf889e12421e5c5950b510f26265869287832824081881c876f28dc51f851114790eae2d683de86ff08bc53f437b84da01fc2148cb1037d0dbe15985f486db10ac0ed43618976212a0fcc1f904c608521adc6af04710d3e4fe8cd4867f09ec10285c08677039467f81e3149a298218cca7d09450b2e1f58318858f0b2c163433984da099c42143278b1e205218fc5cf08a10c5656b834485d70d6c31a4175833605d2173c0b302190b8e024808c80630fdc01842cb8302021a163c08702fe05cc5ba429587da14fa145c029002a056a13bc56d043509662f7850703e6154a123c455099a259a117ca85094507962ad8557084e164a0f1c04f008a03ea0dec02f019626320dcc1fd111106de16f847c836701e41b7809a80df01bc5ea8bc503662f420c7c5e3050d060e2bc8587046d05f60fc84f104d6051c12c819b037a045410a417589de24ba09cc2b11441049e15b81e70b0617d2092c50b043104864a8894b136104162c28577046901f619f884e80df01bc64181b7189101be0dc81b51889002e363812f0c0607d4543890300a6339c0ab400382ea002c5af8ba7031e2edc001806f17620b2c5d1849b00f901be5d38003031e0bac5db40038242063c00181e5177201bc03085c51b5e3854312807500f22e945cf8baf09ce1d0c12983d0800701bc5d683ef176204945d78105174a01dc70a8daf1746017c5ce800b16be0b1c09c8002820b002c5af824703322eb41f7800b16be2ec40928baf1a1e199456a806f031e2edc03085c5045e36bc3128bb900ea078c27383c9173e000c0828742824b01bc03c8daf024101be5d682770242049c0f985e7031e0fbc1a78099012e2edc0058b5f02fa12645dc806f1762022c1b28bb5175e0a2c092816506c209fc5d28ba903c6139c28d832703050a2e1b686c703a501be093800b16be0c545da806f08322e92093c18f176e07d40058b5f05962e8c09386030d8e13245434277831e2edc0058b5f14de09dc24581f50a8a150c2df818b02fe2e845d181591146180a13bc00b16be09dc0e4812684ef29bc53684968463018402f827f00d5063e00582e2824b048c092823080fb180c5d0867706ea01f40c78bb680fb01f419c422f893219da0f2cbb703ca12645d1830307a907961b58bb70a76148a0c1c27702cd05d60c882948277127c2528588827307941e8407d80fa29bc53683ab176a04e409d83cb176611145dc8137174a0b9c5d58cd706ae0dec5d7833b045e139c146818280fb00b403e829905160d3c1b98baf17722ed40ba8ba3026e) (ReplayFast.packedGroup 6 0x106e20d821a89c707d40c74367896610d41b384390eda0e321b3c36706d61b2a253c001096614c221cc4350872129c271453184ba0c5c11544a7894608bc28180010966116c25382ab054914ae22c851b82d2041228bc3f711a9138e21c84df897a12b612288e6894f0004259844701c20c5a21cc435091610e2250c94307d6251224ec2e9001611f224bc9b307d6268a096c12d016a03ea089c84907da211a06fc7e10fd5001e06f8113000e057a244c2990689120e02581d0888f1614223447581860c9a223c577088d116e0a68370889b0004259844b8a960c7c12c4447889a08e2222c45906bd110e13580c707a90066016801902b510d621a843f898612f45114435887e10d41d54441831a065c5b9443f875612cc21f84390a3a09fc2a6443f887212cc1d5851d0b5e0b742538a6701de19b221cc001013510d6000840c833f067c060441b80160c2a206c38901350e8612288e082770b641d0813a8813266c4d442ad88560afc11e81db055a0d7a15fc42b0732045c1af82bf03d10ffe22e858308b60d7c11e43f18a3a12221f0c2df0b6203941fb87950cea291c25343cb840a09ec3af82488757130c1d5437b8a020dea1dfc20914d50ef62d784a914ca0ee616e8520875713145154051948a01420fbc391018e07dc1d4439b8fda109c401438783fa339c1a4c1cb19a90cde2f381da865b0e74196428b89e20d2211bc28b19b1073611b81cc85170434173828b0be50036006833680830034020405b801a016a1afc00d06bd0d66006835886ff00342d1433b801a0cea1b8c00d06fd09de0068276837b00340de4331801a1aea196c00d13b90c7e0068d4e863700344d34317801a15b20d2c00d03490b360068a7e8597003452742c5801a2932142c00d070d09760068660849b003470a4237801a145a045c00d011508c60068cc483af003466341cb801a0f820e4c00d1971061e00685708137003404d402f801a00ba08bc00d073504561c883e912e9042621282a3059615642ad84df0d55026621885d9022e18fc20640638d0a0cb43524061872210d202fc2ad06d901760b289f8801b003434b83f5149101562e68a8b17f100862ab855f0c0d007e1c883d4803b054428584108023161c28d400d877a1e1c11b800d07ca0dc467386890f06030c3cd8a7b0ed61e4c39b86d90c2d00363cd83bd046e003419881d70f0e0fb41218724801b026400681d7087e292434e400d8f360ef44a080c300be08dc00684150f0e018c00886e5085e111c34c868104861c941d4838f0ab600c418d401180c6017412187250e52185c1b186810dba1a64008805508950036006801d0b560fc41ff401d846e0036030800d00be0a0c1d54011822a16ea006c31f04621bb404c806100ba008400e8011003e042427283170bd2072405b847102b6072c0c3850d049a0e341628a3101ee179467a8439032205fc5f18c1d189e2f1c62a8c53001a31620e4c01f0022139414281c901ee09740fa4109863e1bb404c806100ba042416383b9079607cc1de81c30b7e03dc28682cc877b0c7c1ff43b98dda07d42a185bf07fd0eae03583718e72090c3cd4351831605fc61f4231863e08c404c806100ba03dc1ff859903860a1421f8a49170605e45c742858dda004424b8285039207d420d829c84630c7c198809900c6017c02e8b65172e08c41e3843f173508c6198805d00c22e0402f8b6502f208a45c682310e510cc61dc86a6863f018c02f86950dc9075e030805f059e075a18dc2430dea1c94398842307da1efa126c0990042143412643178022007c0ab86ed0022007c272869e836709fc05b4109836605fc08441b5832206d2187c13f0cbd0976282850304ba150451242d185f20862166c38d14610b2e27e848284bb018c02e830f09aa28c211bc3fd01a625020ebc06300be0fdc53441b582f22dfa0d9c05d021205cc0bc8b6e830f141c2df4177844e089460141278b8e318a08fc41d063d046e0c38b80822b167c2d0872881bb099413387aa81b316142bd85810b0e1544256407587fa034c6738ce11282104c309858701b201d206dc83104da1f1203ac41914fe0aa403a40d98402184a06bc511066214ca056c3fd024d02ae1f6882281431dcc43540718a5614c46454047924a236a003c123078e0374166400582ee001c00240418b620f7c33a857f0b0e25ec32e400b801604bc03880a101da180c02080468143180c038800b025e011c05580a102cd02ae097800b00e2011c363822d014f03d40ec40a18b5e07f411b4071825e05a4022812f099a01c436340838b3e0b2a03ac39b0eed016e018839d0ef100ee01d80ac808f01140ae84551511002e097816900ea0acc27182fd0d8e01d402e812f0016000407785af008a0ba402d82ab149a0dfc0ab8475093a0c5c023823704fe074412481ae80eb0114363812f00e303d44c6405b8b5e04bc36584a702ba116c1bf404785660234365840901ae0164682400b85ee028400580ef182501066738166801703d4363860d02361b1c0978169093a1204250800b01b20ba407a80a101560d4c022831700ba0acc02080771ad21984522840901b62f6c6088c0717ea011c05386650c22016c5dd81c50085016e01d81150105010609781690902002c06c82e901ea0284055835300b601d403980ef17b630446038c0517ea))) (q (ReplayFast.packedGroup 6 0x25320f0c58d03c10f76282838b05621d22161c3dd110e13dc43a42af85860aba14dc29b199a262a1bcc32306f1168e4c78a1a891f113c2478615080915764e487331389008629f855d004226e22b5c58d0c710c864f98a1d13960f9c190455593920fb450d45219ac227ea28cc7610ed21e141f38774864328f44cc89cb064228b2225c2d706190f7627d84ff14510ce650e8a0b086227ca169c57b0b0e2a8c1ee40dd81ba0ce43ed406780ce0b4a196c747065a00ba0bdc1db0bce08620b8c1731705046e08d817116e205ec623411b98ae046c61e436583f6112a033c17902fe019a169c2d303220d9226fc4df02f205fc5c644df9702064462b44c5898a08a41128c08898b186c62f44bd8daa1a0436b83ad06af0d5c12f406780ce2e4c2738b8886cb31343298c5285a72ab45be429f86ca0a7a038c071195632242978ca281af146406b851105a507960f2853e8973167c1f5853e822b045420f8427100d10761fe82b70432160c0f3434780ee01cc0e942e793ea107440142cb8b8e22ec1f588bc8577054432c868b19aa0aac15d82ca857b0af41a382bf14a10986173826089530974092449989aa1dea22dc2cb19a90abe15782ca85a70b4c247410987da042221ac4cd0ff90f4626a83d0836f13340db405d88ba0172081c5cf02050c062e5856a837b06f40ae41e58aaa079214ac41f052907760ee8300884b160c4a941198852046220bc1fd134908362128498834b08340d240df81be0fb41f587e886af105c1338356882f1f3c13287a08443088413682650fad0906133879e844320fc13387a6822b26b421187f08193105c21187fa803b12a40648115003a137a08ac4a9019212cc34885aa819316ac08a82410192088413684bc819312a408a8241000e085406c84c519aa059c0ec82e719b101c603880c8866f0cdc3e9826d10750cde13282670f45059e0b387d904ca1ea20b3c26704da210208ac4c50482090c290811500ea16aa08ac4c5022903662cc80010966036208ac4a90b5612cc10a8007022a06dc21a8167029a335210ac155048d04560038241133e16ac254876d09661a4432684b90b160cdc12f85a3042a1db412084b30d2219342cc80070002116c08a815501b1168e121891c81b303642b6c2d9059512f626284bc897f12fc2b68910897f0fb41f5890e897309043ef84b90b461db425f839a8973168c25c85f38be6107c21388048be726ac21187ee8bb70dac3fe45d9818e2aea2e6c5cd105e09b43e145cd84d609a43d645c787da0fa446345ab898a16aa25ec4bd1021148600385208b57090400385a7848a22622d1c5a30fe6108c4d745a3883e109c4044521897a24c21b5c36b0a410f4615b8872809f0ae402781e8847b0ff411e83fd07a20d7a2b9c2571576274a2b8c3ed07d626722b6c3e91231125e24b83ed13b10076259801c8907141c24184c6869307fc1a485e484831134120455f8ae60362204c893081111d62ce84748407161410082030a9b09742fa454b8a961e94133883c8a9709b413287d48a8326fc1f68a12894f233445f4241848210fc25384de846f05bc0ff82368a6709b442244a78a060004259841102aa0534253802b059914c6122889685530ae415482ca89eb196c30f44ef92520fb448a44898912108c2148904887310e448884230f910906254890305560aec1208863029a000416644a98486001c261892c89131f1c21087ca8903172c49a432790b2215c27a89b4848312cc244891f0eda240c43182a10576055c09781b7064e001c24084a909de09043d944ef8852090445544a9884e109412087b08903120447f84290f91120621384250f8d0c9e00388f70486001c2408245111e1ebc448882b0d820fa419341b78b5a06da1cdc7ed073626a2244c243000e130c1228894890309a413687ae88eb167c2d0891a86e3120c0e7436786ce0dc21e0c3c112dd116e45982a102de070c23a85cf0b9625a2221c42708850c9e32383270722031c44841f784d607da21cc42711e110d62cc80010966036417082ca877b13bc47443b991ea1ecc21188bc86ff16141ad4371905209b43dd436784d209ac3d243378b9628ea172c00b01da08e2116c0ed059d088626284bd10f5087e10d821f0b060cda0d4c0eb00d504ee285837e800f001c21c84c5097a28d2096c28509120c2a05fc24511c5001e21c843506ce001c15b84b306e20ff41884007887210d41b38531025a000409d82bb05560b14150876d08aa16bc2ca84b3000e0bec174849d08fa093c54f84a302ca07d427685df0352010c017831b14ba02fc3ef85a7071e234426284dd0c8e216a096c4c5133d001e21a8439000e12cc2d7847d08aa08b2003c001086a04ec15d82ab08aa16bc2ca8165005e0384096843502760aec00082ab02ca10e41b38531087600bc070848104420b9400383b90a1610d422a859502760aec1558001005e0c6c3b680e1030610b411943b9886a04ec15d82ab000205941dc845b02ad0ee621a843906ce14c4251843b048a011c220413b887210d409d83718966115410d85af001611f4116c3b9095104ee21a84b308aa10e41de836709660c2c21a84550456142c10d800105b205941b884eb0bbe165421c8531027610d425984550456142c21c822d09c514c622a85af000212cc16f847d02ca106c12e840f0bb5) (q (ReplayFast.packedGroup 6 0x83c05488250dc62322107c4a70dc60852105c3990416083a1e7c0cf072d083e10786c10a7d0f0612288d6877b1ecc08487b08703236c46281091171087e10f8380874f1cbc47687c3115216e436a420f841e1dfa1ccc4ff09fa20821cbc24513c1073612681cc8553090c154439380fe2f121c0c8dd09f222c2067c5b5155e05bc067437f848a1c721adc4b7079d03660fe80d8869317e41a4413d88ba04f202fc39900bd00f643b803c865b13342ed410384ce040a041c4f101050cae0f9848285370bf424e42758bf2026a0fbc42703ed041608288b4843f13f42a24215904e2084084882282f707b41bd4175942e04244e2412584f61c0a08fc49b05c6070a08dca051032047c4b54049809229c2089c64309b62a3a082c8d90212230207dc597072e16c407284a508320d6c06ac2d7058902ae0f68538811702840a18145015501ee2ca839707e6039415b80c102f50126024821480a310a40288203056e1f7c39184ed054201ec13d895701b611542668a9f09ea0cb4431849701ca10d416f8a970dc9014602883d1085201ec13d80db003a02a4045850b093e255c2c5864d09ea0e0436a85bb0a0209d4346832b019a03544f483eb1425035612288e9105e05d445440cd8782168a045c3fd19f20f4415b8595083a086406880cd0b0a15dc22c84570182333414d80ed0c65014603d827f085201ec13d80510116142c29981ce81170144214807b0236041428f85b50fbe09ec4ab80db0b2a162c0898cf3092e13d42d880e504ea024419580c10432086c2ef8a4501f605a433b8017004a0b6c06a86e5011615042aa83930a5a164c0ba849481f703942d88889059e0b4c28b843c8183160c2be837e80a3087c214807b02360f942da827b01b600746798497009a0144037839280a303942ca82fd08da030402880fa823710a403d810504f6036c00e83a70a16073c0d78459023604921d3c7df04f610ca08dc42900f61f7c13d80db003a0a8408d821f8a1613a40ea411b92ae193408d41058a0617bc26a86311482154c0b482f7003501ee214810500f60f9415b821f04060e9c2f3846b03b603ac0c143a7874e08621c0c9570b1614042fa407b820a0adc10183d10852036c00e83fd043e01ec0f580b9077a1f9c1c043bd8a160e9c092407b80f6063c52981da820b041439184cd08aa2a7c43184e2820b10a4082859d092d0cb600e80db06590b4610c82fd049d041608282d108aa218c391855b09c50b4608284290fbe152c21480db003a0b440f583bd070214ac2ad43bd8c4a190c078806a85a3063c078843f14ce0b42082c4290fbe036c00e810508aa080c26687230b5e2a7c1508b5109da202c08dc4f506590416214854b0fbe036c00e858b023607ac08289570b3a127c2dd86d50db618141de82790dd6132426e853912e614d21c0c9570b16193427a85f50a7e1b0c1f1410587021894321810500d603840fa81a70951046e214854b0fbe036c00e858b031e046c4ab859d093e16ec36a85f503aa0dc427486f708a117d632684f504f116765218cf102d1046e21486250c8601ac077811a8a37146c10c455b824a0be454f454b8fc6290428d4533824a11640d74495848a23a21dec24507790f8e2ce8901142614e451a43a7892a0412196c58b052214fc1b1855b074e0914462413d840e04f2170c32d005e161c17083e28a03091447d40a9872e0fcc2d880e50151111e13d81ae8867255c326858b09ea14fc2ce8901142610cc51a443f888e093a11ac233046902e631282490c8602e4035435d86ba184a214c24301b6091444e435d89f613e4419432189961ed2157c0e901f508560d78aa681b70aec06d4203899a22ca06dc4a302de2abc2da80cf0a120acc30040d781ae14cc3ee40cf819e33540e183f70b0e15ec100862105ae03ac1ef40d784ca099c3d640cf819e035c2fa80750386030c19040d7819e26644458501085227cc06e80d7139606840e180c30bfe287206bccd50b0a161c15783fd02f5033e66a80d70406070c06180cf0fbe036c10a86230b9e0d7424b854a8443090c496421581b210fa101ccd50b0e088206bccd500ea085410180d68c47090c47e40db8486036a2faca2d0286222a19ec6230679019e033861087ab14642fa83d50a7e167c3ad463189aa21ca316c4c11035189e1c583088b930fcc2e446238ede1842310c0cb019e00ba306c959128e0f9c4a74061911a26c45068a1513b61834030461f942212ec50c461b8982281a2d5c9b70982271a120c5ab144d036e06d826504810aa6154892a8c2720d428089088adb25b4260895c8a97162c12f853f0d06156c2cf85a10752243a244c2430911085610a84cd0ada157a25ec1430ad508361c883e7041911d60b586df15410cf640089b6855313f427b890884430aa43bb40d78386030c06b41678fa226b206bc475097e00742c5895711e616ec36a86db0dae1a0435b833d0c0a184c29f84bd06ae059c2a5822104ae2aec06b461390ca095c367461193d628541f389c2897f090c25f40d788a6035a2a6c14d062e15322d5c4b7145d0b9e2d5885309f2221a064c0c905cd18364d882a3130d182e37884f10e15181e3be86168beb1dd43b48519003d172e4e8825e88532664214881e8b8f279c4de83e7142116ae28084fb132d12862cf859d13bd0fa625083e907da) (ReplayFast.packedGroup 6 0x23e46d83ed1189020e46d88cf1152173c25c405f89fe2202027c5b106620594170400f8bf627fa006c00d001e128c02783650131013e1f08a7c809710b42df400f801e00341f0800f001a0d9408d800f001a0d941fe804b0116143409c842b00be0d1c068835f01060dac02e404b801e0ff4006845f02ea0fe4047804b009e17841fe859704fe026c16e80a101de0c3415c83af06b102860f1818314ce0c6a047c3f907fa10ac027404b8dc2087c1fc83fd009e012c681808e801f117c00783f7014203942d8808b0a1a167413f81cd039e145c32182ce81430fe4082400f801e00341b280a103d602fc06fc24511d902fe003849f03ca16ec36d86050eb212b4288849481430284045850d001a0d942da845f0226073a050c007093e003c0f285bb0daa1a8c0068365027e028405f8619093e272410888ec8143001c05080de801f02a40068115001e022c1fe85970a1a04e42158cef0562017c2bf8477050203b40c1400f87fa0654045850d08560ac4156805f039e11dc09b800e822b00341b2845f027e05d41fc849f025e04540e08625078a1324122829507d60c8208ac00d08be05d41fc812f093e04fc08a8245052904be1fe842b05620ab423b812f001d045622f817507fa003408a8477016e0ae40dd41158a02117c09f800700d2057409886250479037e2f98a790e96239a041c2b104420c440b2800e809f0ffc2d78175009e06f4162816504722a04532400f86da08b40f4400d810607ec006838719ce020c06f838b054e1ae407a80f701360dd4184400d8106117c00780df09a207ec07283f70716041426386b9001a190c1698888820b03940ba81e3058a296a007c08309a2003c06f81e50106141c003838b03e61ae424f85bb0a1e045206fc083024a022c681832a801f020c26883fd0106037c09c82b10716003c14c8a0281bf022c04180df002e04940d7832a81bf117c0ae81310655020e22f85b509b6020c16f83f701ca1e5454d839f073a0b3c0b280df011614341a3805b050a01a415a830881bf078c666843c8107020c251845f0b6a020c06f810509b6046e2d783cb000e03340f28245074d041628684db07fa04e421582b119de0d2c2c382bf027a04dc08240df8116020e041809999ce032c03a813f000e117c10f809909ee148a04cc8f301be1dfc2c686d30b3e275c2dd811b0da9020e041845f0b6a081422f86e1027e001c10f8098819b09141dc409983ca026427b8a010b761b5434780cc813323cc0f2877f09921b4c30e88c50f860264469420587f205d426d83fd02720ac4677835f0b0e0594082c8cb01da026c14282048107117c368813f0106092467380cb043e0a2c3ef80070efe084c082428b8fbe001c06fc3e901be099c3b781668493001c12283808107117c03a86e10106087e0868248810701d4280845f043e04fc003808300ea140409f8007047b12543b7823d0991084e4eb859f0da5045636a86db0d020a2c47489ed138a04542ec881881071dfc26486eb0106132c3fc42118d0213dc2ea85d30bae0aa4227821108c2084c1d642118d02192c351858d086e159c10883a50ad10aa64f288110bb226ea14ac00713ae23a211ec3eb0da5088608b823c82cf15c40b3421584be15942b5420589b60b7418442018aea151a0f2c245059505d60168798820b05d44ca40638986018a050caa50ce1018e082806304860802031c243072e02842f280c302de04fc03a8929122a249c2d4806312690286121839700ea1f3447e8439122a099c2e780a1040a24e427b8a79061e0792102c27d0e0502861cb8075122a24a441b80a109fe0a52100c92909de0fac23f89208287163427f8147196504a66ba8128814315642ab85a1106e24a43e680a109fe108c25e4105820a130c1cb807504860f5c494411f8b32141c0f98371035e10b425541098a3a0b7443c410584862432067c02b021902863e6826d106d022e02880a10946022c1d040a181160144110408b819e128c04582451171022e08280cf000e128c04585d7048a0284084827b040a23a447685c1119e167c1f580830b76061436d86050a710426067808b0946091438f80cf094609143e14105819e128c04582a90b99022e06784a3048a22e406784a30a020eac122808b04021b04003811f0972041427988ce820b001c25c81090b16041445d837d05be0f3c3ca411f819e02862518a56811709141d580cf0946140400382010d820aa4107808b0b6e047c14a84b9115613cc456408b819e001c2518501048a080436083ab014212e410784d10122022c27988250f6a050c1c9408b848a033c00384a300a20ef410a808b0725028612280cf09460804003850100a2082c050876f11d10eae06784a309e2125208fc245115d033e0288397019e047c1d5839707a2090c486807507af042448a43d1848624a21e7c42f19c5082e268836484030144105820109460aa41e2c21f0a02295c12286c1000e12e41c080a9119d0e6622783c507ae1e2430c421f848a087a154c4c7093604943de808c8403122410580510b6a0e5c0e18475023e287c26d82a904022b740b98af4840305bc2098cd5040215ec2c3893d0a7e0f9403a83990c410aa627b82a8873312fc16b83df01da0b1a107c9c10efd082e1e784a3048a140446d80070d82082c1f5800704160e642c5825f078a)))) (q (q (ReplayFast.packedGroup 6 0x34413d8169011200bc223828301c20b3c13d808301ea0efc10080e1059e09ec041851f04fe03dc097834109be079403340d180f602b415980bf0182054c01780e10c0601aa066c0cd0241030605f850b0a350226285801702a60224538404980f602b434d807b017202b41fe82b7009202fe285845902960862024c2b7057a142c05f81e705c6012430181a904fe04ba05fc5830e5a045a056c00d0742056a054c5b101cd022e2bf8233030501ee045807b01520fdc09e833b00a1022e03d80bf0116033403d80bf01160794003800d015a1cbc36a86b7074204b40ba849f02ca1b0441588e90a1e14fc1b3845308c6066431284f4815b091403d408b815a0564045813910d20f7205fc07b14ae02fc068807a817f01ec05f8245105e13ec06f40bf80f617340038245119e1b0425c40a9801a0e8203dc14300f604c42d880e507ee0cec0ad859502ea03043f1407b94c628745318131028e16c4054882d11d604dc0f680bf116e0df419f8113034203ec39384f300f503ee304827309761814472817d0a6d02fe09e81308153298c098859102e20b9c07d833f0152068414882c906aa0ecc0ca8141034216440bd80bf0232207a05fc7e5017e24fa0bdc9c712ee05ec3fa419594c6222a0bec50f086903ee5318131028e1b9c2f385e10ece03ea0b8ca630262051c09ec2b30eda14242ca85b101ca0fdc060833b043104c653187ff0262298c0ad8a1d11de04b4491813d02e105d6245809a82e302b443389f3103e272c1f381ba820702e408141658a0613542f7840d0a9104b626a85950bde1db4159849906de0a5c2c1857d0aee17c448b812c815b140c26a8a77015a1d3c222415b94c6051e0068a2c8287298c3ff413194c6241c0984137905a13ec475413194c602e419c88ef13e6207c5058591072a051a081ca3d1342040c51b4125848a249208ac9e3101e257c12d89fa8207114c180407b80f60fcc19d40a9867e044a048c4d70d25017e27d86491305004e098835102e100360098a63001a1e7202ec51f076e3232009c01300b6117c00984a300be024467381fd14c6003402e811501d6232a048ca870416180a02ec05f002608bc25181fd08be0244268820b006b056c01a805d07e2232a048c01300be339c251860303521034048827b070e07cc28381490d7203dc07a8525035e0dd41b882a70c4d0246531800d08be1714009800d14c6128c1178ce700ea030c054405f8026298c006858d08be01d402d817500be18b450f85af0796186c19c88f9020615b202dc22f00b60c6202fc00d0026298c02f85af079601d447c83390b1a051c40f405f94c6004c00680750242339c06184a3027e219c048805f0c4a09ec32181a88123163404840a9824204fc2c6845f0d7e18940d080dd012315ac12f8563089e1a0c4de85c70751017e531800d00be099c40f405f94c600344b8401394c604dc05c805f14c6117c0098091089a0034531805f0026117c08d81a1096616342e280a902420b241d883b3076a12dc1f08241024a21f40be8964812312cc1f08a1e80270034531811b00be12cc009836502ca117c305862d034216342118291070618b422f856d0c36096c26089ee80270034531811b0342017c22f81590286004c4378959012228520a1c45f0b8a27dc2c681210592097c1d883b3076a1a0c0a187ab0fb62af440b41438286251c42e817d1385050e063856703f21832009c00d14c6068400987ab0fb6205c048c19303361ffc0a14013801a298c048845f0b8a27dc0d0858d08460a441c181a10b1a10ec19c888b032611041bd8d2d07ba004a048c09102cb130450c4125896e204a048c9f70342163422f856d058618b421182c905220ecc1c181f90186031c2d58139111610ec19c8013012201fc5e14115896e28da02fca63001a23bc0b28a63001a017c092811b0ffe051404cc76f1479017e09e89f70bde017c0908099067e189413d811503320a1c0f5814311150266090813d13ee0684441876f1aba026202fc0b9034204f44fb845f02b21ffc44584ff00be15ac268844f146d05960068a6311de298c006817502ca00345318867032a0cfc0a28757024215ac3b78563102e184422189c28377031c00f419594c600340b28867103e298c00681210236051404c80c7139505960068a6310ce05d43ff816482eb13dc51f416594c600340a287570b1a02642b58ccb0186158c150881f0172172419c814792e2040c505413d8d9a230a08ac561143a27cc4e5881f07ce07da05cc27b017216bc1e5405f95ba045402f80c30542172421d8339189504de00688ee82630d445b940e78412039a097c1d103aa04c4223411b83be229c13587da8227044c4168265114d044e1348263108502fe06381f8814327cc1f389ca811f266415189ca8107043c01b401392fa261c49f87e504b62602006c00d0106117c009802502b6128c1bf4083801a020c27884ff1109020e041800d08be128c543822f0d7e18940dc813f00ea001c24b80d711e61dfa041c00d0142020c05f8245011d041601884a6817f020c066810481070034050845f001a02a40ac808b02260f94156802901a202fc00385cd0272030c10f808312ae04560a3809882270344082c00d000e173410740d1848a1eda05fc86110e1028627f89d480b70394018805b02ca0b3a04cc58d0429) (q (ReplayFast.packedGroup 6 0x38c33a83250a3e00ba005c007002e000c3bd8051035a0bdc17482fb0016142c02180ef07b60a4c54b8435146e05b41db800c80170bec17480030016093a00bc0030c620bec3f182e9001703bc33a40038016011400b8023002e140c0018045062e0a9417b82e905f617bc0eb805c804707ec0364017801601140d6802300da054400b402380460aac1598003001606dc0d6805f039200941fb82f705d200f4026800b146e0edc077833b07b60a4c006c485001a00da012c00b036e147a011c00b036e009428f8022804b0114005802500da054454485851112297c209406d804a055c2fc81b90825008e001804500f6008c17683f7071a0da402ec0ef07b5008e2ca81ad008a002c0db800300f60c5c09d822b00860fdc18382d7064a072401185b100da0e5c017c3b700b9008e2ef8045005e0c9409a83d3004601b62568a368047011401781330086002c01183b70472017201bc08b1941008e022802f0266002c11c8396800700dc04082b70566002c0db81ad05f60ba417b839f0056008c014800b01c62a6c37285c30af6000c059862109d20a4c28f806d090a0e5c1db800d011501b651b806d003a1b2413e80830a6101b628f85a7010a01c2001c0450016000a006c61f00da00341be8333114a24da001c51f0056038c17486e5073e0bec2e1895b0b3610bc54d82f700fa02340448485072e0edc045861f00da000c006cc79090e325a001c37d06660034001408b98fe306c6538bd904520ccc485408991e628dc1e0801d0f7e02161228104810300dc17b802b004600a40228259059a13aa01bc0e300520fdc00580a9073e06dc02281ad00fa2a242bb86750a2e0bb41cb804500fa13ac1b2851f0056002c0548a37076e00dc18a832500bb017425d8a8c80bb31fc6478bd91942058419a890a806f01f42758365076e147c0e3803700ba05e463f4037832600da03ec02b004600a4166406d8976265a02cc35301020f1c07f862e807b001c1cb400d8e5623aa004c57d0a16183c2e88009001a052c0d7400d8b0215f42ba857f05660222004c57d0582142c00481d30c52021403e805880131784285847306960024267826f06990026239832f036217c4006887f060632ec00481110146041c08e815f03e2027c14682eb05e603f433984e7025100362f8857d001a1db41b78667050d003628585f10a1e153c006809f0016028c083810b012a04ac1298468801b143c2f084730a160d0c66b83130be20544259857d0aea15fc19784b1007a01b40778305001a135c1ef855d076e127c4b088f307da04943df406d8a1e15d42be84b11a2621dc03685d10146042c095819d01fa022c2978101091a258a045c1dd025502262ca82190bbe1622041c177024d01ee18b8aa880f301e451989f7105901e6519887480d7054406d405f82a6052c017405b8302065c5bd404b85b2157a024c52113c5010627b85ca806b09b402f402d896e113c249401f821a2342006c3050ca1001e003800d00f20024039819f001a00b425185750b020b940ec400d800e025c00f800d01ca0fdc16f843d07b5003600f802d19ce030c03a8a63000e17e40fe8001001a1e3432c862b0eda1dc41c782710fbe035c1ea401f805a339c061807514c6001c2fc8025001a105c3c68659003e17bc281875d0095007e3b885190002193c04185190eea1da409080dd003d00b6003802d002f0dfc3ce4007800e016c00b4007800e005c0fe84a3045e339c065804109a2082c2a680348083005c117800719ce032c19884a30b5e01040a684cd04ba072416c847d0bc60dac20d4041802e339c03a80c3000e134c0068a2d0736102405c89b900821fdc1d440418cfe1a3408a8a0e806f060462e402183ea02da003c037002e01ac01081550186012403d80410196153400380b9092e020e4ab88f3093e162c2dd86d50dae1a042b986cf06ad010603d8021006e005c035815500820124065854d024210ec19c80b901ba147c48383b716b2040a03dc03701a6005a035c4a3002d019e1e181be8093054425140418122008201bcce7002d008600b807514c6339c06184a3001a00840a481cb006e03dc07a809b081a0b5408f82a7061100de50f8a2d094210242dd86d50d02283c4f18617137100860068a630192339c03a80c3094604fc11786bf0c4a0cdc5168007094210242dd80210daa1a041938abb04ae2732016c0910159005e03d80ad002e13541b24017802e00b405684cd07c1005e0248037005a16c403d80ad0a1616541f78041002e11640a5820700a22a9c168842d076e190c28f81630469010601685b102d203941678517013500de01680ad0b2a01ec3b682b3017e00dc07283f7134a0354020403782a6022413d80c0805b019c02480ad005a0f2422a85af00f6142c2ca84cd0e46138409d829b017210ec216810f006e02d4049815f000e0ce201bc0e1011600da033c0ad0eda00b603d8067015a0aac285802d010605a422b806b017206ba035c0df00d618ec04d80f101de0b5414f83088107019c28f843b050a026c16a837880cf01ec05680670092024406680d10106142c22380df84fe0dc2068c0910e4e142c00b814b00ae02fc0288aa70966219c0d384e902360edc4c981d504f207ac3618535147d020e0b4806b01c200bc12e81530181019e02480ad012201ec28582b3017e) (ReplayFast.packedGroup 6 0x411281610302090c003804f029e05240098083005e14a4076802d0066076451b804b0599004e009800704fa03ac2f24013802e00040c0822902f209fc6034001801e005c024800100ca065c04380b70026020c075828f17ca00640d881c71792027401d802318450066000800f00ca0082009c00100ca06ca000c04f00022e1400b800701ea03bc2f2827d0105002e1fb886d05be14ec1984001800200b401b802d002e090c0078a3f002e090c0168069097628dc06c80a6800300b40d9802f0002003c01b804300260fdc00c800b143d006651c82df063e0c72009c017044e2d8400380e8801f273c01a80070e0a001c01e8413002e090c00d804d0e06026c0848a370b8a006c01a8017048601343818007007a104c04d8389001e17bc14381610032004c09f8389008633d428783770a7a009200cc035002e070c02a80f503162dec1138b60802700642f385ef006a001c01e8413002e090c026809b07121524259801b0e06003c06e81a10ffe01d409f805101ee03d4262833d05b60c24150801280a307642c3857b0a2e009e21d8026801f010c00380eb01d203c40e1829d05b6003a012c5a502c228b425b802500a2308c6018c7d18ee02bc02c4051896e123a00eca1d139608344f94019800e00d400b87050bde166400c85e90b02076407580f5007d0066003803500a21c140f9801b0a86014c00c801c80a701442a18505000e00f42098035002e090c206809b0086006c13f8075003a062402982db06e603a4013c339004d014e18580f9060d01462f78287009b001c13e803d803600d40b785e50bf2174403a8599000e09d41c482370d72082c1a480f701d603d4118837506121b942d98216806b00d400b8049048613644774035806a119c01bc017048601244774035802e012400d8243000e08ec46f8a3706ca12dc0b0815900f205b4620401d858e2a3c00b827f01de020c0c680548037005c1218049005a23bc26a8503000e010c55780370821005e003803d005a006c00b8051155e036c0aa807d006d005e00387cd005a006c01e800700ea014406d806b027e007400b835d121a24e441b8929009a01fc0f6826d00cd005e00e88f30b161db42408939106e005c01a4051805a001c00d80631259013e0248046807b0124003802d007a226a024c245005a08fc00d4047805a00f44774043802a01f2020c4db08e60c22011c10f021a0054011402d88020012011c1a5019e06aa009c1e11459003e0298045061100162f68cc109b2008c1a7813f0bda330426b8cdf0082003c0028a0f125212d4350832906c2285a002c5ed1982008c26b80130bfa00144f180751372012402b400580460d3c09f85ed19ba15ec0ec825519be11d4020800f00263304259859b0af217f422784b50d421aa4351832906c60e14361804702c20d84248802d0a2a144c002804307f6271430b89ec808725fc03a861712f100161be8421008607ac0f780f501d6119422480510776048c002404786c6248430b80751229008e011804719be2272023c00f004617b40208cc109ae23842598cdd0b36011c28888e8808f13dc1ad83990d5a1b143518535030a12d2020c041001e004c2f68cc10966013c1a78075008e135c09f844f1436148c4e486070809013e01188ec808f17b466084d7145501062f685fd13e1008e11f80230bd6337c49c4023847e17b466084d719be24b4007844f00820a842f68cc10966101c2fe8cdf1242004c12a82fd05ea05b449486a30d861aa41b185270c2e2454158890d004606d402140418b22003c2f68cdd0af2337c11f804f125a051402384810f9a09ac0204047882a076c479400f801e095466f823f1265003e12a88e70bda33742bd81d9001e095406989be801f17b412a85fd13d209540098a1307ce185c3408699001d004e2f68cdd0af6095406181d90026017c473401380ba016c2f68cdd0af6030c0ec806d19be17b412a8cdd0af2030c0b685fd0876079c02d857b03b2330411f804709ae0bf415786e1002501b611f88c480bb017402fc23f00b501762f68cdd0af6030c0ec87c30bda330426b85ed19ba15ec06181d90746031402d88f302c217f446788db07ce0e442c7859b04aa330466f88e1089e017417e830305e203bc0b68aef18ca31cc6358bff00b2088c201405d855e00a4370816b187a062c5c0405b8bda330426c85ed19ba15ec06181d919be22742c885fd124215e449c87cd018e09ac48a847b0fce24a448680230902016c27c8ce280b710c4493405787ce107c672405180a205e40bf8b6280a32d840c88bfc809f135c128404d89f202aa021c4f90a7100de0aa854c805f016c5ca817f18c500262ee8008804b0d6c30a84ae8017002c0a6800304ba112c0e44023921a0df449c401b800e24ea00bc9391266144449a400d82ce1842005c00300161f8c431856f058d002e00b82030ef616540d68051001a16b41238455036e0aac39185df00360e7c00586b305be000c196840f12aa07d41e6804f031e161c0d186b480370c6c2a840178006005c00d800702d9005e0fa800b8006015c54f845502d20b1a001c1ad00061dec02880170016003603b8073001a142c0e9400d800201cc03b81f500de1c4a005c1ad0006002c10d858519aa16540038577040615f42c1871b0ef61a1c0218051146e005c1fb806904ee))) (q (q (ReplayFast.packedGroup 4 0x1600780170486182c09f8001096601841be800503d605e426f830318e5002e30584b307ca0c1417f8061147e28b44cc837d036a0016047840a8007001400180070016161c2bd85170021002e002800700160b6c008caab0135002e016800507ee002c001800107b6013c66a8011001e32ec020400b8092005c121802d000a000c00080f901ea002c4774011884a00c2005c1d905e20042002c02d0006005c12180268007000c0788004801318f422d81490599000e027800300020024005800f09b6001c55580eb000e03a40c381c308e611bc0e483f7130a0b5c68083d8801703ac000804f00ea005c12188f3099a12cc2f281c3027e28b44b8881f04ce0262004c04f0af603ac0ec4003817601240588003043a011a001c0b1017a02ec015801500520004272800303b20574071800b08de1624004824a8017001c00584cd0b65002e2de8004800702c423c4001801e005c000818102f20894009800303ea3212001c00f0002060400b8013003208a40bc827f016e301c0768479000206040bc8017045209fc603800f0026006405b804502c2090c00380e9035a28dc0018657001500660fa8a8e8027005c000822902e60604121804900260b1c5fd80ed038603cc00288ee8027005c000822902f2060400981c1016e03bc6034013802e) (ReplayFast.packedGroup 3 0xf9c0b0827f18ad00360018007001a05bc13e400d802e001c001800b008603a40008005155e003c01684db048628dc0b0800d00220c1401f82ff05f201d422f859908e20724144843b1706319c63a8191014a316401c8281065e10b2008c43b18f5003603a802d01422872005c0050002003c1fa84db00860aec005816f03fe053400f4005800a002e003827d0005001600084cd000a08da004c9f3111607b42fb400583fe17e42f2816f00120014153828504c207141a28323049900162698017048616642e881ff0bf20024406816f027e01d400084cd001e002c00b8243000212cc0078a3f145a2664002801d0019)) (q (ReplayFast.packedGroup 1 0x10c26d8a3701d20aec0b0800d085e28fc00882ef04fe0022008c0170486003c0168001001601d40028a3709b60aec0018a1d147e222c0f689cb13e6) (ReplayFast.packedGroup 0 0x13c00080070e09000602480470016001c00280030002003c00b8243005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23452 : (runProg 6 (evenMask 217) (s23452,get4 s23452 0) p23452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h84 h87 h94 h96 h100 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s23452 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5035 u63 63) u78 78) u109 109) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1270 121),(R (R Z5832 u109 109) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7224,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3328⟩,⟨⟨Z268,(R Z5307 u117 117),Z268,Z268⟩,⟨(R u96 Z1641 96),Z6080,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2613,Z7639,Z2613,Z2613⟩,Z3708⟩,⟨⟨Z606,Z5455,Z606,Z606⟩,⟨(R u100 Z1862 100),Z6468,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u62 Z2792 62),(R (R (R Z4118 u63 63) u78 78) u127 127)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R Z5730 u109 109),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z2053 u36 36),Z6814,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2960 121),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5197,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1341,Z5855,Z1341,Z1341⟩,⟨(R u62 Z2362 62),Z7329,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3390⟩,⟨⟨(R u7 Z338 7),(R Z5333 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1712,Z6184,Z1712,Z1712⟩,⟨Z2657,Z7842,Z2657,Z2657⟩,Z3775⟩,⟨⟨(R u7 Z722 7),(R (R Z5480 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,Z6576,Z1897,Z1897⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z4316⟩,⟨⟨Z1046,Z5759,Z1046,Z1046⟩,⟨(R Z2131 u109 109),Z6887,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3022 57),(R Z4927 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5232,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z1398 28),Z5890,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7499,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3524⟩,⟨⟨Z436,Z5379,Z436,Z436⟩,⟨Z1757,Z6268,Z1757,Z1757⟩,(R u20 Z2679 20),Z3825⟩,⟨⟨(R u20 Z875 20),(R (R Z5541 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1959,Z6660,Z1959,Z1959⟩,Z2916,Z4404⟩,⟨⟨Z1103,(R Z5783 u117 117),Z1103,Z1103⟩,⟨Z2200,Z6955,Z2200,Z2200⟩,(R Z3119 u92 92),(R Z4950 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5284 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1498 u94 94),Z6008,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2579,Z7602,Z2579,Z2579⟩,Z3633⟩,⟨⟨(R u76 Z522 76),(R (R Z5407 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1805,Z6404,Z1805,Z1805⟩,Z2729,Z3868⟩,⟨⟨(R u20 Z926 20),(R Z5577 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1996 7),Z6751,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2944 57),(R Z4564 u112 112)⟩,⟨⟨(R u7 Z1143 7),Z5805,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2240,Z7084,Z2240,Z2240⟩,(R u126 Z3198 126),(R (R Z5004 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5039 u78 78) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z7261,Z2310,Z2310⟩,Z3341⟩,⟨⟨Z292,(R (R Z5311 u63 63) u127 127),Z292,Z292⟩,⟨Z1659,Z6100,Z1659,Z1659⟩,⟨Z2625,Z7728,Z2625,Z2625⟩,Z3715⟩,⟨⟨Z621,Z5461,Z621,Z621⟩,⟨(R u100 Z1866 100),Z6484,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 Z2815 126),Z4216⟩,⟨⟨(R u20 Z983 20),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u100 Z2062 100),Z6818,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u121 Z2964 121),(R (R (R Z4672 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5203,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z1349 28),Z5860,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2368 62),Z7342,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3424⟩,⟨⟨Z387,(R (R Z5339 u63 63) u127 127),Z387,Z387⟩,⟨(R u100 Z1740 100),Z6208,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2661,Z7849,Z2661,Z2661⟩,Z3782⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5493 u63 63) u112 112) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6592,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z2881,Z4334⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5768 u112 112),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2159,Z6892,Z2159,Z2159⟩,(R u121 Z3047 121),(R Z4934 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5261 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1449,Z5918,Z1449,Z1449⟩,⟨(R (R Z2478 u16 16) u64 64),Z7520,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3550⟩,⟨⟨(R Z461 u12 12),Z5385,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1779,Z6288,Z1779,Z1779⟩,Z2693,Z3830⟩,⟨⟨Z895,(R (R Z5550 u63 63) u127 127),Z895,Z895⟩,⟨Z1974,Z6680,Z1974,Z1974⟩,Z2925,(R (R Z4418 u63 63) u127 127)⟩,⟨⟨Z1115,(R (R Z5787 u63 63) u127 127),Z1115,Z1115⟩,⟨Z2208,Z6969,Z2208,Z2208⟩,Z3124,(R Z4956 u78 78)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5290 u109 109),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u62 Z1518 62),Z6024,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2585,Z7612,Z2585,Z2585⟩,Z3647⟩,⟨⟨(R Z545 u79 79),(R (R (R Z5414 u63 63) u117 117) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u100 Z1848 100),Z6424,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2740,Z3876⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5581 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2012 71),Z6775,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2948 57),Z4584⟩,⟨⟨(R u7 Z1149 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,Z7113,Z2245,Z2245⟩,(R u126 (R Z3210 u94 94) 126),(R Z5012 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5048 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z1291 28),(R Z5845 u112 112),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2319,Z7281,Z2319,Z2319⟩,Z3373⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5318,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u1 Z1675 1),Z6128,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2635,Z7821,Z2635,Z2635⟩,Z3739⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5466 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u100 Z1870 100),Z6504,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2826,Z4244⟩,⟨⟨(R u28 (R u20 Z987 20) 28),(R Z5747 u117 117),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u57 Z2086 57),Z6837,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z2972 57) 62),Z4700⟩⟩,⟨⟨⟨Z35,Z5208,Z35,Z35⟩,⟨Z1384,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1384,Z1384⟩,⟨Z2402,Z7387,Z2402,Z2402⟩,Z3441⟩,⟨⟨(R u65 Z415 65),Z5367,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1749 100),Z6228,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2665,Z3789⟩,⟨⟨(R u65 Z843 65),Z5500,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z6620,Z1925,Z1925⟩,Z2897,Z4350⟩,⟨⟨Z1076,(R Z5772 u112 112),Z1076,Z1076⟩,⟨Z2183,Z6896,Z2183,Z2183⟩,(R u121 Z3060 121),(R Z4941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5265,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1459,Z5968,Z1459,Z1459⟩,⟨(R u57 Z2512 57),Z7581,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩,⟨⟨(R u76 Z481 76),(R (R Z5390 u109 109) u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1790 u36 36),Z6360,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u100 Z2698 100),Z3854⟩,⟨⟨Z908,(R (R Z5558 u63 63) u127 127),Z908,Z908⟩,⟨(R u7 Z1981 7),Z6695,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2929,(R Z4540 u117 117)⟩,⟨⟨(R Z1126 u94 94),(R Z5794 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2226,Z6980,Z2226,Z2226⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4972 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1565,Z6036,Z1565,Z1565⟩,⟨Z2599,Z7622,Z2599,Z2599⟩,Z3665⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5420,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u100 Z1854 100),Z6436,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u62 Z2777 62),Z3881⟩,⟨⟨(R u20 Z971 20),(R (R Z5586 u63 63) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2019 71),Z6802,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2952 121),(R Z4596 u112 112)⟩,⟨⟨(R Z1206 u32 32),(R (R Z5815 u63 63) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2270 100),Z7165,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3318,(R (R Z5017 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5053 u63 63) u78 78) u117 117) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5850 u112 112),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u62 Z2354 62),Z7290,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3384⟩,⟨⟨(R u71 Z329 71),Z5324,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1698 65),Z6164,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z7828,Z2646,Z2646⟩,Z3759⟩,⟨⟨(R Z678 u16 16),(R Z5474 u112 112),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1885,Z6524,Z1885,Z1885⟩,(R Z2850 u63 63),Z4304⟩,⟨⟨Z1023,(R (R Z5752 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z6866,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4720 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5225,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1391 u92 92),(R Z5869 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),Z7490,(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3501⟩,⟨⟨(R u65 Z424 65),(R (R Z5372 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1753 100),Z6248,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2671,Z3805⟩,⟨⟨(R u65 Z851 65),(R (R Z5507 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z6644,Z1937,Z1937⟩,(R Z2904 u64 64),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z1088,(R (R Z5778 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2189,Z6900,Z2189,Z2189⟩,(R u28 Z3091 28),(R (R Z4945 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5273 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1472,Z5988,Z1472,Z1472⟩,⟨(R u121 Z2542 121),Z7585,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨(R Z515 u12 12),(R Z5400 u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u100 Z1794 100),Z6384,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u100 Z2709 100),Z3861⟩,⟨⟨(R Z912 u84 84),(R Z5570 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u7 Z1990 7),Z6705,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57),Z4554⟩,⟨⟨(R u7 Z1135 7),(R Z5799 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2236,Z7036,Z2236,Z2236⟩,(R u62 Z3193 62),(R Z4976 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5303 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1579 u63 63),Z6056,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2608,Z7626,Z2608,Z2608⟩,Z3690⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5427 u117 117),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u100 Z1858 100),Z6448,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u62 Z2786 62),(R Z4068 u78 78)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),(R (R Z5716 u63 63) u127 127),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z2024,Z6807,Z2024,Z2024⟩,(R u121 Z2956 121),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u57 Z1242 57),(R (R (R (R Z5822 u63 63) u109 109) u112 112) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2278 76),Z7206,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3322,(R (R (R Z5028 u63 63) u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5036 u78 78) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1271 121),(R (R Z5833 u109 109) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2299,Z7225,Z2299,Z2299⟩,Z3333⟩,⟨⟨Z269,(R Z5308 u117 117),Z269,Z269⟩,⟨(R u96 (R u80 Z1642 80) 96),Z6084,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2619,Z7641,Z2619,Z2619⟩,Z3710⟩,⟨⟨Z609,(R Z5456 u109 109),Z609,Z609⟩,⟨(R u100 Z1863 100),Z6472,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u126 Z2809 126),(R (R (R Z4120 u63 63) u78 78) u127 127)⟩,⟨⟨(R u20 Z980 20),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2054,Z6815,Z2054,Z2054⟩,(R u121 Z2961 121),(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5198,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1344 28),(R (R Z5856 u63 63) u127 127),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u62 Z2364 62),Z7330,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3412⟩,⟨⟨(R u7 Z340 7),(R Z5336 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1729,Z6188,Z1729,Z1729⟩,⟨Z2658,Z7844,Z2658,Z2658⟩,Z3776⟩,⟨⟨(R u7 Z723 7),(R Z5483 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1898,Z6580,Z1898,Z1898⟩,(R (R Z2876 u87 87) u127 127),Z4328⟩,⟨⟨Z1047,(R (R Z5760 u63 63) u127 127),Z1047,Z1047⟩,⟨Z2136,Z6888,Z2136,Z2136⟩,(R u57 Z3032 57),(R Z4931 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5233,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5902,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2456,Z7508,Z2456,Z2456⟩,Z3528⟩,⟨⟨Z440,Z5380,Z440,Z440⟩,⟨Z1758,Z6272,Z1758,Z1758⟩,(R u20 Z2681 20),Z3827⟩,⟨⟨(R u20 Z877 20),Z5542,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1971,Z6664,Z1971,Z1971⟩,Z2917,(R Z4408 u117 117)⟩,⟨⟨Z1105,(R Z5784 u117 117),Z1105,Z1105⟩,⟨Z2202,Z6956,Z2202,Z2202⟩,(R Z3120 u92 92),(R (R (R Z4951 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5287 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u62 Z1507 62),Z6012,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2581,Z7603,Z2581,Z2581⟩,Z3642⟩,⟨⟨(R u76 Z523 76),Z5409,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1817,Z6408,Z1817,Z1817⟩,Z2731,Z3873⟩,⟨⟨Z943,Z5578,Z943,Z943⟩,⟨(R u7 Z1997 7),Z6753,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57),(R Z4576 u117 117)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5806 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2241,Z7096,Z2241,Z2241⟩,(R u126 Z3201 126),(R (R Z5005 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5040 u78 78) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,Z7262,Z2313,Z2313⟩,Z3351⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5312 u63 63) u127 127),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u1 Z1663 1),Z6108,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2630,Z7729,Z2630,Z2630⟩,Z3729⟩,⟨⟨Z625,Z5462,Z625,Z625⟩,⟨(R u100 Z1867 100),Z6488,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u126 Z2816 126),(R Z4224 u109 109)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),(R Z5739 u117 117),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u100 Z2068 100),Z6833,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u62 (R u57 Z2966 57) 62),Z4684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5204 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1358,(R (R Z5861 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2391 126),Z7381,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3425⟩,⟨⟨(R u1 Z389 1),Z5363,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u100 Z1741 100),Z6212,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2662,Z7851,Z2662,Z2662⟩,Z3784⟩,⟨⟨(R u1 Z828 1),Z5496,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6596,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z2884,(R Z4340 u109 109)⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R Z5769 u112 112),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2161,Z6893,Z2161,Z2161⟩,(R u121 Z3048 121),(R Z4935 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5262,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1450,Z5930,Z1450,Z1450⟩,⟨(R (R Z2480 u16 16) u64 64),Z7564,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3564⟩,⟨⟨(R u76 Z469 76),Z5387,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1787 u36 36),Z6292,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2694,Z3833⟩,⟨⟨Z897,(R Z5551 u109 109),Z897,Z897⟩,⟨Z1975,Z6684,Z1975,Z1975⟩,Z2926,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z1121,(R (R Z5788 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2217,Z6970,Z2217,Z2217⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4959 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5292 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 Z1519 62),Z6028,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2586,Z7614,Z2586,Z2586⟩,Z3649⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5415,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u100 Z1850 100),Z6428,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2741,Z3877⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),Z6778,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2949 121),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z1182,(R Z5812 u117 117),Z1182,Z1182⟩,⟨Z2248,Z7117,Z2248,Z2248⟩,(R u126 Z3301 126),(R (R Z5014 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5049 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1302 28),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2320,Z7285,Z2320,Z2320⟩,Z3375⟩,⟨⟨(R u7 Z306 7),(R Z5319 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1692 65),Z6136,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,Z7822,Z2637,Z2637⟩,Z3754⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5470,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1871,Z6508,Z1871,Z1871⟩,Z2831,Z4248⟩,⟨⟨(R u28 (R u20 Z988 20) 28),(R Z5748 u117 117),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u57 Z2089 57),Z6838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1388 u92 92),Z5866,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2423,Z7392,Z2423,Z2423⟩,Z3443⟩,⟨⟨(R u65 Z418 65),(R Z5369 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1750 100),Z6232,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2666,Z3799⟩,⟨⟨(R u65 Z845 65),(R (R Z5502 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6628,Z1928,Z1928⟩,(R Z2899 u64 64),(R Z4356 u117 117)⟩,⟨⟨Z1077,(R (R (R Z5773 u63 63) u112 112) u127 127),Z1077,Z1077⟩,⟨Z2185,Z6897,Z2185,Z2185⟩,(R Z3069 u127 127),(R Z4942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5266,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1461,Z5976,Z1461,Z1461⟩,⟨(R u57 Z2518 57),Z7582,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1791,Z6368,Z1791,Z1791⟩,(R u100 Z2700 100),Z3858⟩,⟨⟨Z909,(R (R Z5562 u109 109) u117 117),Z909,Z909⟩,⟨(R u7 Z1984 7),Z6696,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2930,Z4544⟩,⟨⟨(R Z1127 u94 94),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2230,Z6988,Z2230,Z2230⟩,(R u62 Z3181 62),(R Z4973 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5299 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1574 u32 32),Z6040,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2602,Z7623,Z2602,Z2602⟩,Z3668⟩,⟨⟨(R u76 Z581 76),Z5422,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u100 Z1855 100),Z6440,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u62 Z2780 62),(R Z4056 u78 78)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),(R Z5710 u112 112),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u71 Z2021 71),Z6803,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2953 121),Z4614⟩,⟨⟨(R u96 Z1223 96),(R (R Z5816 u63 63) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u76 Z2272 76),Z7185,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3319,(R Z5018 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5054 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5851 u63 63) u112 112) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 Z2356 62),Z7292,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3385⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),Z5325,(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,⟨(R u65 Z1700 65),Z6168,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7830,Z2649,Z2649⟩,Z3760⟩,⟨⟨(R u7 Z716 7),Z5476,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1888,Z6528,Z1888,Z1888⟩,(R Z2851 u63 63),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z1032,Z5755,Z1032,Z1032⟩,⟨(R u121 Z2119 121),Z6878,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3018,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5229,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1392 u92 92),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),Z7492,(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127)⟩,Z3503⟩,⟨⟨(R u65 Z427 65),Z5373,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u100 Z1754 100),Z6252,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u20 Z2673 20),Z3806⟩,⟨⟨(R u65 Z853 65),(R (R Z5508 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1949,Z6648,Z1949,Z1949⟩,Z2910,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z1098,Z5780,Z1098,Z1098⟩,⟨Z2194,Z6915,Z2194,Z2194⟩,(R Z3092 u64 64),(R Z4947 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5274,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1495 u94 94),Z5996,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2547 121),Z7586,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3612⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5402 u63 63) u112 112) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u100 Z1796 100),Z6392,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2714 u84 84),Z3862⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5571 u63 63) u112 112) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z6708,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57),Z4556⟩,⟨⟨(R u7 Z1137 7),(R Z5800 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2237,Z7051,Z2237,Z2237⟩,(R (R u62 Z3194 62) u64 64),(R Z4977 u78 78)⟩⟩,⟨⟨⟨Z247,Z5304,Z247,Z247⟩,⟨(R u96 Z1580 96),Z6060,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2610,Z7627,Z2610,Z2610⟩,Z3691⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5429,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u100 Z1859 100),Z6452,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u62 Z2787 62),(R Z4084 u78 78)⟩,⟨⟨(R u20 Z976 20),(R Z5717 u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2030,Z6809,Z2030,Z2030⟩,(R u121 Z2957 121),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2282 100),Z7213,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3323,(R (R Z5030 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5037 u78 78) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2304,Z7236,Z2304,Z2304⟩,Z3335⟩,⟨⟨Z270,(R (R (R Z5309 u63 63) u117 117) u127 127),Z270,Z270⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6092,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z2620,Z7703,Z2620,Z2620⟩,Z3712⟩,⟨⟨Z615,(R Z5457 u112 112),Z615,Z615⟩,⟨(R u100 Z1864 100),Z6476,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u126 Z2812 126),Z4196⟩,⟨⟨(R u28 (R u20 Z981 20) 28),(R (R Z5734 u112 112) u117 117),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R Z2055 u36 36),Z6816,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2962 121),(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5199,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1346 28),(R Z5857 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2365 62),Z7337,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3415⟩,⟨⟨(R u7 Z341 7),Z5337,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1735 u36 36),Z6192,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2659,Z7845,Z2659,Z2659⟩,Z3778⟩,⟨⟨(R u7 Z725 7),(R (R Z5484 u109 109) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1919 u109 109),Z6584,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z4330⟩,⟨⟨Z1049,(R Z5766 u109 109),Z1049,Z1049⟩,⟨Z2145,Z6889,Z2145,Z2145⟩,(R u57 Z3033 57),(R Z4932 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5234 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5906,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2459,Z7510,Z2459,Z2459⟩,Z3531⟩,⟨⟨Z447,(R (R Z5381 u63 63) u127 127),Z447,Z447⟩,⟨Z1763,Z6276,Z1763,Z1763⟩,(R u20 Z2684 20),Z3828⟩,⟨⟨(R u20 Z879 20),(R Z5544 u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1972,Z6668,Z1972,Z1972⟩,Z2922,Z4412⟩,⟨⟨Z1108,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1108,Z1108⟩,⟨Z2206,Z6957,Z2206,Z2206⟩,(R Z3121 u92 92),(R Z4952 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5288 u109 109) u117 117),Z141,Z141⟩,⟨(R u62 Z1509 62),Z6016,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2582,Z7608,Z2582,Z2582⟩,Z3644⟩,⟨⟨(R u76 Z529 76),Z5410,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u100 Z1846 100),Z6416,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2732,Z3874⟩,⟨⟨Z958,Z5579,Z958,Z958⟩,⟨(R u71 Z2007 71),Z6760,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57),Z4580⟩,⟨⟨(R u7 Z1146 7),Z5808,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,Z7105,Z2242,Z2242⟩,(R u126 Z3202 126),(R Z5010 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z5041 u63 63) u78 78) u112 112) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1280 121),(R Z5841 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,Z7263,Z2316,Z2316⟩,Z3352⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5313,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u1 Z1666 1),Z6120,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z7732,Z2632,Z2632⟩,Z3733⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5463 u63 63) u127 127),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u100 Z1868 100),Z6492,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u126 Z2818 126),Z4236⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z5740,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R (R Z2080 u72 72) u112 112),Z6835,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5206,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1378,(R (R Z5862 u63 63) u127 127),Z1378,Z1378⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z7383,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3427⟩,⟨⟨(R u1 Z392 1),Z5364,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1743,Z6216,Z1743,Z1743⟩,Z2663,Z3786⟩,⟨⟨(R u1 Z830 1),(R (R Z5498 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6600,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z2885,(R Z4344 u112 112)⟩,⟨⟨(R Z1074 u117 117),(R (R Z5770 u112 112) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2162,Z6894,Z2162,Z2162⟩,(R u121 Z3058 121),(R (R (R Z4936 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5263,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1455,Z5956,Z1455,Z1455⟩,⟨Z2507,Z7567,Z2507,Z2507⟩,Z3566⟩,⟨⟨(R u76 Z470 76),Z5388,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1788 u36 36),Z6352,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u100 Z2695 100),Z3835⟩,⟨⟨Z899,(R Z5552 u112 112),Z899,Z899⟩,⟨Z1976,Z6688,Z1976,Z1976⟩,Z2927,Z4516⟩,⟨⟨(R Z1123 u94 94),(R Z5790 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2219,Z6976,Z2219,Z2219⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4965 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5294 u112 112) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 Z1520 62),Z6030,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2589,Z7615,Z2589,Z2589⟩,Z3651⟩,⟨⟨(R u76 Z574 76),(R (R Z5416 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u100 Z1851 100),Z6432,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2772,Z3878⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5584,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2016 71),Z6793,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2950 121),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨(R u20 Z1195 20),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2254,Z7156,Z2254,Z2254⟩,(R u126 (R u96 Z3303 96) 126),(R Z5015 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5050 u63 63) u78 78) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1313,(R (R Z5848 u112 112) u117 117),Z1313,Z1313⟩,⟨Z2348,Z7287,Z2348,Z2348⟩,Z3380⟩,⟨⟨(R u7 Z317 7),Z5321,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1694 65),Z6144,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,Z7825,Z2643,Z2643⟩,Z3756⟩,⟨⟨Z657,(R (R Z5472 u63 63) u127 127),Z657,Z657⟩,⟨Z1876,Z6512,Z1876,Z1876⟩,Z2832,Z4256⟩,⟨⟨(R u20 Z989 20),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u57 Z2095 57),Z6854,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5219,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1389 u92 92),(R (R Z5867 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2425 u63 63),Z7393,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3447⟩,⟨⟨(R u65 Z421 65),Z5370,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u100 Z1751 100),Z6240,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2667,Z3801⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,Z6632,Z1931,Z1931⟩,(R Z2900 u64 64),Z4360⟩,⟨⟨Z1079,(R Z5775 u117 117),Z1079,Z1079⟩,⟨Z2186,Z6898,Z2186,Z2186⟩,Z3071,(R Z4943 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5267 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1464,Z5980,Z1464,Z1464⟩,⟨(R u121 Z2535 121),Z7583,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3608⟩,⟨⟨(R Z491 u78 78),(R Z5397 u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u100 Z1792 100),Z6376,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u100 Z2704 100),Z3859⟩,⟨⟨Z910,(R Z5563 u109 109),Z910,Z910⟩,⟨(R u7 Z1986 7),Z6700,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2933 57),Z4548⟩,⟨⟨(R Z1128 u94 94),(R Z5796 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2232,Z6990,Z2232,Z2232⟩,(R u62 Z3191 62),(R Z4974 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5301,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1577 u32 32) u63 63),Z6048,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2605,Z7624,Z2605,Z2605⟩,Z3677⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5423 u109 109),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u100 Z1856 100),Z6443,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u62 Z2781 62),(R Z4062 u78 78)⟩,⟨⟨(R u20 Z973 20),(R Z5713 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2022 71),Z6804,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2954 121),Z4616⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R Z5817 u109 109) u112 112),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u100 Z2276 100),Z7186,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3320,(R Z5019 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5055 u63 63) u78 78) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1339 u94 94),(R (R (R Z5852 u63 63) u112 112) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 Z2358 62),Z7321,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3386⟩,⟨⟨(R u7 Z335 7),(R (R Z5326 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1701 65),Z6172,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z7835,Z2652,Z2652⟩,Z3762⟩,⟨⟨(R u7 Z719 7),Z5478,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1893,Z6532,Z1893,Z1893⟩,Z2857,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨Z1038,(R Z5757 u117 117),Z1038,Z1038⟩,⟨(R u121 Z2123 121),Z6884,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3020 57),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5230,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1393,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1393,Z1393⟩,⟨(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),Z7497,(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127)⟩,Z3519⟩,⟨⟨(R u65 Z428 65),(R Z5375 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1755,Z6260,Z1755,Z1755⟩,(R u20 Z2675 20),Z3823⟩,⟨⟨Z859,(R Z5534 u109 109),Z859,Z859⟩,⟨Z1954,Z6652,Z1954,Z1954⟩,Z2911,Z4380⟩,⟨⟨Z1101,Z5781,Z1101,Z1101⟩,⟨Z2196,Z6920,Z2196,Z2196⟩,Z3105,(R (R Z4948 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5275,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1496 u94 94),Z6000,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2548 121),Z7587,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨(R Z518 u12 12),Z5405,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u100 Z1797 100),Z6395,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2722,Z3863⟩,⟨⟨(R Z914 u84 84),Z5575,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u7 Z1993 7),Z6712,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2942 57),(R Z4560 u109 109)⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z5801 u63 63) u112 112) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2238,Z7066,Z2238,Z2238⟩,(R u126 Z3195 126),(R (R (R Z4978 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z259,Z5305,Z259,Z259⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6068,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2611,Z7630,Z2611,Z2611⟩,Z3696⟩,⟨⟨Z599,(R (R Z5430 u63 63) u127 127),Z599,Z599⟩,⟨(R u100 Z1860 100),Z6460,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u62 Z2789 62),(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R u20 Z977 20),Z5723,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2044,Z6812,Z2044,Z2044⟩,(R u121 Z2958 121),(R Z4640 u109 109)⟩,⟨⟨(R u121 Z1265 121),(R (R Z5828 u109 109) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7216,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3324,(R (R (R Z5032 u78 78) u109 109) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5038 u78 78) u112 112) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1276 121),(R Z5835 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,Z7246,Z2308,Z2308⟩,Z3337⟩,⟨⟨Z271,Z5310,Z271,Z271⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6096,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2623,Z7723,Z2623,Z2623⟩,Z3713⟩,⟨⟨Z620,Z5459,Z620,Z620⟩,⟨(R u100 Z1865 100),Z6480,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u126 Z2813 126),Z4200⟩,⟨⟨(R u20 Z982 20),(R Z5736 u112 112),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u100 Z2057 100),Z6817,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2963 121),(R (R (R Z4670 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5201 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z1347 28),(R Z5858 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2367 62),Z7339,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3422⟩,⟨⟨(R u7 Z344 7),Z5338,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u100 Z1739 100),Z6200,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2660,Z7848,Z2660,Z2660⟩,Z3780⟩,⟨⟨Z811,(R (R (R Z5487 u63 63) u109 109) u127 127),Z811,Z811⟩,⟨(R Z1920 u117 117),Z6588,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2878,Z4332⟩,⟨⟨Z1054,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1054,Z1054⟩,⟨Z2157,Z6890,Z2157,Z2157⟩,(R u121 Z3046 121),(R (R Z4933 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5258,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1447,Z5910,Z1447,Z1447⟩,⟨(R (R Z2477 u16 16) u64 64),Z7518,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3534⟩,⟨⟨Z459,(R Z5383 u112 112),Z459,Z459⟩,⟨Z1765,Z6284,Z1765,Z1765⟩,(R Z2687 u36 36),Z3829⟩,⟨⟨Z882,Z5549,Z882,Z882⟩,⟨Z1973,Z6672,Z1973,Z1973⟩,Z2923,Z4416⟩,⟨⟨Z1114,Z5786,Z1114,Z1114⟩,⟨Z2207,Z6960,Z2207,Z2207⟩,(R Z3123 u92 92),(R Z4955 u78 78)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5289 u109 109),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u62 Z1510 62),Z6020,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2584,Z7609,Z2584,Z2584⟩,Z3645⟩,⟨⟨Z535,(R (R Z5411 u63 63) u127 127),Z535,Z535⟩,⟨(R u100 Z1847 100),Z6420,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2735,Z3875⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5580 u63 63) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2010 71),Z6761,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57),Z4582⟩,⟨⟨(R u7 Z1148 7),Z5809,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z7107,Z2243,Z2243⟩,(R u126 Z3207 126),(R (R (R Z5011 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5046 u63 63) u78 78) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1288,(R (R (R Z5842 u63 63) u112 112) u127 127),Z1288,Z1288⟩,⟨Z2318,Z7276,Z2318,Z2318⟩,Z3372⟩,⟨⟨(R Z296 u72 72),Z5317,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u1 Z1672 1),Z6124,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,Z7817,Z2634,Z2634⟩,Z3735⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z5464,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u100 Z1869 100),Z6500,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2825,(R Z4240 u117 117)⟩,⟨⟨(R u20 Z986 20),(R (R Z5746 u63 63) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2083,Z6836,Z2083,Z2083⟩,(R u62 (R u57 Z2971 57) 62),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5207 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1381,(R Z5864 u117 117),Z1381,Z1381⟩,⟨Z2401,Z7384,Z2401,Z2401⟩,Z3430⟩,⟨⟨(R u1 Z398 1),(R Z5366 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1746,Z6224,Z1746,Z1746⟩,Z2664,Z3787⟩,⟨⟨(R u65 Z840 65),(R Z5499 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6604,Z1924,Z1924⟩,Z2888,Z4348⟩,⟨⟨(R (R Z1075 u87 87) u117 117),(R Z5771 u112 112),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2167,Z6895,Z2167,Z2167⟩,(R u121 Z3059 121),(R Z4937 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5264 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1458,Z5964,Z1458,Z1458⟩,⟨(R u57 Z2509 57),Z7580,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩,⟨⟨(R u76 Z480 76),(R (R Z5389 u63 63) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1789 u36 36),Z6356,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2697,Z3837⟩,⟨⟨Z907,Z5557,Z907,Z907⟩,⟨Z1977,Z6692,Z1977,Z1977⟩,Z2928,(R Z4524 u109 109)⟩,⟨⟨(R Z1124 u94 94),(R (R Z5792 u109 109) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2223,Z6978,Z2223,Z2223⟩,(R u62 (R u57 Z3131 57) 62),(R Z4969 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5296 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1553,Z6032,Z1553,Z1553⟩,⟨Z2590,Z7621,Z2590,Z2590⟩,Z3663⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5417 u63 63) u127 127),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u100 Z1852 100),Z6435,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u62 Z2774 62),Z3879⟩,⟨⟨(R Z969 u87 87),(R (R Z5585 u63 63) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2018 71),Z6795,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2951 121),(R Z4594 u112 112)⟩,⟨⟨(R u20 Z1201 20),Z5814,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R (R Z2267 u12 12) u36 36),Z7158,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u126 (R u96 Z3305 96) 126),(R Z5016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5052 u78 78) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1322,(R (R (R (R Z5849 u63 63) u112 112) u117 117) u127 127),Z1322,Z1322⟩,⟨(R u62 Z2351 62),Z7288,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3382⟩,⟨⟨(R u71 Z326 71),Z5322,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1695 65),Z6148,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2645,Z7826,Z2645,Z2645⟩,Z3757⟩,⟨⟨Z658,(R Z5473 u109 109),Z658,Z658⟩,⟨Z1879,Z6516,Z1879,Z1879⟩,(R Z2849 u63 63),Z4292⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z5750,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u121 Z2112 121),Z6865,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5221 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1390 u92 92),(R (R Z5868 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2427 u63 63),Z7394,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3456⟩,⟨⟨(R u65 Z422 65),Z5371,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1752 100),Z6244,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u20 Z2670 20),Z3803⟩,⟨⟨(R u65 Z849 65),Z5506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1936,Z6636,Z1936,Z1936⟩,(R Z2902 u64 64),Z4362⟩,⟨⟨Z1082,Z5777,Z1082,Z1082⟩,⟨Z2188,Z6899,Z2188,Z2188⟩,(R u28 Z3081 28),(R (R Z4944 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5271,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1469,Z5984,Z1469,Z1469⟩,⟨(R u121 Z2541 121),Z7584,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩,⟨⟨(R Z514 u12 12),(R Z5398 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u100 Z1793 100),Z6380,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u100 Z2706 100),Z3860⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1987 7),Z6704,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2938 57),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5798 u112 112) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,Z7020,Z2233,Z2233⟩,(R u62 Z3192 62),(R (R Z4975 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5302 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1578 u32 32) u63 63),Z6052,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2607,Z7625,Z2607,Z2607⟩,Z3689⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5426,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u100 Z1857 100),Z6444,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u62 Z2783 62),(R Z4064 u78 78)⟩,⟨⟨(R u20 Z974 20),Z5715,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2023 71),Z6806,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2955 121),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z1235,(R (R Z5821 u109 109) u112 112),Z1235,Z1235⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7202,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3321,(R (R Z5022 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5056 u63 63) u78 78) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5854,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 Z2360 62),Z7328,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3388⟩,⟨⟨(R u7 Z337 7),Z5331,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1706,Z6180,Z1706,Z1706⟩,⟨Z2655,Z7838,Z2655,Z2655⟩,Z3763⟩,⟨⟨(R u7 Z720 7),Z5479,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1894,Z6572,Z1894,Z1894⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4313⟩,⟨⟨Z1044,Z5758,Z1044,Z1044⟩,⟨(R u121 Z2125 121),Z6885,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3021 57),(R Z4922 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5231 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 (R u20 Z1396 20) 28),(R (R Z5872 u63 63) u127 127),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z7498,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3522⟩,⟨⟨(R u65 Z431 65),Z5377,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1756,Z6264,Z1756,Z1756⟩,Z2677,Z3824⟩,⟨⟨Z864,Z5540,Z864,Z864⟩,⟨Z1957,Z6656,Z1957,Z1957⟩,Z2914,(R Z4392 u109 109)⟩,⟨⟨Z1102,(R (R Z5782 u63 63) u127 127),Z1102,Z1102⟩,⟨Z2198,Z6931,Z2198,Z2198⟩,Z3118,(R Z4949 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5276 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1497 u94 94),Z6004,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2560,Z7601,Z2560,Z2560⟩,Z3620⟩,⟨⟨Z519,Z5406,Z519,Z519⟩,⟨(R u100 Z1799 100),Z6400,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2723,Z3866⟩,⟨⟨(R Z916 u84 84),(R (R Z5576 u63 63) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u7 Z1995 7),Z6713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2943 57),(R Z4562 u112 112)⟩,⟨⟨(R u7 Z1141 7),Z5802,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2239,Z7067,Z2239,Z2239⟩,(R u126 Z3197 126),(R Z5002 u78 78)⟩⟩,⟨⟨⟨Z267,(R (R Z5306 u63 63) u127 127),Z267,Z267⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6076,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2612,Z7632,Z2612,Z2612⟩,Z3707⟩,⟨⟨Z602,Z5454,Z602,Z602⟩,⟨(R u100 Z1861 100),Z6464,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u62 Z2790 62),(R Z4112 u78 78)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R (R Z5724 u63 63) u127 127),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z2052 u36 36),Z6813,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2959 121),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u121 Z1268 121),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2284 76),Z7223,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3326,(R (R Z5034 u78 78) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23452 ok23452)
