import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s34908 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060024331) (lf 90117) (lf 90117)) (node (lf 1008911880453062800) (lf 131953878499352) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436465223) (lf 981884782378696758) (lf 5436465223) (lf 5436465223)) (node (lf 16175177933) (lf 134706147213380) (lf 16175177933) (lf 16175177933))) (node (node (lf 1138699) (lf 116557292929064) (lf 1138699) (lf 1138699)) (node (lf 837765199746654346) (lf 11544002666) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 122610110882003) (lf 981901279884951636) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147447) (lf 8781343810401557757964) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 126456320278539) (lf 10805715085) (lf 10805715085)) (node (lf 837769598262853778) (lf 131952938975272) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832803997) (lf 1008923971389489238) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 972878684648833046) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 123152416636939) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 126456320852070) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 1103472078725873686) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490133) (lf 118759604551748) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597573) (lf 116557292929048) (lf 1597573) (lf 1597573)) (node (lf 6778298403) (lf 112158239719448) (lf 6778298403) (lf 6778298403)) (node (lf 62128917192783) (lf 131954281758832) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 7453115184498247565320) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112711552868493) (lf 12886310919) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 117660227698774) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 119859653197914) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1941725) (lf 8560181039900245147660) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 126456723202150) (lf 12013723795) (lf 12013723795)) (node (lf 12282388647) (lf 126456320278568) (lf 12282388647) (lf 12282388647)) (node (lf 123710025162959) (lf 1035953266674679908) (lf 123710025162959) (lf 123710025162959)) (node (lf 3408169) (lf 7453250305681208459296) (lf 3408169) (lf 3408169))) (node (node (lf 88521223397525) (lf 112160655638552) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503843527) (lf 963886880033259604) (lf 15503843527) (lf 15503843527)) (node (lf 61029808136231) (lf 1103478676466827296) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 1044953873154637912) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409392645) (lf 10469310475) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1026943867054456856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698602707) (lf 116560715661396) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107241) (lf 101164197117960) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 647179) (lf 102266796302390) (lf 647179) (lf 647179)) (node (lf 1433767) (lf 131954281513072) (lf 1433767) (lf 1433767)) (node (lf 12691900407449987498008) (lf 12885885034) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3514795) (lf 738671708118220820) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 112157300195339) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 112158239719464) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 134699301863432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522871) (lf 101166076264484) (lf 3522871) (lf 3522871))) (node (node (lf 6375612447) (lf 123151745089560) (lf 6375612447) (lf 6375612447)) (node (lf 58829040083011) (lf 11543707754) (lf 58829040083011) (lf 58829040083011)) (node (lf 135805726941351) (lf 1103475378334548006) (lf 135805726941351) (lf 135805726941351)) (lf 3359083))) (node (node (node (lf 319495) (lf 123155772432480) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 112160655638568) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510599237781) (lf 1035951072080609376) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023669) (lf 6493920523659648335884) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 12886425735) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 1026940572277702746) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 963886876543598676) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 1044916484390289428) (lf 3260687) (lf 3260687))) (node (node (lf 963857191810515078) (lf 1008923973604081750) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864793395251757214) (lf 125352379449384) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 6778806339) (lf 1103503963892465676) (lf 6778806339) (lf 6778806339)) (node (lf 3244363) (lf 7453277332776530870314) (lf 3244363) (lf 3244363))) (node (node (lf 1297054836638023696) (lf 105565330522136) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 42336231399437) (lf 1008911881861857334) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642341) (lf 1103490772168654896) (lf 66528037642341) (lf 66528037642341)) (lf 3424627)))) (node (node (node (node (lf 155655) (lf 2684551175) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 117660629778456) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 1026920778652483638) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 1103512763877933126) (lf 15906480301) (lf 15906480301))) (node (node (lf 614411) (lf 119855827861544) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 105565331357750) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653084887) (lf 116561118314580) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023655) (lf 7453223273088327909388) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 131953878499339) (lf 11879587985) (lf 11879587985)) (node (lf 303125) (lf 963870381587218472) (lf 303125) (lf 303125)) (node (lf 53332690034775) (lf 8855464093750886432854) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 891795194289618966) (lf 3211553) (lf 3211553))) (node (node (lf 120407194837147) (lf 123153356161035) (lf 120407194837147) (lf 120407194837147)) (node (lf 11953868503918561476612) (lf 112163072344140) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130307766132901) (lf 134700241289238) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227993) (lf 108863999836230) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1204363) (lf 119855827861528) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 1035944469373550616) (lf 125905692565637) (lf 125905692565637)) (node (lf 101553901350691461298487312) (lf 981896881435787340) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040911055) (lf 7305586267904576503816) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552966797) (lf 116559775957003) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 126456320720998) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 1035951072483262560) (lf 1777753) (lf 1777753)) (node (lf 2023647) (lf 8560289126291302236172) (lf 2023647) (lf 2023647))) (node (node (lf 7748434236364146507923) (lf 12886040682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577388695) (lf 112163071557672) (lf 16577388695) (lf 16577388695)) (node (lf 122610245099727) (lf 131949449314410) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309867) (lf 972878685319921696) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230797) (lf 125354795368472) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564253833) (lf 1008923975818674262) (lf 14564253833) (lf 14564253833)) (node (lf 128108608643271) (lf 1103509462792863776) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490145) (lf 1071984267011932264) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 100066028216374) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 123153356161048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698569875) (lf 1008923976758198358) (lf 14698569875) (lf 14698569875)) (node (lf 132507124990184) (lf 972878683709308936) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81605370723245044590002182) (lf 105565331218486) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695688745) (lf 112160655884364) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101272277) (lf 963882478497087564) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 828755799856988180) (lf 3227913) (lf 3227913))) (node (node (lf 30238650343447) (lf 963886877550231636) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953542815) (lf 1035944469373550632) (lf 12953542815) (lf 12953542815)) (node (lf 123710025212121) (lf 1103512759717183496) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195205) (lf 828755801064947750) (lf 3195205) (lf 3195205))) (node (node (lf 10805829787) (lf 131948911853592) (lf 10805829787) (lf 10805829787)) (node (lf 99740291179273090748661770) (lf 963872587053187126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394278) (lf 1103490771497566246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506539))) (node (node (node (lf 1368199) (lf 10469851147) (lf 1368199) (lf 1368199)) (node (lf 57727112224777) (lf 10469851176) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269653364884) (lf 125356808683620) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023651) (lf 7453151215494289850380) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 116560715481099) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 123155772162144) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253867162) (lf 8486511196778003169364) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 8560289130689348747284) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 117656804851798) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288670369) (lf 131949449314344) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 1103469879568367636) (lf 6913024035) (lf 6913024035)) (node (lf 3457357) (lf 909820588586516522) (lf 3457357) (lf 3457357))) (node (node (lf 106113677910173) (lf 1008906378532012056) (lf 106113677910173) (lf 106113677910173)) (node (lf 1495237412451287052) (lf 1080969475899916342) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13282160193960349040680) (lf 1103509463866605616) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 100064618266648) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 12885770264) (lf 15235063971) (lf 15235063971)) (node (lf 7449862223) (lf 112163072458828) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929871) (lf 134705073340496) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1663115) (lf 123151745089547) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 1008906382558887990) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804250415255) (lf 1008923977160851542) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 7453277316283856453644) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 116561118134283) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759362289702) (lf 100063611633704) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 105784551419033653416149022) (lf 1080983765390327898) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 1044917583902015510) (lf 3195173) (lf 3195173))) (node (node (lf 120407194820755) (lf 126452897874022) (lf 120407194820755) (lf 120407194820755)) (node (lf 56630687948871) (lf 123158188621920) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099008066820260004) (lf 1103503964563554326) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391835) (lf 1071965575314260038) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 125353654517784) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 1026938369496236056) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839167571) (lf 112162669150284) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 828752500516749320) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980976582794) (lf 123156845821963) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 112163072213068) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 1035953271506518116) (lf 66526963769431) (lf 66526963769431)) (node (lf 3187075) (lf 6051225691885624573972) (lf 3187075) (lf 3187075))) (node (node (lf 5704458261) (lf 12886007928) (lf 5704458261) (lf 5704458261)) (node (lf 12886417590) (lf 123158187999272) (lf 12886417590) (lf 12886417590)) (node (lf 14967070879) (lf 1103469878763061256) (lf 14967070879) (lf 14967070879)) (node (lf 3244337) (lf 828753601907441700) (lf 3244337) (lf 3244337))) (node (node (lf 720662262378037388) (lf 10469965848) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14497136776) (lf 1026940573351444570) (lf 14497136776) (lf 14497136776)) (node (lf 131407277777063) (lf 134702523777060) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424613) (lf 8560199086184591867974) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074084997) (lf 12886179979) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1080990361923141656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734814781461) (lf 1080981570796257366) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506990739632) (lf 8191246156226359771144) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1433745) (lf 981884783385329718) (lf 1433745) (lf 1433745)) (node (lf 1369155862660497424) (lf 1026937273742819412) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232909840411) (lf 1026932873280389196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 909828289731313684) (lf 3178765) (lf 3178765))) (node (node (lf 84023517438318590189256710) (lf 1026937269984591883) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581215) (lf 1080981565829988392) (lf 1581215) (lf 1581215)) (node (lf 123709958095064) (lf 1103472078054785036) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162439) (lf 101166210383910) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 112161729380376) (lf 10671579287) (lf 10671579287)) (node (lf 8043708269824413548682) (lf 1035930181091246134) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 1103503965637296166) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935))) (node (node (node (lf 22541666164741) (lf 10470088824) (lf 22541666164741) (lf 22541666164741)) (node (lf 1400875) (lf 12483657884) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 126456320426086) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 8559955859918876213260) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 119859250413575) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 126454307160166) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 8855464092651374805076) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 828753600967917590) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233367) (lf 1080983764853276683) (lf 48930482233367) (lf 48930482233367)) (node (lf 5033730115) (lf 100067101835318) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 134702523645972) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 891813893100847152) (lf 3244369) (lf 3244369))) (node (node (lf 123705863938193) (lf 100063611633688) (lf 123705863938193) (lf 123705863938193)) (node (lf 129757137707210) (lf 954863184614424630) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175145189) (lf 134703731900490) (lf 16175145189) (lf 16175145189)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 12885098503) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 1008918473160097816) (lf 12013887651) (lf 12013887651)) (node (lf 14966972615) (lf 123158188736608) (lf 14966972615) (lf 14966972615)) (node (lf 13503521126143666995246) (lf 1103512765085892696) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9887797105876965343236) (lf 9060679720) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 100066028093494) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 1080981571198910550) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161176) (lf 909828289194442764) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403094675) (lf 123158187999243) (lf 10403094675) (lf 10403094675)) (node (lf 12416639143) (lf 117660227125288) (lf 12416639143) (lf 12416639143)) (node (lf 123710025195735) (lf 8855473106447699329120) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227943) (lf 1044936278955327514) (lf 3227943) (lf 3227943))) (node (node (lf 8043492070650799079562) (lf 10469310488) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821735768159698950) (lf 131954281644144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 134702523695130) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162463) (lf 1044946176573243466) (lf 3162463) (lf 3162463)))) (node (node (node (lf 872488965) (lf 131948911722507) (lf 872488965) (lf 872488965)) (node (lf 30239321546787) (lf 117655797940248) (lf 30239321546787) (lf 30239321546787)) (node (lf 14430150867) (lf 981901279482298452) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662138960) (lf 8560036922513145774088) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 385041) (lf 131952938975243) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 123158188490848) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 126456722964582) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 828752501322055700) (lf 3260675) (lf 3260675))) (node (node (lf 85771907383428) (lf 954875280248963148) (lf 85771907383428) (lf 85771907383428)) (node (lf 1573049) (lf 131954281152552) (lf 1573049) (lf 1573049)) (node (lf 1843297) (lf 1103478674856214536) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 828759099465662500) (lf 3473717) (lf 3473717))) (node (node (lf 990879889489035404) (lf 112155286634520) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 1080989266438127716) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 1103500666968145956) (lf 131407143526599) (lf 131407143526599)) (lf 3408231))) (node (node (node (lf 738671712145571973) (lf 116558702665812) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 26940786663461) (lf 11544002600) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544182333624451366932) (lf 119859250544730) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 811091) (lf 5903624713299868942348) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 1035927978913873974) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 116558702510164) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558295504352788506) (lf 1080976068808933452) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 1044936278552674324) (lf 3326221) (lf 3326221))) (node (node (lf 100615985488019) (lf 1080980466318344203) (lf 100615985488019) (lf 100615985488019)) (node (lf 1532079) (lf 1080987063388209192) (lf 1532079) (lf 1532079)) (node (lf 123709823844512) (lf 134699570200588) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293511) (lf 972878685722574886) (lf 3293511) (lf 3293511))) (node (node (lf 14966579351) (lf 125355869110296) (lf 14966579351) (lf 14966579351)) (node (lf 981897982089117834) (lf 918839889314283574) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 57731273498665) (lf 134702523826218) (lf 57731273498665) (lf 57731273498665)) (lf 3457393))) (node (node (node (lf 9740061023700435124228) (lf 12483387432) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 119858311430234) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232641372183) (lf 1026932878112227404) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007253) (lf 8559964867118130970636) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 123157785346059) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 12483657768) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 1080980466855444564) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 101165136642070) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 1026943867054456843) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624729795) (lf 117660227829846) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 1103503964429336596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375445) (lf 1044936280431722544) (lf 3375445) (lf 3375445))) (node (node (lf 1008894837821505680) (lf 117660227125272) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1062970472097464460) (lf 963870382929657910) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1630363545429098538) (lf 134705745166440) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 12483387399) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 12483231768) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 1008906380142968886) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 134703462613062) (lf 16175177901) (lf 16175177901))) (node (node (lf 106507) (lf 116553870016523) (lf 106507) (lf 106507)) (node (lf 837764100167843978) (lf 131952939335792) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119311441748167) (lf 1008922877649223764) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 828750301761896460) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 126456320581734) (lf 11879456909) (lf 11879456909)) (node (lf 417829) (lf 11543707688) (lf 417829) (lf 417829)) (node (lf 14832738461) (lf 8855446079352376918102) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 999900282413105174) (lf 3277083) (lf 3277083))) (node (node (lf 1270031589404983306) (lf 1080987064931844192) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1017928978064261315) (lf 12483657834) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1603338648727093284) (lf 1103473178237517846) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3539285) (lf 127555697705028) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204359) (lf 117653515730951) (lf 1204359) (lf 1204359)) (node (lf 6778331173) (lf 963886874261880856) (lf 6778331173) (lf 6778331173)) (node (lf 62128917192781) (lf 12886425720) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 630578719991365640) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049477) (lf 12886310923) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 119859250954330) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076770979996205891734) (lf 1080983770222166106) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16376496348) (lf 7969903243938975268876) (lf 16376496348) (lf 16376496348))) (node (node (lf 14161207443) (lf 126456722931723) (lf 14161207443) (lf 14161207443)) (node (lf 12282388631) (lf 12483117096) (lf 12282388631) (lf 12282388631)) (node (lf 15101321431) (lf 125352379498596) (lf 15101321431) (lf 15101321431)) (node (lf 3457321) (lf 101165807730720) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397517) (lf 116558702215192) (lf 88521223397517) (lf 88521223397517)) (node (lf 15503909063) (lf 1008922876307046484) (lf 15503909063) (lf 15503909063)) (node (lf 108203214782563847118798918) (lf 134702523744288) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408225) (lf 1071975470918910040) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 10470121512) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1035951066443415576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134467) (lf 1080980471284629588) (lf 14430134467) (lf 14430134467)) (node (lf 132507192107185) (lf 891813890416492552) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385055) (lf 102266795638795) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 12886179960) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509781) (lf 131954281218160) (lf 123709622509781) (lf 123709622509781)) (node (lf 3547567) (lf 8191093040436098662420) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747780) (lf 1080976068271767563) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816283967642) (lf 963886874261880872) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457315920) (lf 1103500665089097736) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 972878685588357156) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 125351036780568) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 131952939040880) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143297191) (lf 1103478676869480486) (lf 131407143297191) (lf 131407143297191)) (lf 3391851))) (node (node (node (lf 581639) (lf 125354795368459) (lf 581639) (lf 581639)) (node (lf 57727112241161) (lf 116558702215208) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098999269854716114) (lf 1080987068354396256) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2007267) (lf 828743704692031500) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 12886425611) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 119857237278810) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 8412697198885266473044) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 8560181044298291658772) (lf 3293455) (lf 3293455))) (node (node (lf 963870385950048390) (lf 1026938372113596502) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526449) (lf 1080990361923141672) (lf 12953526449) (lf 12953526449)) (node (lf 6778806307) (lf 1103509461450686476) (lf 6778806307) (lf 6778806307)) (node (lf 3342667) (lf 972878685991010346) (lf 3342667) (lf 3342667))) (node (node (lf 10625756950164884619280) (lf 918834384642424856) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388872717) (lf 1026926280371372086) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227497) (lf 134701986218032) (lf 62129454227497) (lf 62129454227497)) (lf 3473779)))) (node (node (node (node (lf 155659) (lf 9060024344) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 123158187999256) (lf 11208532131) (lf 11208532131)) (node (lf 7449731147) (lf 8855473083357955145782) (lf 7449731147) (lf 7449731147)) (node (lf 1080994217999302828) (lf 1103509465611436106) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1155211) (lf 119852807553035) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 918834390011314230) (lf 130304007577771) (lf 130304007577771)) (node (lf 122610110881943) (lf 1080980471687282772) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023639) (lf 828753600296828940) (lf 2023639) (lf 2023639))) (node (node (lf 792721505079361672) (lf 131953878720624) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 169328146415636) (lf 1026920777309929512) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332690001999) (lf 1026938370838528086) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244321) (lf 1044917583901917206) (lf 3244321) (lf 3244321))) (node (node (lf 102814874558611) (lf 123154631426144) (lf 102814874558611) (lf 102814874558611)) (node (lf 11953940561512599404548) (lf 116561118855252) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008067021611234) (lf 1103490770423824406) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3277145) (lf 972886383511928902) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335435) (lf 123151744958471) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 1080980466318344216) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396716473473078771728) (lf 1008918479200059468) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040911023) (lf 828750301493461000) (lf 16040911023) (lf 16040911023))) (node (node (lf 6346382602072256233604) (lf 117659287601163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 12483526762) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 123158188081248) (lf 53332287348821) (lf 53332287348821)) (node (lf 1958111) (lf 6051207677487115059220) (lf 1958111) (lf 1958111))) (node (node (lf 1220629) (lf 131954281341040) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 116561118134312) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967070935) (lf 1103458883646619656) (lf 14967070935) (lf 14967070935)) (node (lf 3326251) (lf 999900283084193824) (lf 3326251) (lf 3326251))) (node (node (lf 88521223348365) (lf 126454307012632) (lf 88521223348365) (lf 88521223348365)) (node (lf 15637995657) (lf 1026938374328189014) (lf 15637995657) (lf 15637995657)) (node (lf 128108608643239) (lf 1103473179177041956) (lf 128108608643239) (lf 128108608643239)) (node (lf 3514795) (lf 1044943972181000260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 100066028249142) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 1035953265466703896) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043744303020015894674) (lf 1026938375267713110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1085498367919587504) (lf 999900281473581064) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1187979) (lf 918834388602028086) (lf 1187979) (lf 1187979)) (node (lf 62125695639569) (lf 112160655999052) (lf 62125695639569) (lf 62125695639569)) (node (lf 123159866687700) (lf 981896877006602316) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260681) (lf 828759098391920660) (lf 3260681) (lf 3260681))) (node (node (lf 47832447000599) (lf 963886877818667092) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581243) (lf 1080980466318344232) (lf 1581243) (lf 1581243)) (node (lf 123710025212065) (lf 1103463281961631756) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227973) (lf 7969759143044550311974) (lf 3227973) (lf 3227973))) (node (node (lf 10805829783) (lf 8053391384) (lf 10805829783) (lf 10805829783)) (node (lf 113813212455107) (lf 981886985562701878) (lf 113813212455107) (lf 113813212455107)) (node (lf 8781695141208057757862) (lf 1103492970520854566) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162479))) (node (node (node (lf 1630343) (lf 10470121578) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 131951865233448) (lf 57727649128457) (lf 57727649128457)) (node (lf 1098999269854716052) (lf 1080989267377651812) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2023635) (lf 666609716033650700) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 116560715931732) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 1080987066341130336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 999920078253801626) (lf 8855446078252865290324) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 828747003898052630) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 117657073287254) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115221553312) (lf 102266796605494) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504023779) (lf 1103472078591655956) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 7969903260431649685546) (lf 3490125) (lf 3490125))) (node (node (lf 123705863954589) (lf 1035927976698888216) (lf 123705863954589) (lf 123705863954589)) (node (lf 1495239061920055308) (lf 105565331062838) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13282196226605860044840) (lf 1103512762401538096) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 12482445319) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 131954281152536) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 116561118969940) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929839) (lf 134705744511056) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155085) (lf 126452897726504) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1035927980323160118) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631495) (lf 1026938375670366294) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 792710505600253964) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 117660630179926) (lf 3422724115) (lf 3422724115)) (node (lf 1396180759362289686) (lf 12886425640) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12913153249393756454942) (lf 1026943867457142880) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227941) (lf 828753601236353050) (lf 3227941) (lf 3227941))) (node (node (lf 120409073901723) (lf 131948912394251) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027664488512300269574) (lf 125357211877476) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099008067021611172) (lf 1103509462121775126) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3440987) (lf 111063023091786) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 126450682494983) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 1035945568885194776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 1080976073238118476) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913457) (lf 8560027915313891016712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980775231620) (lf 125355869397092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 116561118724180) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348761) (lf 125357211336804) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 828747003763834900) (lf 3195139) (lf 3195139))) (node (node (lf 10182981044251920580612) (lf 12885884939) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12886417590) (lf 125357211287592) (lf 12886417590) (lf 12886417590)) (node (lf 14967038159) (lf 1103472077786349576) (lf 14967038159) (lf 14967038159)) (node (lf 3309873) (lf 8560036937906308562980) (lf 3309873) (lf 3309873))) (node (node (lf 990879889489084564) (lf 11543052312) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15570878600) (lf 119858311135322) (lf 15570878600) (lf 15570878600)) (node (lf 135805324288199) (lf 134701180813348) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457381) (lf 1044943972181082182) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 112160656121932) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 126451891093528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972254741) (lf 117660227403862) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 8781650052977196253192) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 981884783653765174) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795094032) (lf 1035944472997576788) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558297154224275530) (lf 8855473095452583051340) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 101165002522644) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546404981246148614) (lf 1026937272601968724) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550856879) (lf 117655797940264) (lf 12550856879) (lf 12550856879)) (node (lf 1013431976714764448) (lf 1103473177566429196) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211591) (lf 891813892429758502) (lf 3211591) (lf 3211591))) (node (node (lf 1302683) (lf 116559775957016) (lf 1302683) (lf 1302683)) (node (lf 927853687049044106) (lf 102266796064822) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1908841) (lf 1103509463195516966) (lf 1908841) (lf 1908841)) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 10469965835) (lf 22541666230281) (lf 22541666230281)) (node (lf 1342097980609806346) (lf 12886311068) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 48934106488855) (lf 12483231850) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 8781316788803793485836) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 119859250413579) (lf 2214731785) (lf 2214731785)) (node (lf 450611) (lf 131951865233514) (lf 450611) (lf 450611)) (node (lf 14832853205) (lf 1026937271326900308) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 7305658333195195957270) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346057) (lf 119855828107354) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033746499) (lf 12886425772) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1103490770289606676) (lf 15504007331) (lf 15504007331)) (node (lf 3260753) (lf 909828291610361904) (lf 3260753) (lf 3260753))) (node (node (lf 123708011454621) (lf 12886425624) (lf 123708011454621) (lf 123708011454621)) (node (lf 120960038027404) (lf 8043744286519220420662) (lf 120960038027404) (lf 120960038027404)) (node (lf 131957033582820) (lf 16443179088) (lf 131957033582820) (lf 131957033582820)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 12886007832) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 1026932871938015256) (lf 15235113123) (lf 15235113123)) (node (lf 16040714439) (lf 125357211992164) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 1103512765488545886) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1207006482650996746) (lf 100067101958198) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 792728653582860428) (lf 12886425756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804116066455) (lf 117660630057046) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716307046488) (lf 101164465651724) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12013707411) (lf 125357211574372) (lf 12013707411) (lf 12013707411)) (node (lf 12416639127) (lf 119859250413608) (lf 12416639127) (lf 12416639127)) (node (lf 123710025195727) (lf 1035951067651424352) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 828752502127362080) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539944263818) (lf 11544002584) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14430036163) (lf 12886311032) (lf 14430036163) (lf 14430036163)) (node (lf 57731273252903) (lf 1103492969715548186) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244383) (lf 118759604551760) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409359877) (lf 131950724382744) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 1026940568519524376) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698586323) (lf 1008922877246570580) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662138928) (lf 7453250292487068925960) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 647185) (lf 131952939196528) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 125357211746404) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 1080990367291932774) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 738671707312914452) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 954875276826345483) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824107) (lf 12885884968) (lf 12550824107) (lf 12550824107)) (node (lf 53332690018385) (lf 134702523547656) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506485) (lf 8560081973902582349860) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 116553870016536) (lf 1302559) (lf 1302559)) (node (lf 50033081294923) (lf 125355869274212) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143526567) (lf 1103503965503078436) (lf 131407143526567) (lf 131407143526567)) (lf 3457383))) (node (node (node (lf 1105927) (lf 117658214260822) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 100066027552808) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531270608053633044) (lf 1080983769819512922) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 1080963975187660854) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 1008923974744932438) (lf 132504104607919) (lf 132504104607919)) (node (lf 12765570287405265141786) (lf 8265105231896812109908) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 1071957876316946452) (lf 3162383) (lf 3162383))) (node (node (lf 118209782145171) (lf 116557293224020) (lf 118209782145171) (lf 118209782145171)) (node (lf 1532063) (lf 123153356161064) (lf 1532063) (lf 1532063)) (node (lf 1859683) (lf 1103490769752735756) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 999900283486847014) (lf 3342663) (lf 3342663))) (node (node (lf 1826975) (lf 11543592984) (lf 1826975) (lf 1826975)) (node (lf 1679437) (lf 954868686333313078) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 1103509463463952426) (lf 66528037642343) (lf 66528037642343)) (lf 3482023))) (node (node (node (lf 9740061028098951421958) (lf 12886007848) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 102816082649251) (lf 123156846313568) (lf 102816082649251) (lf 102816082649251)) (node (lf 103367511432038939215151174) (lf 112163071803468) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 6125012663782550487052) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 125356808634379) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 12886310952) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 8412697199984778100822) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 891813891356016662) (lf 3522841) (lf 3522841))) (node (node (lf 48930482233353) (lf 1026943869671735392) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161600707) (lf 119859251085402) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 1103509461987557396) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391829) (lf 108863999754308) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880453079196) (lf 123157785346072) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 129757137707148) (lf 963870383869182006) (lf 129757137707148) (lf 129757137707148)) (node (lf 1630363545428901930) (lf 134706147819630) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 10470088728) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 112163071557656) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 8486529194683838267446) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 1103503967784779846) (lf 15906676941) (lf 15906676941))) (node (node (lf 221195) (lf 116557561364520) (lf 221195) (lf 221195)) (node (lf 837765199679471754) (lf 11544002680) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311441748119) (lf 1026937276158738516) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 6272631652368769122316) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 12483117067) (lf 10805715081) (lf 10805715081)) (node (lf 417813) (lf 102266795638824) (lf 417813) (lf 417813)) (node (lf 8265136760400524181660) (lf 1008923972329013334) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326235) (lf 1044936278686892054) (lf 3326235) (lf 3326235))) (node (node (lf 10404368998033136959498) (lf 123153356161031) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530505150531) (lf 131953878990960) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474425509) (lf 1103478675795738646) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359063) (lf 130854232637508) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335431) (lf 117656804573208) (lf 1335431) (lf 1335431)) (node (lf 10773348921001831055364) (lf 1008922871206674456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12396644407632502292496) (lf 954875283671515212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175194319) (lf 828743704423596040) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093893) (lf 112161729380363) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 123157785837664) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 119859653312602) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577847519) (lf 8191264172823892541452) (lf 16577847519) (lf 16577847519))) (node (node (lf 12013756563) (lf 12886007914) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 131953878499368) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321423) (lf 1080989262948466788) (lf 15101321423) (lf 15101321423)) (node (lf 3162411) (lf 891813892027105312) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682651) (lf 117658213859352) (lf 121506840682651) (lf 121506840682651)) (node (lf 8486466157489704943750) (lf 116559776137300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 134700912377888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440993) (lf 1044957171689521246) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 11544002571) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 123152416636952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134419) (lf 116560715776084) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 909828288926007304) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647199) (lf 102266796335158) (lf 647199) (lf 647199)) (node (lf 1958063) (lf 1008918477186793548) (lf 1958063) (lf 1958063)) (node (lf 14564384981) (lf 8412670172889455689804) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 8781388850795878055956) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 112159246712908) (lf 1237015) (lf 1237015)) (node (lf 12953542839) (lf 1008922871206674472) (lf 12953542839) (lf 12953542839)) (node (lf 1585320401457315872) (lf 1103503963624030216) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 1044936279626416164) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 126450682626072) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 918836590779400246) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805189808295) (lf 134702523793446) (lf 135805189808295) (lf 135805189808295)) (lf 3441003))) (node (node (node (lf 1122439) (lf 125354795688036) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 123155772080168) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834406036) (lf 123157785542752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007251) (lf 666609715228344332) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 12886425739) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 119857237393498) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 981901275053113428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 909808493958610964) (lf 3326223) (lf 3326223))) (node (node (lf 963870386419851398) (lf 1035945571099918422) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526433) (lf 126451891093544) (lf 12953526433) (lf 12953526433)) (node (lf 7181492323) (lf 1103512759985618956) (lf 7181492323) (lf 7181492323)) (node (lf 3391821) (lf 1044936280029069354) (lf 3391821) (lf 3391821))) (node (node (lf 1297089471455674384) (lf 963870381587218456) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1495239061920104516) (lf 1035933479626129462) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66527500738601) (lf 1103500667773452336) (lf 66527500738601) (lf 66527500738601)) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 9328459800) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 125357211287576) (lf 11476967587) (lf 11476967587)) (node (lf 6375989319) (lf 1080963973644107830) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 1103512764146368586) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 123151745089543) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 954863187030343734) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415303) (lf 116561118429268) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023607) (lf 7453250294686092181516) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 12483231755) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1035927976698888232) (lf 1499191) (lf 1499191)) (node (lf 53332690001951) (lf 117655798104150) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 891795194960723990) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 125351439925259) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953940565911115702276) (lf 117660630483030) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9003074085041039229092) (lf 134700241387542) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342681) (lf 999907981276201030) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597579) (lf 123154631229464) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 116556286296088) (lf 125355869642914) (lf 125355869642914)) (node (lf 12396716473473078755344) (lf 1026932877709574220) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1080995317645164718) (lf 6125057697579801018376) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7526974222789667537028) (lf 119858310889483) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 131953878859888) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 1080987068757049440) (lf 66526426882133) (lf 66526426882133)) (node (lf 16510730462) (lf 828744804740546580) (lf 16510730462) (lf 16510730462))) (node (node (lf 1677893651) (lf 131954281152523) (lf 1677893651) (lf 1677893651)) (node (lf 9076626847213796245654) (lf 117660629778472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245099679) (lf 1103463281693196296) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178801) (lf 1044936279357980704) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682637) (lf 10469851160) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638143113) (lf 117659287765078) (lf 15638143113) (lf 15638143113)) (node (lf 135805726957799) (lf 1103475378200330276) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375461) (lf 1044946171204288580) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9463472261) (lf 12483526667) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 1080989262411497496) (lf 127005875364007) (lf 127005875364007)) (node (lf 1744981) (lf 1035945574522470486) (lf 1744981) (lf 1744981)) (node (lf 132507124990128) (lf 1044936277747367944) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187975) (lf 954863185621057590) (lf 1187975) (lf 1187975)) (node (lf 1369121227842846736) (lf 963886878959517780) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1794139) (lf 8486529206778466173004) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 101165002424340) (lf 3293449) (lf 3293449))) (node (node (lf 47830836371475) (lf 1008922874092453972) (lf 47830836371475) (lf 47830836371475)) (node (lf 1581239) (lf 116556286296104) (lf 1581239) (lf 1581239)) (node (lf 123710025179297) (lf 1103466580496564236) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293509) (lf 828759099599880230) (lf 3293509) (lf 3293509))) (node (node (lf 1319071) (lf 12483657752) (lf 1319071) (lf 1319071)) (node (lf 120410416455883) (lf 1008908583326974006) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076843046387410583718) (lf 134701315129382) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244399))) (node (node (node (lf 1122313) (lf 131951865233419) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331929636) (lf 10469965864) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1761367) (lf 125356808798308) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 7969660049559096819724) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 117660227526742) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880016) (lf 123155772276832) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 990912328639266970) (lf 1008922872817385556) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 828750302432985110) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346069) (lf 1008926172358901850) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 105565331488822) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1103473178103300116) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 8191264189316566958122) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454623) (lf 100062672109592) (lf 123708011454623) (lf 123708011454623)) (node (lf 121509793849485) (lf 918834386655871030) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257893) (lf 16443179076) (lf 15638257893) (lf 15638257893)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 12483354648) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 12885884952) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 117660630597718) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897071) (lf 134706147213392) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1206973497100812292) (lf 126453166161960) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130304007577765) (lf 100066027978806) (lf 130304007577765) (lf 130304007577765)) (node (lf 118211661586583) (lf 1035945574925123670) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264484952) (lf 101164465553420) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1812127763) (lf 119859653435482) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 112162668904488) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913153249393488019486) (lf 8855464099248444571744) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309861) (lf 8560054946807259938842) (lf 3309861) (lf 3309861))) (node (node (lf 120409073868947) (lf 9329115242) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736546106338197510) (lf 126456723505254) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 1103512760656707606) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 972888582535184458) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 117654858416152) (lf 125355869642884) (lf 125355869642884)) (node (lf 5704933443) (lf 112162669264972) (lf 5704933443) (lf 5704933443)) (node (lf 62129856716849) (lf 6494001586253917896712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 139275) (lf 125355869110283) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 117660630351958) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882073) (lf 1080989267780304996) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227907) (lf 828750302298767380) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 12886040696) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515702) (lf 126456722931752) (lf 1515702) (lf 1515702)) (node (lf 14967038111) (lf 1103473177297993736) (lf 14967038111) (lf 14967038111)) (node (lf 3326257) (lf 828755800930730020) (lf 3326257) (lf 3326257))) (node (node (lf 990879889489084556) (lf 12482576408) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127557845958792) (lf 1035951071141085280) (lf 127557845958792) (lf 127557845958792)) (node (lf 135805324288167) (lf 1103490771363348516) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506533) (lf 8560289160376162697290) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 112160656154700) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 8053932056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1531272257522516036) (lf 1008926175781453914) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974931) (lf 5534689831825006821388) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 1008906381149601846) (lf 1302667) (lf 1302667)) (node (lf 1369155862660448272) (lf 116558702395476) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1558297154224275482) (lf 1035940072535146572) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 972878684514615316) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279848181766) (lf 1035944471588290644) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550856863) (lf 119854821228584) (lf 12550856863) (lf 12550856863)) (node (lf 123709958095008) (lf 1103478675124649996) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227975) (lf 909828290939273254) (lf 3227975) (lf 3227975))) (node (node (lf 14966579355) (lf 117659287601176) (lf 14966579355) (lf 14966579355)) (node (lf 981897982156300426) (lf 1080966177365033014) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129454243941) (lf 1103512761730449446) (lf 62129454243941) (lf 62129454243941)) (lf 3408241))) (node (node (node (lf 79790579942186610048679940) (lf 11543052299) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736874783047434250) (lf 112161730035788) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232641470535) (lf 131953878564976) (lf 52232641470535) (lf 52232641470535)) (node (lf 1108019663920054450) (lf 828744804203675660) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473609) (lf 119859250815066) (lf 3288473609) (lf 3288473609)) (node (lf 417827) (lf 10469965930) (lf 417827) (lf 417827)) (node (lf 14832853197) (lf 8855473099850629562452) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 8560036930209727168534) (lf 3293463) (lf 3293463))) (node (node (lf 18143619751945) (lf 119856096542810) (lf 18143619751945) (lf 18143619751945)) (node (lf 5570617411) (lf 112162669690956) (lf 5570617411) (lf 5570617411)) (node (lf 1035953273856082082) (lf 134700107169812) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293521) (lf 101166881570864) (lf 3293521) (lf 3293521))) (node (node (lf 123708011454609) (lf 112162668904472) (lf 123708011454609) (lf 123708011454609)) (node (lf 129756131049612) (lf 8412679167994082541622) (lf 129756131049612) (lf 129756131049612)) (node (lf 61030076604459) (lf 134704671424600) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 12885098507) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1035940071326973976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040845519) (lf 126456723619942) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143398363182) (lf 1103512766159634536) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293082253) (lf 12483657739) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907620) (lf 112162669559884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571270) (lf 1026940574693621850) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007277) (lf 972878683977744396) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 125357211287563) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 123157785346088) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321435) (lf 1080987063925211232) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 828753601639006240) (lf 3309863) (lf 3309863))) (node (node (lf 8043618171440365453450) (lf 12483526680) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15503777987) (lf 1080976072298594380) (lf 15503777987) (lf 15503777987)) (node (lf 56631493189671) (lf 1103472079396962336) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277151) (lf 127555697705040) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483101701) (lf 9060679704) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 1080983764853276696) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916739) (lf 1026937275756085332) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792661942320) (lf 828759097586614280) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 253963) (lf 11543707659) (lf 253963) (lf 253963)) (node (lf 1433771) (lf 126456723374182) (lf 1433771) (lf 1433771)) (node (lf 66526963769369) (lf 126456723079270) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 7305649324896429572116) (lf 3350935) (lf 3350935))) (node (node (lf 116558702747794) (lf 1008918475777507404) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550824091) (lf 1026932871938015272) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018337) (lf 134699301765128) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 891813892295540772) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 117653515862040) (lf 2214846491) (lf 2214846491)) (node (lf 58829174317131) (lf 126455380787302) (lf 58829174317131) (lf 58829174317131)) (node (lf 127008828350631) (lf 1103509463061299236) (lf 127008828350631) (lf 127008828350631)) (lf 3309929))) (node (node (node (lf 73735) (lf 117658214293590) (lf 73735) (lf 73735)) (node (lf 57727112241189) (lf 12483526696) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531272257522401300) (lf 119859250659418) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 1080963973643681803) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 117658214023254) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350219) (lf 8412679184486756958292) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 909808493555908628) (lf 3211535) (lf 3211535))) (node (node (lf 118209782210711) (lf 116557561659476) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499311) (lf 1035953265466703912) (lf 1499311) (lf 1499311)) (node (lf 6913040483) (lf 1103492968776024076) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 1044936279760633894) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 131952938975256) (lf 1318945) (lf 1318945)) (node (lf 44535388921925) (lf 963875885588070454) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243881) (lf 134702523875376) (lf 62129454243881) (lf 62129454243881)) (lf 3359091))) (node (node (node (lf 9731907717) (lf 12886040616) (lf 9731907717) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 125355869569124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103367511432038939215151126) (lf 112163071918156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 125356808953956) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 125355869110312) (lf 12550824099) (lf 12550824099)) (node (lf 15101304989) (lf 981902374564741206) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 909828289865531414) (lf 3162395) (lf 3162395))) (node (node (lf 10330573015638421454868) (lf 1035951068658057312) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15235342531) (lf 123157785968736) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339044) (lf 1103512760522489876) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424597) (lf 111063023042628) (lf 3424597) (lf 3424597))) (node (node (lf 8265006124671624773776) (lf 125356808634392) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1695823) (lf 8265123229802647207990) (lf 1695823) (lf 1695823)) (node (lf 1630361895557480490) (lf 134703462531140) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 10470121496) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 116561118134296) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 8855464076158700388406) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 1103509465343000646) (lf 15906676909) (lf 15906676909))) (node (node (lf 352267) (lf 117656804573224) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 102266796474422) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881991) (lf 1035944475413495892) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 828752500785184780) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 12483387498) (lf 11879456905) (lf 11879456905)) (node (lf 3422855189) (lf 105565330522152) (lf 3422855189) (lf 3422855189)) (node (lf 1826911) (lf 8486529212276024311894) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 1071957876451164182) (lf 3178785) (lf 3178785))) (node (node (lf 87421711769747) (lf 123154362990688) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 12483657848) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497681061) (lf 134702523662358) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424599) (lf 909835988728627270) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 117653515730955) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 1026937269984591896) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396716465226540220432) (lf 963882482926272588) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194287) (lf 828744803935240200) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552835717) (lf 116559776374868) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 125356809093220) (lf 3288719403) (lf 3288719403)) (node (lf 9076798001593970114710) (lf 1026943873228505184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023663) (lf 8560199054298754662412) (lf 2023663) (lf 2023663))) (node (node (lf 14161240211) (lf 12885770251) (lf 14161240211) (lf 14161240211)) (node (lf 12282290327) (lf 12483231784) (lf 12282290327) (lf 12282290327)) (node (lf 15101321375) (lf 1080990362460094566) (lf 15101321375) (lf 15101321375)) (node (lf 3195179) (lf 909828290536620064) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 123155772080152) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638143175) (lf 116559776251988) (lf 15638143175) (lf 15638143175)) (node (lf 131407277777123) (lf 1103500666699710496) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473761) (lf 1071978769453793374) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483200005) (lf 11544002699) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 1080987063388209176) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698569923) (lf 981902378993926230) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856689) (lf 101164197216264) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 647215) (lf 105565331185718) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1035940074951065676) (lf 1450033) (lf 1450033)) (node (lf 15101272279) (lf 8043744298613848326220) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 30238247673875) (lf 112159515148364) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953542831) (lf 1026937269984591912) (lf 12953542831) (lf 12953542831)) (node (lf 1585320401054597152) (lf 1103509461182251016) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178821) (lf 1071957877390688292) (lf 3178821) (lf 3178821))) (node (node (lf 6375596055) (lf 7113867288) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 954865387798429750) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394310) (lf 134701315031078) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457387))) (node (node (node (lf 1237127) (lf 126454307315814) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 126454307012648) (lf 57727649128485) (lf 57727649128485)) (node (lf 1098997070630109332) (lf 1035953271103864932) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007219) (lf 7305577262904345001996) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 112162669420620) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 1035951070067343456) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999920078253867210) (lf 8412724220483030745172) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 1044916484390387732) (lf 3178773) (lf 3178773))) (node (node (lf 7896026205551422750854) (lf 1080981565829988363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953460897) (lf 8053932072) (lf 12953460897) (lf 12953460897)) (node (lf 6913024067) (lf 1103464382010146836) (lf 6913024067) (lf 6913024067)) (node (lf 3440973) (lf 8781541985277836836906) (lf 3440973) (lf 3440973))) (node (node (lf 10625756950164884619280) (lf 981884780365135896) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1495239061920104460) (lf 105565330948150) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 66528037642281) (lf 1103503966308384816) (lf 66528037642281) (lf 66528037642281)) (lf 3539315)))) (node (node (node (node (lf 548875) (lf 11542921227) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 126456722931736) (lf 12013838499) (lf 12013838499)) (node (lf 7449731143) (lf 1080963974181027894) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 134704670638160) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1400971) (lf 123154362794024) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 981884784794615862) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441649815) (lf 981902379396579414) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 828759097855049740) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 12483387512) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1080963973643681832) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913153249393756520526) (lf 1080981566367072342) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326241) (lf 8560199059796312801302) (lf 3326241) (lf 3326241))) (node (node (lf 120409073885339) (lf 1080989262411497483) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 119859653738586) (lf 1630279) (lf 1630279)) (node (lf 1099005867797004452) (lf 1103500666028621846) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359067) (lf 1044943977549987910) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 125353386082328) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1008923970718318616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 1035940076964331596) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 6493992579054663139336) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 123156846141536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 12483526776) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 123158188195936) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162371) (lf 8559964871516177481748) (lf 3162371) (lf 3162371))) (node (node (lf 1677893637) (lf 131954281373808) (lf 1677893637) (lf 1677893637)) (node (lf 12886417590) (lf 119859653066792) (lf 12886417590) (lf 12886417590)) (node (lf 14967070927) (lf 1103464381204840456) (lf 14967070927) (lf 14967070927)) (node (lf 3211569) (lf 6494001601647080685604) (lf 3211569) (lf 3211569))) (node (node (lf 121506572181645) (lf 131951865233432) (lf 121506572181645) (lf 121506572181645)) (node (lf 15571026118) (lf 117659287879766) (lf 15571026118) (lf 15571026118)) (node (lf 131407277777095) (lf 1103478676735262756) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391845) (lf 1044957166320730180) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000343173) (lf 12886179975) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 125352379449368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933972369429) (lf 117660227289174) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507124957360) (lf 1071957875511640072) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1302673) (lf 963870384875814966) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795094032) (lf 1008922875233304660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232909905995) (lf 8855464088253328293964) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 891813891221798932) (lf 3326217) (lf 3326217))) (node (node (lf 84022336846697872777953286) (lf 1026937272333533268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581231) (lf 1008923970718318632) (lf 1581231) (lf 1581231)) (node (lf 123709890961569) (lf 1103469879031496716) (lf 123709890961569) (lf 123709890961569)) (node (lf 3342661) (lf 8560081975002093977638) (lf 3342661) (lf 3342661))) (node (node (lf 14966595743) (lf 12886310936) (lf 14966595743) (lf 14966595743)) (node (lf 120410282221763) (lf 1026922981836488758) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266164902) (lf 1103500667102363686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391))) (node (node (node (lf 22541129293829) (lf 131951865454704) (lf 22541129293829) (lf 22541129293829)) (node (lf 10920940892388331913224) (lf 100067102130230) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 52232775721031) (lf 126456320311398) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 117660227559510) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564863632) (lf 125354795532388) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 999919527894007962) (lf 8486529211176512684116) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 828752501456273430) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 1026940568519524363) (lf 18143619768329) (lf 18143619768329)) (node (lf 4765294659) (lf 100067101720630) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1103478675661520916) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 8560199070791429079082) (lf 3211601) (lf 3211601))) (node (node (lf 106113677893777) (lf 1080963973643681816) (lf 106113677893777) (lf 106113677893777)) (node (lf 130305886871693) (lf 918834387595395126) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145191) (lf 134703463465030) (lf 16175145191) (lf 16175145191)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483387416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 963882476215304216) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 119859653853274) (lf 16040714443) (lf 16040714443)) (node (lf 61030076833871) (lf 1103509466550960216) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9887797105876965343236) (lf 9329000488) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 1080963976596946998) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804653068487) (lf 117660629942358) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716307161192) (lf 891813890684928012) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10134659219) (lf 123158188318816) (lf 10134659219) (lf 10134659219)) (node (lf 12416639155) (lf 116560715481128) (lf 12416639155) (lf 12416639155)) (node (lf 12913148743045081579550) (lf 1026943868396666976) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162407) (lf 999900282681540634) (lf 3162407) (lf 3162407))) (node (node (lf 6862900449933387776138) (lf 131949449314315) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12027736550504854511622) (lf 12886311018) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029942616135) (lf 1103475377529241626) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490139) (lf 999910180299456586) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 131950455947288) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1080981565829988376) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 963886880972783700) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 828753600028393480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 253969) (lf 11543592971) (lf 253969) (lf 253969)) (node (lf 1450159) (lf 119859653607514) (lf 1450159) (lf 1450159)) (node (lf 66526963769429) (lf 125357211451492) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 6125057704176870785044) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 954875276826345479) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886417590) (lf 12885770280) (lf 12886417590) (lf 12886417590)) (node (lf 8265145767599913156766) (lf 1103475376321282056) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391797) (lf 7453250307880231714852) (lf 3391797) (lf 3391797))) (node (node (lf 990878240020267148) (lf 12885229592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15571026056) (lf 123156846018656) (lf 15571026056) (lf 15571026056)) (node (lf 128108608413863) (lf 134701180911652) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359079) (lf 1044957166320730192) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 116558702633044) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 131949449314328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1531272257522515988) (lf 1026940574290968666) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 1026920779659116598) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1080980469271363668) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224209946) (lf 112158239965260) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260685) (lf 999900282278887444) (lf 3260685) (lf 3260685))) (node (node (lf 84023517546408279781031942) (lf 1080980467862077524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532087) (lf 1026943867054456872) (lf 1532087) (lf 1532087)) (node (lf 123709958062240) (lf 134702523580428) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260743) (lf 101166210482214) (lf 3260743) (lf 3260743))) (node (node (lf 1302679) (lf 123156845821976) (lf 1302679) (lf 1302679)) (node (lf 981896882577490058) (lf 102266796179510) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 66527500755045) (lf 1103478677137915946) (lf 66527500755045) (lf 66527500755045)) (lf 3441009))) (node (node (node (lf 9739988966106397196292) (lf 11543863336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 116559776546900) (lf 102816082665643) (lf 102816082665643)) (node (lf 47834326425623) (lf 954875284074168396) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007269) (lf 7305586270103599759372) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 123157785665632) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 131951865299056) (lf 12550856883) (lf 12550856883)) (node (lf 14832853149) (lf 1035944470581657684) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 828759098526138390) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233365) (lf 1026943869403299936) (lf 48930482233365) (lf 48930482233365)) (node (lf 6644359235) (lf 116560716202068) (lf 6644359235) (lf 6644359235)) (node (lf 1876069) (lf 1103500665894404116) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 972878686393663536) (lf 3342673) (lf 3342673))) (node (node (lf 864779649745649808) (lf 116560715481112) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1062970472097464460) (lf 8486466144289054965814) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1630363545429098570) (lf 134705074077790) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 112159246352408) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 112157300195352) (lf 1351717) (lf 1351717)) (node (lf 1071978770998051014) (lf 12886425706) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 5460866824533992112136) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479126669) (lf 12483657867) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907596) (lf 116560716070996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8191327264458147414166) (lf 1035947773948379226) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007261) (lf 1044936278015803404) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 125357211607140) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669463) (lf 125356808634408) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195679) (lf 8855473108646722584676) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326247) (lf 747685504442744864) (lf 3326247) (lf 3326247))) (node (node (lf 8043618172539877081226) (lf 12886179864) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14430101703) (lf 112161729740876) (lf 14430101703) (lf 14430101703)) (node (lf 65428391780423) (lf 1103473178908606496) (lf 65428391780423) (lf 65428391780423)) (node (lf 3318163) (lf 999917876880851032) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 9329115160) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 119854821228568) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916691) (lf 1035944475010842708) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792259289136) (lf 8560081958509419560968) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 385035) (lf 11543863416) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 12886179946) (lf 16040452267) (lf 16040452267)) (node (lf 12691792317210438565912) (lf 131954281152618) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3482023) (lf 7453223277486374420500) (lf 3482023) (lf 3482023))) (node (node (lf 116558232961156) (lf 1026932871938015243) (lf 116558232961156) (lf 116558232961156)) (node (lf 12550758555) (lf 1035940071326973992) (lf 12550758555) (lf 12550758555)) (node (lf 53332689952801) (lf 1103490769484300296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 909828290805055524) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 119852807553048) (lf 2214846487) (lf 2214846487)) (node (lf 50032947060803) (lf 1080990365949755494) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941383) (lf 1103512761596231716) (lf 135805726941383) (lf 135805726941383)) (lf 3342697))) (node (node (node (lf 188423) (lf 119857237549146) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 12886179880) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307530389) (lf 1026943872825852000) (lf 119311307530389) (lf 119311307530389)) (node (lf 1666396739890462770) (lf 6272559594774731063308) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695879) (lf 100064618807350) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 117658214137942) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610379350171) (lf 8855401042256591503444) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 81369229721620) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 1008923970718318599) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499295) (lf 1080989262411497512) (lf 1499295) (lf 1499295)) (node (lf 7181475939) (lf 134699570298892) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 1071957877524906022) (lf 3195211) (lf 3195211))) (node (node (lf 53328528793625) (lf 11543707672) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535388921869) (lf 981890284097585206) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500754985) (lf 134701986119728) (lf 66527500754985) (lf 66527500754985)) (lf 3391859))) (node (node (node (lf 79174032212100) (lf 112155286634507) (lf 79174032212100) (lf 79174032212100)) (node (lf 783720904639398026) (lf 126455381196902) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511405016791359471638) (lf 963886881375436884) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147479) (lf 7305604284502109274124) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 126456320548966) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 126455380754472) (lf 12550824083) (lf 12550824083)) (node (lf 14832804045) (lf 8412724221582542372950) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 101165136740374) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421438472) (lf 123154362876000) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14161633475) (lf 125356809224292) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 1103469879702585366) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473749) (lf 12348686404) (lf 3473749) (lf 3473749))) (node (node (lf 1008911880453079184) (lf 12483117080) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436465227) (lf 8486484158687564480566) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 134705744511044) (lf 16175177957) (lf 16175177957)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p34908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131c2ac511180a24012663c04d20091c5e23c8cc680ff009400f807e81331c5c04c510da21a057a887c06702c2443600e9048a21718d421351098ea21b1235dc05d01121aec87950f580ba43d284ad0950191416e156905aa20f1d4c3afc7fb0ebd441604782b301cd0f5604883d48db7017406486db0ff21b1403c800520b9440e17080e6a12f032484b8150a203040c87f43d981220f6287fc069056a039a87ed0af03cd43ee317842aa1f3034c17650eba1d60f6287bc039013143d612f82d31ffe416a879c3ff00ba0dcc1ca50f180ba0e52877c0c90db61fe43b68426a1db1c5c04a50eb804e039a874c3270b9901de02e800700ed1b9637280c8a1cf01740b781509faf14fc7eb50e58d921dc235bc05d0d6d438e36d80c8a1c3032436d87f90d8a01e282ed05d04851f7e3fe87df0cbd437e3b6842480f7017403d50dd80ba096c01e8074a1b71b243985087a10e01ea84dc05d00ed41b602e803f00ed1c7629f842a8023017484d879f0e3a0904008800520d9426e02e86cd0dea426a84ad095048d1c063788700a0f3005c06490790d651ca63cf8728a0f7023c83d50d980ce07642458160a1af0d9419c474b8fd21d2a86ac20d053d3f763228fdc8eb71d0c3ad4ccf8356333a38bc7170191434e02a828d041a08aa36ec6dd019143461b483389faf03242158fd70db5433e15c8648a10b082c84250cd822e019c0eb815ea1970174075809500ee432636486d4a18f10dc28484d4a09f01a482750c588661152139c08704e5430e13687230fe54306378870aa17f01940279048a17b1ddc3a186d8a177040c14982e4a14b022c0818293214942e64d6813115a942de15a824e8e471f6c39150558192415403b50b5819e036c84c5043886612ec82146c18d821e02827c2b5209d403e80785448f231ff43c847ef8fe21fba371c6e301911dee3fe877aa167175c7e850538202414a374c6e90ff61b1a35ec0ff0d79417e03381d720bd1c963fc8724a16308242d082488e331fa438c50af8e161b263f486c8a15b05bc0f050ab80be032484b8156a1531c9c39782ce8da71fec3695057a0ae0b3a853c57d20cb197c83287aca14b0154055509d8ff61c9a84ad0950e3142360f9836a8eab018484e47178db61fe436846bd8116013405546bb8eb6032435e86e48d631c5c38e86b10d761b143ac908c8dbf1b7c06446b781921b6c36f86b10d6e1b143aa908da11a01e2851c0c9072a1b7c850c7e90ea9427e38e879f0eb142761048242a13701d4001814ea1234244064472f8ff61cba84cc04f00fd424e84980c88de31fa437850978de242563f486dea1271b847fb814ea1231b8c847c2d10e671aec399508d800e0e52829c08b0356414a376c7f90dd9422e02f803d01e605bc844c075210f032482ad0550d89421616080690632093a381c7cf0e05420e3a88706a0d341a438b50818386053a83fc7f90e2d1bfe3fd86fea0fb023c15e907b841a0a123a8c7f90ea141e63fd86dca0ef1c1c0f1507581f241ce0f080c920aa1c1a0cdc08d033541c606782e4a0df03fc03f471b822e057a379c6f30f9e1c6a836c14f00ea41ae37690698ff21b12833c7090ff61ba2832c7ff0fb908d604782349fe302447f850638d761c723e1c7fd0f85418607d81e0a0bf0c6c0af505d8e3a032435d86e2846b0af4140422d845a007c11a419f811a067a82dc2090481067e08f819ea0b30b3482bc0c90e5a41563fc86daa0a7014c055505180d20b04827c20b049d1f6603482c10416094235fc6bf0fb1413601080330455412e08382e8a093041403f5047811a067a3a0c67909fe118a361c6c30e81411610a82170ce9407e281901ea087115c3c086990d831b043fa5041813e0fea81fc7ed0e6f1ff439b503d9fe600d281dc20d00aa08ba39ec7ff0e7940e62198456a06f13d4351503582960c4a819c2f3047a0c423f0c7e10cbd1df63f8877c8df31b0437c503180ae08ba817c7790f1f1ffc3c7502d8f1e1ffc3f5502b82120b92814c1f30ab1409e32f87930fe21f823c2c7ff0f090b6e17182db01cd409632086a2a04700bc0188574a043140c04f81f10369407e0f7809f0369407634384b3029611f280dc6631fa5406615d827ea02f13fc30283f0a02b0e2400b87470ff21aba809c6952023150c807c7ef0fe21e92806c43108a9402e107820d068540261a1808f041a0af413f50078932124c094500580ca041c03f4cd5823604e2252c3790949334e048841306f20f62667c117027133366668ccf0baa178466a4ccf99b2175c6694ccd99a2333c2ed8ccca00704e40178230a0030b3c7ffc7170ff21cb27fec41903b2126429b4ffb81a6038c0fc4ff98eae3fde3e786f28b6716a42d986749feb036406f80349fe7083c10886749fe310541ec4fef8c92194415c8fed883a039a7f5c11d08953fa627d83f69fcf073c29b4fe5820a3f8e032807e8f331fe43cc4fe1822e04ea100c4fb07f507ee10080cf03f53f7e30486a29fbb04241b482ec9fb710947ecc7511faf1fe43b644a58122104c1e8449f894a19ac24f4fd58d0212f434c4fd38a061a8a7e8c6970afa3f3e3f687af8ffa1eba7e6c6651f9718247e4c4fb0d453f1e1e184d89f8b170c7dd4fc38cfe12d434c4fc1824e06627dfc6810d313ef621e843f00693eee10982bb04ad3ee6284843709a5) (ReplayFast.packedGroup 6 0x481a904c7a30a85481e0c784e8a40b0e2c901c7490edd48063f68698a3ff1e8c3d2877b0fde115c32a8698a3fb15bc2b68034a3f710ec27345fb8112021c2fd510385b2440a8fcc6610d4547de313862503d615528fac62701cd07ae0f881eb01cd47ce8eb8554a3e30b1431651ef899215428f6c2df0c9947ae15f820d04fd248e044808323c924064918900a3d3022404391dea3cf1fbc3e249238696248a8f2c42307cd431e86391e38f2647863f78698a3bf157c2fe51dd882e18b28edc43309b1476603087592142418c36f800d0485475e045810101cd475600e822aa3a7022c0da51d189ea13b28e7c20107a9473636987529d2703dc07580f51d25472e1b991c9872a44268848078a38f10640e484932366138c0f88536a38b010402f80ed012a1f9437686d0a38719dc11851c1807e03d41358078a37f13f40dc51bd807e0e548ddd109213546e602680aca36f047c89545298a52110427351b583a2047c0cb43f98c120fe28d9c4e31f8146c615b916505d146be24284e6a35b07440af51ab888213c428c84e6a35304640e481a1032d452e07880452295066e0cb819b024e139a854c2072151469e3628078a34b072c1b381fea34700f403c51a18062046c08e83a50b7316e42df8674a33f042482981ab00a60a5c0568143233b13fc8cdc6790d45466604581b6a32f14043515195a22e06c28c9c503015d464634686aca31f148c2a8437b86fa0dec33a518d89f60fc28c5d069048546263e5879309a5461e31286aca30b0adc084836705c9460e21984d2a017402c11851818a12078a8bfc41907493c9e1b38f26a2fb100c3d5517b80ce075c073517980720f8c8bbd09b22eb432404b51738eee10aa8b8c1d902bd45be1f18426a2db00747f1516b85720b9288dc067223545a615786dea2cf13340c251658c021a8a8b1c2f70685458637f870903c1457e30182a086930d240734fed83b63fb28aec4c508721d028adc541084945661b78392a2af11b40b05155822e059a8a9c24322a300541ca514f86520c8c33a4fed858a3fb28a6d0e50849452e1f18096a29315040f151478b5e0e928a2c7ab0dca1b143ad8079000e0e4a860c53d08e2078c8608150a0030aa42cc86332002090a8a1c47902ad41de3d59076a283114c099513f804a08aa89ec2990d4508ce7f98232a27741a482d51398d9201e289bc0511fc544b6186832ea243166c885c36f072943de1b2832ea1eb1a2c35650f1858a439e20d80e6a1530a9c8548274a037181480d858aa1c71e3c26950cb835a1a8a840c1c50f5541ae03a906b210142c634585230d59427e0278fe2a13304fc28081b4a12b014c0d5912ca117427c1ca40998106026282ec06120b9400e03090948fff03f488546bb880e1aea3fec2a921e91ac603186b08ff706fc84547f981ee109238ec4030e391fc603190b08fd3020c86547e780ae400a3f2c1bf22411f860df90e68fb7100487847d3810643da03cc05d00f101d602e8074830702140c1424180c209020c2c08503090e560318394812b020c04a43c981120f221c9c06307250e660318398872f018c1cb424580c20912124c0610491090e0308242848f0184123415780be055a0a8c05f02a1054e02f815282ab017c0aa414f80be053a1e3c089078d025e04180968137020c04d47d188460f9213ac08704e91f3e03390988f971fc43f047878fe21e1a3d8c7f10f611d963fe87648d6b1fa435a47898fd21e22389c7e90e251bae3f486ea8f571fe487146af8ff21aba3aec7f90f951d163fc875c8df71d1437d47a98f561ea23cbc7ab0f2d1e063d587808ed71eac3b547c78fb61f1a3ddc7db0f751da63ed87688f671f6c3d946b98ffe1ae23e0c7ff0f811ede3ff87b68e871d0c3e947bf8e861efa3d0c7430f411e363a1878c8eef1d0c3bb474f8e861d3a3cfc79f0fa11ef63cf87bc8e2b1e7c38a479d8f9e1e723c5c7cf0f151c363e7870c8d671fec35947498ff61d22388c7fb0e21197e3f3865e8fc71f9432f47dd8fc6197a35cc7dd0cbd005e35c80168d6b1ad400b46b38d66005a357c6af002d44d615e834b0509416e030905aa103045402f9080a26306f489850b780d242da80cc08f2031335602b8cd487a302441e840b3811602ca057c08b015d163633b858c9f8b01a47e2424f80d2093a1e9c09107a50f5e04883d684af01a412b425380d2094a128c06904a109560348254850b023c142427d811e09f213fc08f04fd0a0604782808507023c14144658cf211920afc06702bd0596033816482cf019c0b340ad811602b2055c08b015502c604580b082c7019c0b1416180ce05822c5c6770b15164e33b85928b1f19dc2c745918cee1642235c67908d5119e33c846688c719e423144698cf211a27e0c08d1f8106660468198832f02340cb419d811a06727ddc0691f754126033804d209144ce0bd81e28e37019c38d5131810a04440c1512f8c0a1a8a896c101011602b40558fcb03f144ae03381cb02bd4436304829ca0df019c0e5910c8e5f0134033906e8e4f1cbc39351298c120fc2893c05302710e9603583a4a24b11840a14f739ee6097c72247638e861d8a891c6d10dfb1fe437e5121821e05a40a7511f8bde0bb288ec2231fa1446e0e580e6a233082c11846e18746128a064c6e10191445e026806520dd44560288fe4a227)) (q (ReplayFast.packedGroup 6 0x1eaa9a5c2f3269546f61b791bc9237088c48d534b8aba48cc3429064a69301ac0338439094525564aa823d11994d1e3a48388a68b23544be823d111d4cd6405933510214d0e4b288cf047a221a9a0ce4902e2389a99ed33b267a38940338065267f05a4713533d80ce4cec0328e2aa6774cec0b781751d594cee75a816b1dd91bce12486f302ad4ce60b78f2a9c7f096471f533780d601a430f85cea66b08f441a5333850e0b9242bc857100922ce11188b29e4b13dc3514efb80d6019c0328efb1c8605bc792533180d2019471b8f4d04ca3cc2997c25f04b63ce2996c6070b254cae0358069265315ac2e64f7180d60194721825f1ee14c9e00c9325804a08c2991c609206d4c860989230a63f3f8c98ec01f049d01de365875700ee0e4a98dc2a920b91ac63588242a63319bc339821ca62f07442478160a62b13dc0dc5313840a4c461588242a61f04fc09c850108c54c362129139a2721dc23b0c74b0ec14c2e07180d303fd4c262719046a60f4114127530581563f4c057530389a20612980c05f038e1b8a97fc101034602aa97ec3810ce94bee00f8138a5f3139425252f7855a092297ac4f5079a14a2979c68125e6308434092f306ae2fa2979c34d06962f52978c52325df131c2a852ed83ea1552975c1b5237e046482352e9882e0e041e952e58a46130c2a8529f83d623f23cac7c70f292b464d4813115a1215e0988856a443019c0b0802901cd40fe03482510056039a7b9c7ed0f5e15ea793c61f1dfb1a243564e878cfa1a52722c4390d2619d2483c65b0615240e2af857a91fb13f42aa46578bc2195c3d9857d0ca6196c34b903f0615195e39c87f30616195c34b48f5839a4942477c1b50366014c05748eb8ad64b92462c55f244217da43cc55f0f5a1f042fb48038c1e15942fb47218c1202a414f43c5858e18ea1e0c23d1eb909b644f92cb121609b41dec8790bce243a136c3bd043e205c462889f066a4a7c06b80cb0122022c014801b011e00ac127887923863f8c1e0830104620bcc3038907053e0b1c136823b047a240c2b583c50bda3c121e2c8171006022c014801b02960524477868f0cea10e422088eb027e23d40988e6307860f1471280eb00720262136cef104da38dc0b587210e6e0c2a1e0cefd1eaa39147b9816f1e4d0ef640b8803118a227c19a929f01ae032c048808b0102006c047802b05421824303824f10f23f8c473890711fa088c79f8f311d0e3bbc71883c1077a08ec11c8149028e03ac01c9078a5cf04ac185518ba31601e223ec78508f94b962f6858aa5c7024404684f709d54b8615687aaa5bf0c0433a52d589f64b5296ec3870fc64b6e3c08454a5b3022c014801b011a4b5e09f81b6a58313c496052d58c024b12969c08b0036023c015823105414b46045808f053e0a6c30392a4a59f132423152cd8f661ce2965c08b011e0b7c95452c98d420a7a95ec08b011a4af2370c68f0dc1483e27c84c3241d0efe205861d0f3e1b8a1ddc3bb077e41e2963c4f103f14b16048808b07ed4b0e2af857ca5830244046851d09d54afe2f38696a57b13f40f981b4a5770f0c2fb52b98bc615f295bc3c309a54ac625c903890b3024404684f32561201e403813110b140d63439034a56b10c42578456a5670f0c2fe5099811600a400d808d213206c2958c43b09d94abe35081b4a55b051418945a78b4e19d2955d1c305414aa6301829ea397101c8e552a785424a9600d802b04611fde3fb8696a547110429584eea5431a0418986990fef1b0c3fb5177807245da94fc02901aa057a94ec2bb0426094294dc2b52525086610c821b0ce94a6633a821b06854a5e7dc84b10a124a563c887a30a894a4e1058250a523018410286aea51f16841cb528d822a425a945c3d307b24a2627a8142a50f022420487aaa50b09ac7ae528382e60552940c103051202ba93fc1d3067e065a93ec10924f707340735279821249de0e780e6a4eb0acc143820d04f949ce0e682b706ce0d82938ce9f00823b62937c5e10b063f3c34b525f80ce497a936c441240d49ae2af8580a4d34944073808d0685499e1ef83dd1cc949968f385f8a4c718ec35f87f2a37746ec1c952619cda05cc72a525f80d6127a92ec41b0d59496e0808e6aa21310048848396a25b0d9489650a98bea42a2395c7430e55496602b813e8307070c08a8182a4af102c2fa82af01e20f7c04b86d10e4a1d141e4801504e949568728426a4a7432404a514180924502928c08f057a039a927c2c1049d1ba622986e921354936092833d0a56411a925c10f022a395a374c6e9026549260929046a48f1acc363509780be425a380c1c303061c040a85123a2460252922c6910ce9490e16e86092483028414f4727854e0b343938272a47f103c2cb8394a47b18d4169523b83a2047c0b3523983a60cfc15e8360a46f0cfc14142ef820602ba173c2ef01a20b9a91ac503015206e2919c55d0af948c621884ab08ad48be3db87aca45b1ebc2be50a78aba429a915c5e50d2948a627c846282871104274413d8286007409e522788761d02912c51b07a5488e21d8462a44315ec3d887c4a43f17fc328521d89e610ec232521b8ef61ebc2bd865908a9486621d8468a42f19dc35152158be2162a909c693094d484621c84669fdf04242a881cf1fdd483e21c8464a41b199c351520b89ee) (q (ReplayFast.packedGroup 6 0x10c04b4e8180c24e5273fc2b5263d39ee0e293029c8b19e47224e3b881e4a3a710c2b724f91c0608a8700932f010404a49798c0219424b8c0f122f11c7607d871c8fe30abc3f847e980721fa2484c4f9259d22f627b8978912313cc44843c787fe0f1a45cc1d5273d22de020939290ff140c9b5487585723f72439c1cb02c121b608f9316908b1754919480f89ee49b23f2c11f23591f4e02f87e487cf03ac3e9428183aa4c22060c1d5236502ce3018601017e02cc06980b1015e259c01083d68167180c30080bf07aa0f4c4b38021016502fe45e88b5015d02d643980890106203c45b886d05023a9442288b90106021c0448e8d10fe02d400080c1017e181c147828b131e3a2474891e904460b3c3e487310e6a1dac364877707d20f9c2bc8ea700f210ac710853b075a3a8a422c86d0502020c04486030bfe21141168e88908b17fc3018874850321cc4848281117120e690c83d4850317fc439880f121221b443f83db0d42020c043884512e2021404190190506039420b841304fe0a04019821b07ae063c2748e7b1d0239fc335883885070f541e9803306fe481c141484590e624244224971845a21d474248b5803e0084458c27f01ca0f4a456c6a10d5a19ac19f84e891531684358486d90e6203c43688a90d4204042aa88b712e2022404388ad1eda3da4790853f116122b606882810696228a454c8b712e222e443f83db015e014c05886a1010a02242ff889d116a25e48f488ad0f921e5c26c91db085e11a44544979831e13aa4b8c87f0d421a7405a8001018202fc0448083010e181c301913d052e0a444c78f6d1e6e3d848f482230f920b3c3b587310e6a0fa41f386c90eee15e403c842b1ede38ec29d83ad1ed521b6439880f10fe0f6c4bc80d307aa0f4c010886d117a25c4059486d8c060274436497990fe0f6c48480b1015e007c01083d707a6039413f8971913a259e3508959831e24b62748673068521d643a822311692426301892d0696242245ec0d101a609fc01983d2901f21cc283880e9157107415f80e6907316842e88900901f22dc43f86a1010a02240418839117217fc45a91e90f8a1f243f7876b0f2e0fa426b8387115a22a421d8463101e13144558fc3117920e643f86a1010a022404186070c06263c8f487c50f921fbc3b5879707d2135c1c3897112b210ec2318839098a259c7e18996916f264c30188b6924f108c2a1487392f221cc493497990e60d2c4824943a56a1b047e1491d916e181c4c6491989921562439c8730c0e228c47cc34b1139222e3f7869690e721fc0448083010e4fa42fe87c50f921fbc3d8876b0f2e248c1f4888b123a21cc48c834b11f12476431891d12f224460f988fc9123063c9df4873870e1a842aa8551095221cc264891090e707cc9f3887291170214044850709ae250c95c88910a3a222a9f4c55f11f60d2c48e4943928625e2452c20b049d21fe43f86070c0a229243fc87f127e182445a49438a3a25ba43fc87f12864fa430088b8a7d322944a1c6030c12250a43fd3e90c1225048f4855f0f8a1ec495c887ea7d322dc8f4855f0f8a1ec495c8874a56b04c495a52b984464ae29f3c5e10d35478e8f18fb8a7cb131423153e3856a09529f0c02f003a08c29efc20b04a54f768f38698a7b703d435853d986d24eca9ebc417057e18b2358d1c90d614bde10492f6a7ab1a2c220852b09394f4e2958142a7a3015c0a053cf9f323ea42fa8f64a79b0e1c93553cb89f211929e4c1090aad4f1e348856b0b8d4f1608382eca0130d0c1439008a7871a4c24c832ca613049c98453c18a8210aa8dcc0ff23713f860278fe0a77f10ec27453bd8ae600d21e3c37107ba0f1a80cc21320314eee0258579071546468c88360a773047c82f53b794b2088c53e53b585ca180c17652c7834a4b1c0cc53b3821207dc0ff82e505da0cae27e937a864b0244033832b064a411433a838100694ec67658e2522223ae29d7c3e3008a03c4200836f275e45643a990a10e921dc41c484b908494ebe1f1804501e212bc25983892406109283cc085022a070c83c53ad895e12cc25a8cec9ee719f42ae8f730d2d4eae2ae85d726df4dbc34b53118b424c428c9c0cd0032464c05553a98a0606e2389c6d50e2608929d3c4ff08d14e960d180aca747181433b8fc8a6f308149bc53a1899a14da9cfc4e503314e761158590a7370c3491c5399838e4e5e23c815087ef13d41fb4f6785620ab47b3513f803244fa9cac08704121aca9c9c0ed012d4e4627d9164a71f19bc234538d89fe4e2e21c8468a71301ac034868f0b994e1e3f9869aa70b1e8437b5383840a09029c0c6730cda129a9bfc67f0d314df6104905c8eab0ab43aa537b8c061a8a9bcc25926354dde0b881e7837e079a9bac0dd019a0bb29b9c023003219e409f5371869623b29b7c6b90fd538fe3ab90a11fee1b7c00581509c7315ac2c645cf9c7e38e22e5c5cf0cd2172a9b6c1bf1ca93c8e77c816f1e454dae304936981520fea99bc689266d4d9e06f802726bd4d961b983c6a51b070c946536389e61a8a9b0c0db019a07fc99e535f8c020f4a8e4c015000a47229aec50322c94d6e2ff858aa6b30e2c3a486c6a6af0b7c1b5533d80ce019499e495592aa22029aac6c50ea20e4a9a9c4f7269d4d46118934f8c0e1a8a9a6c13108b908fe86e86c5047e) (ReplayFast.packedGroup 6 0x180c059827f068606040cc940727ce4fc425b84ad17514fc6a0a85d727e2327aa0ad4150fda1a545cf8bb3070e4c5aa0ac79123b62e3aa03d02f273a5052817cbbb27e22ec2445c8ad07aa105c1a583d7006600841dc928b0c92222c817529783520a82445c5d306ae461c345867b0cc219b406980e51e4e0b94351850504624a5c150827123be1f1444593e6a05f0d5c8c3868b0696198433680d301ca0b943518505046240bc94bc1a905120d0a817d29703ba0a8491c81b10256329c649902f19394a5e94b8ca6a60b501c34a52ff8262115a963c555116a4b1a496c50312594b1e9f7809107b2473c0108101260a4bfc0558667258e0d0a884d109125950fe1eb941f806600c4a0f520185e61f7c900543d870e486a380c92d0e021c8296bc5e5165d3b1696b88b507b13ade75b8ec50b423af2a1dc1010155506625483b49563198433185c6916313ec2a848ad9562180c30088b1115a180c53b4e7f88f239ba4b3c1071cfd22b6558834b28310a0e35089670506105c45654198c062e6c79386010c0650ec5c49419172950ee2ff8603172550e60af84a6a8571ef43ac445d88ba1ed2458c6a11162259a3dbc7b70fd52ac6a158ab109ea4904a1bc34b14e542ce2ae867d216550d617986850d71433e8678650a8671a44196543181c207daa17c68f07461272a16c5ef0c91508e96b9422a8572ac41a58a7309ee25649868282a853183432454278d5a18342fb4f6d8cfa3db2a11c8b507a5256627b8958a5fb0dfc97e539d895a12dc67f52d7806600849ce48b581ca034ca1148b1916222d405f818f25ad344e29f8d12a84b19ac274542385ca4a2a458c02f006222c29cec381273948362f8858ca3e701540564ab1956249341a58ab2956349341a58abf241a2ac4926942306b647cc1a583571e4e0ee45618ab9157a2a2425b85650cfa0bcc34c87ed0f861f7c2fb84310c1a43d455a51f3812213c498683d3004e440c8f9829ea847034407282d907a60a7c01080aca843174c324445d8f0211729eec3810ae92ac69268ab10cee50741a58ab3157e2b0c793827107724f72a0fc0910be2162c2c98381045200d29eecabd0aca19f49ee8ab8a83b13c4351541b889206542744ab186962ac27b6c5d70d2d2ac6906924d1e4e2acc55d8ab1157a50645614cb99eda32e2a0cc3871ed9505e1118a5ea82b345c2558d0aa8270e1c80654118d1e171aa05c37908260f4a926c4f72483063c926520d89ea1c044ac892d925a483492080e328154906380892d241a4fbca068091082e0b14920520d8e0224b49f78091241a0fb415093e106b650440cc91870cda0d0a906c35b0e02504c9068342a82724b40cc8031261a0f62992c2df053a0a7c94583ed227a0f6433380310686074c0cc492d89ea485c0488701079a13d449693250326213ca08d10324820b14326532589ea0f3404886a305be490c332829d053e13a40538193068e4c940735241a2064904073540f87da1a8aa06c5f10c91502e1ec83812429500e0679402a8131a2c33a54078fda1e447dc5405812240b67de846289b340b426c54038332034c01883d8a7cf329465e8caf19362fac21993e6a8030acc142520983e63f0a903c79124111c069038700a7ff1f143f792bea7bb12dc9ee53fd8262295a9fdc2f30615481e0549206a7df009c9f753f9888600d29fbc34b19814fc621993f0a08704c482153dda7ba17f29fac3391b614fce0188021027d4fc634c87ed0ef61e4422b91db025606040db53ef81be0f62903c50307f544262819216953f19843564701a212334c13883b90e0246849848aab153e2a8c903855b0aca4fac554520788662a6c2fe87c5069a1ab4543867b240d4dbe2b2867d26dd4fb63c087b4a613105c15f9308a7d71a242e85309850a00cc1ec4701a2121c0498453e98cfa4f744014e878bb63a1a380c67707720d2c7e48ab915662b0c3808ab6a7cf3ee41798565204d1c0621984b706ae2a24179868125421a643f6877b0f22115c8ed8fb90e014e7e32e8456a05f3ee481792308e0304c43805309a2124c229c9c7ed0d2d4c2698484fb0d4619841ad86ad082e4e4c0508200a72b1fb434d530986962acc9ca835706960ee498486ad0cf61a2c5448ab5156e2aec17984310abe1f8c3cb8fb915714c261ad84170d4e0f649c9837f07020284984869f07f54e561a58abea7270f640139250a6d71f0c3ea8638a6d3157c95c531f83ee155298bc43323b640bc22a530da3f2461a984c33b0ce94a5e64e8cb7252e324a877c0fd21dd4c0e2af911d8bca4472975c02104614b3e13c9134a517105c3265109a5164422963c2bd253d4aae83e82a2a51f0af4142528b89ea4da293ec02501ba0a12936c2dd0545442688484f5249b13a491ec6650d45481e17987caa3670acc17651ad8fda1a528d2ced31d6a14fc76b5109867e45e488451a184260aec142517981a2033c142802f032d44261e69108944712c45115133839207f2884c091057a49fc0e9802301cd43061988df4a00307240fc4fdd81ee4c327e1c4fd25d53dce0e090c09edf105c9454f6d8bae3dca7b5c69d255501de07b80768783177c1e04f6981fa48f27b0c0f322653cde07b91089e43076c9264ea788364682752c26120013a4620287fe8d7703dc35d47fd81ea1ff2746c1c9258d3a2608491a49d0b)))) (q (q (ReplayFast.packedGroup 6 0x133e5d98c7b0696133a9f3c2db06d5133ea2784cf05ee2db42af8681223a2bea9dec63720ad15c62b893bca53318041f84b8989762702267c34b1722513c26784b7097a12a426b89d30a0210e423144d7897a12c44ea44cf98f60d2c9f39497087219e4a48944f0d160d5c94c818116da157c34092010d321fb43c887c3099e135c1e1915d1711133e345855f0a0e133ca135497a922513c1a594958abe0d5c5c6843724022db29c3d3870af952461a59490a92712c425b8ba088fb11f43f55491a7ce2e3c0c78679087622443549298a18f12c4863548f87460ebaa46c60107f54f9e1a58bb306964f9c5c85443a17a10929f3d3e72842510ca2784b70696522e1ab9489972e2e3c5b6855f08664802a43c61f0c914e1e3d99386a90b50f43f654838a661ab27e7cfcf0d35520607e86350556415a900c68124014f9e1a58b9117162e6c25b8357172e157c5c68b6d0cfe10c417987df0fda4f9aa16c61f285951fe34a8fcf9f9e4b0aa3ec4bb095a28baa34c7850fd527c625b84b913e149aea34926aa1c7438c3d6547b81921e7428850eb812243aa8b0d131037a03ec8b0547985e61a1c3e55477830206ca813c2f30d0e409c7dc54758aba1f7a94ac4b3252a3ee2a39c55f0bf14a6694c88ac8d0b1594342860f047a1692a38c52f079a13aaa37c4150a6d1e563ca85f6a1cf01ac873546d8066112aa35c45b27da240a5d9cbb3172551a63c787aca8cf194488883b2a8cb0dec1d25041870e4102a31c1b3036a5186029813ea18f19fc86353ff8cfa4ffc401545f883a14daa2ec4432811516e20a83d4a8b3110c33a545787720fc280ec4370a12407231ec4230c79511610f859297670d2c5d98b9aa45713dc96351e1882a0f4a5d9d445031e13dc8f18bb327a64b1c5c88b8b096e2e245cc8b8d084619fc34c91e10fda1e943bd8547245648c2a2ac7f30f761692a29c60d0d5947b60c091eca42b17fc90a52b182624ac2a28c6250c915116a22944ea8235044161824ea89f0d2c5cd544d8972277aa22d44506962e3aa22d44506ae0d2c5b686812086273aa25c6af0e8e0e2aa24c56b0b1d511e1d19410a88b2ecca21c34b171551062ff8592a023404434c543f836606dc08080aea84710cc7e352458cee15ac92254218a56203a932d2650d2d507e2818605282b02941fd540785e61a041885405811a00ac45654038aca183c2fc53f193be12cc5d753ef887250229f2c0cb01aa07fc84c531f81a614da17fc2fd05fe00d28ccc08d23312ece280931f176610ec448852b08c6141c8f1834b09520d5c96393e517364f9e34c86810cfe2f729f2c7f50f52150c5c4842317314d8e07280d305d12ece28092c723c64d8c2318357263e0d2c262846309522ecc5cd536386962e6c1ab834b0a024b1c21c91e3263e2ecc25884bd14112f660d981b7020207fa5d9cbd90d022eca5eccbdf17b22f745f48be708464c925d9cb9717662e3c1e18b88a64b0f0c903531f86962e42986c4390a024f92903c509240e3ee296dc43927c94b3e2178462a58f17fc90b528b8c0a23aa934cff3045548ae09591ed83ba06ca8f1c6770c0a3f4a3c3c47b0f0e1e4a3f1c053015502ce1a587e3016619e456185010d46180c5cd4ba58ae619d255bc223160522b61a182bd04fd1f8e1a587e327de02cc5d283d507ae0394019802106fe461c3368ab709f21554456846903420d0c986860304fd2ade8c3868b0cf60ee455b8501280a4c34254860317671a643f6879117222e3c7dc8b8c956f0ee455c8ab717662ad25d2c0b3116b18048ce48ad81c613e445647e386961f8c059889114e522b6069931e8fc702cc33c860326c51c06279843b0cbf015c23440b38166197c5d280b30cbe22b43f1870119111f8e059865f174a22b4059865f07aa105c30191ed19111c06300887f259e4c9232fc34b0cbd1b0e30191ec8cbf02cc4568f2706ae32346438bdb0aca0bcc36185ff116a1c041ea865f082e5082361c0b306ae2f6c1798f27190e15944568c850bae197c3808b8a8cbf1a0464083b907aa461c3458c7f086e1f8c32f86b90f2e1b0c3f584d3062611c434a51098c924ed43274cb9844636c25d9c4b123c502ce45693ef069602cc2ff88b50e0250fa059cbb30e0202cc63dc34b172d2ece0598f27069633046598c7b070e32e2059c34b115a02cc5d986770bfe22d438086a307aa0f5c27e80e3230e4a2c01883810cda06648048590976722b40598bb30c0213ec38092c6a083240c762d2db0f692ece45680b307aa0f5c07280d3006600c40108ec5015e09fc5d9502f886233f25d9d1870cf619b40718f27077241043508551068612a40c08199205e4fc45d99317070e31f2820ca7309fa4c32762c8ad07aa105c1eb91870cf6198433680b3216200c407183b90c061a8c27e8199068609c455d91df0f8a2b0c55a8a5f0fde12b491548b58bfe3b12059c0b3069622b42ff88b522123b1245ac5ff115a4fbc1eb941f2845222e1118afa816722b405987010696222c1a593ef116a189c53986011fa6199c1ad892d24d122d61ec8033116924b62819040916b18049f780910d5a0d641ad866d0cc2039c13f8fd328060d0a445c60111691c0630088ad27de0244496870106b64c3488140b386ae3c9c45683b907aa0f5c07280e3230e00cc018866d0cf61a2c1a5888b0d42) (ReplayFast.packedGroup 6 0x19ac06f80dd00b6009c27984e70d464d9c1a5862d07a649f41ed83ef1ece3c247868e77007e03dc04c498381e60784857909a92fb1a2c034806712d225f44c18ef10d1a237c0a5883c930725f444c883d0d16019c0328019004a260c713868d04c6096c46f8f051dde08f4118858911d626424c1c96902960d3446f497f861a0cd24bec68d066925b6345806b00ce245e2208916927b13149a449178a56129a47bc06b00d23d4c23c8f5a91ab19c4334832c915f00f494891a6911f491c03c45f9911e261c47b85f90be223522fcc98312fa19f4a629393130625f447b80cd003200943e18917115e180c16f932b12f2183449e897f0aca17e42fb827107860a7414f896d238644f427b80aca657180c16f864a930723dc4bbc5ef266d23de9a289872656260c2f688d592ee25fc2af911d0d0223dc46a532b8d124d124c1c983130e179c9a2806b00d21734995855b12ee088ca989386a68b261ca97897d0cfa260c95f87f30f76177430688f7268a16943f5873d11aa196c18848f786ae23daa97c987122e260c2f3953312fa19f495f87f30f7654bc1a6934512fa16942b2897ea71f181c9c78590aa6701a403585cb0bda25dc48b93eb069a156c46a8681223954c6035806509520ec2a97c60f12fd415601f9054aa5b157c1119386aa5717fc47551cf87aa18048e755298b86535284ac69d21293da61558f688fc305a43f043f981520fe2a56c4f729594a6627f9298aa0318142c84e8581de3a124cbc0ed132d52ee27b94baa5cb181ca80522389e6488a8ddc11710e5424e27c92e4847f018411f43bb81120eea1dfc089077d38fe02f909287eb017c71f43f387ea1a841f9508b8b42422c98847e1837e53ba03bc16f00ee3fdc3f08013000646eaa93d4b5099d549616e82d701cd54562789514aa471ebc2c15521a1420e52a8fc5270aa947d631291f4aa3b07d4a8b551b879a139aa8cc2b924f1545e1a8834f01cd545628e8554aa273b54724816b1e01544615182a105ae0a12936c09d24d9543e046809109d954360ad832caa1715b42c555098dfe1b1aa83c5c10ce954160f991beaa071a442e655018ade089c2c654ff8c460a12a7ec1c9208d53ee0dc81b502324962221c56f24190e0e2218382a8b31a4ca2c53f185420a8c16c8284863f0c7c33a533fa7e22eda99dd33b1c564cfc71254f9887a11a2a7bc08d011e0d0a906c5ff241952ee0c694baa9e70394a7954f583a20582838c0e120e153ce06982e4a917074c82351d5805e475267eccfd29163432a78c15100161eaaa77c10f02a153b616f82a2a9d712dc4fb5357866a4d5aa74c2df251e0a72a73c5f504e953961bf83d0a7f3019c0eb812327f2059aa71c32d03ae0582a51c6730ce2528aa70ce491eee097c7ac54df85820942946c6771e49490623c928c9feb13dc224818d1fea40be8f084ec9feb13dca6384e907a606347fa4ce5a48240bc6724189831213a2a6ec69129ae19d2997c03b2135484e9098e31265e3cc2a6dc32d0913048c33a4481890212247f954d785f2535aa6cc491090a19d2a4bc441298d484ea4b9212a9af0bec01a54d58586094222ac65508a9525e13282591c6d31fe63f9496a9a739347bc825f1eb95346349844505f619d2a67c4b7178d484e7a6932f1c7905760ae9212a99b046c08e8674a99730842f38b12a99352dc7a682631c790fe628183f8a98f13dc27354c5911e177c4be54c3926221ec2ef8920a98304640da54bf8242128a68dcb5b047a346aa5ec09d03693f0e0f580e7013a3f0aa5dc44909d152e615c82eca96f09841358e3686930d1c1a454b589fa1a8aa59c09d05ba0a7aa4bd497191931fe63f84ad18fe12ec50454b180ca01ac1d854af888e0f4a96bc4cf09fa0a0c254902925ad529e25a8a2a98ff31fc25a8a0687970f2c7f444af99f2295c2578d0ea92f326c2578a148797473c1e58ff0a5af2e6c96b8282a92b179458052d78952133c32084a9099e13f45d0852324be0d6496c94a697432e8425684bb13a92e865d084b513a5190691394b085070d2c1418641099e13f433994af08c548962519171093940865f38a110296325a320d4af099e0a0c5cd902106ae19e49ae84fd06664894351853925ae3e8432086471f363e8c7bb8405055603f4317842b045a1dd47a1873304460b3a96bc4cf09fa4b945cb949525ad40861418679099e13f4a4b94af0506133c81094b189fa1d04235843d09fa15642a881ab1fe20fcaa57c2830992133aa55c271295552b60c784eca44b133c21d818f115a00cc9125021899e063c44888ad068640840ed851b004a4942935d26b1f8d489627e8891244a13b2a55c3b90bf952a619c832ca94f13f4a52c5510ab214940f554a387060bfa79acf351e8e17d479f549b8abe17da875c41721d5522e1e18cc885070d2c141548982963c02141cb8b05060bdc339944f099e526ca444283a89e0a0ca458b8aa943179459c549f8a463c9aa4ec01b027e4662a4dc51d2415526627e92f0a92f182c35145198a32203aa48c1f309fa444aa38c75f0edd5016a0284cf031e22b4810802501ce0f3428d88bca5bb10c496e542789fa47dc3565241886610dc6704283899e501427e818f0a3a22b41ad88bd24820d640128283204251c40734cff948212d467f44cf8696133a63dc4b1097a28c25d9c4b119b9)) (q (ReplayFast.packedGroup 6 0x559e2f293fd897628c2677c679137a2d0c25d8b52929f174c2548677129e33bc9fe84bb138617842eb89c90c4627129feccef0952253c09889ca99df12a44a785d32ace17642f285e32ad64ff4311c6610cc60e8c2e38665093a107425181d90d3a188cab48ceeaad704c452955678952253c33b95670262293aab3d5670952253c25d85df0cee0e8c52555678952174c1d74cef80ce04ac34f867901ce254e8cc8806929f174c33b86630cc219e434e86652ade55b44a98cf3129e177c2f38cef2ace55ac678556d8ba6198c33086790d3a19942ec85e50bc633dc4ad895d2ada33e2ab7c5d30cee198c33086790d3a19944408b47110a2d342f085d716962d24ab6c3a32ad7128c2e3849d03b2107431180e72ad3194408383b4aacf19dc33c83a319dd559633b867919ba17945a148cf8092233a932c5650c1e176c9325563813a0a8a8cbc679232d558627791b5094d4c1e160930686ff0dfc27083d8a437486c8d6555f8646057aaaec2790685556e505834513f55466505834b13f53d3e303858c9e7704140fc4f338bfe1922719c41d2a31173e79985cf1c653cce799825f04b63cea799cf3304ca3d3a714c05d00be018c71441e58a7e0792aacc05d01ea0a9c064553daa7a099486d50138cfe1424809555789e213f40cc502d8a0240b23b0c37107921d841c5555596fe554e1118af8a1c710cc2af83870af60f0c87152b7886e4ada95fc681257d554632293d6aa9f18142c9554d82320474274554b8a0211a29acc69f03653c5604380851e2922a620788a89e7300fc1b883e126b2349e07580789a430afc1424d1f9a3e3d147bc82591eb9347e68f826704ba3d3268fcf3904c23cc25b2c4ff08d52d8e7328e5d1cce103c102836f21152d765ae8d2116c22da42ea8b6496bb347c5b18b5f0bb62d725b1c5d70bc22d8a68fc5df0bca179c68f4d219a4e34942ee8d209a4f17642f18d268e27010c3898e84aa7b00f4a9e5549807a426a9a0d34102f605bc7805547a3aa04e2aa2c11502a1466e27c919a84fb086413e5543837e05bc4c15541842616c412850dba1b60b32a9fc6ab27d516ae2d58674aa7b099403a553b86e6101c1ca55398072426aa9bc1d902c954d699e88049cfb021c0428e7caa6705a47315531810e0a9c82c552f854e0b4aa7ac74f0db15316028823104565136303858aa7b704140e581fea29303ec8a453bfa7c2059a15dc2130576093a85ac117216a057a9ddc8a500a203447f1539397b2072c0d95371823e53d29b5c04f027d4d9e209837907491efe2cc93130e3e1efc2f45361a3b20e549a2c00f002a41722a1c411080a150a9a1c05f00c20c5299cc60305394cde278851d09d14cae08b8162a6130b0c12a52a183ae0592948c77b2569491e163863ea34f187c2e3514387fe109a870c4f923dd42be3f284a6870319bc27484ed0702478281bc41507a1274e81b89d7096e274a5dbcba7289a2eda81bc4bd09762e8a7b3c4ff07f53d8607e840320b13cae9b585f69e1b14aca4b4f098b4216647c74ef385524f6a73bc1c9032d005e1b8804b002d394e02e90e08c8702cc98486430cca1a7c27446438c860afc20b9309050a00cc81b83d29ca341141294877811e022c14d88769c9703f416784270eee1cd24c8c03b022203cc4c3c1852a12426a4bec3dd277525960e3847129dd25562069158922b100423991589227101c1b9839291ff14f40e08f6091db047c45c46e980761ba246cc1c72285233e1b788c188a60e22438c4f3277d142e28588ed0696244a40dc34d0669142e2fc850b10e22304443814b103523062fc88870a1621c40a588148a1712c4285487190e2221c1868067066a3c02438c871103621c440ac34b102922be07a807890e3221c265814b061a22bc438806900ce019419a88991c4e096c7784871829621c428086790d460c3446080670032009419a8eef0b1208c2460c06900ce019419a88991c4e3bc41318f04915f221c179814b09524a82444c25b115d221e427834b069a2302427c8c7106b0d5c47047f78c0e23aa23fc6cb21350c463a5838a83c317e4188847f097a078440d450b896620f223fc1e112610c460f08311126111de33586a924150c460f0802300320c44283881b08ee244c349925f098a0ccc09f936088ef078418885070bf219ac2848915109e482c47044759e064ce4725431183c20c44345891286231a340f080cd01b607fc34483330d5201ac034806700ca3c0c7c68f5b1c963cac23b816f106a222440841e18d5225f42fc953108ea0d2c33d86890d1a1a643fa87a90fd61a9c2a1854501f6230439e82f306220c4c47f823d08fe05bc0df807b0d961c340f0447f80d6019472885a11ca511d62fc868b08ea1a3423f885b1092052c402447f8d1a141c23f850b119e1424468450b8a0e11fc9b88509029620a223fc68d0cd6482c47688150296230223ac97d0d1619ec344868d08ea233c4b282f3110e4d0c2ef87f7062911d634686890bf225f4258847511b20bcc95044758bf214244be84b10a0e19ec23a86990fd61cf43c2847f0a160bcc18a88898b3a4802285c68d11a21a3433588c12416212223ac5f90a161424286868d0d12141c035806900ce10c423a8ef31112261c4aa488980d6019c0348ef30d1a234411e8888930f01ac03380651c5201a477986890cc2) (q (ReplayFast.packedGroup 6 0xb643888129070a074c07343858e22220c48782df067219dc9f08db10dd237d46f980f707091c4644182df067219dc9f08db112c2047c4b181cb0e21258e33b867926b22b4411189988e23008c01482df06721ba46fa866105c21c440ff4883921e0b7c19c89610dd237d401180290cc20b8416c816b02ea361c6d1911b03964c2c388c1f70a9a509a1c2c90f007a0ff4036810d005e0b64301862f12c6426c36286c70d9e1bb483f8777084e0ecc32285ef04a20e146ca8d8b1b0616844f24385870a37246e3939907ba374420a8dca870b1c4401e805d0cf2096c102822512f637f41c3838511061aca4bdd3992622380470d83dd082a38324b1c41b074e19224b0c3391ae11ba648782df021a1ba24a6c0f70856439484d46e9867237cc6b880f702f21ba46f6494b9b6235c4497c76b07d5243e00e82e105be22123b5c6770ed627c42568d1704462d6a3b5c6770cf212ac258876a91770cc469d48859fc621aa43ed0bd084d21de94e929b054121be20887fa90d70ce469d4867806600847b54865a12e0fd4430c0130725217e42f8f451eba096c726485f90be098c12e8e3090bf3cc41348e3690bb074c1a14859935604c45694855a992534a428c125032d173e2e788551e5e21442e788551e5e38ba42ac5cf04ce09a412e8e3490a3098471648478c064b4a421c843095a12dc4b04843929612c44a648318cde19ac8d3480d8846151a403c431095a115a1dec60510f900b601683bd0116023440681b1100d20361de8029003621ba403c8512596211a016c3bd121e022c014801b011a201c2f3802d027e06c4421402d921e201c2ed802d101a21dc42c8029003604e442f886b10ce4a2c485885510c223ac1e184230d42481c96d885c901b243c40385e1077a4264432402d921e201c2f3802d101a12ec442402d921e201c2f080290036174c43b8139005a20c425e84b512f6483c4b1402d895222ec90886a101b200b447583a5075d22ee254846a90fb13fc9624877877a4262437d0990271201e1de909910dd0ef61de88bb125e243c2f3887c877b0ef40f98877003600a409c8807121713e4264846a90ef006c45d802b12160da4968822b10ed242e065801b1fc600a41de81f3027238941b38ecb04d6210a1dec8bb2b220ef4485559181aa032c1a581fe9177035406588bb03fe07e4965889f22bf4b2c267491f8116023c8af48bb9176564443e890f0bca247aac8c1f31176243c42185e510c922ee2e985ff11760d9c32848bb81aa032c0fb85ff09fa485a43bc90f10ee179c45d558f8b922d72a4ec4f700522164a4e490f926a0d2c487558d8c0219223cac3c30f2a134aac5c09101160fcaac4c6091fa54aa6045808f25513cbe131826b04d23cbaac3c607053d560e72d85791cc9458e047808d22c555be22084eeaacb00cc0188300a8f318142c545f7886e0f0ca3c87c50bed53de28092c6974b1a245d2527d85420a8c93e9104a76f2b0495c8a5ea7570f3428d84e6a5df0a8408180ac9fdf19dc9a74d898a5643d2698c6a10c91113e33b844e99df44441b54cb99492108c5104a53821e071c0a849e59b1a362c6c480f72379254e333802b011e006c04594f71ed6227a4a7c0f701ea378a3dad0ff0b910916102825b04891dae67982231699113e149822c87d70fac0b68177089e368c6bf852186360cd2227c4a907d6253c22784bb2aca12f40bc817712a604ac34e87b5222e445408289e513e21dacac192ef0a4207dc0728a532a4a0a8a529c677276d1dae88b81f30ed60ce46fc8d57075628be6f993af1bdd27c633b867919ce088c5a249e593e2294a3dac3eb02f234ec2bfc81b0671113e0bc817702da04ac33b86790f6a15fc0988b4d19e6088c4f2844f145e34f4529d1151b65113e34f844f037128be33c867719e62d3411189f106ca34ea4f8d117222a35446de83ab1b6e4ebc6da49e58672361c6d193db1a7515fe09586770cf215fc3b5833908a6368c69d8b4d19e6445465c47b5826255ba3b5c57f0c470ce46f6457f83e65414227d1171a610fae4a789e5147219e451689b108a619dc52789cb044612a4095869f2b0e29242278a570b061ed43b58bb7145e48d40dc8a210126108c1f5444f895219e45168453089e561c5248677149e272c111862314a615742bf87ad13e2280a517d0d71bd9279633c89e5140e0d2c4fb49e5ab12254c4a784a908a6113c25b958b145e20944f28a371fde4eac51949e5ab12562c677822308a649bc34089f906ae27927f7c5ef1fdd562e25b958b2a31188e2f78622ab1712a4ac35589895219dc33c8a31144e12dcac38a4093e319dc527855d286a0d5c4f855658cf255944a455878d3e463aac2c1f30aa54eae2ae867d0d2e4eac3f683070f5e15fa832d0650af5148634f852101cd560e33c89a515be12ec566558185620aa46f5557f840a55f61548242aaf7028415155798ea21d1aabbc0f720d955d68fa90b0aae714cc8c352ef8cc219940e781cb0941148629092eeaae3176c5264a2999d212f4514556f8cf22b62ab6c4b70976290aab5c13115b1254e095869f0cf2254aab4c4b70976291a67bccf319f2175467b556782be00bc12b55658cc21994033806b09453fbe34f869d1fdd253e4a795649fdf19447f78558aacb5594ab38ceeaacb19e4ab28ce0aacf19dcab381311471) (ReplayFast.packedGroup 6 0x399c70f8f6b1cde10440e28f2e9ed701ac20c81db24a239ac0828405290206f472c46198c66166415486189d4b18cc1308f2f001a3a92797c2a900c2415a388c5991dbe1c423ffc26109bb39ac3968e6719a639ac3968e6706f201ac2cc80c5037600b41548d4b1e5e395c0e181c51caa39bc24c84e109ba4d9c0b08165003a0c34a6e82470e3e0e043bb83db0ffd3cbe2728e6f038e3954791d3b91cc53bb620284031ce63b963558e6e9dbf0004006918a9d0302241ff86da9c8344b47314e3587b6502a476c1dd037e06f472a8e57275223b2717cd4b0d4538b62008e2d0f9a1d74850876d072a1ffc1b683db23c138b6155863508021872715c32702bd386e6c58e629c1b0aac31a800f01fa100403190908e5b1cb47b48df184c2099c7318e5d1b2b421472d472d8b2e0aac31a84010e5a1d7430e47f1a3c239ba037c40f0b42082404382b100c2422c1ca87530eb2428483187f1061a01bc6c586de80df03cc0378e591d0204348954d8b8fca395c0de90f71cb1360e7f183ab003a399c4b1815e9aa318c47354cc5840e09ca2d3c5ad0b4d2ede04e81b8958b47d4326448d897612f46734483891a120c33a49d38926125c822494d8b864c224a5cf291c5605cc776490f9b6e36cc1f18d50917703cc856488593a62eda441c99b026229da0c4c4f703111f4e21b879487e3140c1f847619e4639021c2d2671dbd025604a8ee507c239aa04ac3e307ba39a2026c0f722722792023c3dd0ec1005e16f809510d60b7c19c804d0d3e19dc33c82df0c0635c48888db1002e37d41d691171a9e188c6fc8df307f615e41f18cc50262286a00bc04d1ae2011c6d18065002e0fac2368873008e368c6c3847308e207346f78df708320e12377cdb91b0236d44418d6a809b005c6c54047812a005c33c82df008e0c3445d936b05be011c18683311ae201346ab89970dae1c3404a88bb03ba005c34f86770c0618bc6f986ef1b0e2b14860855902ee0fac4a5914908da06ec9df46ef932e1b643bb86d70e1a03b419881bf02d2452486083a91bde37b4200916e809b0b7c023830d012a2532023c09505be21ac00b867926d6243c6f882df1b060ce46ca804d057642dc6c38db11ae23764101805f021e1f4c02380870dde0ea43598def06de37b2026c90f1be20b7c6c18069012a0b8416c8603110a007c0268251054238341d686489c1b1884a7f8355070937c60288dca9b2b360c04a801705c20b7c301886b0f9e2b126c1c1dd002e0b7c6c1867926d636526d2c41b1b49372e33b91189b4b54a42e180330749243e04a82df10d6243c0ee801705c20b7c30187cf158a365634f8339222225846fa8559125e36c2562c1dd0d3e436419c91170c4637dc2aa8d571be606e41fd83e30a7e2b126c5c67926d5360e04a82df10d5358620093c0921f243c16f8339012a005c33086670cf20b7c19688bb1aae361c8e2936b1ae1243e04a86610cce0b7c487832d129b445c45d490f85be0ce204ac2df0672025247bc525230d1fa6202894c812b0254144808b0fd2005c33c82e105b20b7c48789f112c237646b08d8711ee07340ff48f78c5e360c29c816b007a1a7c6f980f711ee15444a69279080201ac6f74d838a7205ac01e862f07fa25346f94d618116019c88d81cb261655d40b048f780ba15346fb840311ee1b14aa448f79bee071c08780870dda1eaca779399055a0abc47b8def1bf6357620d8e2093e306ac0a0490f921e1a7c2ac8679002e0254a3082df1b4625843f4890f0a721a7c2aa90d91b0e06fc0ba80f321fa5522487c0950fd2005c33c82df0c5e368c079946112c205d44978df51be6552448786cf0dda1ddc4f8871d1bed27c633c84cb21b211b43f08d86921f03cc01e86c5121e37d40bd9548921f1db436280f30cf2132c84d871d02de37dc2458d86812b27c407b86030fd200f416f83391a9e025436a86c900f209a412d8df91b8a21de2f78876910711cc1f547e991060b7c6a789f1121e19dc95287e9002e0b8416c82df0c5e35741f186229abb03dc33c917707ce1b6419c925912c21ddc0b584271b0e0ff488d4d5981d645da6a7c3391aad27c616f83391be50506029814092f70f744f285f510cf1dbc3af83c88fd30b6416f87e901e603ac6ce90bb1a9d1fa6433801705be220c9fa8da50fd235624b1c30d0fe1243e16f93f490cf219c441c2df05264fd2433c2df110600fc00b869f0cf2180c31783fb12c6357c6a88287121e219c84d86cf0eee1c746b0897b083a27946ae83d1099a13946a681b5037a26449e88d4a93cb0f748a1497b9aca10148f0842707ba35724b1c01705be4fd43f4c7e9121f19e40ba925912c1220e19c8da28e230ac413186da870b19dc17086032206441404592a6802f0b7c19c890f002e03dc6f94017804600a400b910307fa0e1408b8d87023236640e18085121e19dc9f08db1007a043434f86670cf20b8416c82df0e22368c0b7813d036a0a241a18dd906c218941868dfb055e38fa388c3fd0c5e467c0ff8d570a7202546f991730db1005e0718385022e361c08c8d99038619dc9f08db1121e01740868031004600a434f86790cca076c7108df709d2005c09e46e983863fdc381870d02a246040c240179b32021434f81b5051202a46ec83d1040e37b46f8801709a21c0c0c24385804600a4333866505c2))))) (q (q (q (ReplayFast.packedGroup 6 0x21d47314cc5998a41be2008e6a998b39949ac8e5d0fe239cca7f919f22b233143ac8e5520c641bc186954092fb25f47324fe59cc60b0418c931d1fc923d620d810500ca23d2aa0d541040a090412c825d1cc6398443a8e70ab4f0ea473650f1805a166c2cc8e6721e239caaa0d1151cb543be3a1861c8de7002c00686f29fff18d407e82a505820af472e8e5f11da42b472d87551ffe45ba3fdc63521dd1cd60df95948b83021c2e18e6700c616c473880e901a6033c06880cb0b82387c08295991cd6396473084010c6e0a9c1339057059e070439a8e6f0eee55046b08e6c8b8316c473880e9007a09a403c86c50d9a17043998e61054e0b3c2f4c6371cd5170673585c10802101473385c31ce517060848e591cd603a4067803d0b2a021c6a585e91cce3cdc23687fb055e39cc2dd85c12b4e3954ad4c4791dc9569e19381670913048424447fb80ba1fec3d58e55037a395c193923a8bd339ac01e91c50b2a087c36286cd20fe1ef4ad38e5d0b8616dc7398e7104d218c4ac185e8ab4f081c156825b048541a68348078aa93041c70f81091cb239ac06895a71cba5524ad48250aa93041c70f8e6b02123964ad38e5d01a2552473395ab04a155260848e59020e387c0b781bf010e017473580e900ee11e4aa48e6f0d8a1eac1579574ab5703a40838e1f1cd6042472c95a71cba085410b803302de06fc0698d4b074a120c23689d31cda552473785410d8a1e6428a55a99a960ffc20084031cd2399c73789d326cd569e04382ad04b63bb43fd55a582be3952a9ec2a72a794f062368479278146de0e381c50382395472b91b71cb1568e3a891391f8a3eec7338595072d3f5e2018fd6ab431014735559f84320a12acec33f234137c60838e61075656746f88e709b2b3654731559d820a396473581071cc20eac1d48e711cda18dc0b885411392270432886a10ab153c63b8876d0de253c2acdc091005a39a47388e6b0756462c733559980ca041c073559784b6398c18e8e5cab2b398c18e8e54aa8306ec0df81bd1caa395c245811f02c1462e07d806307fe02248c58e6129fe55043b886df038206fc0de8e6f1caa395c08f95911ac2564e86c8e6cab2318d4abac6ab1ce5462e8c58e6f24ce399408380fb07fe0eb47f18e6d003a456c3b890a1122624542368e552acf07640b0518ba4ce03ec1ff853f084a1dc4850918b12255506850891308da55040df81bd1caa4dc472b5541a9fe018c04483ff01f61eac3b683ad01f60ffc736926722b553fe15282a705520aac72f8e5d2a8239ca901c259040a0aa4200806301fa107420b8e6f1cd202249018e59038214fc3d5876d0802534e9338424a4070224200806324061d6485090630dbe09040e381c5061a39548db8e56a4070dcc90183950b3639c2a64c0631cc203f4132803d00f21b143a8907f29923974154820521220904739830d083a105c7378e69250e244c0e381c508da395491d8e56a993398407e8265007a01e436787770d9a1ccc3628751299216547b48e73083a105c7378e69122611e472a83272acd3da673082651ed153261fe80fd21e639a420b8e730c6a3836706842aa903041492d8e1f04ca00f48e2542b86c6398a9e0c1671ca94efe2028e72a773082c72d937d00fd41e672d8e61053641e29bec2170426087c0838e6105360eac738858f2b0641e61338afc9cff3fb473f4cc5a6b239741548063075a39b4732836f1cc644547f28e5b006e081412c8e6b080203f448a90790ea61d6472b909d20c609041868cc506ca48e472f53598fe239cc16185b104a2007c7f247f1a1a21fc473052d3839a4eca3f8c1051fc639948cf840f00420eb473691591cd6428431a80fd0ee2109c21583db012a14ec3f852a786d2398a91fc34d03fd480e489919f88da467c72a910f8396443a8cfc4732285462e2379143875a39b24bec36f080200b48c586430af2398407e86372286166c72e82c3233e0e4c91f84171cd22794901897ca47f0414032911b01ce39540e78e7ea33f15e4025836f0ea61d244be8e690eb61b3c3ac87bd238a387c8c58643082e398431b919f0bd1471607b8078a33f165c739859b1cba0b0c034875b0d9e00b48e08e1f020a49ea8a1d1430729190e7318e652222396c025918b00ca00b47198e6f05720dbc082840100c6352c1b482ed276607240e58e571caa021408a847907261d4c3a486b312fa081c73486431cbd462e739872d1cc243468688e62a303174c1c784a9075d45de07e8637085545ce1d68e70a2df0964167475d91da397407e875d0eda1f34850840f085638342ca87d89c5b0c747314e0d881e1f6c87983971c1a39a42868e2d1cdd450ea1585e88e570abc13a872b0c3544e618c8e62a233021c9be50c1861a42de72f92391cad42b612c90999cb639ac476c5a1081e03f431a872d1ce2424470f83ad222a39b472c8d610ee242841ca839706da0dcc706846f1cd239bc20a88ed07a5424607e82b104be22a2845c0f903823a923ffc4e507a90ca61948e5f0eaa1c7c3a1861b0bea39a426fc4e519a50ca620c81db00ca352c15e9251067e04141408e59037e395424c819f236a48ec26f8329176e09f230cc59904c21d5438f87430c3217d43ff8e689ed718cc13082a900c2080c0068015000a082472f82bd050a0cfc1678e570e624284364923f00f2) (ReplayFast.packedGroup 6 0x344a7ebc089083239bc1fe90830406018415892a71ce218c43a18e1f0c8639645d2c1c11fad1d0e2cc82b104c6090c38f874317494a9e1d383ab1cda387c73292670a760dc401f87f91fba1dbc12d875f1cb60f24106924b8bea397a6b0c25f115d0dfe29f81c11cce10046b0859706fd358629f81c11cce0dbc200839521421dc438e863106ff39c41d6931b1cd901660488075082a0164192c2b72b31016604884150d5639cc6b08e591cce399403a8d4b1c3e0ec471585950b42397494d82b521fe396c02c929d27c6094472f802f2a920dfc1928e549c57100484191bd02de398c72a848b063654da6b0c0750c8604241d8854d254e07fa18fc7a10eb6399484180751a961fa473384011ac224548ac915b0c6a3954236846f07b639cc73792e902c254dc73182fb02460c7a3f4c54121061fa4737840303821c748bb84250c6a39c41ed8e73094a16bc266936708da14423f4ce650a8238ac1d5924b1c3e39cc01f817b0c6a1fa2715c541210639c431b8e2aa49715040ee908300d60b1c1d58e1f021639940bd906d0d9e1ddc8c0924581223fb28c0d0831cd202541ff8424a1a3106c03a82b92b3200b43f8497d858a190c72c806500ea041c1b1959b05da1894073496381e605ec84d414d829a07048688e58829b420c2078063055e021c06487ab0dca3fdc362875b230205342d08e5d25364f8c72d830d007a01e44be8e5508f2218446c414d810e0abc207918100c6420c37190630dca1d6c03a86b7029a0e5c72a846d12fa39744b18164a303018c84186e50eb601d42ca86b7029a0e5c72a846d02c2059417d81232b2e49149f08e5aa29b0abca7350f1857218b21fac3f507253dce2028f729c6b01d415282ab1c693dce0df805f2106150431894f1085538d6acc8e6080eb39ac03a84032a8138ae71a842c80eb39ac84181cd1cb201d470f81d703a6076c72a924b1cde43c47158f731cd938ae03a8e1f1c560ea473350f19c56399c0b895a68dd305c47364075a6b2073472c8e6b210601d472e914d1ce2098c0ed8e6f03ae074c8788e551cae492c03d86e90d9545360e68e591cd6420c7158e6700ea3974ad58e730b5e39948c082ad0552397c73081db21e25544737906d012a14fc8a651819c56399c7328e6b210601d472e806103761b7c364906d074e4602ad5ce6b210601d472e8061037643c4158931d8dbe1b248cfd06d1cc9420e07b80fb263938ae7159082a24314fc28a4e2b9c5611e4aa05079875a39c48908e649c5738ac73581cd1cb2076c737853f080206ec8cf83969c5739ac0e68e59080203ec03b8e1f1c5639b403a8e5d0b3645ca715d0791cd606ec0b88e2b0de21c2c8a44e2b82e238aa9acc08526b11c4613182b10e21459e8b383d8a72f1a84328537781f203d498ece590c86387a715c1bb03ae074c0ed8e5524964e5c737407583ae01d22e0c5b704a101d6070807502ab44e41274075819e007c7f1907900ea395203fc4031ca501d670f815501e605bc03f8e73263a082c72d803d00ea1b1437681bb03a61704925815080ff387c0b780f302aa06ecad0807f26ee0004001803d1c7e396c15582af1cc238ac72f5377a1e20554079807f20d64d660e98e5682ab44e406780e1049e007c0aa8fe321e2387a0aac0e1049e007c0678fe301c2055489c825482ab420c9ac8e710b6239cc2db8e67081e4ddc0aa954183b639ba9bbc0e1049e082c72d8e630662387c731826506c639820aace6708f216540dd830d02a94d6670f80e104d2396c731831911494c7607082512a52399c127830d0b2a06ec0ed8e6f081a38b472a847902ab055437b875b02994c6e2378955233f14543ce8756a30339b4930817b03963962878d07902de420e0eb8e54a0f3073472c414d88f20e5a03fc30d019e038412782bb0416397c72d8087055e053403f8e1e9fcb0a1c1744e7f861a093a715d04f06aa49d230cc06b005a039c92882c1056e397c72e8e61010e082487880f50c324c6a5d2c2b107fa1872437c02f03ae38aa359c0f71ca505360e681db1cb221bc737402b8426397c043820b1cb639547f282c108f239bc0ed82030b2a352c01586b31cd2053473546b381a608541bf8ba48057396c72a84791cde080c0158025003e039c20a8e6b1cd205347f18e1e829b0dcc031803d21e61aec3a9814d0d6517061098e5f0416396c015802520f2170c2e08e7f1ccd41e623680331aba56a47334fe58426397c1058e5b08da00cc0158025055e39cc6628fed1cde11e473385c31abb106c1d24cc5855e39cc1538e610b8255225b1c2bb1cbd25f615a929b04aa565c72d48f58212446a43ac3ff06e20f223f8c3ab1ce11ad63218e5901f60e3c1d68e6d1cca2d8c2a086b51ac218d473087f11caa245484193768fe338b44b346b580960dbc07d840100c61dc43bb90a1122a45641ca8e5508da11bc2ca8e6f253a076472f8087040e0abc35a86e5021a1cd40b347bf86e60e52321cfe51cba1fc473886431ce621d473091111cb60974ac18d510f7d21d63f88e710c66098488a8e5b2b061efa321ce5d0fe239c43218e6104c221d473388f5222a560c14d8e6b20f218dc2c985ff160121d63f88e7104c221d48c08e6c90eb1fc473891151cd60ea472d897d1ccd190e03287f11ce200b473586431aba399a3f8c3ab1cce1fc47398cc51cc2)) (q (ReplayFast.packedGroup 6 0x1adc735415381923954086846d090e49840a946b78b6a398405c80311a960e942ca85b9048e39cc38f863521dd16ae16085aa82af032472a80b9021a00c4011802902ae053c2368619074a387c2ca926102de0e9c72c8e631cca39ac7388e21007e420c7768e610d6e18dc1358e5d1ca6170c18c864f11b91ade1318edf2005186632183a90dd239622dac2b70192395405c810d004600a403a80e72b3203a40848e1f1cb205bc0df814f1c7e11fe7fb800108fd16ae014802300ea039c0648e55005e352c0e381bf038639bc72c8e57238e04942e2825089bb568473985c304a1048e8e08e7081930324091840b858a39ca1dfc1ff1cb1048e0648123056e3982091c0c901ca048c0908031005e352c1df8e5d0816399c2e283a502b6094a205c3bf1cba4ddc2058e1f005e048409184dd1cc6047c72b8121024602e4017831d0d6e094a26ecd4b04d639c4731831d04a616d42d5440b819203448b643bf877e097c85682611c3e1fc473343bfa6ee102c064811f1cae021405c83bf1cde104426e8e1f0b4e399c30c85990fe118669bb9119057a397a2d3d3770b424de484c44dd8816047c72b80850172394c01f8e64877f568403093770816032408f8e57010a048c09080b900621b8c831937701ca034403a82bd1d4a397c73882091b064c4470f83bf1ccd102e06480e501a2047c72b8123024202e40188023005202dc06281c5037a39bc72c8fed0c8638841608e731c3e398472e825f077e22a473343bf80ea352c30c84991ce216cc1d240c9823e395c0918121006200a46a587051cba1efc2d386bb1ce60efc734840b1cce032472c88f51cc21c0c0e28e6f09320e9426e85b31ce11c0e014802300ea1efc07380c91cb2496c35d8e7311ea398431a84050b4e03a43828e5d023e395c0428f2e81931aec73995a1023e395c0de83bf1cd200a401180750f7e039c07487051cba018404280b9021a00c4064870322cd102e35d8e730b4e00a401180750f7e039c07487051cba047c72b80b90b42103c71643bf8d7639cc2d38029004601d43df80e701d21c1472e811f1cae02e420583bf1cce1684716ce2d1cb206f49b04e2d81d21f3632188a91c3d0efe35d8e730816169c014802300ea1efc07380e90e0a3974030811f1cae048c09080b90062352c71683a50b2a1a2433a85a91ce235441df861d037a1f3472c871911ea090c7b58e609c5b1aec739840b0052008c03a87bf01ce03a43828e5d00c2047c72b8085024202e423690071cde0714268905501911aee014802300ea1efc07380e90e0a3974030811f1cae021409180b9021a00c43558e6f038a3dbc73484092635169e014802300ea1efc07380e90e0a3974030811f1cae021405c906f1ce2169c73383ab074e39947358e1f1cda00fc12f8e611c4239640de896309061b1473787ab0d564efa2d3c029004601d43df80e701d21c1472e8061023e395c04280b9021a00c42d38e730b4242b42078e612b32388470f8e591cd606f406486bb0e06459c73445a78062047c09081230f7e00a4011807501ce352c3828e5d20de39c42d38e2d01d2018472b8085017204343558e6f038a03243818e7b1ede39a23dfce1b0f7d4c6e06487031cf54a9e20a8e688f7f1efc6c58e628f7f0ff43828e5d00c2047c72b80850172032436f870321424a9c73987bf0826399c2d0931b06de399298dc3fd07291efe08f8e57010a02e41fe87051cba01840648703254e39cc36f90a1021a39a473d8e6f0832399c2d087bea54f043420e84171cde39ec73450dd87b239a2837c07504c2098c73095991c3d3dbe1ec83d309ea13a2716ce2d1cde10342048e671cd23dbc6ae4e2d9c5a41bc7334e2d8932357270dd0831cd51c1671690dc8b8b16f42e286748d6f352c3828e73081e16540428e1b0d6d4376017824e817302e4152802f049e44e405c476382ae3fe448947058b76541a05cc0b9054a0434018801d004600a401780751cba0ac415482ad1ce6398472f8e6b0e0a3884acc8e591c3e1d8c17f833f1cae09fc80491031cb61aac316803d04b639bc353853f254e048c2248e5507b205bc73490dd2a1239ea953c595018e02e46a586750b72399c8e58fdd1cd20f6c97447639cba0a941568e5f005e0a12382ce5d055a397c152802f050a0ac473984171cd210747378e6b055a397c086833f1cae134473d87050ec60f1c73250558f3a145a7ebc363066d362e18d8d8a9e4714ec20190830eee1e8421283db094a1334689851093a739944e98e1e9a27071c0e28e551e46395a4e9c53b0806420c83686c50d9e1e643bb87f907b61294266850e90df01d40b0448380ba01ac29d84a90806420c03a8d4b0dbe1eac364876d20da1fe48c0926107b602441bc8413094a1334a3d846d074a120c0b285a9003a1124a6e448380ba14ec841807528f611c410bc1611ca901fe03f8d4b13a639bc10a8217090639b429d8e730426397c1578087080a420c1d58e651c3e01744338cd30882411424d8e5524c2071c82a4867880a39a404a91810bea0dc4433407f80660e949b38d5d07fa10647348e731cde02247eb8e5d0426397c2fa807f074e0eac7368e1f1cca499c29d837110ce1fe203fc2131cbe0abc1058e5b042e39bc8418e711a26387c134803d00fe071c4378e549a2739c47378643075239642ab858f2b06) (q (ReplayFast.packedGroup 6 0x39a431787591cb61e7c143924b0c350e6605d8e67024e39742d08e1b031a032472a80b9073206fc3e68e5884e702ec73381271cba168470d818d0192395405c90ad073206fc72c86431c3e42447354249824e397405d8e67058a39cc2d082b71cc23ffc735418d9c3602ec73380c91caa11cc736846d024e39740a98e6f08fe395c0118029049206fc72c86430a9a1aac70f8e73031a39ac8488e6124f20d9c985418d8a9a03440728fe7069e0634899424989ba032472a81271cba0924731814b061a02ec73384731cda11fc72b805f01721b7c36e86c9213a186435b82390a2e39841b1923904e6397a28bc25f04c2145a35bc1271cba11fc72b80c91caa017c05c911920ba397c102833f1cb649d482c8e608c3308f42cd807b0a2d09260a98e6f049255d22d4c157075a387a124c1271cba02ec73380c91caa017c05c85a1049213760a98e6f08fe395c01880891cd2105426e45a79cd2137627283d882a700bc0a98e5d058239fc0a98e5d019239540e380bb1cce11e423f8e570172043470d90ab010e0656ace8e5e82a7054c05d8e67032a39cc2d080c91caa071c23c80b9021a386c37990aa82a7054c730830d1fae398a0cac1531cc2032472a81c70176399c23c847f1cae02e408680750572386c0ca90ab09ba0c3472c836702120d840c581f6832b11fc72b8031005e021c0448e5f032a39a226ec1531cc2386c0648e55038e02ec73384790172043484b816f2a6625f470f4153819239540e380bb1cce11e402f80b9021a4ddc0a98e1f0c8639642d38e7309ba425c37281710eb641e473644dd805e021c72f84dd1a41169e9bb80c91caa071c05d8e6708f202e42d090ad0731137623f833f1cad054e9bb80c91caa071c05d8e6708f211fc72b80b9006200bc12f83990b4239cc0a980870112397c73482bf032b105c142819507b1054e0648e550172071c73180bb1cce11e40869097215605bc0a94399a3b24d141cc447f88fe137228bd1731c3d11fe23f8e730192395404280bb1cce02e4011802900ea0ae470d851701ce56640848e1f1cb239ac0b7840124823b9228bc47f1ce6032472a81c3010a02ec733805f01720ff420b841d0dca39a4737875b0b4d137623f8e73019239540e180850176399c02f80b91cc24ddc26e86e50eb6145c20b841d1cd239bc2d3c37308f20e4a28bc0bb1cce032472a847f1ce639843558e6f08f24ddc0e180b9010a017c26e86e50f4200c428b84cd09a2437226ec47f1ce602ec733840d1dc911fe0938e5d019239540e180850176399c20784dd056e386c05d8e67081e049c72e80c91caa070c042847f09bb169c730447f819239540938e5d1cc602ec733840f038602e4042805f0dca1d6c371879f0dba1bfc2d0810d00620d8c30e81850c5e13349e28e1f05da034c73583d921e639a2124c6e30dca418c3ad91510491049e01781238582055205dc47f1c3e048c2ca80bb061a032472a80b9004600a426e8e5d1cc6049c05b81c7037e070c0a48e6f1cb2395c20c83652472388472f8e610412097c121907f0d8a01ea093c0bb09ba3974731847f1c3e05440918595061a02e4018801d004600a403a8d4b0c321aec730836306c21a2417f86b704c6096c7388e5b0b5219d409390088d6f02ec05c81230b2a054423f8e1f061a398c35d8e6106c639ac84191190d6e397a35dc47f1c3e0544091859501724ddc12f8edf0db51ade91c8e57010a1b6a30cc2b7057a398472f937704be446226ec0bb061a00bc927447f819239543218e59037e05440918023005201d41d083ab1be239ac73880e721060b1415b82c11ce639847528e5c82a33bb473541239cd600c409183a5019239540118029210611fc737848709ba387c9308151018a06fc0e18e591cae38847308e6520da1b3c3bb9591084e0f6c97c80948b6b00fc841804d084e39a41ed92f882a300c409183a508fe39bc24380c909ba387c930908308da395408681510a7b3fdc365919e89bb00c409183a508fe39bc2438e6d08da032472a80b9021a190c1d586191cb239c473281bf0a823dcc0a88e730dee43443bb87a11cc21fa48c0447fa10600c409183a508da032472a805f0172043428381c7080611fc70f864307560ea430c8e591ce239b42ab909729e21c7429e89010bb6262223fc03102460e9423680c91caa02e408684dd02a211fc84b44dd8176032472a816f1cc6054e8968e58824702ec18680c91caa02e4086802f01ca0ff420c84130836095c7378e691cd639cc72e81c70112420c09190971caa186470f92610e220e9c73841239cd6420c0648e5500be0ff420c8e6f038e02e42098e6901121eac36280bb029611c473683a91cca41b470f40bb8192395402f80b9021a02ec1fe84190826106c7378e691cd639cc0e3808921061b94855877708e239b41d38e651ce218c44f240bb8192054c7fb86cb0d76387c05d8e5d09ba39842da9261074e048c73245b5a6ee467a26ec02f0b6a0ad426e40bb8d76387c0a98ff70d961bd483180b90b561adc73080bb0b691aee0a986f70eee190c1d48e591cd63994736854123020c7c73085b521a24efa35bc0c90172055c1318e71074e49848cf415782ae01e22d5c25f1ac2055e002824082a7032472a8157018a071c0df81c30b6a39bc72c8e571cc2190c09281271c3e16ac72e825f02a6) (ReplayFast.packedGroup 6 0x39cc735862f07ea21dc72e43f587fa016470f82b10b82096c72d82871cbe053410483f48b83016470f90831151169ea1594f288170394717942b27690fd63958e6f0bea4a9a18fc31f1cba0554738942b090639cc2d08e67063e39740aa8e712856120c73982b1074e39ac73283f50815120e32294b8881701d403591051cbe39b420580910b4d102e735807510ce14e42a083be87eb10642098e6f1cd2022473283a71cda016470f8d130905089612d8205007a471411287150d990c7e2ca827282ab05542ca861902aa00b403a85990b3639cc73382b921cd055602c8e1f02aa01a472e8263063e224a122c245007a41a218fce6302aa01ac03485d30b96037435583631e4e0bb20aac02d00b2387c03a8d4b07ea098c13481551cba396c73190ff056a413c1fe8e1b1cca0e8473391bd063e4f6472c43f587ea39cc01680750b82102c72e45c18b8200b403a90ff0742399c73580591c3e39940ab803f0c371d6c36791c48b83170430cc2731cb917a682282508b830fd4739802d00ea102e20585a7856e039a205c2b100b2387c1fe8e1b0d62399c20c84131cd639bc73486311d021d0c0e282091cae397c19f9275040a396a1fac02d00b2387c03a82b91cd6039c841841b082e399c73490f30eb2418c3148155239600f472d929b1cba1d54194ce5f064b49d419f833b2011055602c8e1f04c609a472e929b1cb5016619485950b4e016430c8e6080b339ac2d383290b2a0c9473380591ce60fd4738802d00ca01d4200840b0586039c20b81551cd21dc41b995208b4f0fd473881071cc239ac1928e6708020ca42ca85a722ee1dc485081571cc9169e02c8e731cd6190c72c853f1dc90ca61928e6707ea39c401686431cb20ca472e859b0b82034406980e9020e41bc7308e6b0b520aa420085a726da4d822e0c3251cce0fd473883291cba166c02c8e73005a190c72c806500ea17a42058e610572170473580e71cd2100420e83731cde0e547ec871c8817397419283f51ce200b4032807504c2102c07381271cd5102e02c840a8bd30c9473383f51ce20ca472e859b0c3217a47304619864a399c02c8e7307ea39c401686431cb2019403a82b90b8239ac0738e692106100420e83731cde0e5429f90a106ff1dc4a69432980b239cc3218e5905864c2494e94d525261cd472f801f1cb63f8c04383251cce018c1fa8e7101d2041c7308e6b054e099c20093bc864b0c9428b8df11ca90c9602c8e7308360fd4738802d00ca01d416280e680b30fd4738802d00ca00a402c85950b32165c72e8e67253a397c7359083080a18c41928e5b00a2082c01a836d06f239944bd8e68864b0fd473880590b2e399c2cc8e5d0b2a0c94068937d04a10c961fa8e7100b216542cb8e671cd618c420290830b32397494e8e5f055e00b43218e5900ea0ea47328e6d0a8210ac433877508261ccc87f8e6104ce0b3a02cc0591cd5048e15586de80b3048c73383f51ce21cb473086312106190c72c8e6502ae0dfc8508e6f0ee201644f28e688247048c1d0812307ea39c473586310c86396420c8e6f0a7e0c9468c83a90aad0c96306812307ea39ac3218e59083239bc29f83252852180c5da43259a621552091c3f51ce200b4032802902461864730826104ce397472d8051041600d41be94c482470c9472e93b902450c961948e6f08220fd4738802d0c86396403a908b064a3982194c3f51ce200b471a86431cb2186c06281bd1cae3544194461b87ea39c430c8e6126ee5684752461987ea39c40168075064916a615484010b3645dc3b890a10e32454a1fac5a90c323984a7f8e6b2106190c72c85171caa450c20081bf02e211cc1fa800f10c90fd60b883f48c33190c72c959b0c361864739461b9cd6190c72c807521a21704733918b1cd118667328e6b0c8639641d58e6706fe462c73780591cd1170620b82b92b3116d6014886e8b530eac73345a78c863964014853f0a82564c73745179cc600a482f43f5837e11cc1fa41578802442a0aac6431cb2100420b841d1cd239bc8c5853f22ee39c2093ce671cba049c72d85171ce642443968e1f0d6a39c2093c2a900c6420c1fe802900ea23b47398417083a39a4737808906e6049c9b086e30f561b7c2cd90630d8a42847388393278211bc18685a91cd9049e01480750382071c72c8e550c86049c70f89130eb21d6c83186cf02aa055a28bc2c701ca01d490194c91c3d137673984171cd2107473783730112018c84183fd005201d41098e5f054e137436f90a107264f0423c959489bb0e648db447f9cc218dc9bb841b082639cc73482510416084c72d8e5f04ce42a21ccc1c72b2901fe03f85c0863f05bcaca4273a2724f8a124c4a90052498482f8e62831b097c1549377005201d4364871900f616ac9308155861a057a0a9ce65007e097cac8804d1cd21b3c3bb86c50dda097c9b3846d1cca0c7c7918e591cde126472a959102a639049414153818a070c2da8e56824f00a403a915681930ad40aa40bb83824a1a05cc70b0d92258a014c0310176399c23f8e5700520ff420684070b4e39ba014c0291ce6054c77240299c36063405d8e670192395400e82731cc239ac0148e5900ee401470f4029873209240a98e6f004609cc730818d024e397405c80bb1cce1684014864324f20d9c0848e1f082a53cc1768e3b04b6)))) (q (q (ReplayFast.packedGroup 6 0x39c408485b71cd63964733802b00ed000e0038e5d0a2e395402c8e1f000605bc7318e59063243da001c5171caa000c093800300f61b3439985171caa071c73781c31cae001c72e800d029e3984002925b032a001407495912a5d000e0038e5d001a145c72a800501d2016470f805d2112000c01e8e3f1cb60c34062400d810e021472f959d1cad001e28b8e5500b2387c03786cb0e1a398c00383651cb206fc45d400780b2387c05e8e5b040a0014074800700de1b1483f8241061a00340a98e612a7a397c12185171caa004491c823f0386395a006c5171caa02f472d8205000e01bc362907f0482398c00280e900b2387c02e816f00fe39643d58365001901be05e8e5b00b2387c01e800700dd02f600385171caa001402c8e1f017a05bc72c925b031a1b1410b418d80b2387c28b8e55017a398c0b78e5906ca001c00280e900ba00a46a5907f001a1eac03f81c30482416c72b82031cbe49fc91b81a5051e1a8a006c087010a003472f8e572736090205ec007000a03a40a98e6121b6001c03dc00501d2016403d8e1e8023145c72a800501d2016470f8087010a02f472f8e57273600420a9c0070a2e395400280e900b2387c0848e59037e0044731830d06c6053c0438085216d053e28b8e55000a042472c81bf01d2016470f805d210d001e28b8e55000a03a402c8e1f00ba097c7308e6302120d8c72c816f037e4c7428b8e55000a042472c81bf00b2387c0b78087010a430400340c584160014068824e80df00140748078800f001428b8e5501d2016470f800b0a7a053a002c0051cce095c00384191a2639ba003c2571cd60014733806b000e397403780591c3e01d40628e550386071c72b8e6f24a202347f68e5f1ce618d40a9807f0ff9054e0028e6700b2387c03780071cba097c12b80c51caa070c72b808d00d6071c7378fed1ce639ac31a82a926ee054c13986cc818b03142da415380b2387c03780071cba097c9bb807a818b001473383a304ae39ac0028e6700b2387c03780071cba097c9bb80c51caa071c73784871cda49840a9807a818b11b473580c5000a399c0038e5d00de4ddc02c8e1f091e12647368e6f049214ec4e9818d06fe39a212bc0c5000a399c035806f000e397415480591c3e097c9bb807504ae397c732803f1ca60224734841324a1095e062806f000e397415480591c3e4ddc02e80870dbe016470f806f000e397412f8e6b0d92085e7328155807e4712093c1bf1cb1031673580c51cde0014733806b080a0ffc73992451cd103162018e6a80ff0c34014807502925692002ce6b071e01bc0038e5d0552016470f825f26ee01d48488127080239cc03f8e5f011e0afc07380671caa0314400805d0f561b7c72991450d8a1c64002807b0296090203fc0071cba016470f806f04be4244739838f024e0b1403f80c51caa45ec0468e57038a3b92062c1c71dc901fe0038e5d0412021c20080591c3e01bc154825f26ee017401480750f561b7c8a286c50e3211b403d82410296085a003c2c11cd601a403782c700b2387c03a80071ce200b413580e700fe11fc733872d1ce6137420e841704ae39bc734830d0732565423c87631226000c30d407f9ce201fc1d08e6680ff165402c8e1f00de18dc13593770e5a39cc20b8e6921e61d6439982d4800f01bc02c8e1f00fe399c20080c50b2a16c473982ab0c6a055400382651cb61d7430e4007a6ee016470f91c5000e1f6c3ac82738e660b3a0aac6350802016470f93770d8a1b3c3a887771c19031603f8e6700de0b1c02c8e1f00ea4a4c72d803d04ca471436687331ed2094426e903e80ff16dc03f85b700ea106c81f406f9cc20554738806f018a39742db8272818b39ac730806f00d601d41fa80c5080a0ffc7398e690572024407340c5818a0acc72f82ad010e016470f8e631cd6420c730831f00ba1b7c38c85a792fe4bda062c3f50566397c1048e631cc201bc035831f02aa39c403a80c5056e0d8c073848305da0244739862f1cd2102e2fa872a87eb0acc72f8209055a016470f8e631cd6420c730806f00ba0ff420c8413083639bc7348e7307ea362c0e38e5487eb021c371872922990ace02c8e1f0566398c12d8e5b1cc20d8c20542b39cd6420c730806f00d60c7c03a8e6307ea441415983fd0832104c20d8e5b1cde39a4739820501124c4c15890630b4e41721face631cd6420c730806f00d60c7c0aa8e7100b2387c02e80751cbe021c156875520c60adc1fa80e707fa10643718e6f0b4f362c9808e5487eb397c04888951cd216bc73985f5112d0ace7358e6100de01ac02c8e1f00ea44140a684130c5e3994734804d807e0132037c3f51cce0c7c02c8e1f1cd6420c200806f1cd243cc85087710b4e397ca1582b30c5e499c21345a7a85601bc7348e671cd60fd40aa8e7100ea169c72e82b5223e40fa2d3c31f00b2387c8798753213a0554738820909064534739406f80de50ac1dfc2b705d90ace03a9375220905361598fe480df0fd403a809121fe39747358e6702aa39c402c8e1f0c8a39cc15885c104b6396c03782df227e0b6a037c1551ce219147398e6b0c8e352c35180591c3e0ac42e0825b1cb6102c72f814d1cde398c2009083063e01d4732836f237a01bc93085491c560efa205c2b326650fd6733831f02aa39c4072840b0d42169ca15848305da) (ReplayFast.packedGroup 6 0x531273fce7f07563da273fd3bb00a23f8c0689293041639fc1184f6980a23f8c0689293041616f4a624f4b8c1208025a7c4ad096e2d3a797ccb52942330a791c0cb1fc53bd6202863508550bae084836705d53bb62ac81cf0aa109263bd82489dcb19f49324edf80aa08c2752c07912ca00ec0014e81895a529a73fc5ed278d39f620b83d29cf734648e6914a9157023c4554e73810a4202738c471129502ee1ff80fb0176437a428c1d3067a2142737ce8723ce500a736c0b317bd2bc65788a6d0bae299a578c5d90bca2bc2735c05f00c23bd2734cfa91e123d720a8c151135d1fee20287fa9ccb39940d84e679ff2252a732d315033d398e04382a70dbd38ee69391071225117630385f11c75095e1c3845d04ad398633686710b91397e3a0866f2a013976211863e9cb712dc81c4e598cfa177c34b4e398bda38e272bcf431eee09647ac4e558256483a720c08b053538ee2c591fd0452164a71aca5f0bce2b02103c207040a3d2a717c10103ed38b6ab589b09c5704a42b84e1f85da0a6a70dc6710db530ae61284b71855347668e84b919f138360f093489be311049e9940903a621426cac53324b9362e09081629b0719c433683210b9111ee33f84370a121a54a34847a8f0f10dc3c392b692fb06f44be4575837a15d205cc03f017116a613085a89aa3021caac4a23805e288a6a5c57725ad0a0e2bb82828c8313243204d3184be4a12693c40726c921d61ee8874855b13ec1564d19880245620c6c5390319344e146903a9a0b4af48af4ce189e24eaa66dc08b22013316300918c991f03aca9c4c5585be4ce24b2c0391a4d05b60b6896492ab11bc4aa4bff898a48425fec60329d92fce27d92ec97bf13cc8fd42d583560b520e4c1a103912ed6345957296c7020c73e419f83a2067a56bc60329d128b627e91f694530beca6d4a258c064fc2511c01d1fe9274e27d9112932304049d240c589ca03124c4c057207925f607681e29297070caa2401185260042483c40907ba14fc1e394710ff123fe27d855891db015c09c902d24b109a601e82692389237628988d38f321c1a45dc137026a15c2382c55d0bae12b43824897870e12dc90d48958d7e0a3a449c603232d21deac484ce90df567c14d45698aba15a4a2548678aee17ca432c1ef06d51636128929b0ade16323fec2e30fe317fc2f886508fd3403c9bf47cd841a34823dfc52f230d186630182df0c3253b23cfc5f104e51c16382900c843b092c10e447d88fa1a523aec609232d1d0e93186968e6b13f4814472d825651da395c4fd2b091ca6923836a8e2f12d4a44471586962aaa388c38728261c169f6857a8e0748f427346ff89f6155237ac0a107951bce34784a28a5b14b40c446e982420c02371c4a3022e489236ec2c104a91a162ee86848db70cb416085e88d7717fc2c646b79e3a3bc40b78e368d6b100421346b1808a0e24a7a80968c8712c4a3f461d89624dfa30dc5010371186611682310c0643522fac48b26e11706264813e80ef100403b45b582ee45022bac175132114f6338935a8a3f054c2ba902325f5145e344852509bb18a4356447f81a250c222bc10101610f661fd84f507b20fca1fac4a5076102e605c88fe873305dc8a4906722810dfe8e2840126a90cbe0da8053036507f602b8055036d035606580d503f90ca61c3946a863f04640cc41c9823207240cc42d582020b3e02980ac8567147c0c442ad8cc23f7a147c4230c710a1e3d78737120e15f2139c60305be194212bc3870af5085e2b585ed0b1d06360c6867f0d0242c410b42498caa115a109c3a3265106360c682130d022ff41ab8c54847f182415142138c5219fc3408213042f2fcc1a68c8e84271a04291821311a623445ef84c72a3a155a109c357069a305a0c6c67d0d0206320cac6030ca106365ff834d193d054e0188021027105460988ad681934eb406484bb097a336a0a7d56d1451049e048841524ed048e284929481934eb468293ad09723382063ceff1da605ac723407b80f6292451684ab147103160ea946e817b0754823407faa2601fc75681791c4d01fe0b9816d1c4901ee03d947d144901ee25b8a2280eb4d044a5406f8c0e164202cc609099d00ae162927a805304f499d4011820601540578fd32149003607c8122800f134438b400581f645f2001c00d061a00ac72e85171caa000c0028007209e396c6628b62800f01640088006801b01640088005021600ac72e80030a2e3954002800d1cbe331472d820b019100360158e5d001a145c72a80591c3e004472c816f000a03a40148075042601bc72b906b006e00f472d8287045501be19f927f246e411c27b8bb68057398c28b8e5500b2387c0088e5902de0014074802b1cb600f400182a91cc20d8c1568e5f001a00a403a832f061a41ac72b833f24fe4c54823402b80060aa473082ad06510036001800501a6034406580591c3e003472e82a905620ab4837825b1cc239cc72f8e711cb6398c1b18645050e0b9a006c003018e0032008c003000a042473082a71cbe0aac73982a91cba031c28b8e550022399c01586c52b52568a015c0050212398400182a91cba52046ca401180060a9c72f82ab1ce60aa472e91391f89001e0858004800705440038e5d0006003689c85171caa001407480d100b2387c127825520a2396c13282691cc2)) (q (ReplayFast.packedGroup 6 0x1c7de46f58c06521a32ac5090fd1194e00394a48c8f3f7c6a546198a3a4cdca5784ea8bf30e1c382431b86364a820cdc19b09d505262f081488af70e1c44b86530caa3b142bd4569a87a46b22a9c2230bb24d2a285c00725aa180429391030c9a1bd48fa44898c1202a41504475a0f60a7a1ddc3c311890c3e00383512a2e5494432423b88463e4a11cc5071df907860038efd0a2e0b1494f41a5805e51b20a4d43d2729051e28e855081bf11e4a3d40dd8a3a1ab206dc51d0aa5033629584a0818f001c4ac920b04f23daa039d4fd037101c618c82ba80d7001c04581411f7a1d02034c36725a5019623c8e7a80b704248d94025822e0582011c48902c100661b78388800f001c2858007004a008c00c88e1027d001e02d883506ce001c03289191101019601280230032113409f4025804a001c02d880b106a0d9c99e405b910e01ac032805b0761019e7c58f590b423e8a02dc8c7000e016c34080710fda1cdc186806b00d2019c032802300322004440880b027e0cd409880c71d9e3ab47668ecb1c4a3b1c9fd84010292012c07e82a91ca501c603580650d2e1a642e9941880b7001c44c4027924e0a3c2839452800f001c012c30f0669001e00381e1004a1a7c35085f901be036c066806900ce019402d80270046006406e850b127a04fc99e81f9034a432c28184f707a20c3c23a88df12b625144b981311c4a3b1c7568ed100e601c411d8239028e05241dd447581be009c1e8806700ca0064011893d027e01fc254933d03ba20d403584751f7e1fb43fa877b0f52151428384a7085e4bfc49c88a7101a255c13985f10c3111d6033806500fe12a499e81dd119a234409891ff1da23acc268854481bb001c0f080250bf2037449e8821107a12dc402850309ee207c4148433061e20447df92010fda1fac2ad877b0e7a4314a038387266a20bc2f69388886b12c48094025804a001c0f0893d0a1508be12c8d34804b20d41a68007004a008c00c813b019a036c0fc83352a690376003850a804b20d406e8365106a01a4032802506ce484a06ec835000e036c011850b28c625b41a59046804b006401284350455001e41a80dd000e0b7c11784351036246a117c83504e617c4066801909fa13ec0568618800f037400385f112ed001e011847509f613e4a5884c70a9213f4278919301b6555c00c8027004a08bc011813b01be0f44035806710ae22cc7558ebd1d763b0475f8eb100063b0c1f1800688eb037403480650032009418783350456217c48d85f10c8e22cc6d886a2886b006401291c326a1037606e830f869a20d206ec0dd11be212418788d7106a07cc46d85e700ce019444d833510224cf403a937309521324ac4869b119a5214465430f89fa19dc3518607113503764bf80dd019a01a40338065061e131c264856908ea10d44b4814b1de2389c12f825b1dee3bbc17482931e9639d477f8ef907c6251223ac0230032153409f933c886b12a47df84c9098e20d406e80cd00d2019c032843502963bc4713825f04b63bdc77789111dfe3be417482931e9639d41f18852886b1fd437c87ed0ef614e40338949102a11d441b8435104920de0a48f03038205f223ac83500ce0194095933b03e6216a21ac539106a019c0328023003210d476b8e0d08e9209641a8efb06ce3dc240ac06b00d2019c0328ef11ea638dc7ad814902d610d620684348ad3205441a430f9cd235842b48837257e1fac340830d00d601a403388251e7a3fd4410887b08623c047ac8f8b061e4cd423c86b91f3e156ca9f4ff589f2156279ec83503e63fd479e887a9feb20d4034806506ce538279ec023003204e44854e69907a358641a801900ce019403f80231ac201d262ad13518a921ee43d8825095a2082706c1f3027535860f9813892ef019403583b2926313cc90c4925a0fe1b146b0479b88020e4a22cc5db124910d681c85110f3642848ac8393086a1162495c607232d249633e860f0e8508fe054823e924302dc84d48e1898a3832463c4c50992142a43dc4bb096a2522427ce691e7920d64988835124221ec72c87f30f7623844278357118d213e427892b0d0a249241ac97710693d1e2f086810e8520d6427883501ba0334034806510f60bb442a4977909e03740668019004a17b443d82ed046220d448dc06900ca484a427c84f12ee2482427c83500d601a44278ff512363cf47988e698b423d1a48dce690be2246c43d4ff5803200947fa8e698b2a530c41a884f00d601a473450518aba5152427d051109d415627c8550a0a324c441a80cd00d221ec1e0823d0be2120c9939330906b20d4198504f8c1e18e22b4c52324bd159e2b38568923313e448c434183de52f213ec675068209f281ec67d0d022c3281dc50108d52e8ea498ba9095a2e8a814c41903b6336a807c3df07cd40360ed8efca0131a7432450078d3e1542747d0071d3603f4747500781de03c47ba5005820a0daa214cfd30851400e1f1804506de055cabc838a9fff138420a94e49feb17c411840bb8a7e02ea7f2c40f072d1d8e23c87629fb32d0466c85e319a13f5e1ff83df084a3f4e85e80969f8b13e42354f779f7a11a27b9c36f1ee501ee064807a9ee7018c20790a28c8719fc3214f6f8cea3dae224844700693da67d186351eed38ae3378e2a9cff01447f180d12526082c73f85b10b76) (q (ReplayFast.packedGroup 6 0x21925d9c5ff2a4e2dca59acc870976283a513cbb30bae179459a4831891a289a329caf90bbe29fa0c5c24b005a40a40c585011062133c1ac84c90ca520c6418900c8f0f14042e246ff985a312c95b8c568b8b1a3c1d184c508721b8c9c542e58a5a1104a5d9438831740a412585d31cd213f4a958689290e187c7938fed0dfe149ca4f80dd0c9e461428382b70ab20d8417284a902064abc8df818b0b8a0e3c3c34e699cd240a4267824b201b174c30f900d06c20adc3274e69849620c601685d30d12521c30f83510d3a193c16d83a11cd220c4983505b80ae00d2816cc49096a27ea814d52b1d55084e34782129d5729f42f28a588dff5634313897920560b9437f95151d552fde33f868117ed389e713829ca027040414f4ff58c1246727f6c02d0ba61a2447b861f06a23fae16d864e9f8704f400146f58ba61bd27dfc13109761a6479e87ed0af21dec9a64fbd822e559a7cfc52501cd3dfe6ae917f0d593bee08182ce84970d341258357299533d677d85df19e93df62678b729eef015402b81b89ee326dc2ef8a0e8497092c2ff85d328a20d341af835719b62dca65dc03510ca51625c4cb890bce177c65d4f6fa83e08aa675c607296929fe5c084cf14fd28aeab48ceb097a28aa7b5ca83099e2e127b4d0bf0ab13cf634c87ed0ef61cdc9cf830a9df72d242ed8b4a967f108c59f4bbf8bbe2efa710c58f0b2619bc7104b8997122ce277cc0e1019e0ba2762c9c50bb627225c4c5db16692d3e0188021209a181c5c4424d969e0932736c5bb0b1d360e00e8d830ba6542c33b802d0b1619bc3348e6c99d304d4aa54b89805a174c432858a829f053c2ef8b8919d212f44dd4b89896e2e22674cce90bbe2d12760cc37096230ea74acd5d0c9138ce9b383f29c4f47cc14f4d838ba6164a673ce491daa05d47944cdd9c664ff466e4a27948212dc513424b86ae092a578caf11765336e01685d30c062014328424b849631e663c8b1f0bbe319a63cc5d70bca2c825d9ccb10bbe2cca5a1c01d015d1bce21c84a68a5b11042964621829e177c2eb848d138517169b583b28b7b525c8da956e84970d34713861f0672389c12585bd0cf2174c66d864f03b60adc9d989190b8a521c9da81070765171633c86910ba60e741d08537290e10ec2798d8326be171427693710659172e1db804f08d516f619c861f08721314a1783a30de6174c1938e948b7739fc1d943219766339a126cb4309622d12125ce270ba618842e5832118f20934265807b0b96336c71385d30b7a092c348802d067237d47cd867503b6187c1ab958d106214dc3278fa31ffe40a445391a11f2a3a7401b92571ec509361d186911c4e174c8d38cdb005a172c1268e270ba616ec32783a303b656641d945cb99b631e43488e270ba6172c0ed861f290e360cac685370b921a841c0937129513af61ae80e68b97174c71383a30c3e172a2dec5bd075d0d561a9835501cd188607280d30c424422730c69d0ca1336e7938e2698f3389c30f8cda8f0f1e1c33f8b2d0bca324a3c3ce610bca324c6598c790f0e3272730cb2d16522cbc3c38b3699b7389c2e986490c06193ca799071005a398412695990766389c2e986492012180c32790711cc209349d994f319b63af4348839d0b7a360c33a80dd1fd646fc5394e619c4e174c32486030672193ca7990091d7a1a440168e61065a0adc034937122f6040c9578a729d7b174c1d184c7075d3aee14e8edf053d3ace00b90709d5718044bc810307953a6e247832c9d33056c09c4e958b9639849e14e75a7924e5c2a84e6d913211a2734c6210742172a71dc41d0572039a713ce270bca17841ab8b249a0738ec68184b5148d38ee25e84b1146d051e27881469c6712d42568a268a37146c4884e279c4e0d3465a462b8c5618a40734e279c4e179c58f4e2b826a001a713c3450bce2cca514ca2929c5388635084629c1b040c8464d619ed23e6a562c12b2a9528b619a8fa093131cf4a03497f89521cd24bbc0a90a0606d24b9c437231125b614f8ff31dbd25a644984ce8cab12c432a450b8a4a142a4adc51d1cd91f063d687c128e5256627f8fde92af1a242b88674929307348c849458396059249ecf8f1d3e3e947ce8f0500ca3e0a49cc0d301c607da48dc53301cd1196280921d08ca10fc03948d185022342476ced11dae3acc76784d108f238ea470c8e111da0f7c1ee8e9491db3df41f18e9891c33a6c7c983e11efd237e44f885291b74af404f89110a4a214a26ec68b0a661372039c073036d235e40d836a91a32f7ca4548cd8a4a149c412c34f1049232e19a908c918f040c17648c58fca4e4a3b1c1c7021e1d8a45dcbb510a51b0699086c10c3922ce27e86528163040c0584007800e3dda455c0071155229e0038f6e9137001c7154899800e262222ec00708b9225e00388ba910f001c4764127800e049a440c007253d15c600385708057001c015487b800e2b12432c00723f9216e003902c90af001ca924853800e545a424c0072a3920f600391f4906f001c7194835800e528a1a4c007069120be00394269053001ca6b4825800e3f0a410c00727cd0bfe00382fe903f001c8824815800e49e2408c00724a1202e0038e20900b001c8814801800e475a0f5c00703d51fa60038a2c8e0b001c7f642db800e0b6a073c00701cd00d600380348df3) (ReplayFast.packedGroup 6 0x2f9465a48c58a023e8426288c51e0a052c64c93691925283e34086950fda1ebc66f87c30fd626dc5998d1519ce2fa2403cff101650f0650788070be2297c677952b066e4f7c1e08abc941f201c2ff8677296a283a6c5d3e3261219326c1c67706552f6609b813510c9283e67f880727ca2cbc67792c709ee140c0a78807066e17c422e8fa10062132c1eb81871f324f7c5ec86810e2e0f045079043193d2cbe28085f119de117497282291c551c5e4db9043165d185e19b87170c2e48ec99593db2329201e4038abb0d02201c0a786950fda1ebca0b92c2900f053c34086950fda1ebc66f88071b0614b464286810d2a1fb43d7889319bd360e34086950fda1ebc66f87c30abe4b0c10f848919cf157c340930d223a2ca659585691651337e5c9888b2585201e3408cdf100e28344498ca2900f180c0a786950fda1dec3d792c32336088c1848b2b100e2cb266fc14f19be28245068a0b17ca26da66fc893029e1a0434a8ca317d21faa651cce719252fa62af868105e6447466f8b2c97cb088c32143c597ca2fa4743860f1cde1fcc13886bf078a0a7264ec36f06fd3206811940898ef31a42b48c3097b331dc1e18c80901f284c8218ca28a5b053c34086950fda1f0c3bd8737141a113455d82f302620c2c81c8c1b043e327497f880f09ee11042968519031e52b432c848923c24fcc5ec491b8c1e0a3a29ac535123511fe23f88009a2b51fc2af821f0911342604e80e699cf250c6424c0b9816322a30bc71702ca4cac0e58ce68723159430b83910b4533fe7be8a7283c34b040f048df8696237a063d2e3018d15ee25b857a8c8f140c323450b8a3a142a67ac0fd1de911ee258847a96b3100c5ac4b4981f62d220f2c0fb03c901de079807699df17c4a2042138bda084a175c2b705d5301e3458d94944700c45114bbf8646362a5c4c43d274d25ee1ff897a911f017444747fb85561fea2c6c2b50b1916ae15485aa800b07040024b5983824482122c25b04892d46153916e91530ac44544b498802456a0f2c1c103c914f62f8853c918b4cac4624489891252ac1fc4b0d961a12b425d89f8961b27dc25a8c3695f7267425a8aa0828713d40a1485180f63e82347c67310a24cda2efc62910a5176e254855900f506562658fa082871a241d184410285062e1d1868f08721b8c908414f8ba6053c0c58afb25ca181c5a88b591712176c0ca868119ea174c5df85de8bb7092c2ed85e7161a1a045a485d31d8a2efe09884bb288a3cf25c4c02d0ba61404a858d831c5600d25a8c18b0fee2bee57d818b029e092c5ac8bbf17122d425dfcaf90bce2e125c4c4cf16160cd46034b5fa22a33ba5a8cbbf0bb6179c57f4afb831619dc5a88afb0c0e52d45ac4afb829e2e642f38afa96a3062c0a78b510c0e23ac5c44b51829e3df456085e714b12d2e2998852939307cc27e94c12a09062e0a7818b19fe2d7c5ac8b0b1696272439a8943098e2d425afc14f19fe3cba585c4c90e6928962648bf50e2d062e0a7818b144a2c2c0c5c14f16ba053c5ac82f319fe27240c58fd50fd61cf45af903516a12d7e7ea87eb0e7a1fb439b868104961e1c5a58fbf02622d7c9fd825d280d33fe2f385e116660d2c58f4cf1899e2dfa585c5e70bc2092c5854c7b98f633fa66fc73d2069264e50987171931078628e81e0931f264c8f4898e9817250c64c4c0789fa4a2c0f9908d042e53ec7bb82ef85260bba5dfcbbf16012d465a885e51a112fd60b1932b087e4f2a4e4c9c90bca29325a5ccf10bca2d2a584c6811611062e0c58d1496b3053c71a8b590bce2e561a58a5c96b3053c587c34b1559177e52885df13912bc67408cdf097628da513c34b14e1050e29590af028506561258195161d28961258c070bca2c3a37ac34b154d1aee8f890b08b8b19fc3408bf4832b177c605419189f217120c5c5e516b1061e1d192e50ad65044109414f829e062c30191970dea053c0c58603005a174ca288651219e0b840c381912a1651041d2946683231bd40c585d304e62bc20c3c4391729053e0c58191029e065400b935c829f062c30185d328a206440c5802d144e11740188a230cee1bd412585d304e6180c793832b19b619448678187029e1aec10f90bb039a06c40958a250bbe39d43408bd09ceb3dc464f9043190d289681e8f3d16551aee0c392c725ca1aec51281af1ce93c9e1ad8cda944f062c37a85d304e6289a0cac18b0ba60652755c057036139d6337867103ae04a237ac6f503153016340867d180931e662b8509189506460c58191019e034c66d41918316180c2e994510321064e0c981db09d506460c58603005a174c0c8948718f2117400e8031074a3f8c1d94c7998f2062c30185d3290e2bc263cc02d10a52ece05984ea8323062c30185d3290e39d45d9835b18f200b42e9845d258e194c01883d3032214125d9c603005a174c402883d0c952e56262868b01ce45ec29a84a089df2ed445d80cf03de20820c5c18b09de2e5433b8bb289df2e545394191889214c40c884ee972b00b42e9818b0bfe51443fe88528ca717fcaa7921512f242942b683d88317062c7558653172a00b42e989110d56149c2928fea972b2e4c2eb8b948ca7062c75584cf0ca539d601685d30a462ed485884c71cea00ac2ab4321a73a0c82734c8f706a221244104bf78cfa2fda674c66f19d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31dc62047b7a57e1edc34245f9988231a46188c6f0bf2313a5cbcb25163a2c8c590891b16292b6e21884ab20810b2e16584bd15b5275e1e193e8901f203c34a87ed13ae10cc2b487df0aba30ba4ebcc3f13ae30da407cc39188e203c6144b6d97962f545e48bc5084610d25aac4bd096227e256dc4b515b5275e21b9474862b11c418a44d789ae275c25a8ba8849b09345ad8b5309562d3259bc351032d2cd668084b514892cce220940895672acc66c4b31882e1ab2172d40b05c92cbe2228c80965b0e1c9354b2b99e612e468b41898a620622428c4cb10a12ca633f867d1a0d2c1ea2b93e88b4b15742d2419b86be14744cf84f106ba47740cd4af1a99e2f32560cec1095a12dc624431f915a0c7c13fc0e104fe2172159c2b301cd12be57884ae815f01cc05780cf208d2af6917857c914f00840198091114e0f524c5d2ef053925ae2f0857a92bb175452b4843908625744c584ab12d52ae60e38f16956b347452b4ab3870e33e2544ce4d1e5a05bc782438589420e9c2534095812a0e1476e4a7387aa516c8c348a984b622a20a5c9cb02962c4252fcf5902e63bc22cbc5970b32166c7c845979ea6165c7af4a259f3a3e0c1f18e9e941f03ac0798e8290f321e49614a0b8c0a4672504c4791f21052e0a58b52940f2d041e18b5493c33e447af859b1f512696a6f832c93473c1c77f86351ded095e2ea855d04ad0ef61de8ce88a17142c2aa48d1887e2342494c4fb11fe24a47768e2e8c330d7c34684f106ae147406e819b082e0f4c30c8031032d267e34680dc93271f0ca2b949a92530f2c45848c987ba0f8c7514313862612f425d8c8290e32f1c5e68bcf0af62f1206dc4f101b50336220868b0199207632c845a9033180ca16454388460a3c40689270c7e150c15581c120e9203e25685688f0f08a40034741811e022c1504717a7f2127a31ccf0d28164f52308c6072519151e48f88052ac6039a296cc2d1896315c63c92b68a33157c96786b88913157c832443d887640bc438424989f22d949138741233a10f482a8eed0ab242547f883f2832309245088249032212ec6448489032212f41249093195512260c884b5192e0926244824913c11226124819109762f6c0c884bd096a09245ee909317c1092628c8191097612241248b8a8913122428cc249139d12260c884bd096a09245c8909317190f162f8954e87770e1c1dd43c1934612b44d24313940e12dc50542cb934e12c44d24249859609244cf42cb8492064425d8ab30596064425a824921262ad2165c191097a2ae4124c2cb032209245038c7f096e5264505424985960bcc3408191029e0c4c495824914190c4e50584b1261a2822165c191097a12ec340814f06260b2c63f8c830d2e1fcc3dd9303190a19dc0c3832b166a1a1464542cb8626064425e84b506661a040a786790a020b2c34b87f30f760f0419592db0fee12243428c9487834b6c64842cb8d02053c16586812606329a189c19109762cac0c884b50a024b6c59642cb85e609248498c9284931a5c3f6855f141e1f7a0c8c19117ce0644508824903222afa124c191172e06441248cb30c0e19dc340892b1912410c7928ca0849306441248cbf166e053c34086950fd61cf43f6877b0e6e1ebc17992b9044619649fd92ff02563224aa5843920420c4a124c1911252053c34086950fda1dec1248cb31b062cbc6558c89256248ac65042498322053c3408695166e1fb439b82f304460c2c0988893191106460c889e1049206445b642498492064454442498322053c1e082cb17c6181c34d87ed12562f6c09882491e7a087c71c83c487830644464814f05962f8c5978bdb0d3604c43f682491e7a087c67742cbaa5a2c1a0c8c2cb14e60f041658191029e1a0434a87f30f76297c34287f71579122627c84c925b62fd44c943c187822b04165c489139e064433b8607296a122440e8819136e14640a786810d2a1fd43d487f30d7e282c296863f0c720b2416586110a8e40440e090728a5b108c43f8a048a3312241e08a12891314b424487170d022e2c4a1904316e62e3428c8b8e8e2f14b40c886178cee33aa296c52d091206440a78cff0d021a543f987bb0fda1dec38b86850c2e181c33b81871e4a1e1a0c3c5ed030d1e1e6438ca92562327a30bc33709963e8430b85ed19291c5e5988b2b0e2e1b045899421165914b61e08489032219dc3408c8b19fe4d4c40744898a020cdc244852d25b628945c6452d92560642244c191125633fa0c8c4890322053c34086950fda1ebc296419189121e1c1e0814f0d021a543f987bb032232d45998685196112260a786810d2a1fb43d792c3282e1e1c1e0814f0d021a543f987bb0fda1ebc2448cb516661a1465881910a5b28340a78cdf0a5a328a0c8ca0d066e06445128c928913053c3c386810d2a1fb43d792c3043e157c3e18cdf0912088c340855f16524804507c42f12112316150940105451e1e0a783c10f0e1a0434a87ed0f5e2aec2af93b68f0f0f040a786810d2a1fb43d78a0f0f0e28349b48a128f0f053c1e08787029e1a0434a87ed0f5e337c3e188c50a5a3454673452d8a5a3212462c14f0782283c34086950fda1ebc605936919451e1e34086950fda1ebc5078be9066e23142f9878717ca1a0434a87eb0e7a1fb43d782f326d240d46494be9995a4da46534be59932) (ReplayFast.packedGroup 6 0x21042f0949490832bf42f38bb8901b1b7442f4639862a0d24221431f8d3a310a0d4d56525f90656046809109d501be037831f13d101be477884113d627a403793e50c7101be0ca88ef13d2181c42081a9101a01bc2b7835d251e0a8414e809d05d920361ab81a8832b27a44f58841035219dc906891f08ba19a40ca897f00f506564f589e9123e11742f8920d108206a40a786770cd2203419c815b03291b6e0ad86da93d723bc27e8fef13d306a442089e786ae2dca417d2c10a3a20ba4f1c0f11fad275e0298c4692ff056c406c339101923be42081a906ae2a6a44ac66f17b2552a420c34d035120363378e1a8dc7140400e813700e5110ea458b4324110c560f984fd11dd087617c821c84731fcc35f84cf0dc63daa0efc345251d06a60ef86770352140418a41a98352077c40684430472184422c8bd5063e275c5e8481f97c22f52221c1910886315411c480d83be19dc27e8315a69e08e60d4819106962daa0d4c459032208e418a81a90d0220340a786970fe61afc31786071c722e5a406cb2508862b5a371cb7d14fe2e0c48d8b74862b077c27e8677269e08e60c881a906962be20d4c1df03520c5411c892b0a02133c96d8b548c7314040378bd9271d08e60d481df062a33bc0a7892b0d021a543fa87a90fe61afc2678f6b16ea2df45c088950472249a18ac1df03222c2c0d4c31519de18e418a86071c72077c18a86070cee52d40d484b7097633bc4f446398322181c71c834b163106be26e88528353077c0c883150c0e19dc0a786810d2a1fac39e82f306961a8c037866f0ce215bca88826d035206bc31c92ad025118e6303856f10ca028ca884315829e116418a863916fa2ddc25b880c8c730c546778f6a862b18e40ef819108b207cc27e814f12fe1a0434a87ed0ef61e445c18b7716ea0c545bd46398dc6116467781df029e3dac40684a90c722e8a406c68117061edc34a87f30fea1afc3d48b7516fa29fc396c689004d1b8e0ef81910b27147448844598696064218ad4230e5a40e20efccef03bd09fe39f831483bf077c587819083bf077c13f8a951516296c53786770c0e507454783c3063e4ffc549427f83be09fc54681df029e2a545458a91096e108c34d8a6f0fe6181c35f904f1c722a4a0efc27f03be053c340859283bf06445ca868103be19dc22c8a810c0e50745719043135911660a786810d2e1fcc3dd81910d0a11640c8856b0bda3d3c51341df8d02077c13f814f0b271a5c3f987bb15aa29dc18f8ad283bf053c34086970fe61eec0ef8a6115921a1453a831f158d077e0a786810d2e0bcc3f5873d26861fd43d487f30d7e164c4208a65096e0a3c72e880d124e150c20882ab01f2077c82c4593829e1a0434b87f50f521fcc35f87bb0322085c0a7859315d22a0425b806f0cd2009a2c9c68508b30d2c55442398c1a08e218fc6071c7109fe10b8cef04fe053c18f84a92446116454884bd0b2601bc2ad89e713d627bc4f18be313d9164e18f827f08b22a4425e899a88b3116418f84a91c42085c677827f032219dc2c9860700de19bc33484671ca20cd416586e307560e7c90982dd059e0a8440f90cd03b60e122c9ca8115061edc53f4459863e09fc53284bd13310c7e10b8cef04fe06440a78677063e181c03785930cde19a47288a5915f60b1c34d87f30d7e299c5488a69152e11645494a69981a39745f64a678d361fcc35f8a6714d22c3c3db8e5d158d29a65648e5d15e5299e5758ae70f6e2ba252cc14f19de085c13f8a65063e181c52c82c70d361fcc35f8a6b14d218fc22c8b3e94b30a741388a6b14d23b94533431f829e09fc6778a6f14b2312c350821718c629ec18f4c6388c610bc9008a7f0aca2a0218fc3350dba0c7c68f4c4b9c7219dc2c8866f0cd239442c98cef04fe053c52c8afb14f70b1c34086950fe61afc53d8a830c7e108c53a4afb863e0cd472b431f875a0cd4909427f84fe33bc484866f00de2a0a13fc4f904fe12a448592db1212488c3378673087e01bc09c801f063e2bea13fc3350c5e13e433b890b09924b6c4848e21244619ac3378673087e17b40378139003e013c13f825318964d8ca3283b09897538452e4c4996660d2c180442981e210a2222c4450d1652fca044c4793160b3c068828484370a6c10d928e88fb19fc23e4c43834a411261bcc3507863172618c08f0116032c06b8e1e8bc7178c57b4c2f89ae4cfa605c14f0d352c7e88b9111053d2916067931e948728fc1e18a208e2f1c5c24e49e9948a290c52387b713d11f063e092c284ff22b413f8fc0962f31f466083c3194912ae6328c450956314a58ac1fd287d25ae5928b17163e2c744b58b149703053c5f08b830f6e2e02172c68b1e1a14ac1724bd3969a33cc2f18cf8978b1e8c3ea802685df01541774af1897a53aa2a3c6030a8d225695f87f316fa22545ba49d797962f1457889d717a52c6658c8c3e97eb2c8c5908b15163a2c6c2b28be29633310462187b7178d12b65918b21162a2c9458b8b1b16320f0c25693e897d31afc3d4854297cf086494749fb897627ea569ca6315a61a145464be598c630cc635857b18852f8e30783c308463caa5f0cbd3179a2f1448d8bd097bb1a2c220852b1b120b143168c07082e55825edcb2718ea178c6364b5596aa40b244dc67111352c2633f8b08849313241244ba9829e)) (q (ReplayFast.packedGroup 6 0x1a8c6fc836710a621ec44285f309ba18a202cc50b02860cd42bb822d0526140c96c81ef03d2115434e860100b22214314836710a608d41a7853325ea13742c182b121d617cc40693090bf23d947bc8f151f3a3e94735857d095918a619a850325b207bc2658fa10be6177c1b38d611ed5160e0af81210b0515f62be8ab91dd515f60e181c51e0503d607e80f51c8d050e0a1856887e314bc3148efc8287142c1498143125a140c8fc834f11be0ba48c3841507e1050e1a5835108aa142c14985030aee1a748d8809f203e4ea408c9047027e007c1f9857d02864f7462445f99e1a1374a459249165d160e26e8b2e8afb142c2678a6715f1145e019889888cb02a43049235036a0464a7d813f003e231222ac50b052611940548609122211541e544658a16352c488851d0a4a149c904809f11bd11560f98503015206d430484e51fd10a4e28585770a2e010c28a821f27c20a4c1a584550cf2140489e857309521194095813704620844107821b0cae340a2b9c5010d361fb4143812b126201ca22ac5170086087c1498455069630ac2bb8be510e21a047e8926f0abe0e1c62044558086087c34d8fcf0fda1ebc143857d0b0615842b185f90a2e1a6c3f68043043e1ebc91987f50f521fcc35f877b052611541a58573187e1cb461d42938aee1454021850b0526465c14a88ca806700cc97545f9943e01240968131127624dc80a42938a16010c2bb851503e613f419a94fb052642322bdcaf113f630ea06dc1f3257a1cac06d834b119915ce2bb8be48a871fd43d487f30d7e1fb43b289230a85110e41a8342862b110c18a45178a1615dc0218515254a0d2c1a885168ae31a9c36145178c060b7c43d907d2965145611680428a1706441a58715150e1a042af911d14b912b61538f6088b7275c462439180862a6c1ab8390887b0e1c22d43918086064218fd1b907610c3e33e868115250abe27d850a851713cc21e424f8d060e4206cc25f01b108762b9821c843719e49f7406b80a601aa10ac0fb174904a61b8897a80d30adc03440d988023bca008c44f0021010e1a6814f123e15ec1a5804301b20b7493981290c5215c2094c06f029e247c2bd834b01b249cc3218043025212b41b186ab06a217cc1368fa51e8a3cb442b891103820ff47ce831f0a7e079423688d30a2904a61b182dd0d56133497185710bbe0ff42f98fa51e5a3e740e0853f11ba079206cc0430af6053c48f92d101b218a419a830e81b301bc0a7891f00861aac1a586430be64c2406c8911066a347c5fa8b2481b317cc355834f0c5a105c7868bdf122215a41b2885080870d2c1a783510af6190c037814f123e010c1458129058e0d8c93984ad0436165477e857101b20ac428b8419101e18e42fc93eb0576093c00f802f042a0694a45816712ae36646f98dd91b0e368c6f68def010a070c15780fb1ee517e6037814f123e15ec1a58043025249cc32184ad04360a2c77e85710a2e0ac440786970fda1e44283855b0dfe25aa2b8c34b06a2214c046808b255e49f210dc06f029e247c2bd834b008604a493984ad06c60d4432185f304da3d146fc885704360ac418f44ad8a02465c14b8281850206d218fcbf7029e17cc79686970fe62f9435f8729095a17e429f822318bd0ac634594828437482414b94b4825301bc0a7891f0af60d2c021828b0c864b4442982b10a2e3bf426e945b083204a419a831f046e0aec10d867f0d022c242e28bf904463cd218fd3eb0cde225caa5421b8d2e1fac39e940716da2f32094c14f123e15ec968834b00860a2c42982b11dfa10641a7868909ba0c7c9f5866f0ce2086c19a80a306d626442b881ab254204a2407c68110e10c7e15d824f063e0a7237fcac1223a1bfc5d442b1869601bc0a786430be61b7419a8d1f1f52203c592428b83de49b404e86a1255e0a060dc81192915010e1a583510af6190c037814f123e13dc6c48a2302ce0a0416e927300863bf42978853011a474a021d27306c617cc36e826d1cd63cb46fc8f451eba3ea478288571e4a0ac40df83fd05160a5c7b28e9f010e010c07690ec8503053c48f84f706960d3c2bd92d1103e1a2477e852f10a649b41a0809d0d3a0a04437481f80de053c48f86430696164c6c485f30dba2fdc4bf86970fe61afc5cb480f9646183c59045f9829e1a5c3f687f30f221afc40f82f3158217e440786fe8c731d0c5f2457b8c8601bc0a7891f0c720d2c35589110c16465c0a7857a8c73190c037814f123e182c8cb834b0c7215ee2bd8b7e8c73053c48f8a690c71203636e85f3101a412c68f46398696227c1a892091222149419a8e0d0c7129a6321806f029e247c6c4860b232e3c9433080dd066a01ec532c4cb1be920362f9880c8c870d340a7891f0c86180c965926d06a2296e41e86c28c87296c037814f123e133c5328a6916fa2e0caaa864294d3133c44f833509dd15ee5be8b750af62dda533c22316fa2e0c321c64316f12996037814f123e296c6784a61a84a1ab252dc34d029e247c95e835103e6244429283351041247e1a6891e93d71afc62f8c6b051e30b248fcb9506962a1c48f822306961a044f54a59837614da4f6c4b7004d27ae34b87ed0f5e4b0c555497f866a347a48fc06f0de9146e8598bbc85674af428d82b291df2cd425884bd146915a619a836a88ab0e1c22a85689083) (q (ReplayFast.packedGroup 6 0x100c0ee807d08da2234002805d1c6e0ea41d585570e7a3d741258984911b3d5c074882b8eda190e212849b87c63d4203ecf5b0382020c7ab840301d201f43d5947b0eda133421283db07be29d203ec1dd0196371402e8e37020e0eac1d4807d1eb2155c415888d12be05dc68f948f0736126c24a8ec71fe6190c85a4a75894a3d52537c6b702ea122c7de8ec6872f38dc78e8c8f0d6e05d4763802508da123c1cb8f5294d700947634a69916e3b1a504cf1d1c6e1adc0ba871b1d8d24ee6bd86a28f9b0ce4428423f847e1f34390481d997a0d2c638427784ee0a7a3c0c5810f022072079c0f320ed23767d38a091e0d22c656881131c590c7e74f8f9d1c9a3e945128039080610a215fc5b105864a4a0cec557116241542a884fd033a0c7c09e839109e21a845348a6b0e82237432882a30c7217bc1d58101057e4a74400911b03da0ce403f893a91bb29ac2a884f11162155c82a84fd033a29a4252813d07220b1c32293c905be0edc03691b91fc6007ca948e2d067202549d88ed91d9a23747634a6b8aa222c42ab905509fa0674677813d072238b44c590d71d7129a618f8cef027a0e4435083b1075e38b408291b91fc6191400e802105463a341e8898b1d6202547618a691d7d0c7e09e83910836105c49c831f17fa38b404a8b9e94d31344665419d8aae401c034855109fa1a8482a88b10aae1fc49f08033045a4f4431c820d1cfa344c11880511a420d2c1ab835b067206440af88e100fe28820a1c51d0c1213ec332866109d203740e982c5028602848bc951502120a7a057c0af033918a621b862894cf19f48288f6c94bb021c8b449fb8c62109a1cbd159072e3e142d08f5093af10742aa49bb845a262c6de49a39eee08aa4c5cab7177525fe0a78e5c92f719dc65d496b843e010a4abc357032103569f280d4927b0d7c75e493ba426272a49bc229044e00d2374c675041e1ba2496d40b0be20eca491c3dd13ca0dc4902491f80c6022420386de84b30aa412c938291db0f8c433c6d90eee1b543a590a106de055c35a838b0b2a18bc43348dd84ba15e45b0954f1681236e0dc81b502324daa445c88b1725058e247816291a7224c45a81130aee08b402189e68a2f4a9428b48cd9d2a0eca258c4b12609232e0c78f251137199c1a1489783022c52443c4c916c9125e24b84bd09762d12442c14f0d2d125e4dd84b71381124e24b84931fe521c642d9471078d21be1f18fdb02ad218606880cf06c1216e1ff83dd0ff10cf619e9248903f021c970440d8dda1d4423c840d10c24e62407c03f213655dc0798f1e901b06947f94795a27a2c5239ec16302ca00740678fe281c3038439e437b86f63dfa39ec0cf05d90efe462829d02060efa395c0e521f1104608482ec881f10442078f8c88cb19ac23247299ea610347ad4715a6e246ec95746ff89521cd403d46f39972295a371c8950b151b6e40082a28d67181c462456d8cee19bc2b686428ca7181c00f8229014e5442321c69310521b6c01a45918c0e15bc11385908c73404c713457d8d2615f2314c5090f290f162ff85f1078a406ca33839f0ca5184e33b8cef08722ffc26291d51fe6221a2f4c251034a17a2175c69105d5178e2f18a6c8bf31f64a7145df8ce6118a2c1c223136515f617d950c8ae7008c81181608a37054c5c444ada5fa0f5a09bc4c510b604dcaa5446b826e24c2232c66f0ce628a2183d31908c5086610c898a85d750cc08b94e2852755e400c4235811e022c14f41e981461b8a046c08d011e022c95782a0828713eca878ce101cd04d60478e408227001c0c840f58a065052003c14f000d0166297951a800f142c02c82930eba016433c82930a16191c00380a583e6236c48895150a4e4822003c50b028607bc0f480590cf20a4c323889f0aee0d3c42980070d1614d460385830de5001e285814303de016433c82930c8e227c42982350a0645941758365069e07a40b284d7026a1a242ef84550d5a106418383f30d121a6c3f5873d089a142c28183db014a06ac0d1889b08d211ac00385d10b8e10bc1018237075a38a407a8113280e2dba183c68116d503d67668ecb1d923b4c7688edb01ea18d4094413580b219e428582930a064594323814309ae1a6c3f687c30f5e07a40b281ef113e214c1fe823505d60d94183866b0d521a9c9d38463026a06840d58b85170615cc5b1857d1d1e0fcc4d1890300960ee4209805f2936477c49e8613075a4da4a988f750d6638f2183c50b02860a4c1a780590cf2191c44f81ef10a611541f981430a16068c1834455824e2cc2183c50b00b219e41498647028607bc44f885317ee140c26b869b0fda07a40b28365232e0f6c0d583ef08d210bc22a86ab083612b4232855f1f9e0c1c3ef44ad91da3ab222ac50b0286016414985030356465c23580a50cf2191c44f8007040611a421783ef03de214c0f48bf722ca135c0b2823505d60d9422683db0d5a106422a8465279e044c1d68e2888cb0c2428d41138d361fb43e187af0abe3f3c48191e90fbe012c089901506e20dbc7c344559d963b4c76d86351709050e02c829322ba0a4c28580590cf2191c26b850322ca0d3c19a836b05d2027c9d481352aa615ca02cc50b052601641a5845506ce050a22ac72120fa08fa0a1c50308c9016622a850b0526140c2bb814303d207bc96c833500b2) (ReplayFast.packedGroup 6 0x26e07f8e8b1eae3d441f1809b1ea601347ac81051e3a15040838f4d01d2452c36c8777085a18dc1d58f5c813701347ac809b1ea1085607f849b1d15026e0828f1d01fe3a2c7ab80e907c601147e98b48809b00047ab80e9009a3d4c10a8e8b0136041c7a68f5107c60eb47ae86370d6a1dc485081570d56165a04dc2151d163d5c0268f530002034c06880cb1c6e143478e88150a2616b47a8821f0196034c0688f1d102a3d347ab84010136174c01c80e906de0f9c36a86d921421d2c3bb8d1902ae0e2c74884270d06169491788448bd711b468c45ad9e9a3cc400790c91d09144e10a80bb1d1514367458e371eae077404c89711ea1126e0748096842b013400080ff020202640068f5080ef11b424580771de100360818f4d01fe38dc7ab8f53080203a406980d1007e46f484d85950d8a1b3c3648777001a18bc31a862d1ebd00367ab87511a3211b40808f1d02063d34200806301d227942158f550a7203147898085037a0034085c6ab1ebd026678e8a6f1c6d01360008f57090e3d441d38f5d01323a2c07f81031c6e21547a691c10c6e1b3402687bd1eaa4d9c2ca814f0bd502661d38f5d1ea23d5c07483e301323d3408481071c6e042c1cb82151ebd0e5e20289fa842b1aac000410b9e3a1dc43b786c90da62234534409980023d447ab83e30126371406983a71eba121c1638637075238dc0858855013615347f3804d080a3d547af936709c216e2000cf5701a6033c0688f5b0806000429f853b1e3a3d640828801021238dc7458f4d00fa3d4c04c83a701373d5c0748f5d11ea18dc92a40998002033c06880d31eae3d6c29f8f1d1002126c745407d819e03440698f571eb614fc78e88011d16126c06780d101a63d5c29f8f1d10023a2c0828e37007201740848f4d080603a41f386d50db24284364877712ca109c16480990a1a0852000cf5b00fa3d4c0008e8b01363c74134c1051c6e3d5c20180e9017610943b786d307cd02ee24d8f568137020c0318f57080603a404d80051055026e05d8f57080609a471b81071e9a0a9c7a483970ede1b4c7ab80e90936026a1cbcf5701d2034c6e28425085645dc1ed83df0c5e3d742898f5484d33d5c20180e904d21dc4321426980da07747ab80cf21421b2464786b702ea3b1c012846d042b34647a840bb9ebe02ec7a681071c6e042478e80631eae033c10a82690e3a1dc43b686c90f32323c5ac86b702ea11b453542699eae100c074861510de3d4210ace3700723c740e080831eae100c07480cf000a1b7c36290a112c60e5c7ac40bb8106018c7ab80e9055618d467a82150ede3c7436981051c6e00e453a400180fa3d4c0318f5b1eae040c0808f4d1e3a00047aa808901763d7c1558635042902ee7aa837302023c740818f4d01fe38dc0318f571eb618347a88403007e216c1ee8fdd0ee21dbc05d94b704ca1d2c3af82a707161f0443a400f94f638da000c1031e9a3d5c20180e900021b1436787510eee003c2128cf506da0f6c73e8f5e8003040478e81c102063d340318f57080603a40698dc500021094215917719ea0f6c3178f5d1ebe144c7a48e6304d242840074513a5d239f49eb85ad114d09a61b78f50801f3d5c0818f4d19ea3d7c20180e9084a0f6c974842b0c5e040478e81c101fe38dc06980cf1b8a0e4c3ed846d08f2165477893d71e9235443ce8513099a53941e8867500621a340b3400182023c7407f8e3700c63d5c20180e90ee21db48508269000a0004739800f0d6e3c4c1c9846d26e109a60818f4d01a637141558f5f04d20f4c97486a7114d09a60818f4d054e3d241558f5f01fe38dc5408f5680fb3d5c7ad840300fa09a47aa8379116e3a2c07f81031c6e3d3415582a70e7a3d7c7a487711cfa1b24540c0a123d629ee7a8921302a922de7ad807d04d23d547ab8403116e1b5436c86c90eee1cf47a68109020e3c7471b8c8f111a05d476348b79eb601f41348f5506f2032c53d8e37020e04147a68f1d05560a9c7af8f491cfa0f6c6698e85116e13d47988ec72a9a083482d4a7b84d23d5406180e915023d340848f1d14f63b1c0ba90fd191d2a061bc82ab1ebe39f41ed83e694f709a47aa80c31eae100c074888d0d8a1b3c3cc8777084a0f6c25284cd0a25223678e803900da033c53d8c8e84d33d5c20180cf111a1dc43b786c90e961d7c36982691e9a040c08481071d163c7471b83df116e00e46478ec714f7258c35b8f59091e0092134cf5705560a9c1348e8b130b452c7a848f59a622592134cf491eae03fc71b88f51eba09a48698f3091eb3d5c2e98f51007e0f740aa837110ea0e2c13287c0911b3d5c07484250f570f747a8407d9eae3d6c201807d1d1603fc08181011c6e3d343d5873d1eaa216c7a847ab9c6e017478e8f57080603a43b680011ce605ec35b8f1310da3d6239ecf5701d210941ed873c800301743b8876d0d920014000909a8e7b12947ab8dc519ea45dc7af8f5d0b5e4ba4599936680fb3d5c7ad840301d2020c03e8ef100be071c3d5882a80fb3d5c7ad840301d2034c06880cb00fa3c7408288f51c6e017401c873d1eaa0de44468e731e26261424d8fdc930b38dc01c8f5701d2032c9098985191e29de36386d314eb126c04b4985823e37143f293710d26123c24a8f591132257e0bc8ec68e7b38dc01c89e31ead01f60418f571eb6)))) (q (q (ReplayFast.packedGroup 6 0x10947a88ef10ee20dbc0b090a108da0e4a0bdcdc50036058c10a8e3701ee04547a9840100c644f43518291052e05ea10ad1b91fbe1af20b8c01b222e003478e800102c607e40e58ef10036371471b816b1d8e0b547ef905282c704547a9801b001a3c740008dc503563b1c0b18e3702d605e47788f59039605c40ff8f5106de06b40e5803b0d463a2410a846d092212141bf8855242601542c4913d046508561a6816482f73d3490995311e9105c67a8801b001a3c740d18f1303563b1c0b18e3702f23d642a68f5b038a14e40b58ef1039600ec08a8111010a3d4c0b8817b1eaa1344438417b801a3c7400d81ad1b8a1a8c0b181ab03460fbc3ca8069242505c61b780f7080201e47298fdd111e1b3c15283dd23921ddc4008f550856105c30a8f5e82c7445c00d41158036445c00d800d1e3a371471b81151d8e0b54829860902c6014c667416394be503c829805303560b548929128822b38dc7a880f7001a3c740b581791de23d64247887326e200c478983a71eba04548bf93671aba3d6c7aa8f5f09a20f741e39471072d04560068f1d1c6e05ac77881cb02f23d642478165022a0e9c7ae824b1b8a119400d808b074216e44058f5f0c9e21543188b688037006c7a8413b94562ad203ec0f110fa025a00dc01b001a3c746e280688037006c71b8e8b02761d2c00d8e371d1601f409dc3e30daa0f9a03ecf4d1c6e01741f180450106003478e90a10d92259447a91c12426099403e8ec700ae058c09d8f5302e246ec24a848f261d05c61d38a5e82773b1c0068f1d06de10041ca80191a320e2c341844d08da157409d91bb245a068477887b91e26070c3fd85a482c73b1c02e810d022e04647788a5f1e26070c3fd83a71ea60dbc20083951a320e2c3418567157a169203ec00d1e3a05e40b58f591de201f41d38f5280fb0dbc68c838b08da15dc9f0887280373a2c1f180450236006c00e8051009e3cc4763807d1eba15e40b18f4d1a3e3a1438986d5002a0c420b1c3e3008a058c0b88f530e960ea41c684531eb105c636a914a82c70f8c022800d1e3a0e3c1b790030716165c3a388370ea23d6c68c847908da04964398ef080fb0eb41d58f59275e3d4a006c001001a38dc03e8ef102d2427c763411b80023f8a04dc3e30d6101f60068e37000201f4763817701363d6207fc001013745b47a890d91eb60ea47ab872901f614fc05d8099a22e3a2a03ec00d1c6e00043e7400d83ba01b40ba817b0d6e3b1c7ac811701323d6c006807d091e058c9b882eb1e264d9c7a88f5509a2241c7ab407d80da077435b81d700da07740bd8f59013205d476386b7022e058403e8e8b098a518203ec7291ea6045c0b0846d1ea2456424d8752801b01b40ee86b703ae003435b40018002026c745400d86462822000c00d1eb6000478e80ff1ead000600086d5019e034406988011d1626147ab400182363b1c06780d101a6200474581051c6e00347ad80010d92323c0b581791de23d6408a8f5300fa09a208dc0cf01a2034c4008e8b020a38dc01c80010cda19cc7ab80cb1b8a046c0928171041e22641b682310aee3d441f1914b29ea0e2a0b8c0cf01a2034c4008e8b020a38dc01c81091eae03a49098a7712c9049608480cf01a2034c4008e8b020a38dc7ab805724263d44090c9652192452a08ac121091e21ca07fc40301d214fc7a880bb87c6510c8a5409b8002033c04d81212abd026e7ab800d1eb6040478e853f01fe38dc0748ef10d6e079c38586c9101e3d42006c00101d202ec04d8f1d0a263d443218e37042a203c36286cb0dfa1c3400681151e2500367a8809b0c86085471b880f0d8a1d1400680011eae033c0928199117205c21ffc4cd078d00367a88f570b5a003213ec3a91ea500360068f131ea2000405d809b1e3a144c0748e37042a203c36286cb0dfa1c3408ac1e30a7229142668bbf030a0454778400d9ea2000405d809b1e3a144c338866d0ce63d5c07480d11b8a190c71b821500ba203c4b886c91d16040c006809d013e3d3413e92f91e923d541ff8e628c873d447ab85ad820e03fc7a68e8b07c6452c36c87771d22042a289c1bf177e3bc210ac09b01760004338866d019e371401186b681373d4404d8f13019e034406988011d163d5c1f18083020a38dc02e80cb102a3d3405d80010ce219b46e280231de2070c3fd810a8137033c06880d310023a2c7ab83e3020a38dc05d800107ce3564368809b0e8a153452280c502e3133410a409b9eb2026c52f40bb9eae11b47a880bb02e238dcabb86c50ea21bb468c8f530932144c7784215878e3d520b8c0bb1ea23d5c07480ff020a08547458f1d1ea6121c24c8f591de2150421686d70e1a079a05dc0bb020a3c7410a8f53090e12647ac81711de108567a880ff1d1601147ab83e308da34643a986d3042902ee00080bb08da3d447ab8e370b5a3d4c68c87530da6034c06780d10d6e200474583e307cd16b6243849914bd144e236800112963c8478940bb864604848b8409b82f21f9476382f7235101de24380771ea501362a0817b21fa258a000cf51009a3d6404d8e3701763a2c0808f1d02f63d5c2a081031e9a000440786cf0eee33d408540bb813638dc0268f5900023d5c0678f510176297c0bc93af1d8e3d4c24c8024817702ec04d8d591c6d14366e286a289371b4c216d14b1ead) (ReplayFast.packedGroup 6 0x3d4407d853b001a07040f1870f0eee1c2c3c486eb0e0e02441dc800f1d8e00042da871d0012002c04b80770009026e0098e8b07723d5c0208f590a76141c0078ec723720fb47a88b6508a6154456740419c6e03dc7ac8f55001e3b1c71b803b001a3d5c29d840321361b1436787510eee10941ed8040812f1e643a884030a763d540068413082e3d4c7af846f0c623f942cf879b0982185434b850f06ea39cc26c40419ea22554a058f5280273d5c7a8914b0daa428400689711c6e003c7638041012e3d640098451013609f48a586d50e96428436883e30106018c03e836f1a32055c1c586af0d0608842ea82f5214d026e0078ec7021e04447788f1310da4dc42f58f528027452c36a86eb01e2010404d80130265025e8a586d50dd603c422991410026026a03ec40107c601f2035c00f1d8e0034236848f14a63bc2029c00d03b2073c77881e71e39006eabb90e510b5003e007801b012e3d440298ef1022e3d5c134806b1fc238dc061814080d713e484991bb0ab1014e7ab81711c6e01ac08c8f1302163d4c7a8800d1b8a014cabb84050d8a3d7c3768ea708da252a035c01b01823c4c035811b1c6e013c09c411b9e3a3d4404b8f590036003c29c800d02361b2c386897d224e3a2a035cf51012e006c00780011b8a05ec7ad81cf0a963d5c13490bf1c6e030c0298e8b080a1f8c1678f5f227a22ac4f8830700d505ee0608f13012e3d640078539001a00042388e710dee3fdc3c686cb097e11340bd801b001a323c0a0c1411d15030604b801b01820724911813c8183030404b8557001d030604b801b001e0304914813c823700fc4b1410b8002025c1c7909f0761030e0068d58812f003c00d81ec80a7006c0078539001a09a4abb90e50ff1006e0078539001a006c74580530356069c78e8f13037a3d447ab80fb03c61c2c3649577023638da00dcf51012e03ac076801b1c6d025e0078539012e3d6406183a91eae3d4c20080ba8187003471b89711ead025e04b8ef102160114006800101721f3c71b4097808a003c29c800d018611cc2388f531eb607e40d08f1d03ce1c24369809707b60f8497c8f5483f33c4c022810b012e1b4437e818282170f8c7ab40c381861b5c21640c3801e14e40068ff70e1a252c0f38f1303423c7205ccc8f01d645d205bc4cd28b501de15280e6801f003c7a8404d883a039a007c0771eb23d5c000800f1eb6013478e80b71de21f3c05c8e36816f14ec2388b5901f600343d0870f03cd0136000810b001e3d6c03b8f591eae01347788471080614ec00681c51ce2030c37b8f530f42144426684d119a63d52026c00103961f3c026400f801e3c7485f8001001e3c740e78f57009b38dc05b81f8801f01dc7ac8f57001e00340008dc50a82013477881d90f9e38dc1d883b72aee3ff424c86c50d9613343a291550e1a21c41198f5510863c4c1bc936709c225f42d98e8b00a620a2026c04d02e238da026c1bf1eae01dc7ac80fb007e0132119c419018a07547aa83ff0a6d01de7ab8001046601dc0bd40c39cce346203bc077018509a600083db07c60b3c7454077801a3d44abb86cb0e1a3c7407d800f12e23a2c0d38f13037a078c29f8f5b00ee132a119cf571ea208cc85f8e368467003c09e80b7801a06ac05b410b9e26068480040c3801e04f205bc9711d15006648f953b0c2a042a007c0191eb23d5c226800f016e3d4491182931ea608cc06182691d150a4e00683ab1c6e55dc36787770526216c7aa9367094a16bc1ed8f5f080a1fe2134c01924463d4405b800f1eb23d5c226800d04d23d4c1d58e372aee1b2c3c584bf0527150429d8f1d1eb610647f342699ea200647ac8f57089a00341c78d1907621d5c3c584bf0a8214ec78e8f5b039e06ac79d40b7a61a006400780b71ea645742368f57089a00041678e8b1ea2030e68c804507c60a4a05bd15d1eae11340068001075638dc7a89223261a00fcabb84a5059e1b1c7aa88e10e9202da007c019001e030a119c46f08e63d6c7de8ef0842b286c51085d71439030e7ac8f57001a3d441db9223075e12947aa83dd1432150429d8f1d1eb6073c20c8537261a3cea007c0191eb213fc8ae85cb001e21fc61740199eae1134000845f1ea2131406183db003205ee84f8e3682c70474ab88a4e823b175c4ae4019801a371407b803f2aee1b1c36787490eee00641c4838d1ea60db41b883a71eaa3d740489367072e15e47af8f311d4e16fc44c40c39ea23d5c226800d023a3d4c1b7816302e238dc01f80c32aed05c6000909e82c73d4400083e31d160b5402982cf1e3a069c78981631fc638da0b1c1bd001a00fc4c1411d9ea20e9c7ae811d07ba502c7aa411d801a053c5104115aaee0f741b880c3a68e1b1a05bc371071100360068f56803742fc78e400f827a04e408e8462801b006c00691171c6d003600781630036003478e8001016e07e42a784fb1eb20b3c4af40b7801a073478e400f82c604547a984010036003478e80011b8a05c429c826903ee08540bd8e37016e08cc0008163001a3c740b8826903ee05ec05b80c31b8a006c10a86a3227a0a5c7a6921321b6003a134c01b222e003478e81cb1de2058c71b8a5f02d63b1c0f6c4c9027905ee0b8853902c604547a984010036003478e8dc503da085471b80f702f608ce829845728763b1c1ed801d02d6)) (q (ReplayFast.packedGroup 6 0x33bcaa7806f265a2c0c10b932d0016003caa7806f265a002c2e786dd069a2e6a007c2e7056e0d341b1825510bd002e005954f00de003c047808b117e181c150400f8afe002c007858f042e15bca6f400fa22e018c005954f00de084c007932d00d6347c581406b85ce4d8c429400f903a034406981070c5a347c0078b4128162382031ccef00170144791800a802700b4048833103223e644ba89950786251a005c01300a2002c3fe8fe28017004c00581070fe1002e009800b00a22194a26806322d6487a031cf330025014e5a590f480830c5453840198cfa053c34b823914e1004e0058e7f0426014433b8fe3019603440698865289a18b434586ad0456124c24083ae801f025c006cf0913c1002e73f800b0afa00c41098051222e3f8c06991d50c0e0f641e99111222a39fc1b591170322207404b88e1168208f45f7400b866a445c8888339005e077cac391d4801308a467f400581a20ae43da40019ea200047ac800f1d8e025c71b803b000a3d540068453022a3d5a000c0971c6e002c0048f1d000a3d540068001074e3d5c7ae8f5101ee55dc1ee802d0d9e1ddc1cb8f5f083600aa005c0091e3a004c7458f570032002c07b8040801700147aa800b1ea6244c3ad86cf00123c740098e8b0032003c763800d265e01068248e36801711b40048f1d0032072c0028f55001e3b1c00680411c6e00ec02980990016059478980630a9a3d6c7ab81c509a203dc4c3406380123c74000923e80a70ec4020c46d00123c748878019812e006200dc33f251d00667788f53000a3d540078ec7001a38dc01d80190036244a00cce3700323bc47a9846d08f211cc7ad8f5900123c742a681cf001e3b1c01d80051eaa3d4c1b98407001a3d5c07b909b0d8a1b3c3a887450eee54ec69383c9084e183c266945f1ebd006600c8f5680371d5c3ad8ff70d9e2484a774019800a1eac7aa400980123d5c29f80fb000a3d54204800f1d8e003400c8f531ea201241b883dd0036109471b877107521d2c4608f5880333d440028f5506e600247ab853f01f6102400683dd0036109471b8771003242843cd4019801211bc23c809b1eb100260098e8b00323d647ab80fb1eb600147aa800f1d8e01047a98f5107ba00241ee88ce8083000404587051ebe076c0028f550832039c40882b71e923d3431a81291ea100667ad80411ea600147aa800f1d8e014c00c846d0916244c0628ef080a7003c7638f51009200147aa80411ea60dcc203800d0a723d5c07d83dd0036109471b8771075a42843a58f5d02ae0e2c2ca8577023a331410a40199ea200147aa80411ea60dcc203800d1eae03ec1ee8053075a38dcabb91bd0d8a1b3c36487510e8a1ddc1e383c90d6a13343078f5f083a296400c40539ea200147aa8f5707ba03ec7a98f5d00a63c4c0ea80630d6a1dc43b790a10ebe055c1e38597099a517a031c02d000218dc3188f4d1c763d7a029c02d000a3d547ab83dd01f600340008053072e1c147af4053837a1dcc3869060808300147aa800f1d8e00342438f511eae0ea471b801b2aee14e436286fd0e8a08cc0314005808201dc0358f1d001a3d5c07d8005082a0302002cf5700d63c747a88005001e3b1c061805308da121c2458f531de210048ac80c59ff21f82029c0c300d63c74002800f1d8e014c7a984a525f213341d48f130aea38da029c0c300d6001400780531c6e46e4062854903661394a2d40c580a638dc8dc80c300d6003c06281b309ee0f52029cf571ea2030c0358f1d001e3b1c00695770d8a1bf40298539018a018e8988f1280a700347ab8f512aee1b2c386840100c6030c0358f1d01f60244000805301ce0a9407987ff1e2503ce04281bd01e5030e0358f1d1eae03ec00680c19eb6070429f81e31ea20014006870b0d9255dc71b827d0e0e00347a8870b0d9255dc71b8f5b00d63c74002840d013703fc778406b812200047ab806b1ea6104c04d81cd01cd026e00680051eae025c0358f53074e3d747a88e372aee1b3439980f7054a0adc7a688550c6e0b4a035c00d1ea2025c71b95770d9e1ddc36287510d9203dc02e806b00263a2c000815701363bc4439800b0396059400e8f13010a03040e28f5b06ba049a060c4010122000436f82a501ce105c7af8a5d0c2a0aac7a486b51e9a0f6c940409b880200140358099001a3d4404b8e372aee1b1437686c901ee017400093991eb6153406281271e260a9404281c30dbd02660078ec7021a043c092406b9ea2003403586c52aee025c71b406b88da3d4400287510dda34647a9848700d63d6a04bc013013101060098e8a8017047c43940059ea201040028f1300163d6c0e2800f1d8e04440098e8b1eb200348a086e70dda05b47788f570732025a020c00b1eb60ee40208f56812f412478e400b8016004c745807787de0fb4286400b801600848f0400b9ea23ffc20a800f1d8e0014789811100263a2c7ac800d0002371405691410dce1bf40058f1d035a0f545118381099a06140e18ef1229e44aa005c00f1d8e3d640028f13022206f41cc8f56800b3d5c7ac80051eb63d440078ec7001a002c778810f22821b9c3a8891509be3d4a005c0051eb6139420a80910002047c0cf835522e100263a58771169100167ab80131d163d640078ec7001a14ec04d81a31e3a070407d81e30e161bc40b68ef103a2) (q (ReplayFast.packedGroup 6 0x1324063834b195d031e2648c64817302e444984c912d22e1a05ccae5098a13240588a85017222d45768adf01f6048a05cc1dd15860d349ab40b1817226c405c8a03099225a425484c90172295c0d580c7144202c40bd84c513be29242808a3914aa249c3d18a030f2220fc95b8a3f031e14c42978a1506820d1c07340c7838205ea058c0b914aa05ec05c80c707722f7c058875d13bd031e0bd84c5017228e42648a49018e070c3e487971f72069a063c17b099202e452484c5147212a43799207030a28fc501846b018d070e05c8a5710062074344928b149e514ca4d41ab81721324524817b0a0e131451c8509034f28fc4488a0282f726c405cc17b017226bc0d580b902f607244f782f7098a28dc0d381c3149a20ec33c88950396117c3468674839720ec44a81c50a0224c4aa594f9147a10fc06290c7126e225a0e4c17b017212a42628a370cfe070c526814f0d2a1fb439b883b05e626bc2808895038a087c18589dd025616443c341c5aa0201ba0e1c1ab03860d140bd80b91425070e0bd80b9000e284a0d5c0b902f6280205cc14f038606ac26289a90be233bca9580b8838706ac264896929ee224c5bf41ab83564a640e1851b133a028440341c383560706264887f099e27320d5c4a9099206ac0e0896913e5070625481ab0d361fb43d784c912d225ac96189fe83571a6c3f687af0722087c96189ac834f13240bd8a47034e290441685ff0be21b8c4d341a78992069a0bdc4c902f654620d3d55b022505ee26284a9029e05ec51a81a7146606ac50b928b14623f3c11189bc8357208c413814f0d361fcc5f487f4834f13140bd8a35029e12a4743860f27d21fcc1dc86bf051e285c27f912913a905ee254817b034e06ac2648185038227d450289a112560d5c0038a1a838312a427f81c0830b06144e641c18c1221fc58389aa835719e450f895913b5069e0a7867f0d2a069c508834b13fd069e3f986bf051e183c419854282f712a433f817b029e1a543fa87a90fe61afc396417b895219fc0d381ab09fe19e40bd8fdf13b505ee27f814f0cfe1a543f6867902f61ebc4fe9369136905ee7ef817b13b106ae254814f0d2a1fb43d78a1b143e4da44dc41a7a5161fdc4e8419f883249720c9c5430d350616267899a82f70a0c4cd4171858640fa02ec6770bfe507402e413386920d540c8412f86ae0d3454d41298cd619cc21f85f881f72bd457283c3159502c65218a5480bb1fc402e911119dd0176094812f026617c448c88fd0bfe05c429c87f102f602c431786490572017407d8185027a38b471241858c5e04a409781330be21fc42ff8649057205c447e8539123205ec058805d14da098ca95858d000103ee7268f2d136205d409e8ed880bb01bc0a7832522223e747268f651e5a3a7c7d280fb0e3a017420181c10ee21db4364881f191e00045448327114905ee2f8862f05c205ec037814f05de444418f417b827a17c43178e2d1dae3b4c76c8403005a117400e8031015a3f8c1eb810b1c4a3b4401c83df085105c63f8816d86c60ce20a0c6ab0c9904ce35585ff281904be09485f12516274c05c954e825b30dc63941298bfe17c43249217024f153c2a5819c824b262c6d8411d8b06276208dd3710bea46ba050c0a10c02046ca1b818f1136549a08dc11b09ea180408e80b301421a8c33388ad03b609eca029436823b1394059411b8c0213d43518665067e4742050c60109ea046c08e81930d46005c09282a3053a0284455864c824b047430084f50d464b1c08d8125051a0fda092c017108e180414f80a10e0a193208fc1911585047608d860109ea13941e686a30cce076c1a188110142523208dc0b309ea1804381411980f63b5208ac21f0f81042e7168fc281ff0d3400340f38c1a1f02062c67f029e12c41dc9016818708f436e8000818308f400040b9a43e44442ff921528ce0df4466409b81460a7a04ccc3b013211646764099869a320a03bc099173601dc5cc8b93111608b419c89cf11422e4445184bd0cae04c434d9387025e04b43f685630ac2548c7a08423202902665cd888b045a026404d83391e862e2c25d89ce813702641168b9b17322e4c44583391e86273c25a86571caa2e3204cc07717361324254869b0fda2e2c2638b8d2522273a04bc4fb09fa0e4203bc841173501ae2f18aee80c707ac02ac2c501b900560f78852801f3bbc718816f1e350036007800d00c60004109824b103a166c2cc800b0d2621541318e431c9e0e7c878853d1d360eda007c0630afa003c035800d169e24dc1258b02801b00540318001061a002c7268097001a3a7c03b8f64802b002c031800f00d615f4349867700aa2194a26904d045620a47f9809b0659003604b800b1c9a018c109800f00020c342bb90d31d3e3e0c01c8965064a3ce436286c71ef23e6483f87490552091c120801507160f6c496940b27ae003204bc06300162154726800f00d615f43498677012e17fc22e861300d249640088f2d1db23a7c9388175144a02e204bc09700161a4c0078677013208441078ff30137536424a83b4813301ac0318213001e0264114856d28990266031800b011f023c42a409780c6002c42a869311aa0cb4a26853d011f0d341734077a2762592035c091005a3e640458e9f2b16458c7ce83df11cd018e031800b07460eca031c7d9001f) (ReplayFast.packedGroup 6 0x754ac481e080d313ec01585550a4a008c352868d25e2547c0b28559066a17cc1d383ad0c024b546c582af26762084000822d023a0644427881c8057008c330802b272217ca015c0230d1a198444384fb25e24e44015854d03c500ae5ae81d51222562403b4023910e13ec97883db006214e40e9802b0cce19c4011814103b61ab42aa815f00d2052c1628b5d0be63c647bc8f051f3a3e942f480fd00be100c0008425055239cc3b641db828213ec97881db0be6078e1db91171c660eba0edc54d005613ec33381d325e219c4011814116ba17cc0a58fdf03c1052e18b8334828300ac3339390805713ec0e9888725e2052c0a093911f922d742f986090ae601dc0ed802b0a9a206c0f0c22d1e0a3cb47a28ed902d20472015c4fb0d5a15545f9834b113e00aa0edc525069a24440eac33511623b620a0c4fb028223dc2928b5d0be6155486b8df8828313ec34e92c503a600c40ed81d50282155408091cf1fd1050627d81d30d3a4b140ed81d5006205041e541db8d3a076c0eacb5d0be615fc6fc41d3839a547a0a0c4fb0d3a040408181410aa9052e27d803111fe1544776852503a61a7496281d5076e17cc0ed81f503e2052a0edc83d01ce0adc32641d5a22e08020e9c4fb25e20dec9c885f3075d072e350929681df3a4c07e80ef1c4507062ff86772a4d06ae50181ab038227f20e4cbb5127906ae50181ab0fde26744e6892b039615ec60541c384961a5a0d5c1ab23c626720d5ca03029e06ac0e580b2835714e450189f503561f5c3d281c30d16205c4f9899d139a24ac19a857b09de009c50041c3838627f40e481cb933a185c4e641c994062d5405981c313fa27e433f861d039227dc0a7899d0fda1dec91884310fd6204c18289cd23c61ae430389f50ab6150c2c585f1140107260e189fd133a24ac4e641c3940607060d5800713e506ae1a689f2834f397c03741a18262298a0cdc0752426062e4da89b70316270c4e58193868a044a0c5c18b1332185c4d9418b831626cc49589988317272c4e08497031626e40cd811b139620240a781928337272c0c589b9092e19dc2ff952b138a19f44cc86990fda1f0c79289bf0be2192430680eb138d062e8f18998830b018440f417b8cfe12c202cc4f500b1057e0e9833c829718044944147891a2caa03ec4c503150116022807c8237046c59c413789fa463a08dc34b1649043e01e892504b1042e68d8c0281d7159495d40e986be201206fc439026d037630185d328a2336a068c2d904ed02ce059805518bd02ce06880b280ab319402a80d1869a3062059cb1d16fa181c05988eb18c102ce6328bcd047a39644c487ea80ab001c60c404989fe3fba018c04900620154031c12f032101560248031158501260f09515258214742788049016607c40d0933709d619ac02a845500c502ce278851d0aa207b4024c0b306ae4b0434680d100c61a3c024803101be46d473b802f01b9037e2788357133e4cdc33290250335037619c89a481a302cc024899f0a3a0d5c346803109e2105c3128939235613ac27394bb034619cc1f983390be617e44708fef13d230d204ac0f101750126059899f0a3a1a3496084f101a2018c1fe841702f6106c27581a30091019607592531d490126278835700923fbc0188b728093051c278851d09d6046c346882f061a14e426683f30092092c66680dd103a025409881628093037c0328ee31f623ecc750804913c5019607480031d5e3ba40328ee681d3012408580e91e1e3c444f18e7881d3043c074410b9f6a3aa44f18fb681d311e446c93850a1d037e7d68faf1dc23c2c3b18faa81bb092c67b40d181660d7c01881f702120d5c0cd89790c3102ce01880d1032214742788539103a073407490b101ba037c33584e7266e02cc9b3927306c2039416081ab0666000420785a11d1e3e2474b80bb1ef503a60e6803101a20644960851d09e2189416287e9107a202c1b08551020a0ccc4ad80b3176609540008e2d2356046c0a540df839a00c40c8851d09e242c406e866b0cc2139c99b80b326ce48ec430833303ee0cac46e8bae81a306140e080310a3a13c40e681a701a2034c07481f1020a0404430941b02be00c428e84f10a721334199862d2162037433584e7266e4d9c91c8e2923f2070c30481911072042c71680831da63b247658ead1dae3b3c76d8405054e071c06f41a7839a00c4960851d034e00ac162841706c222f40fb41a7839a06140e080310a3a13c406e866b09ce4cdc91c81a701ca07dc0d581c30e420a6c01983d2838700c403b41a78a3a0374335933700624b040d380e6838300c4960872b101506ae0d1847e834f039449c818f1291052e7658e251d5a097c0a5418589e23fbc018814383222e6a018c34b006254540f98a7080630d2c2788fef030a164c0a1803101c6065ca8a802f003a26441b3928f27c20a6a018c593258200c40a1c34b09e2050c7ef403189e214741a58185034e139c1e98031032e033c42941a788922cda0c2c51d09e24cdc2758a61088e3f3473e417b8a5e105c5ef40b98172048e65280fb86963172063c123150902e605c84c50952031c0bd80fb030a330c64d875d18fa108c58b9206830b140433c8fdf0696314c0c28c35084631d20c2d207069604b207dcaf715be3fd4565842301f6481a0bdca850992048e2678b86818f))))) (q (q (q (ReplayFast.packedGroup 6 0x2e471680028173445c49883d711c22b2a035d11706d60b747f1804f003e02fc0618273000601ac04480431ece03d445883451339000e76c8eb51d723b340018ed316ba09742bc914b01da0f8c2ca800120061b6476787772a520e5c76d406ba22e0a841b582dd1fc6013c00f80bf018601ac7b380f503be22c2035c04300d63d14512822319a101ae139804302622f4c49880b9075240ec03540b981720eba061c2730236445c061836b05ba444405f8fe3009e00b40668eb91d9a000c76985790c620f8c76d8b3d0e0a3d2c8d28b56819b062c09880cd008629b430d8b4c819b18247b380f50341030e061859503163cb406682dd06d5033688b8e9f1fc63e0c0278ed902ee265c7d086d5075242847ce81571f1d030e0c5911701863cb474f836b05ba3f8c00e804f1db205dc0b489971f423c1436b90d90e1a3e740f28fa4818709cc5ae836b017f444499640b58d1220743468331018502bea8085f281431a643f986bf172e2a1c55587b71551024e27a912e8073024c86287790f1e460c28380390142244405790c50efe1da43e8834b18e902be1a580b2814300e41a58aae812703ec01ccca5262e43143bf87830ed21bec1f483e501e2024c0c08cc315861f4465784fd011206d40db81dd025605fc0be80392246060a044ca15069606aa043c1f309fa19ac33984ad010e0cbc1a588d0810f10fc0f984fd0e6a117c0d9834b015d021601884a900f603349e980db0fc9020610981fb042a0204340834b118502060fd80811109020e034869a8103084c3f687c3043608ac4c78211010208640c981fa810307ec04080850112020c04388fb0142218c27b818f016a1a8c6a6924d1b36365c20a80bf02660a3493642118fda1e440fd8085011208cc1108345000e08444b742338fda1e443e181fb047208cc0034239810a021c4b7898d116a24fc7e38659256508ce3e191e9068a2412110c791010a0224110422b86961fb444e884d0c0e1e440428089232e1844110c8e923b623ca10dc213042a1fb447c821b03f6001c4c681fb000e23e43f6821b123a19dc11094b510d108863f687650112020c4c091e510d221fc4a0421b8f86022404385fd280617ec32c89010c1a07ec0038791010a022477e85070696136c47988fb0c22213210cc7c323d2241210ac34d0427084c1ab88e2842706440fdc1fb126508468ed895083f70d2c486419b9aea35bc31a8d7c82bb0644611415392da0a7209cd0d50545037e561850b157501f603e80a7261a047a03ec0df17fe01f498687e681bf13149868bff00fa3354053833516be0edc2c2821a80fb029c03e92db0d4245745ff930d02ba3bec1508fbb0336131491181530272129481b83d107ea037c24f41399df60e4409c419b82ba4c348ae80a700fa2ffc26282df05ba0b3c0cd85f3213e0eda0cdc59106961aca0aed2db0d424c348ae8bff014e01f4262829d05463eec8dc82cf05aa033c38d8335033504e6198881d11c22d040608bee81bf034c3e740d5806a0bfcaae40a781aa029c06f8bff261a015c722851f098a10e474c86e081ab4c34262843908c62ffc8ae8693087219e4350835701aa116a06fc4391212036a06ac01f0431029e05382f905ee037a053c2fb05f20bdc06a84ff0c124b14053938d006a04e41bc83f881ab035417d82f905ee19c421c84ff0c124b14053938d006a04e41c18977079e057206ac2f705f2035405380df898a037a053c4390c12029c9d380571189037e21c84630d4214049088cd508b5035606a84c309f2177a06ac2f901aa0d3406f81fa81ab08441a680d484230bec33c920f09f21a8c7f7860304222c2c09c421185f61a4c21c86790a2e30c20aec2fb05ee02f40ae9046841f14ac2de8916832f522c786819681b70d3406d8009869a0024677835716e6181c2c8928f077d00261ab834d001216445b94009869a083c0978213042a002433b94d10d1a25ec1088034842b21fc7b742138d1a19dc220852b16663c348a79381070a51e4a0542118ce60c8c1cd838328b6129a107ccff0ad615bc11483390ad907e61858b77026206aa0f8c34d0a5603349ea834b0fca0e6c1cf85bd25120f4a0f6c0071061079e4b38335249e007c8028fe283c735c435141ad835a0daa026c1cf009907860a7885083b723b48a541d584163b7a0e9c13d222e42fc46d41a784460e1c18587390e761ecc3c0416584462eaa0a5d117226e0a8a0a0d3e124b1049e093864c81b7458c472406981b601a425481410296059439a86f482cb06440afc3571835052e27c81a71fde48a47e2843f00ae04e439a89e70321050663d8c2f12560b2a06dc14111de12a40a584b5175a2b7406d8c968297276c4d680db14210506034815f0226053c0a5867f02820d5c5504141829e01a40af8141029619fc08984a901b6058e1ab8c14829713e42af84a9029505060af81410c5e15dc03482490c16466a0afc11306ae2d520a0c0690282340c0af88930282135a0afc2cb0283157c03484a9029e13e40a092f302971a5c7e887eb060614620a0c06909f2044c33c84a906ba1a8c301835714e2227c459406980d233740898b0d068a31fa034c14100f601a41e04141897612d403d8acd00d3185c5d0402b82c6294452585e11039008e44384fb25e2008c330868d066a00aca8f855502ca1a94034958d16ba) (ReplayFast.packedGroup 6 0x2361a58a71069a023204fd1d5013d023600a800700de0d2c0a791d5003219dca45808d232e14042c481fd162a49a422f843900d228b2046c00700de0d2c10f808c813f20340bb92de812719dc8cb85010df2161c23494cd25bd02360a7857b0d361fb439b81f905e62daa00cc34b14e20064042c6a9122100661a58a71000e006407a868d0d1200542678b6b14fe2ddc0a78b7b05e610cc9b78b8280331a2453f8007069629c48f18018800f0d44003405983520f5a003c34d000e02340428cf100b102361a6808d0696001c00a80a7029e0d3404280930d361fd43d48007002a01f40ee80b318f21512049c06900fa07b2046c34b010a0d340038059002a023404980d3013e02a452d814f032613741588c050c1a062434b41938b8a01a434c87ed0f2202cc2968c68814f2f3c62b8c3d13fa1a04821409f80b20d2c1a7834d000e00541408503013e0d8c021803307ae2384616409f8d424b2483d82a28127215c46b408580b2005495e808506a22444292834b1049021602c92bd002a14541a8834f06964824488809f1f3d01661a5834d00b100561a68085000e0d2c00a8aa680b3001c5534015a93a0164298852f0126215c00a88d680b30d2c0498085069a001c0a780590cd6198433d868b0d1201a434a87ed154e1f0c27b94c726f60ee40c940598696024c02c814f069a001c04286ad0c1a2a9c27b819525c6029a0cac60d029e00c41f884170a52189460280690d2a06264f587f2814f13dc003834b010a00c442981ef013a2edc09580b3179e30b434082f30d2e1fb43f987370d7e0c2c147821f17fa31aa02cc4f51fbe0654332866100b213a4356885305ba490c11f917881270d2c042834d000e2dfa042c1890062024c0cb91e30c22133c0ce80a7012619dc0cb8f25029e062427b80850b1200c48f1819d099628b20cbc093031219dc01881a509960d341a5852b0882065c6f886a1034d065e1a5856b032e0f145ee419783660d446c4834b25d24a8c8ea819683670d3c220852b1b121a2c1a5834d0cee1e7c3039323030e069c974862d073e083a0d3c58b0d1619dc2c286e9070906960c4813d034e069440d8ed4834b06240d281510f3e289a0d2c189110606240d3814f0d361fcc3dd90b90126069435081b310b206240d3800d0bda28b20d9c67d0aca39bc30782710b462c7c1c783b0834f00c40f8807a834b3fbc51340938cee024c03741898312282c03741898696488c0c48930833b0d341724189887606940c491e3033a053c38084f31fde19dc26280b1004a49a4826868d05160cd48d48b5f1511069638084f31fde551a0cec70109e63fbc2c491972a8e24c20c9cc6b18ce200c634415d8f3e004c0ae411f8f3e2a6c009c5f10c0e1e7c1ab811f28a20d6c32888052b16004a08fc3570c221e7c08f413985c255ea074c0e90c9902b67138d21003e02b409c418d992a0d2c626418383060644646418386ae304a0bfc05d069a33fa07ac0f5069617fc8cb8a7082ef41348ea844a825f19cc17892e708d1029e58680830fda1cdc10f877b03f206ac32e92ff16ed00361a683390019020e041812f212605dc09780a701b6457428a417781b604bc053817700ed04be125869b069a0c4c125869b095204dc097417d8bda002a0bbc17704961a6c0e1867d069a01a4a4f8357183905de1a681770107092c041417781b6092c34d84a9038619ec0be8439014e05dc5c884bd22ba0e444698a0c82fb092c189869a82ef19e47f9903108cd0206040944a82d302044444147810238fa061c0810dc9023e0409056808f030c6fa400d8ad617b4006834d289a092c5cd400d842e15ac2f6800d0b76540a006c5ed001a011c945940b1f323e742e1856b028e0ea4a26935b1f060f740478b40828f17b400680472516502c7cc8f9d0b860e8c1ce856b0cee1a44a248f83076e0f740288947105228a2023c00d0bda1a449e385ed1f3a15ac2e4928b281617b47cc928b0ad651347c1901907ba4f3c66b400d801a15ac2f68e6d2a0500362f6800d008e183494583a1073a170c0008f9d00d215dc1868fa107523e0c72683d3007e03dc7cc892306e20f7434d838b0fe61d343a786bf20c61b3c2d5863a808f15ac0e285ed251615dc3488fa90b924f1c73f83a1073a39347ce8405289a3e0c80c83d3007e4f3c0238f988267399499d4123870e088c0d3865b0cba16049f6843c811b4a9404640ff8b224a3a078d59f034a0a1202ac05501e2048a07ac05d19fd03c607a80f101fe04cc3cf81c116f504ce07a80f101fe1e7c53c4119a596214a07fc0ff15c204644238d05113d04661a68007066a28ec2778cfb1286338c4498bb08047008c124813c81f742c42638523033903d6078834b18b503c64ab8c1680ab03c4091805512ae305c02ac34b01ea03ec62b80550bc22c6c0d58223097a3f3c62c40fb81ea0d2c05980fb043e03b658d85e711e22a8c495887f187230a425b869b01da150c33d81311e7903ee03791e3154503d61a58c5901ea3fbc27e8aa281eb063462b855f223a2c6a078cb8f06962dea076c7f50f521fcc35f89ec819b01bca0f83bd0389030e1f58d70817f518c09e40b9863a2532015c02b027618840a385d5103901ae2658118804338b412588b080072d7c061911704e60dac16e80bf1fc6007c010804f00d61a8430481b90086)) (q (ReplayFast.packedGroup 6 0x64a1a85530f5a262c5b393cd1681008e0118601296900d634680150082002c018868b19ca1a24014867b0cc200e400a8cb7002a207400c80310baa01241799065070e2e6c025803519ad012eac480de8073002c33080391f96012a01cc00b0d1a00540188689103a010400c868b19ca00a433d804b00a634a46928c0f1a1e344466c8ab305e60f0c2fb803909121f7c8c4859904fd014e005866106561a3400a804101bd012e3468142809300545f540418082002c02e8bc300ba185c57b404180824e8c0054041801601045e0861715e9010600580310d163394344881d0d1a19ec2b2803100a62dc430b8a98806b159417987dd0f8e2c5c401402980522e9c0148007171500a63468015001600a430b8ad88053002c018868d0d121a2c014881d19ca2fc46798553169900a63468015800e0642005c68d002a002c0c840198aba159469140158d1a00546018b5b005202ca00ac015289e2e1a00ac68d008200640248035002a012c3088c350d16314c02a8423025a481a025c049006a1a2440e868d0d1619ec23b8ce527ee183c2b2804b00a70bcc3e587df0f8a1ee44018685140d012e5fd8c010c522fba024c0c70d1a21fc020ca9914da00a45574035803200d467c868d02ba2e9a01ac689103a1a34345867b006a046c6078d0f05e610c469485650fbe1cfc819403580321a3401a815d170d00d600c8035099e0d2c56140358d1a057200cc01918da2d843468c0900530d2c05a402798da0d2c65b4019804e00a45a6868b16a60bcc00a80190d1220742ae867b25b900a6344881d0d16154c672802908ee2b642188ade80531a2440e8553005210c462240298d16314a013c689103a157400a868d0d1619845888bf117f617643888bef153221dc5eb401996821984593864714d90056345807a800f0d341a583350016001c29385250032009c1b5826d10ad001e01a8027000e00647f7800b09f2185c00a8335254200a44ce4035804e002c29184c70aad009e00c80070016185c9d1860703ea0d34013834b216249cc0564027800e00640058fef069a025c19a861709f204f488a854f254201fc1a5899c802b155c1d683350005002e0038053002a05f400583ad0069005602480150696001c00c821f00de194c1ed86070e8201040298075069a19dc2bb88eb038a553c3378865075a0eac7288be7021a081c886836300023e2c7c0806106de012c0404015829e0104029806d06960d3400380190f3e005434d87ed0fe61fac3fa87370e461afc3c287a9016601649fd8027010e03b462d4027869602cc0208075000e00643cf8aa118a2478c0138c26810f1954863901d22c210d202ccbd517922f1c5828bcb0cfe1b0432a90c7086a10dc284847d1e7a09bc0de80f9022210841648146808312a41a68007003201a40c380358696001c00c803500de194c303874100ea0d343cf8677008219bc2b78be700b2443201ac05306960d3400380190cee089c114800b075609b42c284450602517401a405380ea0d2c1a680070032023404982270452014c254806904da016616e8351069e215c29a819f0e2d014e0038677011a00643cf80930c0e00441b1807506960d3400a8053155a478c02c88e11865014e04680070032181c049801106ce0d8c1a58053010e04ac09981aa810f001c02991e3029e1a6c3fa87a90fe61afc3f6877b009201d41a580150166009c02a8e5b1849014e043808d06a20d3400c80530d020c3c42584dd10ad014e00380191fde023416e8093029e012404380150a0a181c00882c70e8618341f9809100a5021e024800700323fbc00a8505011a024c0a7834b0c0e004404380548093001c04680190f3e053c163834b009224ac03e80690d361fcc35f8aad154a25fc54e4093800e006403a808d06a2181c3a08857033e01bc1d88049099601d41a5808d00320d4400386070e82215c0cf806f23c61e7c1d884a90092053c1b38363058e14cc158860d027a1a6c3f986bf012618ec0a84093a34a02ca046c34b000e0064046806f01fe4432046c34d0ad2001c00c822706963fbc1b2808d035a4a3c964408d8696006400382270c0e0d441a7928f053e3fec40040758d1601a400c834d0696023493980070f3e1a2433480410c0e004416e814d04da024c00380190f3e19a434480410d16181c19a8b1f25423d8c7808e491e5201d474e805f037e1a9c4298c8f141e3e8c1fe86c914b9024e00c834d0696023493980070cd251343458fef075a0cd426592a10162118499d4087810e0fca046c01500aa023400380190f3e1a241a6834b04da1a2c30386a90d4e053c034869b0fe61afc04991e32966214c059814f172e027c0c68c4f17921edc628409f82f611ec1dc838f083d024e1a6800700321e7c04686a7029e1a2c034834b0d122a9455680150d520154303829f04da19ec7f780a124860fb4429841f071e11ec550408d800e00643cf834b0cd21a24020834f20f5021e1dc80b302f62a82020c06f015e3d3a00cc0070032478c513401986960d3444f808d000e01bc00c8677002a010427c8a2703e63ddc0438ff30125010604680150696027c06980e30081027e1a5889f000e023402e806f003219dc00a8849013e1aec4068a7109fa268a04fc08d0696227c424809f0a4623f4538409f800e15ac1a5834d00de006433b8015013d) (q (ReplayFast.packedGroup 6 0x11603680630b2a01146a385b11a92350431a82ab1a7e03f469e8157211e1d62022c06d00c601147018e070b62382431a811b04ca37bc8428db4808b01142d883b2808b01b42ca867700de0114700803f02ae1d4c3ad86d30d9e452c02c8d6503aa36fa022c06d0cee18d408d826500d636c46f681d5008a355a037c06b1be501b603180030d3a37a46f18d390b6e03dc6f0806d00de0a740388ddc80df000c0318d391bd216dc6f08de301ee01b46d786770cf20202036c0030cee372c0ea8ddf006e076c6aa406380c601ae18c833480c7000c6ee85d300c618cc31b8e150b860eca031c06304d6046a031cd410c6e000c34f86770d3a046c1338d330416075411683fb1a563aec69e82bb07c6092c053405b8cee198c33085c716b9016613288ae80a7000c13182611a71012e33b8b5c80433aec116401d969a0e1c5a0400392a6000a008c0711be9001633b8679049a1dac11183211a15000e008800306ce042403781f6800700440028002802f00f41d3854d00fe37bc6f98ded1bee11e407b836f1b0e05a40868872800b001400e810900a601bc19c886b03fe120c6fd804b1aae113c9fa80211bea0e9c6f78df301ee22a400082b52056005c20840218cee19e401080890316088c66e404b867219e40258c7f1be9012e29c83a70a9a103c6f980951bd9008634f869d02e605e46c391bb03c50016029867906d2001200ec0530d3e19e434e9111075a0eac85f9117036e0fec9b886ef003a00841b486ff1be9008619c86231a9e28bc6fa401d8cee1a74044811d0086005c02d82a080231a7c33c801d0022445c46d401182da014c33c801100120222008c05900210076001801d0cf204f40108025801238b2010c0530d3e19e469683ad0bb635da00ec679027a000c2e982c70cee007411b8021031600944588ad10446024a012c237058e1a7c34e8d6903c60cd418e80931ace00f4aa140218cf204f434f869d004235a40f1816f066a0c746b340218cee19e4458816b02ea012c6d1401d803a019c044401d80da19e409e805300420074265807b1b4e05d46bb402182da4cea00ec0030d3e19e409e8559074e155402986770d3a0764ab38011005e00748e1833900420ae420e922110ae040c10080431c5a0182010c679027a19dc33186610d3a17442f9801705c602ac100804300c500466d1869f0d3a34ec0358175004a078a002c1f30dfe2992001c6790012004403783670022022434f86770cf2000c00b822d011a262c0028d33198e074c46d8e2d1ad500166ce83350d3e19e40ba80971ad607440ac80be800700440378089013e0014010800300b3075c035402186c601ba008c089013e19dc008898b002e0adc07382ed06ce206c33b86630cc237e40018da316ba34ec03583a121d20162008c089013e1a7c33b86790d3a02b400b82b705da00441b48df91b622f4c9f0808680230adc04480530d3e19e400884a90ab20322008c0ad002e022404f80530d3e19dc33c869d01ce02bc00893e1226e4964a7d8161004238b404240af80a61a7c33b86791b7a36e45ae84cb0742275c55840ad813e014c34f86770cf208b4002808d27ea0da416d85db2012275c2658db8813f014c33b80cf01a6041c0848103015a0b7404f80af0112262c6ce8d33012e05d40128d6a815f1a7c34e83fb008502b60848107019e014c33b83391bf202b4044818b0bca2832056c3391b4621ac0ba806b004a2582002c6770cc6198477c936305d201d40028b5c814f19dc7ec40a18eb6030a04fc677254a215c11640978cee19e40ba816f1ace05046c0406b80d6361a049c0890316430c041408d8cee08b409240859a5a05bc6b440598d3e1a740ba816f03c61c6c6c3405380b2254c029808505ba06ba043d2590262078a042c0590cee08b4033898b06c636c2040c009131501be75980e0804319dc33c8d930042359a02cc2b700b2014c463846d07460ce46a78df31bde39ec6f640538cee014c2f9806e80ff0e9c6f78df3193a37b2037c0530cee2d7403783631bf101d633b89ba80df014c33b8b5d067237e2035cd3b02de368a033c6790011018e40e898b1c5a3ada030c98b1ad5014e0298059802e19dc116888b27e9014e00b82e3000e22fc45d404b863a35fa01cc015023e05fa004c023002a00e40038cff0072001c18980090c060d7401c800727ca0d5c02581c9176a0d7c170809d08ea151a025c009000e0ce41ab804b0c060d7401c93e50032132c0f08df51e4a03c402988190bd1014e7b18df50c0618bc232800102a608243228f9b01d21ab47d18405082a10647ca80670815012e1258039000e036c2f887cc80130d5c00380091842304c60d814910fe3042004c04b0072001c9f2887f00de288c19c8229027e304c4f98009026201aa025c00701061fb43bd8c1313e6015421992fe8073001c0118041002a020c3f6803906ae304c3bd9039026227ca020c03100a900e6254813700d100d627e92d8805300541ab800716e5008e003806280331a3434480150082008c5ae8029001600c401a868d002a1a2440e804100321a2c6728089007204c46868d0b175e0ca41568cc88073005404492b50ef250d41a58bd6804700d434680150082008c1a58c6c8047002c01a868d002a00c4020868b19ca00a401180851531008e2b886610d12008c3468015103a) (ReplayFast.packedGroup 6 0x1400b8df50636363a00bc03300421a7c33c84cb0aaa005c86b8d86802f19e4265801f000639842f7869d0c9a19dc4a291bb10e60c3401793e129aa01ac0c58037034207cc19c93f5002e000201bc0031ad635bc0878d6c80670084697831b1a7500860a2801f000639843308665070a007c001869d0c9a183473085d30cee008410f822d27c200cc03386771a16000c34f86670d3a199468688790f82314c1dc827111362174273829f033202a467e40338006007c730869d0c9a19dc0108033008a0afc00285d30c5e19e401b8e111a8a379c7028dd10552100412f80d91c9600ec033859d007a1c445a6403780be071c23c8036808b106c8a34037803e18bc0018e031bc234fc6e4803708060aa412f808e8043001400f80030d3a193473086770cf20084022806b0b624a746d2829d010236ec23c8db4808b000c34e864d0c1a39842e9862f0d3e19e401d803d00ce2d3440e86830aba1c445a08b6713261ee42d285a3049e11e47088de70552392a01ec6770cf22d845a38b290d2a1fb4948818a8077000c2f78e608043007c0018e610bde19e4010800916a50086001801f00be1a74326806b253a369414e80211a6636dc6dd8daf1b5a36d46d9894f038e100c73190a11a31008633b8164800b007c001869d1cc21a7c33086790cca12a42a88021028a12842f7824d000a00ec6d8806b0632362a01dc4a90cc2199401081450942007c0018e610bde19dc34e864d006635741d84037800600ea010c003006e008401dc94f01fa34e201bc69f0952154400f80030d3a193473086771b1a384401b8d7507d611b42378e030bde106c1d2892f006636da01bc11700061a7c33b86790d3a4964a308df31b6e523415183390086262a010c4a90cf200dc6a280211a5e100c29d803b1a5a045ca308d3d017634aa01dc4531a7900de00f803b006e1dc4364869f0952154400186610cf2199403d846d094214846ee80471bda045c92c803f00b236c201dc0030d3e12a42a8869d0c9a198433c86651bce364403d8df708da127419a83eb01720c340ad8d791ba249640878dba806f14ec20190fb003d00866a18d410cf23514803853b0131007e0108003008a165401e8053003e34e46eb8dc3129e1d5483f86c5000619dc33c91a300f236bc01b803b27c204fc6b7401f80a600f402285950042000c33b869d00da08b475d820300ca253c00f8dcd055255f438c87310599007e001894f0d3a19dc1168ebb0406007c9f0811b0b2a1a7c33c863700de01e401d813f1ada24ec0cd80d90b5e35ca037c6c50d9a41fc399957d059a0a9c6e04065807a1a74001867700da08b475d820300a6046c02285950042350469a86370c6a01fcabe4053807a0114010806b00ca01bc6a08d351a7634dc0298d47055203f42ca8335061a4bdc38f87190eb61cc416886351a9216bc038406f8d3a000c33b822d1d76080c33c826b04be37340008dc100de050419c8d6d02ea0d946cf406f854e374c2ca86770cf2371cabb86c50d9e1c943a8877704ea055c6e485af07460e9c6ea8dcf0c6a3a4467a806919f2349456d8d0e80cb00f4001802100d601146f18d391bae370c6ee894f00a637a46ef8595000600fc0328de102ae1d6483185a680cb19dc9f08595000616bc1d183a71bd63794202806521361b1483f818525ee06ec1868167066236141b281bf1b41019600186770cf205e40a08d6e807b0084001803d041a434c8e1803700ae01940378de31a72370c6aa8ddf1ade253c029914b07c637a44338d591bc205e41d38de480df019401e820d2386015c01b90d3008a008400180ef00de09ac12f8dcd1aa6371c6b68dd322960f8c36c88671ab21ddc6e481791d2216bc1d38e1880df000c01e90d301de019410691c3006e01140108d411a6a34ac69e805322960f8c6a386d910ce1ddc69f8e910b5e3522032c03d21a608348e18057006e01140108003023601bc07780651a8234ac69e86370c6a452c1f18d471a92219c2d78d3e80cb02140328d5e810b165431b8635010a37fc6e38e0101b216bc6fe40858b2a055436286c70ea21b4c0ab914b1ac635942d78d5a80df000c6f18d391aaa04846ef403d8042000c0368de31a7236bc6e1803d1bd208942bc8dde807b000c0368daf0042370c1028d39007a253c6f1806b023601142ca86790ba6468c12282250d8a1d4483f8243262656047a382f30b5e2d346f08f3702ae1f6c343843106ee4192036c02100d6046c022859500da01bc6a08d350c6e18d4abf807f9a8e352438f85af0eb601c669f81571a7901be022802100d6046c03685950006253c0378dcd0c6e18d46e98dd50b5e37248d186c50ea2055c6e3406f808a0084035811b00da00f42ca89252afd01b62ca80211a6636ac6db80d90c6e18d46da8dbd0b5e36fa035c06b00da34cc12f8daa80db0994117406b800634e46d7825b1b85011601080030cee17cc5ae8d471bd2384c6e9894f0552097c08d86351c3a01149eb8e0b00d636f486d91a280d7434c6b189652192403a022c67716ba17cc0018de904be253c6ed820900061c9c6f44021800619dc34e8237008a17cc5ae929d1a8e37a470980211b7a0a74132898b16022bfc57e863514cd008600186770d3a082c0104063863a0cd2022c04500da018c2db85c31a8e384c70e8635023609946fc90851b79)))) (q (q (ReplayFast.packedGroup 6 0x2400380150006003400f83571842005404187f30d7e001c0a78c1f183a246c6084003802a001c0af80070226092c04187ed0f5e01140018391043e0012001c11301061fd43d487ed0f221ebc1258009009a10ec02a8439087e10bc014850100a2000c96182870256242c027803705320d140394003808a087c0218009009a00a428080472332117c10f8135058e022c08991630ce60144301866b008a10ec001843900d2020c3f986bf0fda1ebc125804b00a6240c464863f1841011e02686730012087c01480510c0619ac022843b0006044c04187ed0f861e441258055085e012c2bb804700a6157c1e18fc72566060419c827106863e640f485f3043a1be2029c11306ae307a028d197001100de0348036809f0134004843900d2140408980830fea1ea43f687910f5e092c21d8055085e4b0c143812b1216011c01bc03f1956142401b404d82260d5c027804d04462c4a027c24b01061fb43d78009258601341438ac5157d013604187ed049600240228043043e0134aa5812b050d013612580830fda1ebc0228043043e4b0c1a28aaa8097001c4ab80451821011e0218045803e002200ec4e700a9006e0e6880b0db5005e14f801b0361003e30b84fd001e445c4e495051ed2013c2e0400f83e6235c39a82dd05ae13f40f98017052e06d4022950513920a5443f84c709921c540078335068a02f4488400f83e6010c044800f003a1d82022c2b309c6244200ec21f0086009c111801c807f326c0b181908007000c256403d80064bf201dc003296900ce001937a805f000c9d9401fa2ba00f402a80450066092401d802f003d00ee019803e803f00cc022801f00762aba019c641006500de26a91ed0a8900ce0198f67008a182430280368067007c02280a9233a18140194045800601141248876808b007c8ce86050c1200fc0898a7c807f46743048a84807b007c91384c9002a3fd4063403b82262a9a01bc01f0067031c0898b7e805f02cc0628aa08057182400b401f9fea000c27f9165000613fc897801e8043000c934401f869a01da00bc0030d4500460019390800b4b0c55f4003802212a400b800500061a7c33b86790d3a199400f81d30c9a0084015846d0dc20fac5ae893a80571a7400291170d3e19e40e983fb002e000c32680110cee176c257807b020a066c0a580770a2a07cc7164021802e000c34e869f000a19e40e9864d222e007c00884a90cee198c3308665075617cc25185d1095e39fc0cd86ef05460fac08e84b51315007e0028663002e007c1d586610cee000c34e864d0be6174473f869f222e0fec151807703ce145418e808c803f1a7c002867903a6005c001869d0c96004433b801f16ba38746f48e131bf224ec31a833902a204eca4884ae803f1a7c002867903a6445c00b80030d3a192c00886630cc2511c2e49371095e39fc0db819b0546220a008c01700061a74326801f0022005c00286770cc619841d683ab0be617440318df4803f004400b8003003e38646f28e170c6600ac008801f1c2e005c00286770cc6198473f958e803f001433b86630d3a0084a62801f0459008600b802f00423872017c017000a0ea402d4021800a000c6f48e130c6a1cbc6ff8e1300061a7c34e83fb0546358c1f18b9c8023005c001869d0c9a005c0108e190006379400286770cc6198434e802f0756383c31a85f30236174473f8db90022088c14e8bb8805f008470b867716ba005c70c80031bca385c31980050cc619842e48e7f005736e4133811a8043008400b80030cee1a74015802f0c962ac401985390a9a2d7400b80031c3a364c6f48e131c0e36a402f81bf055633d407e84010eee030a019c02f0056005c55880050042000c34e864b0cf2132c2368033020a073c0ff804b06ca37e2019c0171562000c34e864b0cee2d7400b80031c3a364c6f48e131c0e37fc6d482ab080a017c07e8d19037e0282017c3ad000900ae1d4800480432a7c00bc0050cee1a7400b8051045a470c00fc20d163d005e033800500061a7c33b869d002e0eb4328911705460fec03a898b121e029a00bc01f00420fac236812b00ce005c33c8e2d00f6001488b9505067100860338005000619dc34e8db91316445c151401f800a1a7c33c81d30d3a000c00f82a300ce19dc030401fa22e001200bc0050006377400b801f1bf200841d48e611be618dc6fc80031bba001433b86630cc22d7408d85cd04ce39fc6d840219bea007c6fc8005000619dc33c866500f611b4023936b022e1b84730802a803f001433086790cca0eac1d68df500f611b42518047022e4daa00bcdf3000a005c6fc83ab075a37bc6fa8ded00ce02249d791171aad005e0018ddd1be6005c29c80050cee18dc00f83a91bde37b42d480011cfe36c42bc814f1a49007e0018ddd1be618dc0168017000a1a7c2ac8551020a0134161800104c2046a00bc005000639841d680031cc2001434f85591dda1544082841d1156376400f8def002e00042f78170803f0eac0024017800a04140018ddd1be603f43178539080210ac3ba8733226e2d446d84005803e000c34e864d0d56001469d8005004214846974005802e001400f80030d3a1934730802f006600dc1d385211be900de23680030a4237bc6f68ddd06de00fc1bf826504be36c415f8000806714846f9402f8cc219941c240178042) (q (ReplayFast.packedGroup 5 0x16e00d8fee80af015c07587c30faa013431e804e8067141c29a803300af183c02640338aca1f4c01f401d805a006c019400f801e018a00ac0150039015626683d4808f13a402a403389d60152018c4ed00a900be2978054805b063c02a4025888e015200dc4f700a900562798054802312cc039400b802a002c0084017816601443148038802b01ac03b8068802301d40088015005e011a00ac03100aa00241e1801701f6016c00c80150d5a141c26987930f620f6c53988f700ba000c00d90e300664b0a00dc52700ba174c0168cdb0c9e0b6c00d401580620154004801700320f0c07d805b11ee0174001860d0c4e187c355949b00de1f143be8057005a17644408025087a005202bc3c300ba000ca4d87c50f624b0c1dd80338446005200bd19b0c06005c02c401b845a01b419c8f3e802f466c301801711ee237c065881b1cd1005e35490e08017002c03b889300a5002e301801700360a7417082a10e82015c017803306b6002c41e88050d5a1efca2d84190a0a072c0518442803701dc02980170c06232c03b8057043e0024009800300aa006c0c08183008a10cc596401b80ee014c00b801b068601e40518eaa80f3004c17e823080af21fc03c401780ae005c144833f003601dc009800300f206d40d885010256007c02281230305015e19f801b12ee01e200bc01304f2006c301807900f60a341188057002d01ee03c8603054602741ad807a805f180c01d80788037073400d82d900ee00ba00dc07700d6006c03cc07700a5006e301801b057a0d4c06893390136057403f401ba55201e40e680770c0607fc985810100360a7c10f827100120374009864d01e6000a03fc1a3201501ee954860310f501e63018127006501de004879f00060b7c301807712f219342e9860d00f6490c03c813880f70b7c301864d0c4a046203bc6c305be235c0e6860305be4b2c03b883c80f309c408a407783de04041a592ab0c71009e44880548007000c01340758006031a039c003011101c6001810a80df000c40e406d8006262a035c003184501a60018b8680cf000c49a406580062a12031c003155d01860018bda80bf000c255405b8006339202cc0031735014e0018ac280a3000c629404f800632ba026c0031985012e0018bee808f000c5cf4045800631f2021c003180500e60018c34806f000c63a402980063112011c003181d00860018b26803f000c59d401580062d32006c0031a96478c0134009800631cc00193f6800f52ec02a400588760152001c0030046001400a800906ae033400485010d1a001c60c9093001a185c19c81290cbe0082002c00500060024a7b8038800b) (ReplayFast.packedGroup 4 0x4fcc02291e111c100660458d088027001c1ad83590696010429280b70026246401a80e7013a0cdc47080448027149403381ea800f004c00384fd23dd004e003803b00820d641a5803500321ab40098337003a07ac20d804511c2028c4c882910885007647e8007869600240058001004e00fc016801b008e00740038025012203541e9930b065d00fe001804507860134027818308660e1c3e887670f621df49e683090879009e1a580010006002403e8023004d00ce01f8045078610dc0249027009d008e011804f0a1200fa011c55f0092011401f82f307861a1c4b9401f826201ca009c41700a900061a583570662007c009805b00660174303803b10fe002401180d301c61cac14e804300de3eec00040438c563bf2011c6070026016c43f80550076002402283c3009a08ec027401f80b600cc303803b10fe004c004822700ae03941a980550662007c021802300de094c06040438662011402783c31f2e14240c3803e8047008c025804308460f0c7c94057844e004c02d8607007621fc00488eb00de09441ab80018662007c00080c100950006198800100de01c42b28057018209845f1802280bb181c06580d7046a0d2c17640338696002402e8607002601b4045809d11d601bc1ac803280db017443f80b70672238202ec87f0089))) (q (ReplayFast.packedGroup 3 0x2cc21180510032000c010806126d21ebc0088bc4803301440598fef1256006c02f932480271afc037904f0bba0082000c34b0002014a003c07d261a0192000c35710fe0d6c1ac834b000e004c00e850127ca465c0118001036a0cbc14880190686105420c88348003007403e834b0026000400180090abe00cc0164023803a01f4009800706b60d2c00480010006008c9d0802d0049008e011802e804b0d2c9f283590a0201f4354835b0012000400193a10032039c40a8005020a00c4a0591e1076600f42e9833b0536087c96192cd025d00761a58013000e0d6c1ac80010012002c01f802d003600bc00c81b7066e) (q (ReplayFast.packedGroup 2 0xe0348001800201ac000800f000200e40058037001202cc2118063002201bc00985650c1e1dfc3d38073000600a4003892b00a2005c5ae84b3000a3cac49383b90a0e0052001c13109724ac412b801b1fde000a008c00100720044003802900421fdc001801f024500463448009000200e4031800b006e) (ReplayFast.packedGroup 1 0x60014000887f001a0294000887f001a2dca002c0030002140c01580748007018c1a5805280030004001834b00b1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34908 : (runProg 6 (evenMask 217) (s34908,get4 s34908 0) p34908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h84 h90 h95 h98 h100 h104 h117 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34908 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3903 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R (R Z4823 u29 29) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1984 7),(R Z5486 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2812 126),(R Z6626 u98 98),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z194,(R Z4150 u84 84),Z194,Z194⟩,⟨(R Z1073 u117 117),(R (R (R Z4933 u14 14) u22 22) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2216,(R Z5609 u32 32),Z2216,Z2216⟩,⟨(R u57 Z3022 57),Z6931,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4403 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u90 90),(R (R Z5070 u22 22) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2393 126),(R Z5798 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R Z7253 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4659 u117 117),Z599,Z599⟩,⟨(R u65 Z1704 65),(R (R Z5230 u22 22) u29 29),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6178,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3713,(R (R Z7744 u28 28) u98 98),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4010 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z873 26),(R (R Z4857 u76 76) u124 124),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2038,(R (R Z5518 u29 29) u32 32),Z2038,Z2038⟩,⟨Z2857,Z6725,Z2857,Z2857⟩⟩,⟨⟨Z289,(R (R Z4201 u22 22) u32 32),Z289,Z289⟩,⟨(R Z1127 u94 94),(R (R Z4970 u14 14) u29 29),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2238,(R (R Z5628 u32 32) u117 117),Z2238,Z2238⟩,⟨(R u126 Z3207 126),Z7020,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4450 u32 32),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1378 95),(R (R Z5110 u29 29) u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2432,(R Z5855 u124 124),Z2432,Z2432⟩,⟨Z3509,Z7428,Z3509,Z3509⟩⟩,⟨⟨Z679,(R (R Z4740 u14 14) u76 76),Z679,Z679⟩,⟨(R u100 Z1797 100),(R Z5268 u22 22),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2632,Z6306,Z2632,Z2632⟩,⟨Z3757,(R Z7764 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4051 u14 14) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R Z4883 u76 76),Z938,Z938⟩,⟨(R u121 Z2121 121),(R (R Z5547 u29 29) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2905,(R (R Z6840 u28 28) u98 98),Z2905,Z2905⟩⟩,⟨⟨(R u7 Z310 7),(R Z4314 u29 29),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z4988 u14 14) u32 32),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2267 u36 36),(R (R (R Z5648 u32 32) u117 117) u124 124),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3337,(R Z7090 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z491 u90 90),(R Z4539 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1490,(R (R Z5146 u84 84) u124 124),Z1490,Z1490⟩,⟨Z2472,(R Z6010 u104 104),Z2472,Z2472⟩,⟨Z3579,(R (R Z7526 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4761 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1877,(R (R (R Z5308 u22 22) u117 117) u124 124),Z1877,Z1877⟩,⟨Z2657,Z6402,Z2657,Z2657⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4096 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,(R (R Z4910 u14 14) u84 84),Z977,Z977⟩,⟨Z2175,(R Z5567 u29 29),Z2175,Z2175⟩,⟨(R u121 Z2949 121),Z6890,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4370 u29 29) u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,(R Z5030 u14 14),Z1224,Z1224⟩,⟨Z2332,(R Z5759 u124 124),Z2332,Z2332⟩,⟨Z3386,(R Z7150 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R Z541 u76 76),Z4596,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u95 Z1600 95),(R (R Z5181 u84 84) u124 124),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u57 Z2515 57),Z6090,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3665,Z7637,Z3665,Z3665⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4800 u32 32) u76 76),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1931,(R Z5436 u32 32),Z1931,Z1931⟩,⟨Z2677,Z6506,Z2677,Z2677⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3977 u76 76) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R (R Z4829 u32 32) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),(R Z5497 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),Z6650,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4158 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z4953 u14 14) u32 32),Z1105,Z1105⟩,⟨Z2221,(R (R Z5613 u32 32) u117 117),Z2221,Z2221⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6953,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4411 u29 29),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5093 u84 84),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2402,Z5804,Z2402,Z2402⟩,⟨Z3470,(R Z7265 u98 98),Z3470,Z3470⟩⟩,⟨⟨Z629,(R Z4667 u124 124),Z629,Z629⟩,⟨(R Z1734 u36 36),(R (R Z5236 u22 22) u32 32),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2599,(R Z6202 u98 98),Z2599,Z2599⟩,⟨Z3727,(R (R Z7749 u28 28) u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4018 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z4863 u76 76),Z909,Z909⟩,⟨Z2054,(R Z5534 u29 29),Z2054,Z2054⟩,⟨(R u127 Z2868 127),Z6757,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z293,(R Z4215 u22 22),Z293,Z293⟩,⟨(R u7 Z1135 7),(R (R Z4974 u14 14) u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z5633 u32 32),Z2242,Z2242⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7034,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z436,(R (R Z4456 u32 32) u117 117),Z436,Z436⟩,⟨(R u95 Z1386 95),(R (R Z5116 u32 32) u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2438,(R (R Z5869 u117 117) u124 124),Z2438,Z2438⟩,⟨Z3524,(R Z7449 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z687,(R (R Z4745 u14 14) u76 76),Z687,Z687⟩,⟨(R u100 Z1853 100),(R Z5278 u22 22),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2642,Z6342,Z2642,Z2642⟩,⟨Z3762,(R Z7768 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R Z4887 u76 76) u124 124),Z943,Z943⟩,⟨(R u121 Z2128 121),(R Z5552 u29 29),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z6844 u28 28),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4320 u32 32),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1189,(R (R Z5008 u14 14) u117 117),Z1189,Z1189⟩,⟨(R u100 Z2279 100),(R Z5723 u124 124),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3353,(R Z7108 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z499,Z4554,Z499,Z499⟩,⟨(R u95 Z1582 95),(R Z5152 u84 84),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2481,Z6026,Z2481,Z2481⟩,⟨Z3633,(R Z7568 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4765 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1894,(R Z5422 u29 29),Z1894,Z1894⟩,⟨Z2661,Z6422,Z2661,Z2661⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4107 u14 14) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,(R (R (R Z4917 u14 14) u84 84) u117 117),Z986,Z986⟩,⟨(R Z2187 u98 98),(R (R Z5573 u29 29) u117 117),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u121 Z2955 121),Z6895,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4383 u29 29),Z334,Z334⟩,⟨(R Z1231 u84 84),(R (R Z5038 u14 14) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2344 u125 125),Z5769,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,Z7170,Z3413,Z3413⟩⟩,⟨⟨Z547,(R Z4614 u124 124),Z547,Z547⟩,⟨Z1649,(R (R Z5190 u84 84) u124 124),Z1649,Z1649⟩,⟨(R u57 Z2522 57),Z6110,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3675,(R Z7673 u104 104),Z3675,Z3675⟩⟩,⟨⟨Z787,(R Z4806 u76 76),Z787,Z787⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5440 u32 32),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2689 u36 36),Z6526,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3990 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1997 7),(R (R Z5510 u29 29) u32 32),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2828,(R Z6678 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R Z4959 u14 14),Z1112,Z1112⟩,⟨Z2225,(R Z5618 u32 32),Z2225,Z2225⟩,⟨(R u121 Z3059 121),Z6986,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4431 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5100 u84 84) u124 124),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2423,(R Z5835 u124 124),Z2423,Z2423⟩,⟨Z3489,(R Z7285 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z638,(R Z4702 u124 124),Z638,Z638⟩,⟨Z1782,(R (R Z5240 u22 22) u32 32),Z1782,Z1782⟩,⟨(R Z2611 u98 98),Z6222,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3735,(R Z7753 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4028 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4870 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R (R Z5538 u29 29) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2884,(R Z6796 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z297,(R Z4227 u22 22),Z297,Z297⟩,⟨(R u7 Z1148 7),(R (R Z4980 u14 14) u32 32),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,(R Z5638 u32 32),Z2248,Z2248⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4462 u32 32) u124 124),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5120 u32 32) u84 84),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u127 Z2443 127),Z5970,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3547,(R Z7491 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4749 u14 14) u76 76) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),(R Z5286 u22 22),(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨Z2646,(R Z6362 u28 28),Z2646,Z2646⟩,⟨Z3778,Z7821,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4072 u14 14) u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4895 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2145,(R Z5556 u29 29),Z2145,Z2145⟩,⟨(R (R Z2930 u104 104) u128 128),Z6866,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4338,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5015 u14 14),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2310,(R Z5741 u124 124),Z2310,Z2310⟩,⟨Z3372,(R Z7131 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z515,Z4567,Z515,Z515⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5162 u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6046,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3642,(R (R Z7589 u28 28) u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4773 u22 22) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1919,(R Z5426 u29 29),Z1919,Z1919⟩,⟨Z2665,Z6438,Z2665,Z2665⟩,Z3824⟩⟩,⟨⟨⟨Z155,(R (R Z4114 u14 14) u124 124),Z155,Z155⟩,⟨Z1023,(R (R (R Z4923 u14 14) u22 22) u29 29),Z1023,Z1023⟩,⟨Z2196,(R (R Z5579 u29 29) u124 124),Z2196,Z2196⟩,⟨(R u121 Z2962 121),Z6899,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4389 u29 29),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5049 u14 14) u124 124),Z1235,Z1235⟩,⟨(R u126 Z2377 126),Z5776,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z7217 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z553,Z4639,Z553,Z553⟩,⟨(R u1 Z1666 1),(R (R Z5220 u22 22) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6130 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,(R Z7690 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z799,(R (R Z4811 u76 76) u124 124),Z799,Z799⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5471 u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u100 Z2704 100),(R Z6546 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3997 u32 32) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z4852 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2021 71),(R (R Z5514 u29 29) u32 32),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2847 u63 63),Z6698,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4182 u84 84) u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1121,(R (R Z4964 u14 14) u124 124),Z1121,Z1121⟩,⟨Z2233,(R Z5622 u32 32),Z2233,Z2233⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6995 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4443 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1372 95),(R (R Z5106 u29 29) u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2428,Z5844,Z2428,Z2428⟩,⟨Z3501,(R Z7360 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z647,(R (R (R Z4733 u14 14) u76 76) u84 84),Z647,Z647⟩,⟨Z1791,(R (R Z5244 u22 22) u32 32),Z1791,Z1791⟩,⟨Z2620,(R Z6254 u28 28),Z2620,Z2620⟩,⟨Z3750,(R Z7757 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4039 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z919,(R (R Z4874 u76 76) u124 124),Z919,Z919⟩,⟨(R u121 Z2112 121),(R Z5543 u29 29),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6816,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4243 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R Z4984 u14 14) u32 32),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,(R (R Z5643 u32 32) u117 117),Z2255,Z2255⟩,⟨Z3323,(R Z7085 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4514,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5124 u32 32) u84 84),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2454,Z5986,Z2454,Z2454⟩,⟨Z3568,(R Z7512 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4757 u76 76) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1871,(R Z5300 u22 22),Z1871,Z1871⟩,⟨Z2651,Z6386,Z2651,Z2651⟩,Z3786⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4084 u14 14),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z971,(R (R (R Z4904 u14 14) u22 22) u84 84),Z971,Z971⟩,⟨(R Z2160 u58 58),(R (R Z5562 u29 29) u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2945 57),Z6886,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4350,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R (R Z5019 u14 14) u124 124),Z1212,Z1212⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5750 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3380,(R Z7135 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z531,Z4579,Z531,Z531⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5175 u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6070 u98 98),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3649,(R Z7593 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4778 u22 22) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1923 u117 117),(R Z5432 u32 32),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2670,(R Z6454 u28 28),Z2670,Z2670⟩,Z3829⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4136 u29 29) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1054,(R (R Z4929 u14 14) u22 22),Z1054,Z1054⟩,⟨Z2207,(R Z5602 u32 32),Z2207,Z2207⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6915,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4395 u29 29),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R Z5786 u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,(R (R Z7249 u28 28) u98 98),Z3437,Z3437⟩⟩,⟨⟨Z561,Z4651,Z561,Z561⟩,⟨(R u65 Z1698 65),(R (R Z5226 u22 22) u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6158,Z2576,Z2576⟩,⟨Z3707,(R Z7695 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4817 u29 29) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1975 u98 98),(R Z5477 u117 117),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6562 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3918 u29 29),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R (R Z4824 u29 29) u76 76) u124 124),Z811,Z811⟩,⟨(R u7 Z1986 7),(R Z5492 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),(R Z6634 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z4934 u14 14) u22 22),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2217,(R Z5610 u32 32),Z2217,Z2217⟩,⟨(R u57 Z3032 57),(R Z6936 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4404 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R (R Z5071 u22 22) u84 84) u124 124),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u126 Z2394 126),Z5799,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,(R Z7254 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4662,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1706 u98 98),(R (R (R Z5231 u22 22) u29 29) u117 117),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6182,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3715,(R (R Z7746 u28 28) u98 98),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4013 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z879 26),(R Z4859 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2044,(R (R (R Z5519 u29 29) u32 32) u124 124),Z2044,Z2044⟩,⟨Z2858,(R Z6726 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z290,(R (R Z4203 u22 22) u32 32),Z290,Z290⟩,⟨(R Z1128 u94 94),(R (R Z4971 u14 14) u29 29),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2239,(R Z5629 u32 32),Z2239,Z2239⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7023,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4451 u32 32),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1379 95),(R (R (R Z5111 u29 29) u84 84) u117 117),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u127 Z2433 127),(R (R Z5858 u117 117) u124 124),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3512,(R (R Z7445 u28 28) u98 98),Z3512,Z3512⟩⟩,⟨⟨Z680,(R (R Z4741 u14 14) u76 76),Z680,Z680⟩,⟨(R u100 Z1799 100),(R Z5270 u22 22),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2634,(R Z6310 u28 28),Z2634,Z2634⟩,⟨Z3759,(R Z7765 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4052 u14 14) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R Z4884 u76 76),Z940,Z940⟩,⟨(R u121 Z2123 121),(R Z5548 u29 29),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,(R Z6841 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z314 7),(R Z4315 u29 29),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z4989 u14 14) u32 32) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2269,(R (R Z5650 u32 32) u124 124),Z2269,Z2269⟩,⟨Z3339,Z7092,Z3339,Z3339⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4543,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5148 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6014,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3613,(R Z7527 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4762 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R (R Z5310 u22 22) u124 124),Z1879,Z1879⟩,⟨Z2658,Z6406,Z2658,Z2658⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4099 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,(R (R Z4911 u14 14) u84 84),Z980,Z980⟩,⟨(R Z2183 u98 98),(R Z5569 u29 29),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u121 Z2951 121),(R Z6891 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4371 u29 29) u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R (R Z5032 u14 14) u117 117),Z1228,Z1228⟩,⟨Z2334,Z5762,Z2334,Z2334⟩,⟨Z3388,Z7156,Z3388,Z3388⟩⟩,⟨⟨(R Z543 u76 76),Z4600,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u95 Z1637 95),(R Z5184 u84 84),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u57 Z2516 57),Z6094,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3670,(R Z7648 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z780 u14 14),(R Z4802 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1937,(R Z5437 u32 32),Z1937,Z1937⟩,⟨Z2679,(R Z6514 u104 104),Z2679,Z2679⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3978 u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R Z4831 u32 32) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1993 7),Z5500,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2821 u117 117),Z6666,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4159 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R Z4955 u14 14),Z1106,Z1106⟩,⟨Z2222,(R Z5614 u32 32),Z2222,Z2222⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6961 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4412 u29 29),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5096 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2406,(R Z5805 u124 124),Z2406,Z2406⟩,⟨Z3471,(R Z7270 u98 98),Z3471,Z3471⟩⟩,⟨⟨Z631,(R Z4668 u124 124),Z631,Z631⟩,⟨(R Z1735 u36 36),(R (R Z5237 u22 22) u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2607 u98 98),Z6206,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3729,(R Z7750 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4021 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4865 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2055 u36 36),(R Z5535 u29 29),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2869 127),(R Z6783 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z294,(R Z4219 u22 22),Z294,Z294⟩,⟨(R u7 Z1139 7),(R (R (R Z4975 u14 14) u29 29) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R (R Z5634 u32 32) u117 117),Z2243,Z2243⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7039,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z440,(R Z4458 u32 32),Z440,Z440⟩,⟨Z1387,(R (R Z5117 u32 32) u84 84),Z1387,Z1387⟩,⟨(R u127 Z2439 127),Z5954,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3525,(R Z7450 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z689,(R (R Z4746 u14 14) u76 76),Z689,Z689⟩,⟨(R u100 Z1854 100),(R Z5279 u22 22),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2643,Z6350,Z2643,Z2643⟩,⟨Z3763,(R Z7801 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4064 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R Z4889 u76 76),Z958,Z958⟩,⟨Z2131,(R Z5553 u29 29),Z2131,Z2131⟩,⟨(R Z2926 u128 128),(R Z6845 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4326,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1201,(R (R Z5010 u14 14) u124 124),Z1201,Z1201⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5730 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3355,(R Z7118 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z503,Z4556,Z503,Z503⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5154 u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2484,Z6030,Z2484,Z2484⟩,⟨Z3635,Z7574,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1898,(R Z5423 u29 29),Z1898,Z1898⟩,⟨Z2662,Z6426,Z2662,Z2662⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4108 u14 14) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,(R (R Z4918 u14 14) u84 84),Z989,Z989⟩,⟨(R Z2188 u98 98),(R Z5574 u29 29),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u121 Z2956 121),(R Z6896 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4384 u29 29),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1232,(R Z5039 u14 14),Z1232,Z1232⟩,⟨(R Z2345 u125 125),Z5771,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,(R Z7178 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z548,(R Z4616 u124 124),Z548,Z548⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5208 u22 22) u29 29),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6114,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,Z7674,Z3677,Z3677⟩⟩,⟨⟨Z788,(R Z4808 u76 76),Z788,Z788⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5441 u32 32) u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2691 u36 36),Z6530,(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3993 u29 29) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z4835 u32 32) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),(R (R Z5511 u29 29) u32 32),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2829,(R Z6682 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z247,(R Z4170 u84 84),Z247,Z247⟩,⟨Z1114,(R Z4961 u14 14),Z1114,Z1114⟩,⟨Z2226,(R Z5619 u32 32),Z2226,Z2226⟩,⟨(R u121 Z3060 121),(R Z6987 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4434 u32 32),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5102 u29 29) u32 32) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2425 u63 63),(R Z5839 u117 117),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3491,(R Z7322 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z641,(R Z4711 u117 117),Z641,Z641⟩,⟨(R Z1787 u36 36),(R (R Z5241 u22 22) u32 32),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2612 u98 98),Z6226,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3737,(R (R Z7754 u28 28) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4029 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R Z4871 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2089 57),(R Z5539 u29 29),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2885,Z6804,Z2885,Z2885⟩⟩,⟨⟨Z298,(R Z4230 u22 22),Z298,Z298⟩,⟨(R u71 Z1158 71),(R (R Z4981 u14 14) u32 32),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2249,(R (R Z5639 u32 32) u117 117),Z2249,Z2249⟩,⟨Z3319,(R Z7058 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4463 u32 32) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5121 u32 32) u84 84),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u127 Z2444 127),Z5974,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3550,Z7499,Z3550,Z3550⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4751 u22 22) u76 76) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R Z5290 u22 22) u124 124),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨Z2647,(R Z6370 u98 98),Z2647,Z2647⟩,⟨Z3780,(R Z7825 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4078 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R Z4896 u76 76) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2151,(R (R Z5557 u29 29) u124 124),Z2151,Z2151⟩,⟨(R u57 Z2939 57),Z6882,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4340,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u32 32),(R Z5016 u14 14),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5744,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,(R (R Z7132 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z517,Z4568,Z517,Z517⟩,⟨(R u95 Z1590 95),(R (R Z5163 u84 84) u124 124),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R Z2503 u128 128),Z6050,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3644,(R Z7590 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4774 u22 22) u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1920 u117 117),(R (R Z5427 u29 29) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2666,Z6442,Z2666,Z2666⟩,Z3825⟩⟩,⟨⟨⟨Z158,(R (R Z4115 u14 14) u124 124),Z158,Z158⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z4924 u14 14) u22 22) u32 32),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2198,(R (R (R Z5582 u29 29) u117 117) u124 124),Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z6900,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4391 u29 29),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5051 u14 14) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u126 Z2380 126),(R Z5777 u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z7220,Z3427,Z3427⟩⟩,⟨⟨Z555,(R Z4642 u124 124),Z555,Z555⟩,⟨(R u1 Z1672 1),(R (R (R Z5222 u22 22) u29 29) u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6142,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3692,(R Z7691 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z800,(R (R (R Z4813 u29 29) u32 32) u76 76),Z800,Z800⟩,⟨(R (R Z1972 u98 98) u104 104),Z5473,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R (R Z2714 u84 84) u124 124),(R (R Z6550 u28 28) u104 104),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3998 u32 32) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z4853 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2022 71),(R (R Z5515 u29 29) u32 32),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z6706,Z2848,Z2848⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4194 u22 22),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1123 u94 94),(R (R (R Z4966 u14 14) u29 29) u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2235,(R (R Z5623 u32 32) u124 124),Z2235,Z2235⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6996 u28 28) u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4446 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1373 95),(R (R Z5107 u29 29) u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2429,(R Z5845 u124 124),Z2429,Z2429⟩,⟨Z3503,(R Z7401 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z649,(R (R (R Z4734 u14 14) u22 22) u76 76),Z649,Z649⟩,⟨(R u100 Z1793 100),(R (R (R Z5245 u22 22) u32 32) u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2623,Z6270,Z2623,Z2623⟩,⟨Z3753,(R (R Z7759 u28 28) u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4040 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R Z4877 u76 76),Z922,Z922⟩,⟨(R u121 Z2115 121),(R Z5544 u29 29),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6823,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4244 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R Z4985 u14 14) u32 32),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,(R Z5644 u32 32),Z2258,Z2258⟩,⟨Z3326,(R Z7087 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R Z488 u76 76),Z4515,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1484 95),(R (R (R Z5125 u32 32) u84 84) u124 124),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2459,(R Z5990 u28 28),Z2459,Z2459⟩,⟨Z3569,Z7520,Z3569,Z3569⟩⟩,⟨⟨Z705,(R (R Z4758 u76 76) u84 84),Z705,Z705⟩,⟨Z1873,(R (R Z5301 u22 22) u124 124),Z1873,Z1873⟩,⟨Z2652,Z6390,Z2652,Z2652⟩,Z3789⟩⟩,⟨⟨⟨Z88,(R Z4086 u14 14),Z88,Z88⟩,⟨Z973,(R (R Z4906 u14 14) u84 84),Z973,Z973⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5563 u29 29),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z6887,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4358,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R Z5022 u14 14),Z1217,Z1217⟩,⟨(R Z2321 u61 61),Z5754,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,(R Z7136 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z535,(R Z4582 u124 124),Z535,Z535⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R Z5176 u84 84) u124 124),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2507,Z6074,Z2507,Z2507⟩,⟨Z3651,(R Z7594 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R (R Z4780 u22 22) u76 76) u117 117),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1924,(R Z5433 u32 32),Z1924,Z1924⟩,⟨Z2671,Z6486,Z2671,Z2671⟩,Z3830⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4138 u32 32) u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1060,(R (R Z4930 u14 14) u22 22),Z1060,Z1060⟩,⟨Z2210,(R (R Z5604 u32 32) u117 117),Z2210,Z2210⟩,⟨Z3018,Z6919,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),(R Z4399 u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),Z5790,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3439,(R Z7250 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z564,Z4652,Z564,Z564⟩,⟨(R u65 Z1700 65),(R (R Z5227 u22 22) u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6162,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3708,(R (R Z7741 u28 28) u98 98),Z3708,Z3708⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4819 u29 29) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5479 u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6566 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3974 u14 14) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z4827 u32 32) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),Z5494,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),Z6642,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u117 117),(R (R (R Z4935 u14 14) u22 22) u124 124),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2219,(R Z5611 u32 32),Z2219,Z2219⟩,⟨(R u57 Z3033 57),Z6947,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4407 u29 29) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5088 u29 29) u84 84),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2396,(R Z5800 u124 124),Z2396,Z2396⟩,⟨Z3449,(R Z7255 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z625 u29 29),(R Z4665 u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1718,(R (R Z5232 u22 22) u29 29),Z1718,Z1718⟩,⟨Z2590,Z6190,Z2590,Z2590⟩,⟨Z3716,(R (R Z7747 u28 28) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4014 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R Z4861 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2052 u36 36),(R Z5532 u29 29),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2859 127),(R Z6738 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z291,(R Z4211 u22 22),Z291,Z291⟩,⟨Z1129,(R (R Z4972 u14 14) u29 29),Z1129,Z1129⟩,⟨Z2240,(R (R Z5630 u32 32) u124 124),Z2240,Z2240⟩,⟨(R u127 Z3254 127),Z7024,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4454 u32 32) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,(R (R Z5112 u29 29) u84 84),Z1381,Z1381⟩,⟨(R u127 Z2435 127),(R Z5860 u124 124),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3517,(R Z7446 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z682,(R (R Z4742 u14 14) u76 76),Z682,Z682⟩,⟨Z1817,(R (R Z5273 u22 22) u117 117),Z1817,Z1817⟩,⟨Z2635,(R Z6318 u98 98),Z2635,Z2635⟩,⟨Z3760,(R Z7766 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4055 u14 14) u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R (R Z4885 u76 76) u117 117),Z941,Z941⟩,⟨(R u121 Z2125 121),(R (R Z5549 u29 29) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,(R Z6842 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z315 7),(R Z4316 u29 29),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5005 u14 14),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u100 Z2270 100),Z5711,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3351,Z7094,Z3351,Z3351⟩⟩,⟨⟨Z493,(R Z4546 u124 124),Z493,Z493⟩,⟨(R u95 Z1580 95),(R Z5150 u84 84),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6018,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,(R Z7529 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4763 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,(R Z5420 u29 29),Z1885,Z1885⟩,⟨Z2659,(R Z6410 u28 28),Z2659,Z2659⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4100 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R (R Z4914 u14 14) u84 84),Z982,Z982⟩,⟨Z2185,(R (R Z5570 u29 29) u124 124),Z2185,Z2185⟩,⟨(R u121 Z2952 121),(R Z6893 u98 98),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4372 u29 29) u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R Z5034 u14 14) u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,(R Z5766 u124 124),Z2336,Z2336⟩,⟨Z3390,(R Z7158 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z544 u76 76),Z4602,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u95 Z1638 95),(R (R Z5185 u84 84) u124 124),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u57 Z2518 57),Z6098,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3672,(R Z7650 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z4804 u76 76),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5438 u32 32),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2681,Z6518,Z2681,Z2681⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3980 u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z4832 u32 32) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1995 7),(R Z5503 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z6670,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4161 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z4956 u14 14),Z1108,Z1108⟩,⟨Z2223,(R (R Z5615 u32 32) u124 124),Z2223,Z2223⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6976,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z387,(R (R Z4415 u29 29) u124 124),Z387,Z387⟩,⟨Z1341,(R Z5097 u84 84),Z1341,Z1341⟩,⟨Z2408,(R (R Z5812 u117 117) u124 124),Z2408,Z2408⟩,⟨Z3472,(R Z7273 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z632,(R Z4679 u117 117),Z632,Z632⟩,⟨(R Z1738 u36 36),(R (R Z5238 u22 22) u32 32),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2608,(R Z6214 u104 104),Z2608,Z2608⟩,⟨Z3732,(R Z7751 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4024 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4866 u76 76) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2056 u36 36),(R Z5536 u29 29),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z2874 u117 117),Z6793,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z295,(R Z4223 u22 22),Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R Z4976 u14 14) u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,(R Z5635 u32 32),Z2245,Z2245⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7043 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4459 u32 32),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1391,(R (R Z5118 u32 32) u84 84),Z1391,Z1391⟩,⟨Z2440,Z5958,Z2440,Z2440⟩,⟨Z3545,(R Z7451 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z693,(R (R (R Z4747 u14 14) u76 76) u117 117),Z693,Z693⟩,⟨(R u100 Z1864 100),(R (R Z5281 u22 22) u117 117),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2644,Z6354,Z2644,Z2644⟩,⟨Z3775,(R Z7806 u98 98),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4067 u14 14) u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R Z4891 u76 76),Z961,Z961⟩,⟨Z2136,(R Z5554 u29 29),Z2136,Z2136⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6846 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4330,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5012 u14 14),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2295,Z5738,Z2295,Z2295⟩,⟨Z3357,(R (R Z7129 u28 28) u98 98),Z3357,Z3357⟩⟩,⟨⟨Z506,Z4564,Z506,Z506⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5155 u84 84) u124 124),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2487,Z6038,Z2487,Z2487⟩,⟨Z3639,(R Z7578 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z4770 u22 22) u29 29) u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1899,(R Z5424 u29 29),Z1899,Z1899⟩,⟨Z2663,(R Z6430 u104 104),Z2663,Z2663⟩,Z3821⟩⟩,⟨⟨⟨Z141,(R Z4111 u14 14),Z141,Z141⟩,⟨(R Z992 u28 28),(R (R (R Z4919 u14 14) u84 84) u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2189,(R (R Z5575 u29 29) u124 124),Z2189,Z2189⟩,⟨(R u121 Z2957 121),Z6897,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4386 u29 29),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1233 u84 84),(R (R Z5040 u14 14) u124 124),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2346 u125 125),(R Z5772 u124 124),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,(R Z7192 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z550,Z4622,Z550,Z550⟩,⟨Z1659,(R (R Z5209 u22 22) u32 32),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6118,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,Z7675,Z3689,Z3689⟩⟩,⟨⟨Z794,(R (R Z4809 u76 76) u117 117),Z794,Z794⟩,⟨Z1959,(R Z5460 u117 117),Z1959,Z1959⟩,⟨(R u100 Z2695 100),(R (R Z6538 u28 28) u98 98),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3994 u29 29) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4836 u32 32) u76 76) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),(R (R Z5512 u29 29) u32 32),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2832,(R Z6686 u104 104),Z2832,Z2832⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4172 u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1115,(R (R Z4962 u14 14) u117 117),Z1115,Z1115⟩,⟨Z2230,(R Z5620 u32 32),Z2230,Z2230⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6993 u28 28) u98 98),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4438 u32 32),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R (R Z5104 u29 29) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2426 u63 63),Z5840,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3495,Z7341,Z3495,Z3495⟩⟩,⟨⟨Z644,(R (R Z4716 u117 117) u124 124),Z644,Z644⟩,⟨(R Z1788 u36 36),(R (R Z5242 u22 22) u32 32),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2613,Z6230,Z2613,Z2613⟩,⟨Z3738,(R Z7755 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4030 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4872 u76 76) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R (R Z5540 u29 29) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2888,Z6807,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z302 7),(R Z4231 u22 22),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R (R Z4982 u14 14) u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2252,(R Z5640 u32 32),Z2252,Z2252⟩,⟨Z3321,(R Z7072 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z473,(R (R Z4464 u32 32) u124 124),Z473,Z473⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5122 u32 32) u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u127 Z2446 127),Z5978,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3551,(R Z7502 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4754 u29 29) u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5293 u22 22),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2648,Z6374,Z2648,Z2648⟩,⟨Z3782,Z7840,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4080 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4899 u76 76) u117 117) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5559 u29 29),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2940 57),Z6884,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4342,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5017 u14 14) u117 117),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5745 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,(R Z7133 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z518,Z4570,Z518,Z518⟩,⟨(R u95 Z1591 95),(R (R Z5170 u84 84) u124 124),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6058,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3645,(R Z7591 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4775 u22 22) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1921 u117 117),(R Z5428 u29 29),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2667,Z6446,Z2667,Z2667⟩,Z3827⟩⟩,⟨⟨⟨Z162,(R (R Z4123 u22 22) u84 84),Z162,Z162⟩,⟨(R Z1049 u29 29),(R (R Z4926 u14 14) u22 22),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2200,(R (R Z5584 u29 29) u124 124),Z2200,Z2200⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6907 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u29 29),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5052 u14 14) u117 117) u124 124),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u126 Z2382 126),Z5780,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7225,Z3428,Z3428⟩⟩,⟨⟨Z557,(R Z4644 u124 124),Z557,Z557⟩,⟨(R u1 Z1674 1),(R (R Z5224 u22 22) u29 29),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2556 u117 117),(R Z6150 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3694,(R (R Z7692 u28 28) u104 104),Z3694,Z3694⟩⟩,⟨⟨Z804,(R (R Z4815 u29 29) u76 76),Z804,Z804⟩,⟨(R (R Z1973 u98 98) u104 104),Z5475,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2735,(R Z6554 u28 28),Z2735,Z2735⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3999 u32 32) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z4854 u76 76),Z859,Z859⟩,⟨(R u71 Z2023 71),(R (R Z5516 u29 29) u32 32),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2850 u63 63),Z6710,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z287,(R (R Z4199 u22 22) u29 29),Z287,Z287⟩,⟨(R Z1124 u94 94),(R (R Z4968 u14 14) u29 29),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2236,(R Z5626 u32 32),Z2236,Z2236⟩,⟨(R u126 Z3204 126),(R Z6997 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4447 u32 32),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,(R (R Z5108 u29 29) u84 84),Z1375,Z1375⟩,⟨(R u127 Z2430 127),(R Z5850 u124 124),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3505,(R Z7413 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z650,(R (R (R Z4737 u14 14) u29 29) u76 76),Z650,Z650⟩,⟨(R u100 Z1794 100),(R Z5265 u22 22),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2629,Z6294,Z2629,Z2629⟩,⟨Z3754,(R (R Z7761 u28 28) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4042 u76 76) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z4880 u76 76),Z926,Z926⟩,⟨(R u121 Z2117 121),(R Z5545 u29 29),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6829 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4247 u22 22) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z4986 u14 14) u32 32),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2261,(R (R Z5645 u32 32) u124 124),Z2261,Z2261⟩,⟨Z3328,Z7088,Z3328,Z3328⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4526,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u95 Z1485 95),(R Z5142 u84 84),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2461,(R Z5998 u98 98),Z2461,Z2461⟩,⟨Z3572,(R Z7524 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4759 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1874,(R (R Z5303 u22 22) u117 117),Z1874,Z1874⟩,⟨Z2655,Z6394,Z2655,Z2655⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4088 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,(R (R (R Z4907 u14 14) u29 29) u84 84),Z974,Z974⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5564 u29 29) u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z6888,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4359,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R (R Z5025 u14 14) u117 117),Z1222,Z1222⟩,⟨Z2323,Z5755,Z2323,Z2323⟩,⟨Z3384,(R Z7146 u98 98),Z3384,Z3384⟩⟩,⟨⟨Z538,(R Z4584 u124 124),Z538,Z538⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5178 u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u57 Z2509 57),Z6078,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R Z7595 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z758,(R (R Z4781 u22 22) u76 76),Z758,Z758⟩,⟨Z1925,(R Z5434 u32 32),Z1925,Z1925⟩,⟨Z2673,(R Z6494 u28 28),Z2673,Z2673⟩,Z3833⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4140 u32 32) u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1070,(R (R Z4931 u14 14) u22 22),Z1070,Z1070⟩,⟨Z2212,(R (R Z5606 u32 32) u124 124),Z2212,Z2212⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4400 u29 29),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R (R Z5067 u22 22) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2390 126),(R Z5794 u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,(R Z7251 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z569 u28 28),Z4654,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1701 65),(R (R Z5228 u22 22) u29 29),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6166,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3710,(R (R Z7742 u28 28) u98 98),Z3710,Z3710⟩⟩,⟨⟨Z808,(R (R Z4820 u29 29) u76 76),Z808,Z808⟩,⟨Z1977,Z5481,Z1977,Z1977⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6602 u98 98),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3976 u14 14) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R (R Z4828 u32 32) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z5496,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z6646,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4154 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z4952 u14 14) u29 29),Z1103,Z1103⟩,⟨Z2220,(R Z5612 u32 32),Z2220,Z2220⟩,⟨(R u57 Z3034 57),(R Z6949 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4408 u29 29) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u26 Z1296 26),(R (R Z5089 u32 32) u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2401,Z5802,Z2401,Z2401⟩,⟨Z3469,(R Z7256 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z626,(R Z4666 u124 124),Z626,Z626⟩,⟨Z1729,(R (R (R Z5233 u22 22) u29 29) u124 124),Z1729,Z1729⟩,⟨Z2593,(R Z6194 u28 28),Z2593,Z2593⟩,⟨Z3719,(R Z7748 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4015 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z4862 u76 76),Z897,Z897⟩,⟨(R Z2053 u36 36),(R Z5533 u29 29),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z2860 127),(R Z6754 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z292,(R Z4214 u22 22),Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R Z4973 u14 14) u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2241,(R Z5632 u32 32),Z2241,Z2241⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7025,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4455 u32 32) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1384 95),(R (R (R Z5113 u29 29) u84 84) u124 124),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u127 Z2437 127),(R Z5866 u124 124),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3519,(R Z7447 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z683,(R (R Z4744 u14 14) u76 76),Z683,Z683⟩,⟨(R u100 Z1852 100),(R (R Z5275 u22 22) u124 124),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2640,Z6334,Z2640,Z2640⟩,⟨Z3761,(R Z7767 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4056 u14 14) u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,(R Z4886 u76 76),Z942,Z942⟩,⟨(R u121 Z2126 121),(R Z5551 u29 29),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2917,(R (R Z6843 u28 28) u104 104),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z316 7),(R Z4318 u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5007 u14 14),Z1182,Z1182⟩,⟨(R u100 Z2273 100),Z5717,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z496,(R Z4548 u124 124),Z496,Z496⟩,⟨(R u95 Z1581 95),(R Z5151 u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6022,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3632,(R Z7530 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,(R Z5421 u29 29),Z1893,Z1893⟩,⟨Z2660,(R Z6418 u98 98),Z2660,Z2660⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4104 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R (R Z4916 u14 14) u84 84),Z983,Z983⟩,⟨(R Z2186 u98 98),(R Z5572 u29 29),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u121 Z2953 121),Z6894,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4380 u29 29),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R Z5037 u14 14),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2342 u125 125),Z5768,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3412,(R Z7165 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z545,Z4611,Z545,Z545⟩,⟨(R u95 Z1640 95),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2521 57),Z6102,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3674,Z7672,Z3674,Z3674⟩⟩,⟨⟨(R Z783 u32 32),(R Z4805 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5439 u32 32) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2684,Z6522,Z2684,Z2684⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3983 u22 22) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z4833 u32 32) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1996 7),(R Z5506 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,(R Z6674 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R Z4958 u14 14),Z1109,Z1109⟩,⟨Z2224,(R Z5617 u32 32),Z2224,Z2224⟩,⟨(R u121 Z3058 121),(R Z6982 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4416 u29 29) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z5099 u84 84),Z1355,Z1355⟩,⟨(R Z2422 u63 63),(R Z5814 u124 124),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3475,Z7281,Z3475,Z3475⟩⟩,⟨⟨Z635,Z4683,Z635,Z635⟩,⟨Z1765,(R (R Z5239 u22 22) u32 32),Z1765,Z1765⟩,⟨(R Z2610 u98 98),Z6218,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3733,(R Z7752 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4026 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z4869 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2083,(R Z5537 u29 29),Z2083,Z2083⟩,⟨Z2878,Z6795,Z2878,Z2878⟩⟩,⟨⟨Z296,(R Z4226 u22 22),Z296,Z296⟩,⟨(R u7 Z1145 7),(R (R (R Z4977 u14 14) u29 29) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,(R (R Z5636 u32 32) u124 124),Z2246,Z2246⟩,⟨Z3317,Z7051,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z454 26),(R Z4460 u32 32),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5119 u32 32) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2441 127),Z5962,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3546,Z7490,Z3546,Z3546⟩⟩,⟨⟨Z696,(R (R Z4748 u14 14) u76 76),Z696,Z696⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u104 104),(R (R Z5283 u22 22) u124 124),(R (R u100 (R Z1865 u98 98) 100) u104 104),(R (R u100 (R Z1865 u98 98) 100) u104 104)⟩,⟨Z2645,Z6358,Z2645,Z2645⟩,⟨Z3776,(R Z7815 u98 98),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4070 u14 14) u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R (R Z4892 u76 76) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2140,(R (R Z5555 u29 29) u117 117),Z2140,Z2140⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z6847 u28 28),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4334,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u22 22),(R Z5014 u14 14),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2306,Z5740,Z2306,Z2306⟩,⟨Z3359,(R Z7130 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z514,Z4566,Z514,Z514⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5158 u84 84),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2493,Z6042,Z2493,Z2493⟩,⟨Z3641,Z7586,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1902,(R Z5425 u29 29),Z1902,Z1902⟩,⟨Z2664,Z6434,Z2664,Z2664⟩,Z3823⟩⟩,⟨⟨⟨Z153,(R Z4112 u14 14),Z153,Z153⟩,⟨(R Z996 u28 28),(R (R Z4922 u14 14) u22 22),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2194,(R (R Z5577 u29 29) u117 117),Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4388 u29 29),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1234 u84 84),(R (R Z5045 u14 14) u124 124),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2347 u125 125),Z5774,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,(R Z7205 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z551,Z4627,Z551,Z551⟩,⟨(R u1 Z1663 1),(R (R Z5218 u22 22) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6126,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,Z7676,Z3690,Z3690⟩⟩,⟨⟨Z798,(R Z4810 u76 76),Z798,Z798⟩,⟨Z1960,(R Z5462 u124 124),Z1960,Z1960⟩,⟨(R u100 Z2698 100),(R Z6542 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3996 u29 29) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z4850 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),(R (R Z5513 u29 29) u32 32),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2837,Z6694,Z2837,Z2837⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4176 u84 84) u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1118,(R Z4963 u14 14),Z1118,Z1118⟩,⟨Z2232,(R (R Z5621 u32 32) u117 117),Z2232,Z2232⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6994 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4442 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1368 95),(R (R Z5105 u29 29) u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2427 u63 63),(R Z5841 u124 124),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3498,(R Z7359 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z646,(R Z4723 u124 124),Z646,Z646⟩,⟨(R Z1790 u36 36),(R (R (R Z5243 u22 22) u32 32) u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2619,Z6246,Z2619,Z2619⟩,⟨Z3739,(R Z7756 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4038 u76 76),Z35,Z35⟩,⟨Z917,(R Z4873 u76 76),Z917,Z917⟩,⟨(R u57 Z2095 57),(R Z5542 u29 29),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,(R Z6808 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4239 u22 22) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z4983 u14 14) u32 32),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2254,(R (R Z5641 u32 32) u124 124),Z2254,Z2254⟩,⟨Z3322,Z7082,Z3322,Z3322⟩⟩,⟨⟨Z484,Z4513,Z484,Z484⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5123 u32 32) u84 84) u117 117),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2449,Z5982,Z2449,Z2449⟩,⟨Z3564,Z7506,Z3564,Z3564⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4755 u32 32) u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u104 104),(R (R Z5296 u22 22) u124 124),(R (R u100 (R Z1870 u98 98) 100) u104 104),(R (R u100 (R Z1870 u98 98) 100) u104 104)⟩,⟨Z2649,(R Z6382 u104 104),Z2649,Z2649⟩,⟨Z3784,(R Z7846 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4082 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R Z4901 u76 76) u124 124),Z969,Z969⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5560 u29 29),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4346,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5018 u14 14),Z1210,Z1210⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5748 u117 117) u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3376,(R Z7134 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z519,Z4578,Z519,Z519⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5172 u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6062 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3647,(R (R Z7592 u28 28) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4777 u22 22) u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1922 u117 117),(R (R Z5429 u29 29) u124 124),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2668,Z6450,Z2668,Z2668⟩,Z3828⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4124 u22 22) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1051,(R (R Z4927 u14 14) u22 22),Z1051,Z1051⟩,⟨Z2204,(R Z5598 u32 32),Z2204,Z2204⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6910,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4394 u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R (R Z5054 u14 14) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2384 126),(R Z5781 u124 124),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,(R Z7238 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z559,Z4650,Z559,Z559⟩,⟨(R u1 Z1675 1),(R (R Z5225 u22 22) u29 29),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2560,Z6154,Z2560,Z2560⟩,⟨Z3696,(R Z7693 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4816 u29 29) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1974 u104 104),Z5476,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6558 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4006 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z4855 u76 76) u117 117),Z864,Z864⟩,⟨(R Z2024 u104 104),(R (R (R Z5517 u29 29) u32 32) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2856 127),Z6713,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z288,(R (R Z4200 u22 22) u29 29),Z288,Z288⟩,⟨(R Z1126 u94 94),(R (R Z4969 u14 14) u29 29),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2237,(R Z5627 u32 32),Z2237,Z2237⟩,⟨(R u126 Z3205 126),(R Z6999 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4448 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1377,(R (R Z5109 u29 29) u84 84),Z1377,Z1377⟩,⟨Z2431,Z5854,Z2431,Z2431⟩,⟨Z3506,(R Z7418 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z651,(R (R (R Z4738 u14 14) u32 32) u76 76),Z651,Z651⟩,⟨(R u100 Z1796 100),(R (R Z5266 u22 22) u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2630,Z6298,Z2630,Z2630⟩,⟨Z3756,(R Z7763 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4044 u76 76) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R (R Z4881 u76 76) u124 124),Z935,Z935⟩,⟨(R u121 Z2119 121),(R Z5546 u29 29),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6837,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4248 u22 22) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2264 u36 36),(R (R Z5647 u32 32) u117 117),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3335,Z7089,Z3335,Z3335⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4531,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1487 95),(R Z5143 u84 84),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2463,Z6002,Z2463,Z2463⟩,⟨Z3574,(R Z7525 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4760 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1876,(R Z5304 u22 22),Z1876,Z1876⟩,⟨Z2656,Z6398,Z2656,Z2656⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4092 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R (R (R Z4908 u14 14) u32 32) u84 84),Z976,Z976⟩,⟨Z2166,(R Z5566 u29 29),Z2166,Z2166⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6889,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4362 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,(R (R Z5027 u14 14) u124 124),Z1223,Z1223⟩,⟨Z2325,Z5758,Z2325,Z2325⟩,⟨Z3385,(R (R Z7147 u98 98) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z540 u76 76),Z4593,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5180 u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u57 Z2512 57),(R Z6082 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,(R Z7596 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z765,(R (R (R Z4782 u22 22) u76 76) u124 124),Z765,Z765⟩,⟨Z1928,(R Z5435 u32 32),Z1928,Z1928⟩,⟨Z2675,(R Z6502 u98 98),Z2675,Z2675⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4147 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R (R Z4932 u14 14) u22 22),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2213,(R Z5608 u32 32),Z2213,Z2213⟩,⟨(R u57 Z3021 57),Z6925,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4402 u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R (R Z5068 u22 22) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2391 126),Z5796,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R (R Z7252 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z572 u28 28),(R Z4658 u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1703 65),(R (R Z5229 u22 22) u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),Z6174,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3712,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3712,Z3712⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4822 u29 29) u76 76) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1981 7),Z5483,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),(R Z6622 u98 98),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34908 ok34908)
