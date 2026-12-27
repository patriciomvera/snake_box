import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s28689 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 14631141466) (lf 12013838499) (lf 12013838499)) (node (lf 11953868501719538221060) (lf 828753600028393480) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 66527500755017)) (node (node (lf 9740205143287027277830) (lf 1035926879402246196) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1044931881714614408) (lf 1026943872557383734) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6376005711) (lf 936849886958714892) (lf 6376005711) (lf 6376005711)) (lf 17114783959)) (node (node (lf 1712273) (lf 125354794778648) (lf 1712273) (lf 1712273)) (node (lf 1466531) (lf 15436709990) (lf 1466531) (lf 1466531)) (node (lf 14967038103) (lf 8560172038198548529174) (lf 14967038103) (lf 14967038103)) (lf 3227913)) (node (node (lf 10671595675) (lf 112161730035740) (lf 10671595675) (lf 10671595675)) (node (lf 12953559221) (lf 134700107087892) (lf 12953559221) (lf 12953559221)) (node (lf 8265145767599913156766) (lf 936853188446388286) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162431))) (node (node (node (lf 1597573) (lf 85770966892568) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 954862082686779444) (lf 125906229436579) (lf 125906229436579)) (node (lf 47833655337027) (lf 1044936277747367944) (lf 47833655337027) (lf 47833655337027)) (lf 1144045712428351662)) (node (node (lf 95117487743109) (lf 105562176553024) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 119859653066816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465225) (lf 828753600833699860) (lf 5436465225) (lf 5436465225)) (lf 16712016057)) (node (node (lf 14161240211) (lf 125356405587992) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 9371954913417183887446) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558295504352788506) (lf 8781442902787499622436) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178773)) (node (node (lf 10537361557) (lf 7822284264148849655836) (lf 10537361557) (lf 10537361557)) (node (lf 17114341567) (lf 1103509463866605616) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 1071971072872398928) (lf 17248821471) (lf 17248821471)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 123154362794008) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 119858847760436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 5534689831825006821388) (lf 57729796874309) (lf 57729796874309)) (lf 679987)) (node (node (lf 647215) (lf 1144030862645379156) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 14362001480) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 8560145015501272629268) (lf 6107619411) (lf 6107619411)) (lf 141304358887647)) (node (node (lf 117110136283269) (lf 119860458373144) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 126458870415456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 909828290939273254) (lf 14832804045) (lf 14832804045)) (lf 3244315)) (node (node (lf 4228112407) (lf 1026940572277620764) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421881) (lf 1103512766159634536) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474425509) (lf 1044949469739221062) (lf 128108474425509) (lf 128108474425509)) (lf 3408215))) (node (node (node (lf 13221798021) (lf 10469212171) (lf 13221798021) (lf 13221798021)) (node (lf 15637815463) (lf 981896881167351862) (lf 15637815463) (lf 15637815463)) (node (lf 981896882577490058) (lf 675616914617319436) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007221)) (node (node (lf 7600842271574581133446) (lf 1144037459110920203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 1144030867275890772) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 738672806958759958) (lf 186922681532436) (lf 186922681532436)) (lf 17248821441)) (node (node (lf 118209782145171) (lf 125358687567896) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819341483) (lf 1103473177297993736) (lf 12819341483) (lf 12819341483)) (node (lf 105785658223678075989245982) (lf 936849888971980842) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309863)) (node (node (lf 12953297041) (lf 125356540788790) (lf 12953297041) (lf 12953297041)) (node (lf 9445602264933595545776) (lf 7674512142180183867400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 108203214782563847118798886) (lf 3424615)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 136354744074360) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 8781397851398063046664) (lf 125907840311491) (lf 125907840311491)) (lf 16712016103)) (node (node (lf 106507) (lf 1144013270459334708) (lf 106507) (lf 106507)) (node (lf 1342097980609806346) (lf 1144039661892517942) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449731147) (lf 7674728317161321299980) (lf 7449731147) (lf 7449731147)) (lf 16577650871)) (node (node (lf 1812111379) (lf 1144000075715018776) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856932) (lf 1026938377012428884) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950551) (lf 8560226081394077073430) (lf 16711950551) (lf 16711950551)) (lf 3178765)) (node (node (lf 14698127515) (lf 11544002588) (lf 14698127515) (lf 14698127515)) (node (lf 12685058205) (lf 1103509462121775126) (lf 12685058205) (lf 12685058205)) (node (lf 9371950412022486253726) (lf 936856486981271620) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408193))) (node (node (node (lf 1597575) (lf 98965106622488) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 125358017249332) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 7674728314962298044424) (lf 56630687948871) (lf 56630687948871)) (lf 909361)) (node (node (lf 95118293049477) (lf 126452897726536) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 1117018064799334464) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 828759098391920660) (lf 123709085573325) (lf 123709085573325)) (lf 2105533)) (node (node (lf 29139004497941) (lf 1144013269854748696) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091751) (lf 136353804124246) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867210) (lf 1071957877390688292) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162391)) (node (node (lf 121506572230797) (lf 1116978477548503068) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292335) (lf 134704134553680) (lf 12819292335) (lf 12819292335)) (node (lf 17248821457) (lf 936853181466984510) (lf 17248821457) (lf 17248821457)) (lf 3195211))) (node (node (node (lf 2483200005) (lf 1105944) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 1035953270701211700) (lf 15503515811) (lf 15503515811)) (node (lf 12101532530700077023300) (lf 6272559594774731063308) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 2007251)) (node (node (lf 1302673) (lf 1035945571099918422) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1144037459110920264) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 8560172037099036901396) (lf 14295916691) (lf 14295916691)) (lf 140204310257855)) (node (node (lf 954862087049461892) (lf 1671192) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 1117019166726881382) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034775) (lf 1071957877524906022) (lf 53332690034775) (lf 53332690034775)) (lf 3375389)) (node (node (lf 1302679) (lf 1035953269090598940) (lf 1302679) (lf 1302679)) (node (lf 12953575609) (lf 7231754255613330292744) (lf 12953575609) (lf 12953575609)) (node (lf 1099005867797004452) (lf 8191291228506517274698) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391835))) (node (node (node (lf 319495) (lf 123156846174304) (lf 319495) (lf 319495)) (node (lf 12416589989) (lf 8043735279319965663286) (lf 12416589989) (lf 12416589989)) (node (lf 121509793849541) (lf 693631313126834188) (lf 121509793849541) (lf 121509793849541)) (lf 8121147479)) (node (node (lf 5435957261) (lf 1117019160485757030) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 14362968150) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803989) (lf 7674593214670058078230) (lf 14832803989) (lf 14832803989)) (lf 3195139)) (node (node (lf 963870385950048390) (lf 1035947767908483096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819259547) (lf 134699301781512) (lf 12819259547) (lf 12819259547)) (node (lf 123710025162959) (lf 936849889374634032) (lf 123710025162959) (lf 123710025162959)) (lf 3244331)) (node (node (lf 105563720745104) (lf 12886310976) (lf 105563720745104) (lf 105563720745104)) (node (lf 5033746499) (lf 6051207670890045292552) (lf 5033746499) (lf 5033746499)) (lf 131407277777063) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 17047060606) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 7674638242969750470664) (lf 125907840311429) (lf 125907840311429)) (lf 8523735143)) (node (node (lf 1155211) (lf 954863182198259723) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 139650191573046) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 828744804740546580) (lf 14027448523) (lf 14027448523)) (lf 25233924214)) (node (node (lf 10134659219) (lf 15302230040) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 15302557780) (lf 99517816152213) (lf 99517816152213)) (node (lf 16644751572) (lf 101165405093914) (lf 16644751572) (lf 16644751572)) (lf 3293453)) (node (node (lf 1286173) (lf 1026919681556381724) (lf 1286173) (lf 1286173)) (node (lf 69823350956079) (lf 1103509463061299236) (lf 69823350956079) (lf 69823350956079)) (node (lf 193520556818512) (lf 111063023042630) (lf 193520556818512) (lf 193520556818512)) (lf 3547567))) (node (node (node (lf 1335443) (lf 13691314200) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1026937275353301044) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 936823494653034504) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 860241)) (node (node (lf 6346382602072256233604) (lf 117661435486294) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 139650862661696) (lf 7449485359) (lf 7449485359)) (node (lf 114912791199888) (lf 882806691967041556) (lf 114912791199888) (lf 114912791199888)) (lf 140753864720572)) (node (node (lf 46732801122309) (lf 954868679756480536) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 15302606938) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 936838887815823396) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293463)) (node (node (lf 12684861581) (lf 1026937273742688284) (lf 12684861581) (lf 12684861581)) (node (lf 17114325151) (lf 1103496271069052996) (lf 17114325151) (lf 17114325151)) (node (lf 1859683) (lf 999906875724578884) (lf 1859683) (lf 1859683)) (lf 3244369))) (node (node (node (lf 10000343173) (lf 810733698323546123) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 126455917625396) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 7231790286609372577804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023603)) (node (node (lf 1433739) (lf 1117012563415990362) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 15435874376) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1044916484390305812) (lf 14698569923) (lf 14698569923)) (lf 1153061708849987774)) (node (node (lf 30238247673875) (lf 981901273039798296) (lf 30238247673875) (lf 30238247673875)) (node (lf 136902151184567) (lf 1144050660095803512) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701855) (lf 8781532975879558823974) (lf 69825498701855) (lf 69825498701855)) (lf 3522845)) (node (node (lf 12819095707) (lf 139648446742556) (lf 12819095707) (lf 12819095707)) (node (lf 17248559295) (lf 6051198663690790535176) (lf 17248559295) (lf 17248559295)) (lf 1892455) (lf 3277151))) (node (node (node (lf 1368199) (lf 98965106786356) (lf 1368199) (lf 1368199)) (node (lf 15637880997) (lf 9371900852629469298742) (lf 15637880997) (lf 15637880997)) (node (lf 121509793800333) (lf 828753600296828940) (lf 121509793800333) (lf 121509793800333)) (lf 8523800631)) (node (node (lf 9731940489) (lf 16644137080) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 14631403610) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 882806692101259286) (lf 52232641372183) (lf 52232641372183)) (lf 3285391)) (node (node (lf 153933305790484) (lf 1035951066443415576) (lf 153933305790484) (lf 153933305790484)) (node (lf 104466222563482) (lf 1103509461182251016) (lf 104466222563482) (lf 104466222563482)) (node (lf 122610245099727) (lf 936845484885590064) (lf 122610245099727) (lf 122610245099727)) (lf 3244337)) (node (node (lf 123158188507280) (lf 1671340) (lf 123158188507280) (lf 123158188507280)) (node (lf 13624713411) (lf 7231799291609604079624) (lf 13624713411) (lf 13624713411)) (lf 9076870068535266394278) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 13691314187) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 8486322028001467220020) (lf 11611185315) (lf 11611185315)) (node (lf 1026932878448541828) (lf 101164197134344) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 139654017630414)) (node (node (lf 1155085) (lf 1008906378532012043) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 13691781184) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 693635711173345300) (lf 16040714443) (lf 16040714443)) (lf 16712130793)) (node (node (lf 10403111059) (lf 819754091852234776) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 139652204838996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 936833390257684506) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 156132597514260) (lf 9371756723147742019612) (lf 156132597514260) (lf 156132597514260)) (node (lf 11732696719070564040734) (lf 1103509463195516966) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321425) (lf 130854232637510) (lf 15101321425) (lf 15101321425)) (lf 3162439))) (node (node (node (lf 1089541) (lf 117656804573208) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 9371900851529957670964) (lf 56628540137507) (lf 56628540137507)) (node (lf 40136939708425) (lf 8191291192222633558024) (lf 40136939708425) (lf 40136939708425)) (lf 974931)) (node (node (lf 647185) (lf 963886877818667092) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 136353133035592) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1044936278552674324) (lf 1728595) (lf 1728595)) (lf 1720444884563640382)) (node (node (lf 117110136283283) (lf 116553870278680) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 139652607492186) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853149) (lf 8781442903887011250214) (lf 14832853149) (lf 14832853149)) (lf 3490073)) (node (node (lf 1302559) (lf 9371900838335818137628) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 134705073340486) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 8781695121958818873412) (lf 15504007363) (lf 15504007363)) (lf 3424597))) (node (node (node (lf 11074117765) (lf 954848888546885643) (lf 11074117765) (lf 11074117765)) (node (lf 11208532105) (lf 105565330604086) (lf 11208532105) (lf 11208532105)) (node (lf 120410416439491) (lf 8191020978444014092300) (lf 120410416439491) (lf 120410416439491)) (lf 1108019663920054450)) (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (node (lf 4362477585) (lf 1144050653250650184) (lf 4362477585) (lf 4362477585)) (node (lf 186922681647172) (lf 8560226080294565445652) (lf 186922681647172) (lf 186922681647172)) (lf 17249067233)) (node (node (lf 47832447000599) (lf 1117009263874179096) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 1103458883646619656) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 1044926379994955814) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162407)) (node (node (lf 14966841503) (lf 12081004596) (lf 14966841503) (lf 14966841503)) (node (lf 12953526449) (lf 7010429355525432049672) (lf 12953526449) (lf 12953526449)) (lf 56631493189671) (lf 3408225))) (node (node (node (lf 9739988966106397196292) (lf 954862082686615563) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815433) (lf 9371909859828724056118) (lf 15637815433) (lf 15637815433)) (node (lf 990906280989720716) (lf 828759097855049740) (lf 990906280989720716) (lf 990906280989720716)) (lf 16712130791)) (node (node (lf 1187977) (lf 819740897712504856) (lf 1187977) (lf 1187977)) (node (lf 12148170899) (lf 1117015866581385312) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 1044936278686892054) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3482023)) (node (node (lf 10404098780955983101962) (lf 139653278580760) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1581245) (lf 1103496267310956556) (lf 1581245) (lf 1581245)) (node (lf 140202699612319) (lf 8560226095687728234544) (lf 140202699612319) (lf 140202699612319)) (lf 3506485)) (node (node (lf 2886000675) (lf 14228488276) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 828747002958528520) (lf 15235375299) (lf 15235375299)) (lf 1108016365720846502) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1117012565899018330) (lf 15235063971) (lf 15235063971)) (node (lf 1459205866317692932) (lf 7231871349203642138632) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 8121032777)) (node (node (lf 9731907717) (lf 12080021511) (lf 9731907717) (lf 9731907717)) (node (lf 1044936279761125512) (lf 123157516910646) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449747535) (lf 1044936278015803404) (lf 7449747535) (lf 7449747535)) (lf 17114783927)) (node (node (lf 14027202705) (lf 1035913683047514136) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 16644669560) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 936831191234428950) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260681)) (node (node (lf 120407194837147) (lf 954857689472204828) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559213) (lf 1103509461987557396) (lf 12953559213) (lf 12953559213)) (node (lf 9371954918371161194654) (lf 1044939579503476798) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244351))) (node (node (node (lf 1138823) (lf 85763786211339) (lf 1138823) (lf 1138823)) (node (lf 12148121765) (lf 12080185396) (lf 12148121765) (lf 12148121765)) (node (lf 56629748359235) (lf 1071957875511640072) (lf 56629748359235) (lf 56629748359235)) (lf 1144045712428351662)) (node (node (lf 95118293082253) (lf 13691314248) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580123788) (lf 1026943873228472384) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6510223433) (lf 747678906701889556) (lf 6510223433) (lf 6510223433)) (lf 9445854497302812360888)) (node (node (lf 7748434236364146507923) (lf 1035926877187244056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 15302574166) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 882806693040783396) (lf 122610245066907) (lf 122610245066907)) (lf 3195157)) (node (node (lf 10537361549) (lf 105563585773596) (lf 10537361549) (lf 10537361549)) (node (lf 140200686117047) (lf 134702926594110) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305041) (lf 1071978769453793374) (lf 15101305041) (lf 15101305041)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 123151744958475) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 9150566944242804670516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 5682263784414951669772) (lf 44535120437257) (lf 44535120437257)) (lf 1666396739890462770)) (node (node (lf 81605370723245044590002182) (lf 1144030862041055243) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1144031961552699464) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 8781505944386189901844) (lf 14430150867) (lf 14430150867)) (lf 141304358887615)) (node (node (lf 810733704834072708) (lf 123158993305624) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076626847213796245654) (lf 136354475212896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 936849888703545382) (lf 14832803997) (lf 14832803997)) (lf 3277083)) (node (node (lf 6375596055) (lf 8486484144393913319452) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 5460866824533992112136) (lf 106115691421873) (lf 106115691421873)) (node (lf 125909316706469) (lf 1044957166320730182) (lf 125909316706469) (lf 125909316706469)) (lf 3424599))) (node (node (node (lf 1105927) (lf 98967589650443) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 125358017265718) (lf 12416508041) (lf 12416508041)) (node (lf 981897982089117834) (lf 7674521151578461880332) (lf 981897982089117834) (lf 981897982089117834)) (lf 2023543)) (node (node (lf 1187857) (lf 1867787) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 981902380201885782) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 7674584207470803320854) (lf 14295916741) (lf 14295916741)) (lf 1157564758855778496)) (node (node (lf 118209782210711) (lf 1144031961552699416) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819341467) (lf 1103478674856214536) (lf 12819341467) (lf 12819341467)) (node (lf 123710025195735) (lf 8781587021274110623786) (lf 123710025195735) (lf 123710025195735)) (lf 3326247)) (node (node (lf 15100780689) (lf 1035927981396901942) (lf 15100780689) (lf 15100780689)) (node (lf 1597507) (lf 8191020976244990836744) (lf 1597507) (lf 1597507)) (lf 131407277777123) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 15436447846) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 828759097586614280) (lf 125908377182403) (lf 125908377182403)) (lf 16712016101)) (node (node (lf 221195) (lf 100064618414134) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 126456051843126) (lf 11745468587) (lf 11745468587)) (node (lf 6375989319) (lf 936825693676290060) (lf 6375989319) (lf 6375989319)) (lf 2039929)) (node (node (lf 1812127763) (lf 98967589650456) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 9371909876321398472788) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711950549) (lf 8781695096670051434518) (lf 16711950549) (lf 16711950549)) (lf 3195149)) (node (node (lf 14698143899) (lf 6715425576528734748700) (lf 14698143899) (lf 14698143899)) (node (lf 12684992669) (lf 134702523777060) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 999906881764573252) (lf 1843297) (lf 1843297)) (lf 3440961))) (node (node (node (lf 1204363) (lf 100064618266648) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 13691682868) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 8191237149027105013768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449944145)) (node (node (lf 112710479093893) (lf 1105992) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 1144039662563606592) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 792714902975676436) (lf 123709085556881) (lf 123709085556881)) (lf 2007261)) (node (node (lf 46731190542357) (lf 954863182198259736) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091735) (lf 1026943874973302874) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867162) (lf 855774093852000292) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211543)) (node (node (lf 10537312397) (lf 125358017052700) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 134705745166440) (lf 12819292319) (lf 12819292319)) (node (lf 1843409) (lf 1044939574134489150) (lf 1843409) (lf 1843409)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 136348502523928) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 15302295604) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 6493920523659648335884) (lf 1663051) (lf 1663051)) (lf 2007219)) (node (node (lf 1433745) (lf 1144031961552699403) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 126459138850888) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 909808493555925012) (lf 14698602707) (lf 14698602707)) (lf 140203773386943)) (node (node (lf 7822230220957683957892) (lf 136353133035544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 1144040764491153510) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 855775193363628070) (lf 69825498701915) (lf 69825498701915)) (lf 3391773)) (node (node (lf 1564831) (lf 15302098972) (lf 1564831) (lf 1564831)) (node (lf 141300197744825) (lf 630578719320277000) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003056068993060733092) (lf 8560226109981379395658) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440987))) (node (node (node (lf 581639) (lf 1409035) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 1026937275487518774) (lf 11879620745) (lf 11879620745)) (node (lf 112713566560397) (lf 7453178237092054122508) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447)) (node (node (lf 3288473609) (lf 16643981319) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1144031966787518550) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 792716002487304214) (lf 14295802005) (lf 14295802005)) (lf 3219847)) (node (node (lf 963870386419851398) (lf 14630469656) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819194011) (lf 1103492968507588616) (lf 12819194011) (lf 12819194011)) (node (lf 140202833862871) (lf 1071957878195994672) (lf 140202833862871) (lf 140202833862871)) (lf 3309867)) (node (node (lf 123155906789520) (lf 15302230088) (lf 123155906789520) (lf 123155906789520)) (node (lf 5570617411) (lf 6124994647185017716744) (lf 5570617411) (lf 5570617411)) (lf 131407143526567) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 1315079680977813508) (lf 1144050656337707128) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 125908377182341) (lf 8781442887394336833544) (lf 125908377182341) (lf 125908377182341)) (lf 7449927727)) (node (node (lf 1269899) (lf 963870381587218443) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 12885491776) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 7231799298206673846292) (lf 14966989007) (lf 14966989007)) (lf 25233924200)) (node (node (lf 10403094675) (lf 1409048) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 1144039663905783892) (lf 103916265447573) (lf 103916265447573)) (node (lf 16644833494) (lf 936849887898239002) (lf 16644833494) (lf 16644833494)) (lf 3326221)) (node (node (lf 15944730714125) (lf 8486313007608072929308) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 134702523793446) (lf 69823350956063) (lf 69823350956063)) (node (lf 23623114832) (lf 114361557975110) (lf 23623114832) (lf 23623114832)) (lf 3359043))) (node (node (node (lf 1597587) (lf 13690404875) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 8486457135990288580660) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 999873890375745544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 663601)) (node (node (lf 7526974222789667537028) (lf 119860458373131) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 116561923440712) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 101165002440724) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2089087)) (node (node (lf 83418980732527781374738436) (lf 1035933474257109016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669463) (lf 1117018066544164954) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 828755801064947750) (lf 15101305051) (lf 15101305051)) (lf 3326231)) (node (node (lf 14832345229) (lf 8486457122796149047324) (lf 14832345229) (lf 14832345229)) (node (lf 140200551833775) (lf 1103509465208782916) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023779) (lf 1044942872669372484) (lf 15504023779) (lf 15504023779)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 819740897712504843) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 136351522422836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 666609715362562060) (lf 113813212455107) (lf 113813212455107)) (lf 1859795)) (node (node (lf 1695883) (lf 125359359058016) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 1144040757645852744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 7674755343157132083220) (lf 14698569875) (lf 14698569875)) (lf 1153061708313116862)) (node (node (lf 47830433718291) (lf 125358553333784) (lf 47830433718291) (lf 47830433718291)) (node (lf 16711622839) (lf 136354877866086) (lf 16711622839) (lf 16711622839)) (node (lf 52232909938767) (lf 909818389160575014) (lf 52232909938767) (lf 52232909938767)) (lf 3195173)) (node (node (lf 14966579355) (lf 954862088592457780) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 6124985639985762959368) (lf 106115557171377) (lf 106115557171377)) (lf 61029942616135) (lf 3318163))) (node (node (node (lf 1122313) (lf 98960878764043) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 8043744286519220420662) (lf 15637717129) (lf 15637717129)) (node (lf 990906280989769924) (lf 747674508655378444) (lf 990906280989769924) (lf 990906280989769924)) (lf 7986798679)) (node (node (lf 1187981) (lf 17046683659) (lf 1187981) (lf 1187981)) (node (lf 12282405043) (lf 1117012568046501978) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672326) (lf 101165136658454) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293443)) (node (node (lf 153933305790472) (lf 1144037459110920216) (lf 153933305790472) (lf 153933305790472)) (node (lf 104466222497946) (lf 1103463281961631756) (lf 104466222497946) (lf 104466222497946)) (node (lf 140202699612375) (lf 999895880608301104) (lf 140202699612375) (lf 140202699612375)) (lf 3375413)) (node (node (lf 123158188490896) (lf 963886880033259604) (lf 123158188490896) (lf 123158188490896)) (node (lf 14161584323) (lf 675614715594063880) (lf 14161584323) (lf 14161584323)) (lf 1071984270166999206) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 117656804573195) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 100067638165556) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276495052932) (lf 909828288926007304) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139654017630382)) (node (node (lf 9887580933094851559428) (lf 1035927978913873974) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511117) (lf 116561118134336) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 828752501322055700) (lf 16040845519) (lf 16040845519)) (lf 17249018089)) (node (node (lf 12013723795) (lf 98960878764056) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 8265123247394833252438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275530) (lf 828753601907441700) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260687)) (node (node (lf 156132597514252) (lf 7822239228152575868956) (lf 156132597514252) (lf 156132597514252)) (node (lf 12953575607) (lf 134702523875376) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 936859785516154954) (lf 17248821471) (lf 17248821471)) (lf 3211591))) (node (node (node (lf 872488965) (lf 117653515730955) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 8043744285419708792884) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874311) (lf 8560226073697495678984) (lf 57729796874311) (lf 57729796874311)) (lf 974899)) (node (node (lf 385035) (lf 981901276059746388) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 14227767368) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1071957876316946452) (lf 5839167571) (lf 5839167571)) (lf 1720444884563509310)) (node (node (lf 99516339626117) (lf 589848) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 1035953273654001760) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 855785095410728998) (lf 15101305045) (lf 15101305045)) (lf 3522841)) (node (node (lf 2080595991) (lf 8043744272225569259548) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 134705744511046) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 936859778536783942) (lf 15504007331) (lf 15504007331)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 963856087935844363) (lf 13221601413) (lf 13221601413)) (node (lf 15637733541) (lf 12214403126) (lf 15637733541) (lf 15637733541)) (node (lf 8043708269824413548682) (lf 8559955859918876213260) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2040053)) (node (node (lf 1433759) (lf 1117015861950873696) (lf 1433759) (lf 1433759)) (node (lf 1369129474381430800) (lf 963886882180743252) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647124) (lf 8781587009179482718228) (lf 186922681647124) (lf 186922681647124)) (lf 17249067201)) (node (node (lf 84022336846697872777953286) (lf 1144030862041055256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711688377) (lf 1103463281693196296) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186910) (lf 1071947978161831974) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3211559)) (node (node (lf 12953313437) (lf 1144013272942362676) (lf 12953313437) (lf 12953313437)) (node (lf 141300197695665) (lf 7231790284410349322248) (lf 141300197695665) (lf 141300197695665)) (lf 61029808136231) (lf 3440993))) (node (node (node (lf 79791760533807327459983364) (lf 963869282075574283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637880969) (lf 8265123229802647207990) (lf 15637880969) (lf 15637880969)) (node (lf 1695823) (lf 7674638245168773726220) (lf 1695823) (lf 1695823)) (lf 16712130775)) (node (node (lf 11879456905) (lf 864776894657298456) (lf 11879456905) (lf 11879456905)) (node (lf 1499315) (lf 1144037464345657440) (lf 1499315) (lf 1499315)) (node (lf 14967038163) (lf 855766397270605846) (lf 14967038163) (lf 14967038163)) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 16643981336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548469) (lf 1103509461450686476) (lf 1548469) (lf 1548469)) (node (lf 140202699579599) (lf 8781695110963702595632) (lf 140202699579599) (lf 140202699579599)) (lf 3522869)) (node (node (lf 3422871587) (lf 1144030865128407124) (lf 3422871587) (lf 3422871587)) (node (lf 1017928978064244931) (lf 693629114103578632) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 1908841) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 15033794656) (lf 11476983971) (lf 11476983971)) (node (lf 1459212463588810756) (lf 747672309632122888) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 136904835916005)) (node (node (lf 79174032212100) (lf 12080021515) (lf 79174032212100) (lf 79174032212100)) (node (lf 1044936280432230536) (lf 1035953270835429430) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302214727) (lf 1071957875780075532) (lf 5302214727) (lf 5302214727)) (lf 16577781975)) (node (node (lf 1204243) (lf 10469212184) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 17047322750) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 999881586957139990) (lf 15101255893) (lf 15101255893)) (lf 3293449)) (node (node (lf 10537361555) (lf 981879287236476956) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 1103489670912180246) (lf 12953559197) (lf 12953559197)) (node (lf 9371954918371161129118) (lf 107764488126532) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309887))) (node (node (node (lf 1204359) (lf 11543830552) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 1116991671688036404) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 855758700689211400) (lf 56630151028807) (lf 56630151028807)) (lf 909417)) (node (node (lf 112710479126669) (lf 117656804573256) (lf 112710479126669) (lf 112710479126669)) (node (lf 846771849111306380) (lf 1035953271506518080) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436416017) (lf 7674593213570546450452) (lf 5436416017) (lf 5436416017)) (lf 2105589)) (node (node (lf 1220629) (lf 12080021528) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 1144039664040001622) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 101166076182564) (lf 122610245001371) (lf 122610245001371)) (lf 3277077)) (node (node (lf 12684861595) (lf 954848888547246108) (lf 12684861595) (lf 12684861595)) (node (lf 140200686117039) (lf 134703329247300) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843421) (lf 1071984267011932264) (lf 1843421) (lf 1843421)) (lf 3457353))) (node (node (node (lf 2483134469) (lf 15301926936) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1026943872423166004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 6051198665889813790732) (lf 57729259970569) (lf 57729259970569)) (lf 2023669)) (node (node (lf 1187979) (lf 981902372551442443) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 1008926169741606984) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 882786895523250196) (lf 14698586323) (lf 14698586323)) (lf 141304358756543)) (node (node (lf 954848892909928580) (lf 15302492184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 139653010145376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 999900283486847014) (lf 14832738461) (lf 14832738461)) (lf 3293467)) (node (node (lf 6375858207) (lf 119857237147676) (lf 6375858207) (lf 6375858207)) (node (lf 12953575613) (lf 5534653800828964536328) (lf 12953575613) (lf 12953575613)) (node (lf 128108474179749) (lf 1071978764487606342) (lf 128108474179749) (lf 128108474179749)) (lf 3490135))) (node (node (node (lf 73735) (lf 116559775957003) (lf 73735) (lf 73735)) (node (lf 15637880999) (lf 13691699254) (lf 15637880999) (lf 15637880999)) (node (lf 114912724082885) (lf 6272586616372495335436) (lf 114912724082885) (lf 114912724082885)) (lf 8523817079)) (node (node (lf 1140957193) (lf 1867915) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 1008923977966157910) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916693) (lf 828753600967917590) (lf 14295916693) (lf 14295916693)) (lf 3162371)) (node (node (lf 819742003734659206) (lf 1008926169741606936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684976283) (lf 134702523547656) (lf 12684976283) (lf 12684976283)) (node (lf 123710025195727) (lf 882806693846089776) (lf 123710025195727) (lf 123710025195727)) (lf 3162411)) (node (node (lf 15101075613) (lf 12215222326) (lf 15101075613) (lf 15101075613)) (node (lf 4765294659) (lf 8559955857719852957704) (lf 4765294659) (lf 4765294659)) (lf 128108608643239) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 3441023) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 1144040760733057126) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 7231916385199915925512) (lf 125908377247941) (lf 125908377247941)) (lf 136355080093924)) (node (node (lf 352267) (lf 100060390408203) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 9371981917422762115126) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 8191264172823892541452) (lf 7449731143) (lf 7449731143)) (lf 206716307161192)) (node (node (lf 3422740499) (lf 13691617304) (lf 3422740499) (lf 3422740499)) (node (lf 169328347742228) (lf 119860995244116) (lf 169328347742228) (lf 169328347742228)) (node (lf 136354475983060) (lf 828753601236353050) (lf 136354475983060) (lf 136354475983060)) (lf 3244301)) (node (node (lf 14698111123) (lf 810733699665920028) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 134701180829732) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 1044942878038360132) (lf 193520556818512) (lf 193520556818512)) (lf 3506497))) (node (node (node (lf 1335435) (lf 105562176487448) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 7896161325630509187124) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 8560172030501967134728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7449944113)) (node (node (lf 112711552835717) (lf 139647037456456) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 126456722931776) (lf 3288719399) (lf 3288719399)) (node (lf 123159329751244) (lf 7674638249566820237332) (lf 123159329751244) (lf 123159329751244)) (lf 2007229)) (node (node (lf 46732801155093) (lf 125356539822104) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505339063) (lf 123159932829786) (lf 135802505339063) (lf 135802505339063)) (node (lf 999920078253801626) (lf 7674728330355460833316) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227927)) (node (node (lf 12684861589) (lf 13691486236) (lf 12684861589) (lf 12684861589)) (node (lf 17114325175) (lf 134702925660222) (lf 17114325175) (lf 17114325175)) (node (lf 2105569) (lf 8781695118660283990078) (lf 2105569) (lf 2105569)) (lf 3260747))) (node (node (node (lf 4630814725) (lf 94568469200907) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 1117018063994028084) (lf 15503581351) (lf 15503581351)) (node (lf 12175256455500754599946) (lf 828743704692031500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023651)) (node (node (lf 1695889) (lf 1008926169741606923) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1867848) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 936830091722801172) (lf 14430134467) (lf 14430134467)) (lf 1153061708850118878)) (node (node (lf 954862087519248516) (lf 139651667968024) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136901614297269) (lf 16644866168) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701911) (lf 882796791127900198) (lf 69825498701911) (lf 69825498701911)) (lf 3440925)) (node (node (lf 1826975) (lf 1144039660147687452) (lf 1826975) (lf 1826975)) (node (lf 12953575601) (lf 7674476113383164837896) (lf 12953575601) (lf 12953575601)) (node (lf 1099004218327990436) (lf 8560289163674697580624) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539291))) (node (node (node (lf 1122439) (lf 1409163) (lf 1122439) (lf 1122439)) (node (lf 15637815461) (lf 8486457137089800208438) (lf 15637815461) (lf 15637815461)) (node (lf 121510062301381) (lf 8191048000041778364428) (lf 121510062301381) (lf 121510062301381)) (lf 8523800679)) (node (node (lf 5435957257) (lf 16644104312) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 1008926176989413466) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 7674638250666331865110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227907)) (node (node (lf 7896026205551422750854) (lf 1144034160575987736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12013887643) (lf 1103496267042521096) (lf 12013887643) (lf 12013887643)) (node (lf 140202833862863) (lf 855780690921766960) (lf 140202833862863) (lf 140202833862863)) (lf 3178801)) (node (node (lf 123158188507292) (lf 1409096) (lf 123158188507292) (lf 123158188507292)) (node (lf 6644359235) (lf 6493929528659879837704) (lf 6644359235) (lf 6644359235)) (lf 135805726941351) (lf 3506545)))) (node (node (node (node (lf 548899) (lf 9059893259) (lf 548899) (lf 548899)) (node (lf 160531180961796) (lf 7822239241346715402292) (lf 160531180961796) (lf 160531180961796)) (node (lf 1026937276964839618) (lf 855785093397463048) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 140203773452495)) (node (node (lf 1400971) (lf 981884780365135883) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1116998268757803072) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 675621312663830548) (lf 16040730831) (lf 16040730831)) (lf 141303956300009)) (node (node (lf 12013707411) (lf 136350985551896) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 126458065109076) (lf 101716973625493) (lf 101716973625493)) (node (lf 16644833492) (lf 882790194058133530) (lf 16644833492) (lf 16644833492)) (lf 3162383)) (node (node (lf 1279038238836817932) (lf 98966515908636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893667069982) (lf 134701315047462) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321437) (lf 122058139484230) (lf 15101321437) (lf 15101321437)) (lf 3195205))) (node (node (node (lf 1597603) (lf 116557292929048) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 116560312827956) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1044909887320539144) (lf 44535120453701) (lf 44535120453701)) (lf 7047094321)) (node (node (lf 7527046280383705464964) (lf 1671179) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 15302492232) (lf 4228243499) (lf 4228243499)) (node (lf 123159329751184) (lf 936849887495585812) (lf 123159329751184) (lf 123159329751184)) (lf 69826438225983)) (node (node (lf 99516339626131) (lf 12885426200) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841239) (lf 126458467762266) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 828759099599880230) (lf 14832853205) (lf 14832853205)) (lf 3408153)) (node (node (lf 121506572181645) (lf 116558702215196) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551833759) (lf 134703730999366) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789635) (lf 8191291225207982391364) (lf 15369789635) (lf 15369789635)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 112160655245323) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 139650057355316) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 7453151215494289850380) (lf 120410416455883) (lf 120410416455883)) (lf 1859763)) (node (node (lf 1302663) (lf 125359359090784) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 16643981384) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 8560199058696801173524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1148553160883421374)) (node (node (lf 30238650343447) (lf 1035944469373550616) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 139653412798566) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 936839987327451174) (lf 69825364451415) (lf 69825364451415)) (lf 3227941)) (node (node (lf 12819095703) (lf 981883686356729908) (lf 12819095703) (lf 12819095703)) (node (lf 12953559225) (lf 6493920521460625080328) (lf 12953559225) (lf 12953559225)) (lf 61029942616103) (lf 3342687))) (node (node (node (lf 40133852209157) (lf 112162266054667) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416589961) (lf 8486466144289054965814) (lf 12416589961) (lf 12416589961)) (node (lf 990906280989769868) (lf 828755799320117260) (lf 990906280989769868) (lf 990906280989769868)) (lf 7986667575)) (node (node (lf 11879456909) (lf 1144050653854679160) (lf 11879456909) (lf 11879456909)) (node (lf 1482931) (lf 125359359623264) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 936849887629803542) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3318163)) (node (node (lf 153933305774088) (lf 126459138850840) (lf 153933305774088) (lf 153933305774088)) (node (lf 103366039781530) (lf 134702523580428) (lf 103366039781530) (lf 103366039781530)) (node (lf 122610245099679) (lf 1044931877553094704) (lf 122610245099679) (lf 122610245099679)) (lf 3391797)) (node (node (lf 2617548835) (lf 981901278542774356) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 7674521149379438624776) (lf 15235326147) (lf 15235326147)) (lf 1108013067185963174) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 123154362793995) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 8043645206227906461748) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172895966150788) (lf 936849886690279432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407076245678)) (node (node (lf 9887580933094851559428) (lf 12214951990) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460010125) (lf 1026938375670251584) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065200842) (lf 738671707447132180) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 141303956185273)) (node (node (lf 14161207443) (lf 963869282075574296) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 119861129461846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275482) (lf 747687702794911780) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293455)) (node (node (lf 1279038238836817932) (lf 8043600157037493141532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575599) (lf 134701986136112) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 999913478834339920) (lf 1843423) (lf 1843423)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 119855827861528) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 117659824472116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 8560289124092278980616) (lf 44535120453641) (lf 44535120453641)) (lf 811091)) (node (node (lf 385031) (lf 1035944471588290644) (lf 385031) (lf 385031)) (node (lf 7449600047) (lf 981902372551442504) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 855765297758978068) (lf 6107603027) (lf 6107603027)) (lf 141304358953199)) (node (node (lf 117108525670533) (lf 136347495497752) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 15302656096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 882806693175001126) (lf 15101305037) (lf 15101305037)) (lf 3162395)) (node (node (lf 4228112411) (lf 1026938373254332444) (lf 4228112411) (lf 4228112411)) (node (lf 21475369022) (lf 1103496271471706186) (lf 21475369022) (lf 21475369022)) (node (lf 1035953273856082082) (lf 999910174259494982) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 981870486713761803) (lf 11074183301) (lf 11074183301)) (node (lf 12416589991) (lf 1116992771199664182) (lf 12416589991) (lf 12416589991)) (node (lf 927853687049044106) (lf 8781316788803793485836) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007269)) (node (node (lf 1695903) (lf 1117015860944044043) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 981901280690258004) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 8781695095570539806740) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17249018081)) (node (node (lf 84023517438318590189256710) (lf 981902372551442456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1116998273120780468) (lf 1103464381204840456) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105785658228184424664121374) (lf 8560226090190170095654) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227943)) (node (node (lf 15100797085) (lf 954863188104085558) (lf 15100797085) (lf 15100797085)) (node (lf 17248559289) (lf 666607516339306504) (lf 17248559289) (lf 17248559289)) (lf 65427854647335) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 981883683873701940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 1026940574022451254) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 882806691430170636) (lf 5436465227) (lf 5436465227)) (lf 16712130743)) (node (node (lf 14026940553) (lf 85766739034136) (lf 14026940553) (lf 14026940553)) (node (lf 12282388643) (lf 1867980) (lf 12282388643) (lf 12282388643)) (node (lf 14430134423) (lf 882787995034877974) (lf 14430134423) (lf 14430134423)) (lf 3178761)) (node (node (lf 10404368998033136959498) (lf 17046683672) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548461) (lf 134702523645972) (lf 1548461) (lf 1548461)) (node (lf 140202699579551) (lf 882809992917844030) (lf 140202699579551) (lf 140202699579551)) (lf 3359031)) (node (node (lf 11208532131) (lf 14362706006) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 828752500516749320) (lf 1613893) (lf 1613893)) (lf 8121032807) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 1867948) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 7674593206973476683784) (lf 117111747289283) (lf 117111747289283)) (lf 15638257893)) (node (node (lf 1138699) (lf 1116991672695062580) (lf 1138699) (lf 1138699)) (node (lf 1044936280432214152) (lf 15302311990) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6375989323) (lf 7453340366678639755276) (lf 6375989323) (lf 6375989323)) (lf 16577781943)) (node (node (lf 1543675923) (lf 1116978477548142616) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 8043744303011894837332) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711868629) (lf 1044917583901933590) (lf 16711868629) (lf 16711868629)) (lf 3326217)) (node (node (lf 120407060603027) (lf 125355869569052) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 134700241305622) (lf 12685058221) (lf 12685058221)) (node (lf 9371954918370892693662) (lf 909834889216999492) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3350935))) (node (node (node (lf 1335431) (lf 11542921227) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 981896881033134132) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 882780298453483528) (lf 56630687899719) (lf 56630687899719)) (lf 909393)) (node (node (lf 112711552868493) (lf 15301926984) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580074636) (lf 15302393920) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632502259728) (lf 8191102047635353419796) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2105565)) (node (node (lf 29139004465171) (lf 1116991671687872536) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 126458199326806) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 936849888569327652) (lf 120410684874907) (lf 120410684874907)) (lf 3293461)) (node (node (lf 86322065875085) (lf 10469572636) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117023) (lf 16443179078) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305041) (lf 882809985267433534) (lf 15101305041) (lf 15101305041)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 126452897726488) (lf 4630618117) (lf 4630618117)) (node (lf 12282290339) (lf 123157382692916) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874249) (lf 6124985642184786214924) (lf 57729796874249) (lf 57729796874249)) (lf 2007267)) (node (node (lf 1187975) (lf 1008923970718318603) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 1144034160575987784) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 7674728321559367811092) (lf 14295916739) (lf 14295916739)) (lf 140204310388927)) (node (node (lf 954862087519248530) (lf 126457528238104) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653868811560468630) (lf 15436906598) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1044936279760633894) (lf 1826911) (lf 1826911)) (lf 3326235)) (node (node (lf 1302683) (lf 1026943870812553244) (lf 1302683) (lf 1302683)) (node (lf 106115691389105) (lf 828739306377019400) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099005867797004484) (lf 1071984262045827142) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3359067))) (node (node (node (lf 188423) (lf 117659287601163) (lf 188423) (lf 188423)) (node (lf 15637733513) (lf 7896161326730020814902) (lf 15637733513) (lf 15637733513)) (node (lf 114912724082829) (lf 7010456379322219577356) (lf 114912724082829) (lf 114912724082829)) (lf 8121147495)) (node (node (lf 3288473613) (lf 15435874315) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 125358688534614) (lf 12953460881) (lf 12953460881)) (node (lf 14832804037) (lf 747680006213517334) (lf 14832804037) (lf 14832804037)) (lf 3187075)) (node (node (lf 963857191810515078) (lf 125358956036120) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819259563) (lf 1103489669972656136) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862875) (lf 101166881488944) (lf 140202833862875) (lf 140202833862875)) (lf 3195179)) (node (node (lf 15101075601) (lf 1144014372453990454) (lf 15101075601) (lf 15101075601)) (node (lf 5033730115) (lf 8781316786604770230280) (lf 5033730115) (lf 5033730115)) (lf 135805726957799) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 16644407416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 792708305905909768) (lf 117111747289221) (lf 117111747289221)) (lf 1957999)) (node (node (lf 614411) (lf 954863185621057590) (lf 614411) (lf 614411)) (node (lf 11745452195) (lf 136351656640566) (lf 11745452195) (lf 11745452195)) (node (lf 7449862223) (lf 8781559983183671934988) (lf 7449862223) (lf 7449862223)) (lf 206716307161192)) (node (node (lf 5570224147) (lf 116559775957016) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740181) (lf 123159530176596) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034138836) (lf 882806692369694746) (lf 15034138836) (lf 15034138836)) (lf 3260685)) (node (node (lf 8043492070650799079562) (lf 8043591149838238384156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956087) (lf 1103496268921569316) (lf 69823350956087) (lf 69823350956087)) (node (lf 23623114846) (lf 1071964475802632260) (lf 23623114846) (lf 23623114846)) (lf 3522881))) (node (node (node (lf 1597579) (lf 9060286488) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 8043735278220454035508) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 8781532959386884407304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449747505)) (node (node (lf 112711552966797) (lf 116561923440651) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 136352327729216) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 855785094202769428) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1810621)) (node (node (lf 46732801187861) (lf 12214255640) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 1035953273251348570) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 8781532974780047196196) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277079)) (node (node (lf 14832345237) (lf 8043735265026314502172) (lf 14832345237) (lf 14832345237)) (node (lf 17114325167) (lf 134703328313412) (lf 17114325167) (lf 17114325167)) (node (lf 17248821457) (lf 936856480001867844) (lf 17248821457) (lf 17248821457)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 810733703893778460) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 1144039661758300212) (lf 15503646887) (lf 15503646887)) (node (lf 1486230763019452426) (lf 7010429357724455305228) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2023635)) (node (node (lf 1302667) (lf 14630838362) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 136354743648328) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 999880487445512212) (lf 14430134419) (lf 14430134419)) (lf 1153061708850118846)) (node (node (lf 1237015) (lf 963886874261880856) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 17047519358) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701903) (lf 7674728331454972461094) (lf 69825498701903) (lf 69825498701903)) (lf 3490077)) (node (node (lf 10671579287) (lf 136349911810076) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 5534689829625983565832) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099005867796758692) (lf 8781695128555888640080) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3162463))) (node (node (node (lf 1237127) (lf 136350985674872) (lf 1237127) (lf 1237127)) (node (lf 12416491657) (lf 116560447045686) (lf 12416491657) (lf 12416491657)) (node (lf 114912724033677) (lf 8781343810401557757964) (lf 114912724033677) (lf 114912724033677)) (lf 8523800663)) (node (node (lf 5436219409) (lf 16643981323) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 125358956970074) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 855785094336987158) (lf 1761367) (lf 1761367)) (lf 3252619)) (node (node (lf 13745439023113) (lf 125359358738456) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466222563498) (lf 1103503963624030216) (lf 104466222563498) (lf 104466222563498)) (node (lf 140202833862815) (lf 7674728336952530599984) (lf 140202833862815) (lf 140202833862815)) (lf 3211569)) (node (node (lf 1008911880251736208) (lf 136350985551944) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 97322144410151951708749891) (lf 828744803935240200) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1108016365787996386) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266635) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315079680977813508) (lf 8043600170231632674868) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 954875284410613892) (lf 882806691161735176) (lf 954875284410613892) (lf 954875284410613892)) (lf 140203773452463)) (node (node (lf 1663115) (lf 1008906381149601846) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 1144019866924679232) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 7674521155976508391444) (lf 14966972619) (lf 14966972619)) (lf 141303956299961)) (node (node (lf 14161191059) (lf 139649520484376) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 136353669906516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 7674728324857902694426) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 1279038238836817932) (lf 9150395794262824747036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96114251527134608588390430) (lf 1103496269055787046) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321437) (lf 127555697705030) (lf 15101321437) (lf 15101321437)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 116553869885451) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 9150539922645040398388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1071931485487415304) (lf 57729259987013) (lf 57729259987013)) (lf 1657385142991847472)) (node (node (lf 253969) (lf 963886874261880843) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1671240) (lf 7449468971) (lf 7449468971)) (node (lf 123159329734800) (lf 999900282278887444) (lf 123159329734800) (lf 123159329734800)) (lf 1720444884563640414)) (node (node (lf 117108525670547) (lf 13690798104) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 792724798580326438) (lf 14832853197) (lf 14832853197)) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 9150539909450900865052) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9371810785588483047582) (lf 134704133701702) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789603) (lf 8560226106682844512324) (lf 15369789603) (lf 15369789603)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 954848891969896476) (lf 10000375941) (lf 10000375941)) (node (lf 12416508069) (lf 8043645207327418089526) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 7674512144379207122956) (lf 120410282221763) (lf 120410282221763)) (lf 1728691)) (node (node (lf 1433735) (lf 1035951068658057312) (lf 1433735) (lf 1433735)) (node (lf 4362477615) (lf 17046683720) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 8191291198819703324692) (lf 1744981) (lf 1744981)) (lf 17249067257)) (node (node (lf 47830836387863) (lf 14227767320) (lf 47830836387863) (lf 47830836387863)) (node (lf 136902151184565) (lf 139654620758136) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364418639) (lf 999890383050162214) (lf 69825364418639) (lf 69825364418639)) (lf 3309861)) (node (node (lf 14966579351) (lf 125356406571060) (lf 14966579351) (lf 14966579351)) (node (lf 12953559217) (lf 828743704423596040) (lf 12953559217) (lf 12953559217)) (lf 57731273252903) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 954862086109429812) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637881009) (lf 117659958689846) (lf 15637881009) (lf 15637881009)) (node (lf 990904631520952460) (lf 7453250294686092181516) (lf 990904631520952460) (lf 990904631520952460)) (lf 17114800375)) (node (node (lf 14026940557) (lf 94568469200920) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 15034056800) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 999900282413105174) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3449251)) (node (node (lf 1269787) (lf 1867800) (lf 1269787) (lf 1269787)) (node (lf 104465551409306) (lf 134699570216972) (lf 104465551409306) (lf 104465551409306)) (node (lf 140202699612367) (lf 1071953475719970864) (lf 140202699612367) (lf 140202699612367)) (lf 3424565)) (node (node (lf 2885984291) (lf 125358554054740) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8559964864919107715080) (lf 14161633475) (lf 14161633475)) (lf 1108016365787996326) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 126452897726475) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 105565196386356) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 999900281473581064) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 139654017433774)) (node (node (lf 1206973497100812292) (lf 1116992772206690358) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 846773498580123812) (lf 117660629778496) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 7674584206371291693076) (lf 1712209) (lf 1712209)) (lf 17249018041)) (node (node (lf 12013756563) (lf 981883680853491736) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1026943874704867414) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 8781397866791225835556) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326223)) (node (node (lf 156132597465100) (lf 100066027552796) (lf 156132597465100) (lf 156132597465100)) (node (lf 12953575583) (lf 1103496269726875696) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 1044949475108126800) (lf 15101321425) (lf 15101321425)) (lf 3260743))) (node (node (node (lf 2483101701) (lf 119852807421963) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1026940573888233524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 8781695088973470040072) (lf 57729259986953) (lf 57729259986953)) (lf 811059)) (node (node (lf 647199) (lf 1117009264881107028) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1008923970718318664) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 7674701299961603538964) (lf 5704933395) (lf 5704933395)) (lf 141304358953183)) (node (node (lf 117110136348821) (lf 116561923440664) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 1117018066946818144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 101166210400294) (lf 15101304989) (lf 15101304989)) (lf 3195163)) (node (node (lf 6375596059) (lf 8265123215508996046876) (lf 6375596059) (lf 6375596059)) (node (lf 21475369008) (lf 1103509466014089296) (lf 21475369008) (lf 21475369008)) (node (lf 128108474425541) (lf 999913472794427462) (lf 128108474425541) (lf 128108474425541)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 1035913685262712860) (lf 13221666949) (lf 13221666949)) (node (lf 11879637129) (lf 954875283403079734) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300426) (lf 5682272791614206427148) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007253)) (node (node (lf 1695919) (lf 1144037459715145824) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 14228750420) (lf 12953460911) (lf 12953460911)) (node (lf 1531270608053633044) (lf 693636810684973078) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17249018049)) (node (node (lf 84023517546408279781031942) (lf 1008923970718318616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819341491) (lf 1103472077786349576) (lf 12819341491) (lf 12819341491)) (node (lf 105785658228184424395685918) (lf 8781695105466144456742) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3260711)) (node (node (lf 15101075615) (lf 981884785868357686) (lf 15101075615) (lf 15101075615)) (node (lf 17248559281) (lf 7453151213295266594824) (lf 17248559281) (lf 17248559281)) (lf 108203214782563847118798918) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 981883680853491723) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432230564) (lf 119858981978166) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436465223) (lf 101164465569804) (lf 5436465223) (lf 5436465223)) (lf 17114783975)) (node (node (lf 1450129) (lf 963856087935844376) (lf 1450129) (lf 1450129)) (node (lf 12282388627) (lf 136354744336504) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 7674728322658879438870) (lf 16577716439) (lf 16577716439)) (lf 3211529)) (node (node (lf 87421711769747) (lf 810742501396086812) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548445) (lf 1103489670777962516) (lf 1548445) (lf 1548445)) (node (lf 9371954918371161194702) (lf 104465953243198) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3424567)) (node (node (lf 11476967587) (lf 1144031964640034902) (lf 11476967587) (lf 11476967587)) (node (lf 46734143692867) (lf 8781388844198808289288) (lf 46734143692867) (lf 46734143692867)) (lf 7047274569) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p28689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc0e481649e3f0e1c14f476f87ba1ac23b3c76f0ecd38062cf8e009e3b07342ce81ea9e3716ac0f64f198b3a07b23c1c72d0f053c5e2c28587099614ba3c2c7d30f091ebe35386af07c11d863c387ae8e7b200439e409b8112039c022809a8de7005c37987609e2b024c0e98f0c9e2707240704f1180aa37b2787c04f01e2021211fc069047d1c6e2d581ea81871c6c0614f0d82063c2e24980e09d073a0c04f47258fca1c92784c08d1d4d3c1e37886fc9e0b1cfc3cd4f03832207a238bc0c30f521c5a780c3e908a13a1e74380c29ceb0acc73a4e8982063a2277ec79b0f53200c3d44e89812a0afc070445f812e117a3cec0ff03d51c660618e8902b91c5606187150e3220043f886fd0f3a3bf42154463812e118a77fc0710582038277cc1bd01163be277ec00700f93bee24d82cf0c3d39fe1918e7e9df3042c77bc3231d4d3bd601d809e9de311f403283e91de13bce0328ef1887a10b273dce7b01853bbe165861e9ddb03740648ee08e3f1c7c0614eeb8d6a0e62774c0c30e2a200437e807c9dcf13ac28a4ee5887e1bbe03286ee9dc71c540614e779cee08fa770c5ab09693b7e0328ede810301940404edf807e01e276ec5d10c453a460328e709cff019474887d30ec208f400880051cfd3a4603287050e623a42743ce8704850e5e35a8396889b005c061844d0dd11dae3e9876a9db7037c25a4ed980de075c28081668f2f1fc43cb4ed783fe0a8a3d1c7870f453a0e74180c29dab1c5c06146eb81861bac0bc4ed39d960efa768cea90e193b3e26085490a390a2604682888e231dac3e987109d9b19942a582089d971fdc3c54ec99d8e249451a812b13293b1e7638129025a26d2763c957025e2412379c7d30de53b1625e8e6c8df71bec3dd44b7896e163a761c6650d1d3b0640587c9900a1f223fbc7f90fed1c7638e80c28f8b1f143ef88108f6f20143db4ebf84aa0cfa75ece6506113aee337854d0d753ae63ff8dd69d6f1dec3c887ff0d211fa607987e89d6b125430f48079012201c7334eb3892a0382758c49b0b091d6607887589d5f01bc0ea832b02c93ab61e480f903d11d9640087649d5707e42ed82448ebb1fc43ae4ea98fe21c02750c0691d413a9e03380c31d12057a752ce650d1d3a8e0288dfa9d4300f403c470b90061c2a74fc8030ecd3a1e743875c9d2f01a474b4e838e2a200438447598122013c05846f5809e01440db46e78eb21d8437386f50dfa1e847414e9d8e32030a377c0c30e2a1c6437386ef0dfa1e74741ce8300f93a6e3f8879c9d331d843e987a09d2f07e411f4e9587d213c42194e93820216ac0f84e9180f2000c0ad4e8f81360b6c385876f90061dba746c0971d1712440704e859d0a030a396c7f10e593a263968e878fe21c62742c71b1c26056a741c00708591fa604881ab0fd11ca640087289ce301e40618e710df91d0e3f287429cfb39f43ac479990021d6239fc8030e7d1bc640087988dd71cfc226c8030e2d00260bd873f0e861bac37887170f5a030c004844c9cf739ec38e4e8182220592397c72f0fca1d7a73fc15b00f21ca473ec8010df91c8e40187229c17025c7054e7b847a39e637a87609cef1d8406186f50e3939d60fc823c9ce70b6c061876d1ce3200438a47e980ae02c237cc6f90fd137766ee868c9c6308ac7104de18cca3782104c4a30c0638c2103c20704121962737c4a30b1939b626d87bb0d221bee37d87fc9cd7029423c4e698cce18043464e678cca1aea732c7f50eeb20143ba4e618cc23982731c4bb09b519ce339842709e5398617983189cbf04941854e5d8c820c2a72dc6650d21396670680369caf1ee426d478d8fba1bec3c683bc9cab19c435d477d90121df23bbc58d0f6e20143ec46f78eee0ef437b878a9ca7201c40487729ca30bb41854e4f82b20c9a726c74d0f731fe43dc4e4b8cee1b3a39cc6fb0e7139263da87c790121f1a723c6f70efe0c9a722c7b50f7f20243df4e4386e20dcc18082909c831d3471fc7f90eed38f601880330b7938ee10682cb052138e633a815909e938de1c286b085b30b641df4e35858e0a42719c541081a11ca718c68d1c5f163425bc7f70ff21f6a256c4ad019a12da2e3c65d0b8d38b636b86a29c5712ec26c4e29803a00cc20b4201840207fc1ba4e2786e20dd404a81ff05920a42712c3a106e1388e35386af0a7a07b40f581cb07c13886330835507020c5a70fc111028538761be83748f0320043c04e1b8db638661c186b09c2f033406e81ea9c2b1e7c709c7e50e5d38461bd82f5062d383e06980d9006d383610082030cb1382e24b84629c131a8428a4e0781f207240f44e0589360382701c53d08e938062498dff839a16026fec0f9039207aa6fdc0f9010b01b404247cf90021f3a6fcc111028937de29e847883e7031c06a81ee83db07cc06481ec9beb167c6f9c493096916be07f82e88b4f16bc2d386b09be3124c25a80c90b0937ae330822b0b9d165e0e681e903d61b842cb86b08b07025c1f88dea8aff160c06e857e9bdf07342cf84930b0937b603680fd010937ae232849108b537a611a8221006d379e2a2838b0d6137962a286b09bc714f43584de18d1e377e35c8ddd8fe6376e40488069bb304840c74dd78cd61a42264c4c7099200da6eac6910c760c226e9c205058e094a6e8c5490982146a57cc4a315f1) (q (ReplayFast.packedGroup 6 0x7a40f890358a7e196c36e903386fe1ac2818c10101e6315a7cac47f087a3e54218502f8a321142816c05d02911c4604e8711051140ae36e86b0a05306ec08581789d1f3a3c3865027812a0b24070471980ce1c62812c061006d408e36c86cc8ecf16e4343865885b70aac16d87670511408615581f70511407e24685d3085940760e7811902d9406e1798389063140662828416a02f38fc3c55015835e1ac2809c39b05f60dba808cddb0d6d403e2c7900d8fa22042805c223062d402636f86b0829b132c2954147829a00740a350078e961f62802c6530b8d400e16483b6a003182c2e3441f815e0a9a20ac4150042107a7ffc60b0b9d3ff607b80b49ff7016c2358ff987e2105a7fbc6550b993fd617a83749fe713142764ff184620c6a7f7c2f506353fb60c481b69fd710342764fe98d12140a7f3c68906813f962a6858e9fc70e04115831c9fc30bb41c783269fbf194c2e485c700c20fcc20b4fdd87021ac27edc40d0b993f661c683709faf14e47e94fd58fb216327e9c1890a553f462db80369f9f152c28f4fcd8116023c7d38fcb897a395c3e54fc59f8a0c2a7e4c13d09d93f1e2db85b5006d3f1631d86909f87127c2c64fc189b20ff423c849f0b253efe26285289f7b19743584fbb86fa1ac2765cecb077907760f181dd01c13ee609f831a9f6f0b4430e4fb5825e06727d9c2e107c13ec67d5874c9f5f1b241b8419b811602240cd4fad8f963eae3fb86909f53126430e4fa7897a14827d2c6810da93e8e03487a11d3639e474e800d047d3e8604880f301c13e7e02d80b29f3b117c23183f11bed3e6e385879a98f703b407280eb18f53e661f4843f1f2f10b47cacf0700f93c2e0e681011e153e4e03384f10fc238540af404f809e02ca7c8c1191e413e3e2b88f8d899614a27c5c5231bb13e2627e85289f0f0704191815a9f0b171420c4f8381d2011c04f4f45835e06b47804e7b811601a415c81bd1cf50a667bd87e90356015c14d829903da3d1432f85a69f0316947804dc9839607c26dec1b10d6136ee6de8481091636ea6decdc908fe36f27bfc5bd0cb13df633086b09ef70f5c1ec80ff0fd206ac02b829901663d142a0865f1ed13de60d981b11e013dde2a186b09eeb0b0c1744f738f4610aa375c08d056a1baa7b8c389062d3dbe29e84729edb16ac2564f6b9cee105a7b4c3df07ae1ac27b3c1f51dbe3d9673e823c9ec719343514f6185e60c5a7afc6fd09021e9a7aec06f03aa03822cfc59f03e10f4e1e986b09eb71a0436c856b0da13d66768809c9eaf0b141744f49876e0dfc7a44f5585c21d62789c06f1e253d4e06d81e89ea31b6c3674f4f8a821ac27a6c1bd02f13d2e1db8f4985f60dd21cfc39f01c13d1e16181d91e1938160ec8e048ed307dc144876904293d160a2814d022a0c5a7a1c3e508553d0673b841a9e6f126c79b433986720cd432c4e0585a2381279bc6cb1e6d3cfe18487750f120eea401c0f310050a7614e86b087970f2c3584f3d806a106279dc00708553ce6278815e9e6f0b443104f358a0205aa799c31f1d4d3cc636585889e5f383411b4f2d9d5201f2795c6610cb60d72780c5ad0d613be61f2842c9deb072c0f44ef3836202c2771c6cb05a20eda755c5c508353a5675480809d1f3aa403c4e87820207aa741c78f077939de1fa83f30cb11b0e16886c3076d16862d086b09c471b64340856b0d991da63aa87689c0f1f442c64809855a200607380451001201608084ae8edb039c156804503ea08f43ad87990e161db404e82db03220ee470348038b4e12d21a2c76f03e10cf619e86510689002604780089003022474747f981123a0a3f8c0691ced1fbe0348e868dcf01ac37347eb811e3c023f2c2b91df11f8e0358eaa8fc3121c74a47df8a8a388a3eec47f1de51f560448ef480fb019403e407980ca01e203fc06500fd01ee032807a82f3022c0bc423d80d208f204fc089013d05ee045817a82fb022c0be442f80d610ba216c06b0859113e047844e885701ac215443380d610ca218c06b086109060348240848b01a4122424380d2090a0afc06702bd0576033815c82b7019c0ad409d81120272228c08f08a11f4e3fc87e08f871fe43e1477f8ff21dfa39bc7f90e6d1d2e402874a802f1fc400b47558fe21d523d3c8011dc51b9640086e48f2320043d3478f8f221e3a3bdc7910ef51d463c887508e771e4439d47d18fbe1f723ddc7df0f751d3e3ef874e8f671fac3f147a58fd61e92321c8090c850fbe40483ee8f0f1e1c3ea47958f0e1eca3abc7d30ead1e4e3f287d08dd3200c374475390061e52376c8030ea5190e3f7864287df1e4c1f740178dda005a374c6e9002d1b9637280169e5306f415a83949ceb01a473a4ead83963ab271dc0951c7538d604a8e349c5b196c7164f27820237d222dc09708b502d604880b48b9319742e4431b8cc20c6a22ec09708b9118604b846084a701c41294291812a0a420b2c06f02c905ae037816a82db01bc0b640b3812202ca058c091016105a6037816882cf01bc0b345cf8cba173a2e5c65d0b95173632e85cc89db197c27643198cc20c6218ec66106390c5e33083168d47196c3514dd9812637620c7c093031d38463308e109e4b01546fd4dd380e2374a791c6d90d613a060e4806f1d011dc623784b08e031c043f8877105b53a860758ea09e43) (ReplayFast.packedGroup 6 0x1d6a886c2b91cfd1dbe2fb84a30ede4434222882f01b2031c77384b51b5d443606c80c7096a37023b7c4a301b2031c21c843f0ede12d46db476f8bee20bc77345f789460364063876f0bee10fc878c4b519b12dfe3ba830c8bef128c06c80c716fd17ce2fb864d0be51dbe25180d9018e1dbc5bfc4b519991dbe88584a308722dfc85a8cc721e2139c3b7486f84e2327a3b7c5fb105e439c43783830edd442613b8cac90df44244374b7f8052006432f865d08362dfa885c4a301b2031c88584b51969442e251882f0a2a13ac88251099c5e1a4a883d107088a10e46cb51079b0a10fc6c65105a16a440e6c9910188723622755c02900323aaa87fc00f086543f6747809ca1f7190431d84f29b4f20bc2894d159b4e1f9468a4feb898615047f550f98cca1ada87bc0af08f143d61e481f0a1e707d485650f1905e1452877c65f211d12de25b8692903301b4044808f10322f1c2358c1aa1db205438c50eba1b63062874c4a3112d20be41790e781aa031c0f850e580da306421d8c20a1c701b45f2843b17b93e5e00a80051f2d42de36583469c5b01bc0368bf708762fca454c6771c5920be45490b7105d43862218cfc905f435c41750df80da305a5edcbdb087a110c6624bdb80da2f7421a8bdaa1bb035406381eaa16f42dc30588d31152182c25188a682a305540a8844ca1b710f42218d84a16f42dc83cc67d06a241e285bc6df21b60d6c454806d0d4642dc6ca8c3d887a10ec61e50db9116436c037908706b642dc67b50db82b2229433d9086a1af128c420423b9dbe1bf411d87a6a17b19f41a690bc9e7f0bb479f50b781b2035433d86770b0d22a645490b721a6435a86cc025003205141c4814891030914397815e90bf2204427885ea1af036406a85850cb6031c0f881eb0dbe430286ac16f19e942de06a80c7219e42da869c0d5018e43460f8838503d5433e1ad81f0a19b307c67b816f196d404680887d6a197187c2fb4e079c0e2042864c3bb0f1e204a454c0d5018e19dc45486a1210e07c2863c7750615431671f87daa18742ec422484f87123792410c84f1041430629c86b0a1670bec1a348a99152141c33b8e2d01b20354063806f00da182425a8cf51b263074860816f196a13ac6c481f1087242cc452815911154306423882f084e20e285fc2311fef3fdc18b50bd80e201bc1798342915319dc71680290032182c20d80d9018e12d403888a91a8542ee03890b98b6617d2454c06d183a364c06c80d71b1210e430488a90bb618746d050b79b3a42d606c80c7096942ce038806f07460cf2858c12d1cc542be381879f087a10ac003807aa15b0ab43f846e78dce08fa855c6530cae083a854c291214f0bec852c37d06e1428e0fa90a1857608fa796c4a71e5a1ec284fc0dd019a07c284ec0cd01961b2c311476b88d60fc422d47118d061b3a387c70f02f2000c00887108e1f1d143a1876b0e1e0a24002809ca13702c405a909986fe379284bc51902f93bae0e282bd1dd51c461558710a12b06ec085815ea1271334809c3f90cb13b2e159824493233b2c349492189320fe422e490186f2404a42bc8571242240409689b0924304a4097895290af24844c8812b146120864108835025e20a2427d093109e04b442b5093825604a443b509180de059c01580e0a11f0de4358508d8cfe1b32845c4c30d12196270cc6e11c31417e31c863b20bd415634183a320a942262658502a04f072c813508786b641e27fcc5c90b8e01847fc50858b5237da841c2f902720c6a28dc54b0a3542061c580af054541fe1c783bca0fb300469e84391a7d41ee33c90798dbe1a8a83ad07510d941de048809504620a9283ac091012a0b8411182a0a0e7025c0488e02a0e304ac731506f87020c5a836c097012614e4296505181a6031404b809120a141ae2a28474a0c714cc8315069825a3ade75b830aa0cf089c150506585da04a41855063812e024c2b3852ca0c312f426d5059812e024c29a90589c9f19d47274e458cea056409584f51c8a136a82fc4db20bb0c2c82dc77b0f794166262852ea0af024404a82a4a0ab1b6c36845e38bc619627ccc4851f31414e17082a29c8f391c4064fdd8cc23f72828c4b508e9413e2a5851ca09b1bec26d504b80b602d2105c20b041a1962824c6a90d4a0c0432c820d06e9411e2a487c90fb2163a7fecffd071602ca228c48507d210cc77e8450a08b16742c346e580d207d4372448989120fa42ed8432a087117423185370299410604784870f4d40fe15c81c51d39084e0fa8212a07b19b435c503b81fe40de0e580e09bab03fc555c1cd01c1284e1ec83c91ad924561de87890f161dd43fb8dd48d87014c04245a1a06e072c0f881e920761b0c2d089150d02408a48ac1cb06ba0bd41c4838d076e034406b82cd05920dd40d0818506363c8413782290436088c1158037207a24545098b4b1556180c5654aab9d861ffc3c783bd1549284e33385fd14261a3c3ff878f077a2aaa509c6111bc124565a48a130cda184435c8915102617fc3c783bd152940f634285b90be1245666e8d0b187e05bc48a45a186ba0e24330853f0b41201e40387f29fa7132c7e946c3839640dc1ae81e903e214fc1c4866103961b0c358503ba06e0d7417a81cb03d20e2433081f10a7e09c418d81a106ea0b2479183b6a0733b2c6eb50378396))) (q (q (ReplayFast.packedGroup 6 0xc6a0a8cf7d047213ac012801902920c54014841b0642151c0a88e970b910546275911902a21a7c28842398ed60fac11c83db0ff210fc2d58cd88ff301b43fc43db87d608e403683db0ff316ac5f043db9efa1a84190876b07d608e41ed84f10386122c03882770ff22114237846b194a32b4669808f07d20432422c5ab18ad1fe61ed81c304ee16ac3fc8cac87b701bc2d58c9684730fac3b5832100de08e427890b5192d08e61f583210ed6122c7be807100de211421f8bd10d4242d464b8ca503860f6c62b846b19a60fa413b8cad011e043615680eb087e018c0018e9d00ea3a6c0868433002208e475343dba16a1fe488443d387b60f4a3fcc0e5007601c465280630ff221ba5e8c0d9018e43c2422c06d01b2031c42243eb86421dac2458f7d00de01b421e843b179e2f942788ca3081a0fac2c58e0887d701b465585c517a212941f54cab8112023c5e1846b17bd0fae036807117a607d41f5806f179e070c031871f0f0e157c3f886b301b2035c03685d10c2218845f34ca38ed610f47be843b00da2f941f586a1064201bc5e784f1038601c45e9848b094a18342e882711f462f4421981f5001e1fc23b5cf7d0b220c8406a80c700da44448898ccd17ba111c668876b0b1607c470490d307ba327627386b08ed701b45ee844719a232ac350806f192a070c24080ed00e2328c0318ccb0ed63a743aa875d197a18342e88271047e07d464e4cbd8b8a327401f81f5042e08f4182831f06460d741e48cbc9997145c0368bdd088e334465586a100de32540e1848101da16442a380d5018e018c6658e9d0e3e1d743c3855909de1444289853b09c616b42958f851bc60f540d281e89f0b01b45ee844719a201bc64a8071194600a400c88311f0a056464e911d83ea08f2665c0c700320224047808b18a6332c64c81a308d602ca655c07119460ab413b8caa8ed70364044808f18a61dac665511b8c22177a37dc6fb0d25446603791178ca6193428151139efa00a400c84eb082e444c2d68150a22b18441c7903ca2273b9c34f81509efb3df4888c0d9018e3b827bec06d1efa13ac885cbd721b332cc21e8cb49efb01b47be90d9196a307421f8e971b3d43667be806d087a439474b8bd69efb01b46598c191b26111c6cb8e978052006420b81510b5a1a6c28a4e8f8cae19442814e7f8df61362734c0d5018e06bc0f5400381d60ab43d387190dfa000c03c4d1d976e110c5d74cd783f21fc2645c2b31d2d31ce07580711a3a31cc01f8e8f0fa932260e08e7e900f201c7614b6f8a7a105a3fcc2ad03ea1fe404f84250e1a1d7411f48d38cd63a9472845918052006432f865d08350c862c8832100da322c46985990b4616a460f806d16de43620a8c4eb02a1234e6458591064201b401480191efa234c61c8435191230aa469c3210b22322c7be85950b3639a421a806d0052006466b88d3182d436618986b0a187009400c866121850c4e01280190625430e32f81489cd316442cd85950642322c036802500322db47348c1ca167062417d83709efb322c03685910b3a30ca645c5911916110c21c85ab0b3a36fa645c5910642322c2cd8599005200647be88d321b636227bec3210b22322c2cd859519af009400c8cd70cbe39a6358831386260dfc0a14cd7804a006486c8f7d0291322e0148019191610f42d68cbf11a713ac4694cbf8b5636d2645c029003236c4644c4eb082e16b40a848d382a2105a40ec3130d6117761388d2c8b23164446c44fb8d1242ca192c7f50eea3942190c4fb064201b45ee8325199a111c6688cb30d422f6c5c080d5018e145427390d3068913ee190859d199d0c961908ccf0b3242d2190c3210b220c9485a843d01aa031c038806f192e32d465281f107920d3c65f8323112d0c96190843d06490fb606c80c709610c962ce85ab19ad0c861f683210a1220ba190c3ed00da2f8c2c884ef09f613fc2ce806d00e22f4c5eb884111b642d45f090e308fe10ec19288d30642177434687fd0e7205d2190c81d0642235a469c0d5018e01b40778bd507b207c2192c06f00da2f3c06a80c7038243d45ec432180da2f5c1f5807117a601bc5e78b5b00c60c841928be705d6178a1f6c06d17c616746d343eb80da01c45e982ad04ee2f52192ce9d1d3610cc00983ed07d63a9c19288d28643176c15d8e9d1d3610cc00983ed07d63a9c192832111a71a3432187f28bef16fc469459181b2031c036858b094617dc2c88845896a2f822c8c58b0bee128c06c80c700da164425a8c308edf10dc614473790961a4473486930cc6211c2fd90c28b2317dc251882f0b221f6c3fb873702ea32242fd84370ede175c42588470d22211433190ba991317dc41784a30b221f6c39b81750fee1a4c425484f8b6617223b7c07100da3b9c6014151804a00640a4810f828a1984427410d855a018c76a871d215a1ba473c85dd0bb20434087823d0c8605443f9868d109517de251910b0bee1dbc8888c8b087220bc7738c889013035406380711a9e439c0f583d91011322606c80d5018e01c425a8d4f04ee439c0f58809835635bc1dc819110123222645c0d901aa031c03884b51aaa09dc87381eb035635c41dc81911012322a888d10b0ede128c888843904e2036406384b51a6144462fb882f1dce128c06c80c72222442c138876ea22312d4696510f8f52) (ReplayFast.packedGroup 6 0x34dc083806f00e2339c076881500c601e437e8729105a352c15781c10f4e11f44188c7308d6354a416c06f00e2339c1e4882921ce0c7c2ce815b0386355a3d2c0ed109600f409282ad1d421bf437f87290f321bb413887a5063e20a441681f5042920b60378ce11a56041c7c3482981aa031c1e481e906ba0dfc7f747a580de20ac7b3823d069e0d2c6708011105a20a47c389148893043418988252222154c350884b0bf60ff440f80711aaa35c422482ad01d61e943fd82710d1a34c43358f668aa7207c06a80c700e2018c437816f020e20545b783c921ce07a42ce8191175e111c6aa8d711b7e0ab40758ea103861bf4394873d0f4e05742a9817b107a062468c4baf82de01c40318d591b8235d46e182ad01da3a840e18f5e96df21bc0388b6f1ab237046ba8dab055a03b46444b6f80e2111c6aa8d711b520ab40758c8890df01bc68184471a0d2096189882522222d6a412c10d024a035406386a1104a38240f581518a26150c0a8482586260434888886f02de347406a80c70b4a16b435883d503d20e2c412486f80de4384681481f90de09dc40f4b5b96b6110c2228dc096b736bc2238db2919309a42e4486f87b2439c2d283d901aa031c87381e90b5a40ca422c0d5018e439c7bc81e8903f16445dd8445175d20760e0910c9037135c09944fb89ce105a189c06d021a306418984fa852f031c00c829701611fe604681f90dd113ee036806f17e6041c5b480d9018e13ec3fc90e721a60f7440d8c311bca12ba40dd0e700da01bc5f983c9184a07040388c0507b2303c156832309f603bc2508ea70fca02245fd81a317951fe6036806f17e616b408384fb0a7e01b43fc44fb80e201b4602806f17e603540638f1d03d207ac61983d9079216ac0e18c0f184a30c415680ef06461204753881709f6206a404c029003214ec5b74313862616942d6806d18321fe65b4876f81aa031c35883d506fe07a23b5c65309d90c4e0368c1909de035406390cf0a25043606c80c7062612d408646fb8a2a144c190c54102a3130c276410d821a054403683211832305c21a8c1c8643054408683210bbb01b41e98c271862110461a43d387b630b421a8c3a86430c842a3806f021a05441e980d50626031c0f883c903d6068486986a11c12144c27285030ca20dc226ec435180d108e5e6843517910c56606843518210c4e086815109ba16ac211831506260f4a26ec10d02a201b460c8c17086a16ac60e44bf80e21a142fa4423804a00642d1853b0a7e05141e943ed80de01b45f8843517e90f6e21d876e87a701b45ed8be0862b01b401280190cc2197c0a48b5a821b04342d590b5021b0c542228443021a0544190854700de364c6668d1d1b821a8413883d30626145428984e52232140c2e686850c190c4e1898f0087a7009400c84e9028a14fc28a43458dfa01e218ac10d02a20c846c28cc5175e444418a83131f010c566d784471b661a8424080ed0a2613bc0388d4d00de33f406a80c703e207ac1e481a11a290c3e2d985c6821b054421e8345021a16ac881410d868a0c3c03b843f087a10e4190848b02a201c403783d319fe353c6638db7038613c43508315103609c413b810c87a716ac1a2c43d0872054488283db2186035406383131cd20d12187c3d3087e10f421c832102a2036406383ed061e440c25a84f10916108a1edd0b5198d0c3e1908151087210f421f83d307da13c424580d9018e108c25a8cc702a210e421e843f01b2031c190848b07a60fb42788423096a36dc2a3883922320c3c1ed44239072070c2c585090a0a212c41a86930fea1edc26e84bf097a05742ac87870e650c3e861911900e201bc34285030bea1394350830f0df6212a1f6c0d9018e01bc012801919e22e1467f8c93096a14f42d483ed2066050a1f6cb8510390c3e01280190292144441a830f22321a1426e84b90cb10f4e21e843902a20c8406c80c700de108c1e9883909e20fb21e9c151087210f406c80c700de0f4c1f6c4b119fd0f4e03b842307a61774350843d08720c84245815100e2070c278881b04e209dc1f68d4f021b34b46b781f50219177621e815101b2031c2589102884710f421c81510846036406384b1198d108e1e9843d087205441f68d89062a20242ee43db8d42183413885cc862b10f421c815100e2353c6c484ef004a0064282814502920c5469681f5064210f421c815100de33fc0e18d890d4201c46a7848b034206ac13b8d1718f635bc045810d821a108c85643d3887e10f421c815101b2031c2588db682a30c8406c80c7005200647be876b02a2105c27583d307b610f421f8cd907d716ac25743db80da00a400c841709d6139c20c859101b2031c038806f179e2f4c8718be509e22f842eb84af2032142c2d488c90d6242ec2d983790d0e1724115835c87a700a400c8151082e13ac190876b01b2031c03783d307d610f425883db192d0fae1e9801900520544036841709d61dac190806f179e0f6e27888b087a700640148151083217147be86a100da105c27584e709c61dac2c883210a8e036406b80c700de141428184af0d0a1a2434083db06ba0f4c31083eb17c22f543178be687d7122c038806f087a325c6528c9f195a336c0e181f501d60ab42ed881f0fe10f6e190854700de00a400c8151082e138c281865109d610642e2823986f6)) (q (ReplayFast.packedGroup 6 0x7d42d686b1009203bc1ea8bc5013e0fb6386875504290f5606380191de50f4e0ad8213062601bc031810d007a10f421f8d090d4201bc404859104e216b4671827719da03ac037807119d2035406386b107aa07a442281911002318a189c06f07da10e421e8cfe8427056c3b78313087210f41e9859d197e070c10943d380c6056c1898439087a10fc3b791111b6e1a84086816f0e6d0c562a084ec8427162c086831302de056c21f8439020e122c2788345107213ec3998509106a1e1c42582130ab10c4e3b7810d00c6056c42484bf0b5604340ad80630ede212425f880300de167418986490c8a140a189c06d02b61dbc0868063109212fc2ce83150b4a16b4083880309de0f4c1894315985610d461c43138916070c18985dd01aa031c03686b104ee0f5418a81e9108a0ab41c4842306ba02240738f3290070f4c03685110cbe14ec2d5859d102e10d44018c2a902f16740368c39100713c445885ad0d6237dc1ea8844897f0f4c25f851287a701b4350911107a512fe09280d5018e12fc28a84c309da150c0f544bf81b2031c036865b0d421a7c283882f07a6151c24f84af223212fc4014815897a1362401c07100da200c40a85d72222301a40ac8bd025a04ac42f480380da444461d47f98f6e1f642c9473790821cdc3d2c1f30ff91dbe031876f0b2203540638029003207ac86986e50f4a327420b47a58b2237923b7c063101216b42c8876e8ee31d6c11e47278d621b961ee90e68d9315140f545f78b32137628b858088d309dc46444498a4a063a189c07100da1374601429b8cba3862109c693097a39fa0f9c7d10b25018e086806300da056c03781f317de10f488890d483e70434031816f03e601b40ad90df086a444460e41f380c604340b780d5018e07cc87381e90b5a20240368b65206507ce0368063021a05bc8888c1d0052006414d8213082e139c0f9429b80da018c086816f16ca202414bc5ad211d084e06a80c703d615140f9c07100da018c086816f18022d9403790d30d620f4419e8c15064643a2031c15b021a01bc03681f317de041c8888c1d08fe439414b81c309e20c4c605821308d2112403681f3021a01bc5f78107222230740ad8435182e0a5c278829b0e561c8c38590e500e2300403185f71d562ff40fa86e907d2306c2358bc701d2027a2fbc06d00de2fbc08380d5018e135c099819103d613ee282883888d301b40f9810d00de2fbc0839111183a056c23f8435182e0a5c0e184f10626302c14d872b0e4643945b280d5018e00a400c84170832135c27385c51ed22ff40248f03026511260f9806d02b6444460e84351032305a189c06d00de2fbc0388c01055a03bc876429783e601b40ad9111183a10d460b90e5087601c4600806f183e1674251882f11b60a5c44b833d071a201c46f86cb0d92308c1a185db0caa17e446b4297905e236c0368c1f00de2fbc0388c0106460a5c60a429b83e601b40ad9111183a10d460b90e5087604340378bef020e01c46008f87182a0d1460f859d094620bc46d8297900e237c36586c91846176c46b85f70bf1084e024826d17f907ce0ad80d9018e10f421f829701ca07cc8838d9f0ee2320a0f9c29701d603940ad843d087207cc6b48d65042631e20f9c0d9018e3b840ad843d22060a5c0728c81062604340378cf5020e01c46a18ba9007a035c063826d1a4e07d42248f6905d202bc14d8f0103e5112622487270eae0852189c029003211c427d4297821a00f403c815b087e10f4086803d01b2031c37f870b052e441c6cf85ab095e11bc04f8c82852f1bf439486ff02b610f4086807100de0c4c8888cf51a86041c7c38d81052e11a42ce83451b3911a6086815b087a01bc67a81070b221c8c385803d00520064234841709ae139c372813288d311a42358c81013a1b960c881f30aa70f448474297821a056c21e806f19ea041c0388d430dfe1c8c37e803d00c600a400c8d9b011e0fa437287f91a4e358475585c509ae139c20c813303220a5c23a4345838613c40ae431382b610f421c8d890b56056c21c843d216a36220adc10d00de056c679831302de00f48888d9301da0d140ad8313021a01bc679816f020e44446c980ed0aa616746ca81c309021e942d685a5174e031c00c873d0d620d8c1bf837d1a2202c4814819318fd1e960378cf300e234fc031833d1afe0ae419188171d09154e189810d00de056c679816f2222435c6c94449818e00a400c80b3082e064440d42138b2203640638019100611bc7fe415b904a16440868313103e00f4092806f2222154c350827102b605bc03b8d0319d633842248cfb0426318440a87a50346042466f421380de01c40b78ce7007a031c0318089100206440948f1d042634143aa8481207d20060fa82ad100202741dc870d0eaa1d74109823d060a0c7c1ae47a580de01c467382ad0b2244446818063102a068c3d28cdf0e86022c0de84a10185205606a80c7003207a40f580b10b4a38623d2c06f0322068c7a68cde889301bc0388ce704e233840fa82ad0d42164406a80c7079220a40f4831f032208f43ad870b013a2114630415b8626043440f88252222154c13886a1007a0494037844901da01e437e8729102a1e9467581071f0e284c6b690e71052167418f8d730386056a40ad1110aa609c4350881f007a0494038806f19ce) (ReplayFast.packedGroup 6 0x8141b7508b8a8202ac83bc40f08f141762a080971bba00dc1f88479034e13b281fc37506e20b24148484185f62f1a0cec2ed025221040ce503d8b6e08742e44c0b8c76302a5bfc64d0cc63f6c348821116fd40ee3428658a07314d42628061206701742764fd99cce05dc7ec502b8cb60bec33e8658a00f401c1485019876e0dba717ce2f1d85405e17d83769e7f0e3c79f501385aa0efa735c5451cd506a60d482a4a01304b426d50078b6e31ca7a8c09708961fd43ff87c90f1e3e9c1dd81771ea134662258d189ffb018420d4f33849e3cca7f7c12d19f9338e5008ce31409279e4f389ff02b2245a7f1c03105213f5607980b0925304ac4944fd38c8a191c2f74e6d831e39b41b9483d874220f27e8d05d09c13f2633e8351067d180621386011f910ec60c583b10a56193c3684fcb884e3f2634887fb0f66177a7e0c5cf0b9210447e84f5f86fe14dc7798455031221bc29586530cae389c1b885cd059210441488f5f004e409a7d8c6551c4d3eb617d8f978d0e0d0a678c4bb19e2394247ec12d11f939a67348dd69ebf02947af4f95840a20d27c3c2051f0d3e4e04c819e9f1741748584f87869e20d27c2c7bd0e7605c27c0c3530d453df633b86cc9ef30bb4184486f8a720dfc4374f6787ee404a464c379190502d646488d7016a0dfc0c48f5f829206da7a8c38d1c853d2e1bc82fb07360dc2799c68710692326018803311913cb60978cfda0be33f237bc38f0ded3c0e1fc85bc8ff31fe42704ef389a606342954ee38ca22452769c49108b93b2e1d686830da13b1609784df9cba137a755c6850bdd3a8617d87669a07340c52a4e979d7a3b0a741ce83102539fe113829e9cdb063c7a5483d907a1b42734c2ed1d7939961fb81211c1e118a72ac6810cb1392e24884b49c930b84042828098c70e0c6314e4596fe1a4271ac137006d38b659c8d151669389673286929c13118c24884789bc303741db46bd89321af480984629bbb15042078fc89b8b0d3c19e4dab8706320a6d4c4ed1aeb044c0a14d738946164a6b8c6d717e135be1c790389adb03740b24d598f923f526abc03300420522663c611198d34c669886929a970e2c0578bfa805300a46a54d558cb640aa6a9c4cd006d353e76986909a9b19c41c786b89a9703642314d3787f2118a36ac3ad0da934c62a287f50ffa1edc3e88fc09a5b1b6484646d58d061b52695c4270a9a3712106c20d03fe172268cc6651f5a146a68bc6030d19345630885fd1bc1341e1a08d05839e04640c74d03871e286a67fc209144533f63488cfb8fea1dd43db8bea99e3416c26d4ced820212d2675cebd0d2533a67d881988def1bdc7284bf387422fca673d09308c5300e3058c0299c73f2c28d430f8c0a0c3a5fdc2e117f5331e2aa8cc699c3152c28d8ec119bf19b430886b699b719e42f74ccb8c222ab2663c4271b89331665d862f196932fe3088b14921304bc096890896ff2dfc3fa451b897a146a649c12f192532f601b83031957133c32c4ca38a36392426c4c9d8f1e0eea47dc12f025a23ea649ce51202e0efa644c12b1d89303e25d8c0e85cb0b941534bf38db62fca641c65b201131ee06d81f098e707fc2e64c6385c20a9a630c4a315ad309606b80369823181c2e44c0f8cd239b2606c06108f10c961928dd6981738fc1854c078c2240f2602c1c701c121c603188709807089c2e74bfd844e17225fdc227054d2fd62c9900703312fce36986d10cfe20225f8c6770da12fbe0e381ee97db0b8c1534beb9cba136a5f4c0ed1e591c3e157870e8dd706f43754bdb8cda446a5eac0ed215d2f4e034903e97a303b47ca4bcd83863e4a372c49f0dc92f2e022809e87b710fc1ed4bc9837e425a5e3c65f21152f16074809c975f0b0c81d4b85897639123f5c1cd20891f8e24287ea856f0adc3f147e180d61f8244bc539112d20e629a8838897f074c25f444983a611225b7c54521ed2d760e4816696930e3c72a4acf83b23b8a565c5391fa5284e1aa8fe28fab03943ea491586f23892416c6db105920a617a882891bf0e1c83b48db83a63e2a42fc6d71c9502d642f80b511af007c01088c98522037c22e48b18bb61b9a44bc1890a5921be0c4852b0cae0dd242fc0cb019a0a4401a845c908b126c16580e090833904185483d8ca20dba41cc1890c3520d617d833e90631824454482d87461c42414c37b06dd20963408f50903f19542fa481b81d61b9a40cc657068516861e485a0902f0bd41bd837090131264165861c8dcf3e5c373480383f23b2a400c57302991dbe36c86d08e6f01740a547278bfe180c5a446e5887a2d6a364c61115a10a4e1ba82931c4d192656785fd159503c60fa82b90479013e078804e8c37131429546198cb239dc2eec5bb006d16463328ddd0d6d08161028e3489f701342208402897f125c292858488470e1c85f43d583fa094a1e9c61901be186a189c05b0161084e02a808482b707ac70c81e8821b176c850406380de01b4109806302b604341ea83d316ba4444372831317ea38b464e8e0887a703640638029003210e41e98423095e0c4c20b86e51939108e21c842307a61c9a211c0d5018e1b221eac10d21a50f4e0378591170904362d5821302b60c4c2c888090b5a1ac41be821307a6056c1898591101201bc0368bf500c638b4086827717da01c45f5827117d2)))) (q (q (q (ReplayFast.packedGroup 6 0xdc41b98023060239b27d8c4970b0d3ea623184748047024c0118dd8841b08347364f95984a0dba736ce6d18c13e1e049802d207d3df610e8c60951b04047354029818e00a206cc6650cd6199c546402981b200a425a84729ebf16dc10e85cc9ea31b5c771c8d713e13af624b849916fd02d61bf80b505ea04fc115831a816b02d44ec4e978b0a4462736c0d70521397e1bf8e5d03960dc2721c603144537661b88373012a30926d4c093012a0dca675c0c5019e07c2630c37f184a00dc0c2903e816b318405a4c2586020c0c01b46bf812602440db40b58a8602d435f84c520b220e40c484ed0a5e04dc09e8c2513e11afe35f89f096ab0dcc1b880950ca2390a35fcb55016a0dfc46b86bf0dae1b146d485130a8613b4671837f19d6069c7364ceb8cba11dc6eb8dd921263f6c2e382eb19d52d565aa89f09adb117c6b685029c133b8c6394b558a8638242768137016a2d541bf88d70dae144c3408ce31cbe39b681f82eb0caa3f6c2e38ceb842217ec6758a0e9cbf06048574e5d836e03cc0f84e0993e202d426188d70dae144a6ebce0908ed2d561bf865d05f60eb434181fd06de06046eb829116aa082a6ebc3ad05f60dbc6eb80df05961b5428085809b53130c6d44e438db60e8472183731c6b0b2c3674c2583120dfc46b84570d7e1b148248c251c85381e1fd80369baf0bec1d68683211a0d1a6d4c65706de0dc40e9900701be16026acc36f1c761962639c6db07421b425aac6570ca60eb4639836e816b284405a84c50a8606242978839092e358c276837f20b22d542c384ff19c604942838a0f207e0bac6ac4d63881a0fc422e4d598cca3ada671c65d060216dc32c40b5816a2842605c2570d451da62a48d591ba102d663080b4851f397428e40b5940a02d45078a010a8619741bf86b1181604f4436854b105e338c80040b5940a02d42a1837f0cba1a2c35886e30ed227c42a1828f08ed34c62a68e0721f1233e343824f0b66181c2f8428f81560244467828f19c63a5c53f47698a860dfc2a586650d221fd43f987750f92376c35d838d0ed214740bb83710cae195485f4769897219043b44d19a1921ae2671c5430ca616dc2da8e3509d9328e2e38fb10b9d0a3e04885431e9624040d3900709da0a3c2644c0b89da1a6c80240b586fe025c05a8497097e16145aac0db03b2390a05ac3050169235e32e90988ff3049475b47a58a9a16423b4ce5f09d914860bb85208d7b0e6c48086891f0d146e304907a83fb0bec1d6837082630bec1d6836e816b281c0fe8131016a28141fe89f9131227b409784a30ff102d609883f103fa02d4502851b08c221bc46b84168a37197423590991ebe1b5c4fc89ed1402283c30184bd1a6102d609883f103fa112c05a8f5f140a27e450889ed1402128c2a58d590a350b5e25e8ca2816b118429c80b510dd04c60fe813105ae2d544fc86bd141d0b5e4f882d7026207f429b8769141e23240f6476993f21af6796898885af04c40fe844b142227e44c4812f19c504c60fe837f181604c429c81890f4a14aa098c9f1107a0dfc32e854516aa1ac44fc8a01141e27a467e813105ae118c1fb83f90b8e17342fd821119d60bac17686bd0daa279216bc0df0922126480386d513ca375c3fa8f510eea0b5c31486331ef21da46b14c0b83fa302c670c53910de3d7c05a4c0b83fa302c4f88a0506fe19742a286b113f2338436f8a0e99c32844371830f089628046708a0a981707f450289f91402346450847a58ca6195c71385cc83fb281c0fe87a5140a318429a84c509da049441c852b02ee2d544c48c0b17ea128c56a4c0b89da04946054d2b8c1622a23d2c7a5140d331e480839b1f291e963d28c61881a27c23d2c1fd0a6a13142768125107214ac3d28cc702ee34ac4e88c6117e934ae0fe84c50a6a20e429587a5198e283c187850713da0f4c50589fd0c2234aa663c535098a2d0c57b840d1b5240e47ff47a5940e07f441c85351de627c45028535098a10342768a110cca050c81c80570b9e11e42fd849f0f4a1a3a0fec1fd140e331c20683f108c138b62a58cde998f331c5078b55861e2d52663ca01141e2844187850707a6282c4f68cc713f92fce3e187ca96ff1b5c7be4b558dae19dc5f886cd075e3ea20fec1fd140d20f61bc8bf30db620f20fecb7f03fa117c23080dd00660fdc1fc83f106f217342e382110bf609c41368607217e150c3d7818f0742389c1758ebd1d861a3c3338b5483fb1504206837903fa13b409290b51bb3150420684ed005219542db83f9207e118c08980dd092241740c741fd8cbe150484786db081a0de40148097089612e432786530cae131c2e685c708c6389c2fd80df01ba124424c81771bb2401c845836f09920e340fe85f90d261fd471687c90a412dfe5bf845f08c2037c06e8499006a00cc1fb83f907e20a4485f86a70d5e150c2e68e6d031e1b343288e26a16b173485a85c696ff15042068b7f08c60fdc1fc90bf89da17342e38125216b08442fd909b9c4a0c325bfc40d0a82124423c8453019a00a432f8097216a13b4092805716fe426c0588137034e412401b50b5881a150424884790052025c32985cd00b208742644e9785da10347ed85c7042217ec74b50af82ca140a674c9e520ca244a605c19919d2302c3a650ad871e3aea850c1290ded425e12f85f2a11b) (ReplayFast.packedGroup 6 0x13fc34091771182337c2a588bb1596208472851778cc61a443fa8775061604b442451758caa19341a151738a6a1ac2826d04d0d1945c63b585cca2df0b2c10590a88de707d437980f097f70e0c5fd4bd588fe2f526ddc5471b75433e05790cea17b14e485e4f7d87123df25e5c0e717952fc636b8bf0a27714cc89d46438a72190a895c37b225508ee034823a9d0b019c7425015870a405274cc5db09123a64121516d8886010403d516b80be38a40a24bf18cee1b341688bf0a2cb299429e86d922ca27943568fbaa2d30144042500b870e402a8b3c67f0c2e1b3a8b2c6b10cba2a1a8b1c3870d61458617c8318a2bf0404759515d8d9e0b2c71a8373023e063a75bc1291d6d456e22a8528a2b30b146ea43a7874e0e9407042e581460b928abc091012e11da8aac093012e14ba8a9c161068545461a08257068d453e32786510245453620685c69e931d04396909480470dfc0498095019e03447a48022a29716cc343824f0be945262da840b0b8d1c3e073870e9f1f14e47c75147848e083a864c73f0dfd17b62f686589f1f43242978f8f03a6038272fcc251cbd43b620990ec9cbf150c72f8036a28b16dc10f85c8a287045c0db5141819631ea89fc05f029144f601b81851bb1133626683fa9bd308d46f4513b8ac6053289cc40d08f144de20584c709d944d6049809506e944ce6be8d8b0d6a363a894c097225144c60ec83708b0f124c2c34643830e190a78bcf170a59117e064845ea25f073c0b3512d80c2171a5e2c047178944ae17a8318a2530fc401b5127820e05726ddc4871b7544961a1833f03aa059a849c6570caa424a2c4c0c90b1137a61c48de8a2473ec4297417f82fe07240914fe18ce23f82890c45708e5444e7fc852e8307060c2954e5f826e061472f4de99bd2440c889511f8d0e43dc32c511b858217c2889c135063144461a18dcd823a19626e1cdc3187a3732884c43b088e3062655c6891955441e2e486550b6a16dc18d9105826a00da881c2f705f200da876c389081643b287bc2fd21ed43e606580cd0c4543de17f8036a1e3124c2574c618cca3182001c069000543b609f90e9a1060c6c17b8036a1cb04fc18e50e38d12133c17f8658a1c302bc835469d8d3a25942aa895e92db25b44b1c54912c5437e0b18fe8a1af045408b8658a1ab0bfc19f50d3839a161a867c54508ed432629c85288c87134c29545d98bb2190a1cfc39d073d3e76268845c9c17380c7ce84531c15430e52c893502b22a7a85ec1890a5d42ee06580c9076d424e1fd8c24a0230a14361827e9fbb1b847ee43bb871e0eea803c5671fad40162b18acaa007096c1a150019d063532180c4c10601162606685889fff40d40144fdf8a7e355271ac3af1c6a0dba254c4ab095203826b6c2011ad93f6634286590bbb16e42ee4fab8b76424a28ec5550a393e1e20384ec9ea312f428ec7f50fe61f246ed8fd90a393b0610d8229006d39b616882cd0be5399e26687669c1f1e4438443018cea0564180851c95cb15545724ddf85da04b418546bba01e1aea651c303207d146e1ad851a805300a45034bf3a022163a34ec54b0a9a257227ac7750e69135636b885f09362fc2180cbf309e9083601a84d4830304942704029860227c4014818906fe0bd47138e11207e009c10688d703021a745074c619bbe1a42014cca300512d2624d858089b31b6c41285810da512ce08e816888bf0374259434d97e63742106c68b2001080624b845e805300a4800418186fe0bd480381851efa3e1c63085c70b9210246f440b58a9619947d587cb101a40147338177071a205a014c60b1d823d440c085451d2e41440148409041a291c05a89f903021514828802907fa280425e84d90f6a1f1c508854b200a20bc0bb8200841b08341bf82f510520dd40e88185169238447e0834d004e39b25a4c221200637a20c0cec113b23d4405a850f06fe0bd47be80b5169206040c28f871c1e3f7c7ff8027200742f47364fff882e37a42e54fdf899a3f7a736c37f05ea3e1c01b8e6d01ae0edc4144fdf8cba19ec70786589efb04ec11a831a9ea33b0405a89d90dbe0d5c771c6a30cf6143a760c3050603400418086df1dc538e602d81b699c313042a48e3886030c04651cf5120010c0680080b506fe42ec1808539031233842a3882f04023f7a5a4cfff207e389c00f8035082e172a014ce970a8a00a463085c6860342ec5029001060227c480086790b66151474b85c720a23df2180d00313e202d474b830102ee27e45088a010a9640147608b4886030dfc651820108120c02801c9f106fe0bec80381771d2e3e1c05a89f9142228042a59005105e1f2c63087b90b8e0ff440a4ccb86ea400c1b84b49a18619c45a48ccb0d6d430e66f8a8aa17f182c8434f8b825a3e2a7efcfff1fbd0c0606a80d7076e0c0285dc60b200108062a2837f194610448288200a16b0afc1b74b5587422d527fcc49708b933860c4853919c214b27efcff91fbe14ba857c12d20c1424e12485f4a11b151c368505d8d0231ca827c01f006a105a824c0550501401e7ff8e270b91401625e904e98c316dc2da8c609efb10247be420186fe3ffc2e385c9081208046304f7d8c0e42ec7be85c8a00302d428a4e978a8a008405584111bad383e0c281810312024c2db85b51c1e3a5c6304fff8caa16dc81f430186fe)) (q (ReplayFast.packedGroup 6 0x313c6248c4718ae03bc0fc8e7aa40b13bc06e849b18b213c46208167003a37ea8ffd1ff0c6a312a901c0ed00f9480662591ff84ea31328fec5d7047d47ee21e843517863c9462851f9865e3132194c3291899335e0468cd6a3df47d48f751f7802a04328fac0ef057610f445851f3811a022c8f8cc4906d6310a8f7cbc30d8309bc62644bf8d961faa224cb731e6e313c0de81c11886310422481e321321b0425f51ed84ae31328f5cc4b23d618ac62d51eb856203bc21e88b1188e47a61328c4ca3cf06e4790811902d6310c0df91e58a0231628f1c10d18a5260e13d8c4c92ff176c1f2848d0865179e2ce85028bc7179c2f143d587aa0a1a494c37d1251242e484895a91ef23dc4858983025a25fa485c1290256274a47bc90f11ee04bc48541838a72060a4d9c2af10ed107602d865d0cbe10720a5c05f029510761f8841c933316ac28a4993802610aa494ce1d03a20dba481c903136604b44c94909921224a44cc4f178b0a3c5c07051e181fa45a28efc43d086a30b28eec01f006a106a8edcc39087e36fa8ecc4c32075475609f91d4a3af093c14251d58712150c35f51d384562b2a8e8c097012a024c1b983770d5e195c29751cf897a04ac26d51cd8a8210348ab51cb8a7e3c8a8dbc3c9236d3c5e06980cf012e024c78b40918122025435482a4a393194432a85eea38f05bc6574b5b8bf610fc5ad51c581a6033c82c850b0a0e16028e1c2fb2269034606880c505d1419e06280d12386419c82982e8a387239404a80930bf62ff432a8e1ca0cf23944368091012a419a6bbcd390bae35da40fc651103d470604a8093075a405a8dfc4eb083546f634391bca0a7024404a886d0706414a7d9c3831f6546f612791bb8bea195419f51b9812a024c1be8372a36f0254049837906e53fd604a809306f63fd28dac7e11e0b3c145e4476b8a8210343b58fdaa0ef029c1be82a5054e0a340819077006d46ce1be91af051a3e528d8c4070b5244828d7c037031a37622b2c4550aca14a28d6c2a501ea02ca8d5c5b7043e3f6a41cc40d16de433c24888391a6e089c7ed4839881a2dbc7938838824f0bc4093830a971b2dc48d28bbe925703e43614919887a2e3247cc919125604bc47c51a98bf218328d3c65b0cbe14428d2c43d1775468e2928dfea34303b40758b9e8be33bfc2f841fb83ea07ec184519f83ea0902752c66b1d4a3de28cec07f1e0f3c1c417476d97422e445bd876d1731466e0fa9199855a08fa8cbcb7104e22d9220ec46b083946562378f9ea2db070489349b781da45b24cbc1ff114125b632586ad2269253e4db812d132d24760b2803104a523fe48e88ff025e253a34ec69d12da25ca8c9c687068d360e6a38cf90646360a8c8c1c70f39463e0e681c71c1146361b688db1ab13dde32f838b1eed462e86b8036a3131b6c1c183a31f65461e1468e1c9e7b007c79e518581d63b7a8c1c0f903d5456624d91589f0319f47c0513183a644c28c0c2ef0615009e01a802d004e007c1bf8f94a2e7197c8b9517f96fe3d1c42f517d8a6614fc0c7517b8226045c29551798a8613b28bbc34b1ec144be04a82cb22bd22fe3428fab117e00da458c48d116143be072807ca1cf0f4c30e849b0da1437636d83a70da1432632084f687db01141f68bca82bb042c0ae508d99b210f4668501b8a2e063a7d7c2b90f4d3d8e01d807a9dd300747744f5183ae05aa79cc5c311a10b6e0fb82da9dd300cc20c4ebb8dc214ec8774e8b88ca12c2739c0f9039207c2730c5b30c0a172272ec1c91cb9391e08c912e9c3f014470f414980a205226dec0f903e1369e0b581690192333e00e8084994f3e8c2168c11801e1fc600a87f0959716cc60848f59e1e09f2476c5330ace14aa474c1d502d523661bc852b0a5e125c1f8839f1bb12346030823691830d6411588c1062e1aa47b185c8918319542e448bf8b7217d245ec13f20350fe6329852b0a5e0fe47fc480f8f66203a452c381114922ee1c0822b114922b628d835b0c1641e46e9827e914f0d2473048a586923d82451c0ef090239ca450c0612251227e2ed85d51b2d206e156881a911f0a2c014488b838e024c0808e8a911306cc6de487780ca3ba2438c17b219201ea424c095058e0382417c48507d210aa224c11908911fe60e18f388c3714d430d46758db60c9e1c280d58cbe3dda00cc7f910ee035428988711092056436b8019105e151c368838d0cea018c17683270efe1e2c63983bd1141221e1c6908c90fb03ac03e487790ee151c6d3487780c6035487390551115035646c80d51b4d212e3378e471d7513fe328864f03123f5c1bf8fae8033439c00c84ff108f1a2c289482b825e3942410c2ed1d6d1fe603188a489e712ec27945d9887236da06ac06301a913fe00c88d900c623b4417867701ab22942a688ac8033006433d88ec80331a2400c887100c6198c44582ed01aa13fc3fc832089ff018c45140d580c6228c031840d114d006634086850d1219ec33184ff104223a4443889f05da236447a88bf01aa031c03880250032212c0a485d911a22b2c0f545d9825a152c85784bd194e333c2ec87b4904313fc34086630ca22364410887711121a4486e8385159621f42a58f5090431a24410888f1fde20aa410c6630d0a208434887f50eea22f46ef884690430bb433188d90d221fcc6ed87f50eea) (ReplayFast.packedGroup 6 0x1d7c62a848701861d0c5e4417b82f602e462782411dda315c80e8bc301d6312c1e68e9282f702e4627817b189a0cac8f3417b88f6091462380690232310c04580bb003a030c38e8e9d0e8639e474d817b18ba1bbc2488c5318ae176c8fb80cd0fba0ad2377c1191886022c05d847b048a311c03480c30e8605ec62e8e9d1d360334082801d18aa2f2462c849318a6315c2ed8ef1056b02145e1417b820a0ad205cc1191886041405c86ef0e8605ec15ac49b09320ad20bdc6ef0e8602e4311811918860e341228c47023600c43d685d118a605ec0de80bb020a00cc66b8f3182fa121428b8f0588c631523d6c61d01711d7e231845d0a6e14aa377c11b0172046462181bd011602ec1228c4700d2188c061847b0ebe0e34018861d0ba2322c0bd4623804a00ac12080e31dda038424a8c568173046462181bd020a0094015824118ba1bbc0718eed01c2315c249849118a6316462a86b50a3202e43d687e282f7188c62440b99dda315c2498c590922315428c80b90e861e4c0bd855d0322162c70b46ef8dde31723f8c7f108651bbe1228c472452046462181bd071a0914623811b017600c43118c49244e335a311d0a5052109168fc8244885b12348978bc323d610f413086ef0ba6316a122cc5316e6047408d803104a617b462e85d10232310c05d8f31048a2f0c311848d020a3bb40758c5718961244249826118aa316462d83e9087e3c142164623848a188c5e14f3196e6047408d803104a617b462e8025005609040708f31178644bc07e8c569e6300ac012824101c2038c08e811b0062094c08c8c430176188a744cc5b1c2b096c622462396e617b462e848d0ba2022c120816b0d0a19642f28c5b087e479c377433b84821fe40af8c5909de411205ecc5304a609542e8909704c231145e1920518b502ee05d80bd18ba0ac491142b598b22f2462a40bd81760aa40828031017a125424d849918ae314c62c8c550c46094c18f91fb056a310427887f91c2a20ba15ac03101760aa4311825316e6046408e833b066e313c8b782b493670bfc08c83370565188e05e8c53093231541f4849b18b2125462b80bb01820414019801d004a00ac5b985d10bd2316c21d842d0f361cfc6128bc90bda048462140bd80560aa401280bb006600745b98c25017a18742f6c5eb0bd902f6019802b004a007461280bb055204140188241023a134c09084cf1882118c6218c55017a174462982b3236a3cc462c42b3a14a08141bb40bd84a6188c1d690a9202d02ee012802b188e0ae41568c4f18962ebc62382bb18ba126462a8c5307d2126c62c80251d12315c1598c49055a312c15c8c4f018202f405d8105006600740158c2506d60d846218bc90e823a6c1498c4503ea005c01f8bc304f241044d94e898576317412084951d111cbe15d84f10bb61cba15ac2b5189148de2e887dd18a53ace1628eb2a12f09e484b52339cf2200a918c795094d3bb6076922a8483314c12092328fcb10d47a142419dda315c23f9231188e09040e381cd03962f0c6218c59189e03b427887e4a46b175c629498393062f0a919c1c9188148c60dc901d038e07340e58bc318863164627808b189a099412e825718b6312c62280eb055e00fc629843f091621da917c4b518ad48b6075922ba03a2f0a914c5db18a5489e2468c52a44b13c42185223a43e312a910d1e918b5487e12e8c4ca43b03b443b520181fe3c4a8ffc47d07ce113a897c25f0c5e312a80ec241048b098c626424198a6407462c8f2518a244bc623898318b6419c03685d7086e0f94245842d0f4239e46458c490596090462081c922be47fc62b4241988e260c62d85d71e4a314421b83e5203a3164245842d0f4239e46458c490f3e384c897824106463134627826f04ea072c62282451895090612080110ff144be62e898318b618b4900488184ee3132122c2cb012a03e4036912f18ae39ec070400b8382019c191800b1d3a3a9c3ae80110489002e005800d1101425615482c10586311c62781f906461cbe122872f2129486e6208337189d373608d8dcc9cfb39f403e5219878e2b3a90bc16518814856155828882db13bc278816c99570b345b98031023e485432c8cab0d0a094a90ac031059a17ac1948252a4271bc41948dd318a617442f48431087e316a908cc4d04ae3112360c6c11889483e21e859918ad483604682b51d393a2615682b318963a2462450259cee409280ec59d01f237cc62b91ff2039482e0eb8166a08310ec80ec98318b539ee0fa82ad01de126c24c8c5918aa023c23f806b23f639ec3d08e9b1cf23a7411e81c3037e0c7c6208f91188539ee1f48e7b136710b42eb8c5a923b47ec0358c4b01de00fc03e86fd0de21e6448e8c47055a07d48fa823d18ba0c7c24d849918b23154820882f038606fc2778c41203a310a48ed1fb189603bc01f807d0dfa1bc423d920b0ba247ac62e849b0932316462a808f105e13bc2788c41123a391c19b8c43189e06f44d9520b9de2315424c92098c5e3172903c0f920622f0c8fd803f2405481601f8f9882db05b4620509192fe176c3d08e79214539ee1f48485105e10b473d8c5d0bb6099c6234e7b89de48148488c41039239ea848c4ef01f213c462c8f250b3a3c746ff850f0a863fca73dc0f902ce391c0b59091003a310c18f82c505a20b2c1678ded1896))) (q (q (ReplayFast.packedGroup 6 0xe546238c53004a00ac120848f058e038c776922d18ae312c75982c118ba17bc2b0c5d304c2316a163cc4f0ac2314c08280b91882123c3fc87330f461cb41ca8c47038613c40bc8c43023e019c05d80311d4e48340078c4908660b1c2e883c904a631741a08fe70d061ad44654561891e314c08280b918821fe439987a3072a311c0e184f1017609742b08c4b085648b40078ea6891f0e5462380b91882070c62984f101760c7c90f8c4b189a48b413182570ac22f0c622803f00fa1c1c24788770f46174487f456184ca098c62d843f17850e563978c5d0ac2312c0bc8c4318a602e46208105030a0e541618c4f06463bac3c187f8872b158462580ff18a61cbc62e85db0172310412083950bde0c8c6278c4d078e07a2397c561189602e462081c318a613c40bc8c430176041412082c50c460f247538323189e0f3407f818503d10f260bc8c4300660f22360c5db048915869168395817231040e18c5309e205e462180bb006609142ed85d718ba316c1ca83c9811e315424c818d08c50e5605c8c410176070c6268c5309e205e4621811f020a3a9c18f83230d42313c1e4835d04e208e2122cfa3182210ca0bccc530172310403380bb011606ec1ca8c470e5e312c2b0922d0ba205e462c84f109161c7c3d187f082f300ac3978c4b048a0094120922d0d8203846298179056f11fc8184179856e31740bc8c4f0d9600ac3978c4b048a0094120922d0d82038405c8c410376022c0bb806701760414019801d1daa1cfc612817d0246145c267858882f31cbc6258395188e02e4620832302f11cbe15b8c5d004a00ac12082c50c461b0407f80e08d830adc62e80b9188206ec0458c5300ce02ec23d84990936125438f8c5518b2315c3d186c08ac30adc62e80b9188206ec0458c5300ce02ec625922d0e5e1c7c3d185610932126c24a8c5518b2315c360c3e909e247ec215456198a602e46208241056e317462582450d820e546238323189e1d7c62c84f100560094070922d037602ec04580670e5e1c7c3c3803321f21acc2b085170a323c123afc02b004a4274070472f817231041ca8c470d820c8c6278c4b048a0adc62e8c53004a00ac120847b0916038484e8c588d83312c1228c53004a00ac1208bc9189605e4627922d056e317405c8c410376022c62980bb020a3a9c27885f79e6e31620bcc245245a05e46298025005609045e44245a45a0adc62e8395188e02e462081bb18a602ec082803301be0b441658c4f18920c8c1228f311d110ade1ca8c47017231040dd8c530176176c24686c1056e312c91687ad06461d7c62742b78d82037c6298395188e176c05c8c410376041412082bf0586312462781f9212a0c8c39784ef056e1eb462c875b1dda1cfc62b85f702f91b066298395188e176c05c8c41020a009401582410d82038c77680e118ae124c2488c59236a3152360cc53091a0e5462385db017231040dd808b00ce02ec38e871f1cf21e8c3d68bcd18961b040868bc3002a001421981591ce12f3605c8c41072a311c6268c53091a06ec05d808b00ce1c7473c85db04d2428c62247ad98a6123405c8c41037602ec0458395188e176c3f745ef98a602e46208105004a00ac12080e31dda038462b8493092231645e68c54872b314c05c8c41020a0094015803104820e542f780e31dda48b462b8c4b05823bfc7598f0d04a6124462e8c59063e098462a8c5b0ba62f322f7c5ef017231040dd808b18a602ec3d68c5d189a09941318c5b1786174c77247ad811602e462081bb0176019c0bb83950bde030c7098c53020a00c412082cf04a60c7c17f8ea70ff2048c2778c5909a6126c2ce85808bdf314c012802b0482123423f8c5d18ae0b3c8af43958bde48820bccc530172310404581bb020a02ec75384f118b2019c38e87851daa1cfc1ca87ad02f13a2662980b91882022c0dd810501763a9c2788c5900ce1c743c28ed50e7e3d3479487ad83220ee478c45ef82ee314c05c8025005609042fd85ef059e1eb45e4c47b08fe40c407047ad817205dc2fd85ef059e188c2e880b9188206ec0458c53017631341318ee5178517be8a791c90bde194c091475f85860b246258c49245a335a377c0b91882009401582411e8e040c6278eff0646311a375c36b1891123e05d8dd31892023443b42db85b601f21bbc87d05b7001411e4289a43e311a122c7410eba07e40bdc323047902e605c817b18ba0b2c168811902360dda0bdc2450eb602e40bd8c4b0582311c15f8c4903f2478a122c0b902f6312c15f8c490582311c0fc80bb1d3e0a220bdcc5302f6311c80e8bc300ca046462180b9059a313c1638c49245a032c0828241091a1bac0c88245077207a2122d22d05b618b4744417ba45a091462c848f02f51b0691685db21e61b020bdc17b00d20464621808b01763a7474d871d1cf2090462985db021a1fbc00a831f086613bc0b54245a44e48b40bd81191886022c05d824118a6176c3f7831f1e6905ee05c80df0196046462180bb004a00ac05b81bf037a31646278e05203a2ebc1668c5d1786312c6238c53116247d4907922e817302e462e802b004a09040bd80e1048a311c05d8c5301c6407481882b5a3f622c45e140b9817205ec30f40b980560094120817b01c2038c05c8c4f048a311c03481191886022c08e80bb020a00cc3658c59037e) (ReplayFast.packedGroup 6 0x6409040b983ea00fc90182150eae1c1200cc289246a40745e182bb00de01c462080bb188e314c21f80190172226c1918c4f189a09a462281f5007e01f437e86f10f32043411f8c5d018248649128c5881730aec80e8bc318a610fc0388c4701760c7c05c8c4504d2313200cd01d17860aec629843f00e2311c03780bb0bf6207c00c831f0d0e0d0c1348c450173467c01f8e7c8033313415d80b900e217ec40f85f3203a2f0c629843f00de310406b800b048248641e38c59076e122c912816d03861acc363879f05d217d43c9826906fa44642af831b0b16006205cd01d178601c46238c530176090462782b906c211fc62680b918ad0aee144833b18ba40745e182bb0176314c2468361887e1b9a19dd067203a2f0c1208025058a315c0708eed08f6126424d8c5318aa3164778808f0f423a6c73c8f99007e311412a8c4717a6322c6278c4906c20dac1b3829285b73b6462c42c788fe10d477c411f98a6311c08f8c450676482208fc2ad00d63bb423d800b048247bc62e84990936315462c808f07d247ec08f8ca70e3a1e9c74e85d71cf21bf474d8c5b085605b418f82db0ac1047e00582410386310480e811f178620bc3d087a31cf21c1c16382da86770b5406f82411cf624745e142c98386071490d410d8f321bc40868015203d0b1e18f8164857f00fc158922d116201f462386fd00e21d9412082b1204222c46248849188d0ad6404808f18a905e608084951dc104864408c5a823f002c12080bd89de059a05dd22d18963bb462b8241189a02e61ec8e92804b040c759400b8066314c0bc8c43001611ec245848506763162005c025005609041638c590016047c62e849b01c240c4005811f18ba0f241638c59072a048405e8c4718a602e4620806701760094015901d22b247ec5e18c4b0e2a0ad43d087a31cf21c1c1bb815501010ad662980bd188e47ec0158025023e31741638c5922b2312c80e8bc31036174405c8c410176019c090800b072a0f2438a8241093603840bc8c43006620bc62a85250892116a08fc00b058e316401281791886047c6258f1518ae314c05e8c47072a02ec80e82b4823f314c05e8c47058e31640058025005640747858bc323ea315a005c121017a311c62980b9188202ec08f82bf085a31742ed800b189e0b0c1648c4b189218bc6458c570ec61e8c244897f18aa160c62842bf81be048405e8c47058e316462980b91882041405b8eed245a315c62586ef058a0afc0af8c5d18921cc42ed9232885b048405e8c470172310405d810505a20b2c6278c4903820c8c784411f824202f462382c718b205e462180b9188202ec082852518aa023c08f842d18ba0b4462781c11ded10b60bc8c43058e31642928c550a2e048405e8c4718a6176c228411f81be04841638c590172310408280b71dda48b462b8c4b0dde057c39587a9023d048605e8c47058e3164629824109de0484776922d072a315c62580df0b321bbc16282bf0b02317462485db1006443c08f412198a602e462084ef017a311c1638c5902f2310c012802b02420704627901d0b3a12fc5e18c5d085a3c2c62b91f5189637541e6909e885b167406580df0fd637fc1d2818717dd048621680b9188202f4623812102b2188c6278c5300ce02ec74e8ea9091e02f46238179188602ec66b86ea891f175c21380811306316a090c623189e0b1c62c8121091e31741e4849b0d963b742c4462398a602e462080bd188e019c05d8323091e31741e48e9d1d521d742c485d7084e316c07882db0ac231122c4c0bb017a1fbc623456184e62f0a247c0bd188e314c05d85db0fde10b61638c5902f2310c019808f18aa0ca624b832882430b1c62c8179188600cc06f8121011e0cee62a83298a4a118a090c0bd188e02e4620806701763a743ae812118ba0b2c73a8c488243314c05d85db0485047e0bc8c4318a6145c29287e318a902f680e8bc3017a0b0416682cf18ba037c06582c718b205e46218c5304823c742ce91eb030e07c462b8def104a160205ec2c718b205e46218121023e02e462080bb020a0094015803104822dcc1ca80bd065231742f683c90936094c070831f1d4e070462786cb195606342c44329891e44bc5e18c53243e47aa05ec48f058e31641ca81791886314c05c8c41017613bc05e8157065231742ce872f18aa023c21643298172310405e815702b20b1c62c839502f2310c090811f18a6019c05d8105004a00ac018824116e617b41e4849b04a61e9c06180e10dfa384c19d86cb0d0645449038c44817b48ac62980b9188213bc24782c718b20e540bc8c430176041401886230ac20704627859d0e5e315425f8c5d091e0b1c62c839500620ca431780bd189512fe24d84be8e5f125c8d1462398a610f41638c5902f2310c120808f0002315403d84970a4a1c1c2c087950bdf162c253456180ce3a1438f8e91063e1e8c00382530ba21f72247c2c718b200940158f0b18ad0e56012802b0482038c77680e10926315a163c395188e0b1c9169222858f05e462182c7091e0c7c0188395188e0b341298b730242047c2f6836b1892023462e85d1017231040e18c5300ce02ec012871f085a1e8c62b87e111163152247c395188e0b1c16680b91882070c62984f102f2310c05d8105091e3a9c04686ea891f314c91686230bde312c2b08c5c858f)) (q (ReplayFast.packedGroup 6 0xfc4231422f845e000a120c3a31eb508fe36c86690cd62c7453f856b1d9508ee2be90de847300cc010814283ff07fc4d78129145d07fe095812d131d07e604b8497155506d667a8cb502de30720b6c1c72305055632786570681048636f90791f9209841f0411f838e07aa086c38705f204d47f840f18cc2458a063c2fb018d035e260851c81ab0e247dc40c786fe3f5c85e91311f6103061178141063502ee01b84c9080e45e2040c0f7016101c61bf80d480df1954326833e80331abc837831d022a015c0da80b30a820512007c2271595003624081c50f4d002e1689036800b0e0445340018002006407f8c4b055e313c1558c49056231741568c47018201c4620901d1786314c00286fd242613bc27884bf18b1001600c80ff1896314c00082ad188e481c90840018002314c15b8018800300040fc400385ea08e2000d01d1786000c62281f50032038c00080050dfa1e6411e800b0eca003c6259215189208fc0388c4123e60dac11d81bb1885002e0018c4503ea001437e8799047a000400c80e3203a2f0c032812123e61e9a002c00d00070064063901d1786002c001903101021bf40378c51000a1d8c3ae87a3017602340478c49132e315205dd01d1786006481880e300ca3a7408f8c53087a3cec05d4005803201c462080032062020437e8005047a04840ac80d718a5001680e8bc3000a03c2040c001203a2f0c0388c410006006407180650f3247cc3d38121037639d48f840038032038c0078c4b00060ee438080808007003c625800100e2310400c901d178647cc00181bb0386310c62c903101021bf43cc8c5323ea3174567831f1cea1baa040c0192062038c80e8bc3010247ec6294003801e312c0388c410032038c80e8bc300ca1e9c74e8e7100061bf43ae8005010208fc2138c52801f03fc00c40018032090400c80e3203a2f0c03280711882313c0e080011d3a1d743d386fd001e311c191910d06ee05b403a80f18176314a007c0711882313c0e0901d1786019400c80e300021e9c37e8c4d04ae00361218c448003313c0388c410032031c005808d011e00346248c55000231140ff88a118a2003c37e879902f647b4623400f803240745e1806f206100060388c41189e00640008c47064603c43cc86fd02a9000600c810d206240745e1808d1892003c00080e31ba631341328c5b088e01f437e86f1246d043608681f983f2311a122c59d0e5d090e0aa801883f300640fc824181fe312a0fcc01920623134132863518b505b6818801882ab481c629410d863e01c46208c4f03820064071901d178640c407f8c4b18a610f40fc8001001a3d9443e40bd8f3208f2038c01901fe314c625810d188e0ab403884ef02aa1bf43788799017a09040b6823f002a10ba120c07109de055437e86f1017a312c0868c47055a1e640058c5708fe10ac00a823d063e3c8205ec1550dfa0434623807109de40745e1843d18ae05b428080bd18b10556005824102ca312c0868c4700e213bc18f91e5055a40745e18019091640c48fd80bb06ee001c7b9876281af0064071901d17860194122816d18ae10f406b410d801609048fc816481af1c5400080ba817b122c3788019203a2f0c218843d206101e62e88430803300646294071801609040b3406f8082110c90140198016090400c80bf01790066005824100f20c7c90b810d00f2035c627901d178600640388c47055a01bc62b816d245a1b9c12081c318b2313490790f482430c7c005824102aa485a03cc10d00de315c80e8bc3003248b40388c47055a05b40bc8c5d0dce10e46288079023e3a6462a84911d15047e005824109de055c090407980e2311c0378c5702da40745e18019055a090c3cc86fd0ec61e8c086922d0016090403c8007086613bc0b38c4103863c9c62c410d8016090405ec11f017a04320b6c5db02d904361448485091631540868c58851301bc62b801900e2311c156922d0d8205b2086c06f18ae124c80e8bc3051210e4907810c851301bc62b801900e2311c156901d178648b4458816c823f01bc62b811f02db05e462e411f803201c46238c4100de315c156922d091a1b042788df518b104366288465095d01be00c8071188e0ab480e8bc3245a09048fa811f087a11fc62e86e70ba204346248095059603840378c4102da0ad40fcc0650f4e3a7443b87150dfa1d74002808102b208f20b6c1c103f2313a086c071188e40745e18019055a11fc916843d0dce17448fa8c5d023e002c0868c4f05a205b40fc8c411eba024c62181bf05b507e60e185f682db01c462381f9011a11fc80e8bc3087a0064156922d00ca002c12087a71d3a1c5437e875d09de020411e8159024104360388c4703f2023423f901d178610f400c82ad245a01940058241021a3a7438a875d09de08f4191812182ce3102086c47f203a2f0c21e801900e2311c156800b0482070462080d7047a1d8c3cc86fd10fa001c0b384ef1ee5035e0e08c41063e479a038c071059e317400c91e90c5a316a038c0710482035c62b8e8d18aa314c06b8c5700e209040868c5909260384833817918ba316c2498019203a2f0c25a920f057e3852086c0d718ae0064005824102f2317408683e9090a0ac4916808f203a2f0c032871f0ec2113a086c2c90386485a06bd1e918b618d400cc019189502ee21e92028033) (ReplayFast.packedGroup 6 0x3e0a422c0951089248e06480dd0969247e2a585491585247632f8f4e80db01b4028918a913f369444f8d4692171b3c8ac86d09213040c25a46e78dce2d5a483c7e31dfa20ba481ce83180d233e0578dd69183416c83048b18f724182453c3bf1a9e1e2431d90c68a4b149449848878fb21e2444383bc913716cc2e64887910e163a442c909121626e40948a388f8f05840914749844e2bf210cc219044a00da0ffc1ff12a204bc48f428f83321d343a48e3f0f8e0a3a441c3bd0f121e2c3ba87f71f892206440894f025604a451b488192b2241c097892690ef1a2c28a484f8c162ff20bdc1f50d8205ea424cb131e5a273240dc66b0cca29e238ac4a315d90e5e0808714838b07141cb42c985fe0b220bdc2b902f5206621d91de9023197c8ec459f839a167a172c38505c91c3e0de870e867f14f419f47e588fe1f92060c3870181203e0e48e92900715047c345658a661592400c34f2311080e1018f388ff303947b147f1807643ba3f7c4991ddd008e017802289eb1b6427a47ed8a6a3efa1bbc1ab06ed1f8630588c08fbb03dc8ca43af875e45723edc389220d1f5e1bf913c8f5b132c7c747a185fe44422d0c1e30b41008e00d80228f2714dc890457986f22d521d8c57907611e0e2938e648ebf2af4563854d15890f561ea82848eaf03cc7cf471f80ba39620aec1bb02b918e615691fc879f016c1f8846b08310e5e15e839687870f0c1e786b0894b193c40c4393a1d6364a0f9c1f314a6390c0f98a530726291c34987fd0fa21c7a0f9c4a51496276451186d70726291c251800f14a20f4c2ff869f0dae295430881f30c6e0b5430582271806373c788828683e70e4c52381f30fd912965158a4b11ae292c4ec89950726291c51184a30b261f643db89250eae28f42838a350256473c26d8bf5148218e40bb8537029a20042a384a48eaf0e4c277850f081a300a382c26f0b9d1ade2a6900f2159189e3138e2e8a47195c3278c730a462452249c34f09250ac60ac82b086c30d844ca8a2b0a8a0e14641436194560e4c52383610fb21c7a1b0c6b7146a0d8452a87b7149619744ec8e1b0a6e29048e789248d6f0d8452a865f1456150470d89d886c30d8452987050f050d863af89250f061f643eb8ddb0e0a294c51583610cda1d5a1b0c74b0726291c1b086b71482151c29b814d02ee292c0cc812502563fac51a47058fb61fdc33287048f070e4c523871f8b26128c511471d8cf2213c12b90b88e0b345c51144a5947a292c2528a53072633fc52344a594aa12945288cdf10221f441c98a471cde288a252c67b0b66181485c8efb19b50946128820e872712941c98924894b12942848a5287271294529871d06a6286c38289950726151c51e8b850a1628d238ec71f094a294c36e871d0d451c7e2528a530cf628f451184a514a619dc33c8a5507a6294430885ff084e371c38ec60b14951c1629f84a514a61b7432d86b10716276237cc24b049e18722d8c53d1e45156634181fd05f60eb468344a593b2129452a86d90f06292a252ce430e0a0e4c2a385910c222944403860f0d66287c68188cf149512862d98fda872728ac3c986f9149627640078a510c62189c36c8a550dba294c33286e1143e162c4418885144616c425084a5146a345c68a85910fea1fec1c683931a060e443db87c90f663b5438f82fb0f521e1c85281770e3a156440a8fa707fe113a38ec00f14a238ac21383fd0f411be64ec8a4b0f261b6452a86dd14a619943548a231c8616c451a871d1a2e26543fd80af0df2003c1138a51054e184416a863683030ff40c045b18dba294c7218a2313b2292c36c8a550cca003c1138a511fb618442d88fcb0a0a28f23d0c00f044e29442e685b117b51c7651187930dba294c36c8a550cca345c3fa87b70e961a9c2d4871d12491e4e52589d90f0728ac32e87268ecb093c6e247618cf216cc3028e61181617d23afc6110eaf146c52847058e0a292a39fc12b20991c1632e89d90e0a3862398c65d1bc51c9e29e8fba8e3b04ac26d906109c212e452083fd0a5611e40bb8099032d1c5624a800a8e0b14f451547018256303a19dc21d06751bbe1c182e11cfd1bae09781988dcf18445a946cb8a6e115c20484768d8f125425a46c18eb61c2c5e541838aea060a324c4eb091d188e02f91be8bef16cc81d45e181fe07c22e5c611180e203c2f0436782b20d9a2c4ced91ae1160e13e82cd859a094a2c0c3a10927124c639417380ce01940b9456b8a02391a2b0c13d09d6381a2afc5011ea11496094812d1341147611c85bd1c7a007c0a144f58cfe15b425fc6150d99124e36d83e122b21b3a121c4970485123e02f8d57083512360658f52891300c401a904f1f82106a23dc13b026a177222dc05f1e8111463048f808893240c224812b025e248a224c955025228ca217c67f0da110b6243902e87b301941568e70822f045c6a943c986b2402a1e3cfc7046217321cac387046243a21bbc0f300ae02ca1b3c12902e213d472843618a962fca1a4c7270c910cfe3228e1886773f1c2e54315a2fa3c8a117c13b045d0b6e09d800285930e6c7a58119069e0d0215fcf791ca6353215dc40f06290ade353847885631a4c0b887390ff908fe11f82b0856b0e1c7f842b18cca2ce2155c387044645da11fc23f16590a261c082f3114a0d2475f83e08487))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15046f482f50d161b8c8d88b4f1646035c598492992524062760c6571d8223b22d8c5b10a293bf678782a69947328c77dd1d3140d3be6092817703293bde1c490e49ccf0bcc343834b049e0d0c33081611cce2fd240cc81923913bc65638bf50639303e17b8ac70576303a727c1592192393a777c3a119fd083e124820e8a430ff4290423585c227c2110c6a9053d035609f80d522f208d41104eed8ace3bae27a8d2d0c2e0772772c1591fc13b8636d8edd923a2bf2732c6911a9e1fd416a874b1f260a9a107c28d041d2d265a484c8937b003c4f849b19362398c4de4e1d9eb63edc7114b49851a2d22651c00f15f92f0e0eb81d50da129d68388b228cd3199c33447db8ca6399462847d7831a328a114c13b0452086c3eb413b87123dc418e813b181d1f5e1c48a53181e0c623d0c7db0b9219547be46698cd219ac53a43d1871606143eb81b71c3a028c2d683d1213e2f0a2fec6030bfa1e845684ed5825e3f42110c22109913b062b383690edd236e0e988da9d7f16cc8a64eb38b6645344f84e9f88160bdc5634cd798d62bf25adc65f19ad0f6e5ad83db184e11046184e99a212307421f8d928f431e84007860313d93a4632e85b0874f3d6c0f383a69d1719ac7454e8d83ca00a2745c2ed20d13a261c58fbc9d0b1a2c2884e83819a0ba273fd0d7028939f62b98f8c9cf739ec2fe860315a138de29f86e11c6d39ee3d085fb229539e612790b89ceb08ac8bb4e71845a087401b43cb8b6a16dc56343c187820f2a38fc71f1cbd345e08881131a2d1c7e2fd91490cba419c2e386530c9a1c7a737c43f08762f82732c13722f1397e83385fb0b9e172472cc41318a1394e20485c69c87419c2fd8bc98b9e10245e441ef819a03740f74e398a661ac2717c4c30a05060e26581829c57197c262865887530ea41d580e09c430df41524ac782823882159c2fb106a2b1c159471f8e3e13b2713c0612091388609c803699fb215c67e4e158db2159c7654e099c8e0d1a523c3ad148d185630b861501c1381e6ee8e05826e00da698c0ad08f11e863018acc8c631e8489246258c621894698447b86aa44ac17a8e21043608a46f48661022e381c62e847b02723812703c1172075381617a83791c420d541148e27225637fe08981449bdf02a420c4de985ea0d548054ac38a8a2b0a0ecc1d919952afe3af854b0aaa2afa425c1591095376617088f518c5375629e80f08a4315142904dcd88360fc47014d5385f6075c0e98d1785660d1a68acd05068d341e1d083790d064154416918d1201340e7bb802899ff439c3674cdb8cfe160266bc4c318b932f616e82e301c132ae0e4816a994f033406e81e8921315ec07049078a32241a25fc6810af612fa229c4531211322e7bc821118d528d617a8a3498f330141a14c6ba026107a5a4c24921552af61c58abc84ff0a0c13f805501f602124acce471cb923f648d88fc907b0e8436d8c7316921b3a291c523107a14a246dc8db031e0c0c6ac43158ace0c52031c06312b1211603188449343018c4d0458180c6160238fc0630e3d242e031890a8433018c10c439780c60e5a2b0c0630ac10e560318394878f018c1e341f980c607e2244c0630911045e03181168bbb018c2ee4c5d80c63f6223dc06308f5316e0318e8c98b3018c81248a180c62282012c0630049002e031800a8177018c05d4c5780c646ca62ac063223d314e03191ae98a3018c7e34c4f80c63c5a626c06320ed312e0318cbc9893018c86e4c4780c645fa45fc063117d31160318f94874f018c1d348d980c62362445c0631115310e03191588faf018c3eb4c4180c6424a3d6c0630f591f6e03187da984b018c72f4c1580c644a2608c0631bd10e7e031839e981f018c8814c0b80c643b2254c0630951301603190f697eb018c7604bf380c630925e6c0631bb12f260318fc08c33018c30c4bc380c6409a5d7c063175d2e160318fa083bb018c0ee4b7380c63c2a5aac0631c092bb60318f0c81c3018c070403780c600da264c06309912b3e1d68f5a923704bc095891a958f391c1a04ac58ace23b47ce852c9587018c0578b6f219e222c0db44938d06124a290c38b015e433c0db844b0a41124e03183a309252af605782a4841b00c41064aab8d0a144a52ac12500050dfe1bf8fec90df159c811431598e619141bc8e09031a062c18a414d8a221a040a68f9121111e363c685928677018c19d43f7851a1514057886f07e60fdc23b486f80c60dfc3eb803706d6450a268c06310de3f5c14684d094a7018c09d9104915737340b3406380c622aa51bc53f1fb910061f28400846308c4153431b946e0c6a06ac13f01aa195c8bc4a518a6a3fca523c37f216529063cc86fd10f928f68e58514946f195c27645638ac6422251ac22301a928ce1768f8a94571b5c7bb441f8716107a05bc0b700f5288e09f838922f2195c18c46e580be38e22c0c379074236a42c045d98dca30ec2ec8dc09033096c8d446e58dca206461a4a1f8abe23a46b84a1b8a8a11e24dccf6f009d26860498c04932f265c64080ef18f1265e07380e91ad126561be82a6930702240478c6a92ff0df41b7481b8cd2206a4acc4c909d9134626984d1006d255607f83cd05d11cde39b814b0b9925463058f80929f16642564931a38e3052493c07d0fe200f4000445d89321172492c7e51f36) (ReplayFast.packedGroup 6 0xe561ca84228f671f843d0cde9140d1b263648ad68f2731446028bc681ef473420687da80b31dac8e6840d0a8244dc6eb805900c646ac05880cd01ee118c71944e1898a13841f8852e8e7f1d9c2ee8c54859f0b3c36743bb9a9a18a41dd46bf8ed610348d5823300c514868308815024a148231ec0ed00f516c62b38d2c8b4310345284525981e0c62270c4c52226186a25cc4090f2504ee51191d5081604ea1e3c8fb0a490e2609e813718a10ad6327876e845f2dbc60a90e082ff17f4345817f14b21a4c3fa87ff0e961e3c15a899f13220efc1c689e505aa0df41178227054e02641c3835d00063be440b4387801e089c3d942b582fe27940bf8a8714b217f434987ff0f1e089c1df82d5070d0ac60948e64845f05fc5434181855e228a0bfc17f0bfa19ac34687f50eea0ad40c0822f0b6207cc05a83890562329c70e42b1878e17f433589f9056212e4489873f13110f1e261850505610e266b78a10856319842fe866b0d1a1ffc3c787fd0fa235bc1de838d140a28442c782f51052151c72a8e3b1f4908be0c082b506fa08bc11182b10bfa19ac34687ff0f1e000c1df83bd05aa0e34153881700ae37fa158c17f0a0a06040f6422f86fa060415a85fd0cd61a343ff878f0fea1dd4345835d03e63de410883bf05aa08bc00787b2845f17f4335868d0fea1dd452a4181856a17f4335868d0fe6376c3fa87b702fe060411780b511ea281c11580290b4218f40019005024a418459c9115166908be0c085fd0cd61a343fa877502fe07cc47a890883030ad42fe866b0d1a1fcc6ed87f50f6e1a2c27082b1016a088c35f83890c7a0436086822f000606041e346bf8562088c05a84e102fe0ad42fe866b0d1a1fcc6ed88770b422d1c88a8b4e8c7b1e8458a42b189c20df415a85fd0cd61a343ff878f0fea1dd4345835d03e63de410882b10cba003c3d982d5077614548e58b191bbe25f2158c5fd0cd61a343fa8775056a07cc3ff878f0561138651a854302fe0df415a85fd0cd61a343ff878f0fea1dd434581f31916394409285050d7e2bf47bb88fd0dc50ad64f489350bfa19ac34687f50eea18f44d1906503e61edc0bf868b06fa088c553891b153632240958aa109c20ff47fb8deb0b9a09dc32a82a7056a015c0a281132276145248dc22307962a623bece3d1ca918f64f4891b04462a9c31e8a990efa384248dc17f126a17f4335868d0fea1dd40f98aa71ca23a2c54c81251fd62a6a484c9131bbe27e22d0c5a11eb523f634088fc8b431684708438981aa0e2432e8a3c91fb130c1928ce30826102c61248f58a0a00a246fc50503d922762518af4907315f448447fba3c210e461047a1a22a2c623bec277083d19a66e9827c8c7b237c3d04601923623f44c6417f82fe3a1227bc2c104a50e1e20f8a6485633de41088cd682ff05fc1588a8713ca2274192840d14c90c96113820f8a8617348b88f5f0b6a04f4702417f870e27b41c382b1041e19a42fe868d0d1613dc1ae81f3064a049450589fd084e05fc0ac891289ef281c06ac22b01a90e1e1c382b1159a20e455b4387841e0e1c33485fd0d1a1fcc3df877d0d1624d48618a9f155a109c72784f709f20e3431e85470c02183c35a8ab10da61b6428947b3853e0a9c6e988f4870f0ac410786690bfa1a343ff878f0fea1dd43458a3506ba07cc7bc8e51042204946358b0115d2109c0bf8159129105fe3f987bf09ee12e4679816902d6046c0bf42b185620e1c10786690bfa1a343fa87750b6207ca1e5cfdb239a0f2a1c3c2b1070e08ac43689f11fb60f2e1e5876a870f0ac4503431b928a2b9c6708aee85631a2c289831b0562089c10786690bfa1a343fd87b303e60e1c52d899f151624bc8b28a77084e3adc548863f17b50e1e19281250ed6252441089ac86370ac4345831b0a2503061c39083078e173432a80c08637089c29d831b072b102c20984eb07290c6e1c39083078e050418d42b1841e19a42fe868d0fea1dd41588a8714ab272c4bb906503e50ac654382230bfa25dc5918a550561303e32b8c0e89a3418c77643ab8756354a23dcff508f5122683684d081af00b424440d581ae03524c1c6511d8103568ea80d486ff14e41bf4955858625522cfc1010b3d200e2da8e528ac3022c4c144c7898e200a1a8c4e50ac104861a881209823031462646f380d21bca46cd15511b10f6607583d8875f036c1d7471d8c0a1c721cac8df0729208633588208913007c2444c0b888e46925a4d1d118a50f1e46f83c694eb46e462b49299b52311209dcc110275206e3038ebe841f3a141078a070c0e3aca2d8cce91311083e34585130cbe14ec2d68fba83b336346cb84351b3d03c61be892881af475460540b59df6088c330868b1fea0bd40018ca3016a04fc16d8abd026a0fdc62e8510816b3bec1c380d71946198434585b10169029e0538bec816b3bec11180d71946000c6f482ab001e1a2c10780f10a7a14dc59e8b11169e02d459840f185ea3fd41c3866101e21b8c0ec881b13630084056805f1bad206e34281450066044c66580dd19ce169c311847283b30764056805f0b4e11e2107c003024a17f440d868f0fea1edc4bb89b114ea2c420ecc1450066044c8bd81d918ad035e77d8ca30446000c17a8ff5070e003c330908302822d6c5a485dd0cb2083c331867f158e17f41c3891d0d1e)) (q (ReplayFast.packedGroup 6 0x16e668a90a48b431b8471c45838bc6268a292ce7706f511ce1068206879700b401785bc87931a0c06d83b519fd0e9632986810a050dee7068f7e86df20e462442f58db60e948b340598b42016216dd06113f10aae2a288ce81630444892400380060bd41e4897c80070dec0018e7505560dba001c00301622d32115ce4d20e1000e001837b05b608ac7488514845708ac1e54469884e33ca229cd971b1a1fec0ec436f816228221accbf10c390d2e06280848283050456641d78a56075c03642f389321b3216dcafd01621f8458142cf899e1df2148c253059a0b3a118cf3d044739dc2de41d583961b4209dcf510da102c600280b1055605fa078c943126d02c6503822b01e20d2c70840819bae015c04080b108e6033469b41358d021442086ca2306e103c6002817e81ab42345f240c181b60a441b74003800a05fc229835916ae00140bf845306b203042c186e7044608ac16d8ff5000604d462880d505ea0dec33085cd027603c42348a53046239dc0d3866306e20e3435c880b0f6e043458b413b800a114c1ac82f2818300140bf845306b22d5c29282230456000c17a837b000a05fc22983590b06030402f813b081a2c0a078c28d01e104ee0bf8dff06e20e3409d8c0710261e3c83f8a8e827705fc5a940c1800a05fc2298359044608ac09d80c1141d04ee09d8deb044504ee111822b0006114c1bd800506b20bd40ea827705e6173411886530c9a015c6ff813b0a21160e8e982228a4b0014229817f06b22aba111c00508a60d641ba40f184460bd400280f105ba3c7a0eacf91199607541b8437582fe2d321b7c36f03a20dd227bc6850a2113360818f75216a0ba223dc38f16a111de81e831688b7305470144599c9611da229ce1104560bd48058a0687f7037c6f04395a13e1faa1c0ccbf16310d5e0bf8b0286ab096447d4343a3b6111c61e8c32863b46b414f4319809e19a218bc28709ee0a0a188caf915710bde2998ef285e705fc50742898cf22aaa114caad07f5086e06f8e82830703ec153413b999644c4281413981b603241744117835611da036d1230a5500660c184590f59001600c800507020d540f386c3010a014418e401986aa00647088223005100663d080050cc241d4718822b1426194432a82f700da014473f840b0b9900161c086610032001429f86e10d61001608b83570d1200641aa88bd0cc2001428a86df051206bc2a94117803228dc83a813900320d541c0822904460b8401a8ef7022d04e650387e100320d54503813b0a29045e2c18514816b24c46774019816a0aac05a88bb016a22941ab868906aa0bcc00c811706860014330825b0a0a116c2d5842313d5045e1c0835705e6141445140b5816a088c00c835506ae0e040ef8ab1022e0c6432b86510bcd045e00c813910da02d402e838106aa1b840ef8ab106ae1424115821b022e0c4430685d886231a142f3413982720d548954139816a09b400c822b00ba0d5c28281450066106c52a8acc816b00641aa835720de194432b8381063a3a042f3401982721f841aa8139016a281c1c08dab0446318c0538018827304e41558139070239d450341418c1a23ea09cc515016a0d541ab838120ea149437d813902820c44115821b17ea183451a82df05ce268c4918df302ca316c717864d09990c461c0835520ea14941ab84c320de0f2c32a82f7181e2b3430683fb146a114c1ed414188f60d5a05ac35506ae0e040a088a505e61a2405a850720f2228c80142f987a60c4205ac141070239d405a860d028200141c08e75055612b417c89ea816b22941ab8e67016a23c20a0c31706aa05041ab8507095a1f841118415072627aa18bc3551c2105060a0851485f32a441ed414186aa050416f82f9062e0e5411584ad0e290e56837828305ee094a18bd075072a183217cc4ad05f20c5c8e9841513450c5e25683550c0e105450542f9a0ea05041aa8357070216e440882f905ee3bc4010831704aa09b445f431787020d54256831d09d6226c50543118d9236920a0c51506aa44ac1aa814105ee0c4413e8317123e094a18bc14106aa0c4414384ad0c0e2b342758392828304e40a0907506aa0d5c1c083171c622d6c10d860d14692ac6740916102c92ab66b6803308c12a46275916a947b28f45fb4a8b8066106a53bc5430a8a105252ac5ab07b528f668484431a0128d62ec83d50dc2247a511ce470679250e251894288b3116407049fd93fa30023d9c16f19e50d5e3d983570a763f72505c39315990d5e28983570f651c5647d8acc8baf14ec70c45d58e2a128c57245d38ba617542eb8d988ba734fc2e98d488b071b7c28d858293fb34fc21e8d4293470f6c566499180be106a4c6c5a71d0d1ece3d9851092fb1f84503491f8196036c0f5475f957e1d7c48f8ac8923700f401d80008bb30a1416683e087b70f6c2ec45838b060f82211c4231236111c2208c16923730842218d8c91f73a6448d4393872623ec8808c1c8a4b13ac2038524872b0e04509822b072a3fda49ac40d095924be0fa86c12331246e6108d9f087a365a2dcc6550b7216ec5638318921314cc56248fd8c0a41ea47dd0db086a305a451c317063201746fc4829858a187240bcd991a92175c6d243958b8a3a7c837435786ae1b7c1c083948fb7385c67644239b3e30742228d88872b3b741ca891d13e1) (ReplayFast.packedGroup 6 0x141456042cb8cf22b1a151c3a106f21b3c6398cff1052032c16582a31112165a347c12d110e199e3ba87b706161904804434b80360d2a119c68f1d86199c569421f8466087c01b47c7923601ea3afc2ad22391b2e8e187c68d5f306c60f851917f1179e05786cb098a1afc8d58e068bab1ca437884f10916264c1a2420d841a3832270c1cb039a35c2264d09f21f231ec3104423957206da1e4c01d1515092e84f8cec848f0b0c42f4223998a32a20ebc2ad15fd031e36b8450816302c406388d88163031c289850f0446114430486a703ae091c40f80b0848f114435486a70c1219f417e89bd09da09fc498803305fe3ba47cb8e4705260a148088f0f1e2203347d44223818e144c4de867d0a1e091c111824b0a1e3c948bc4223848e144c33e80c70446387c028823918f1088e78785130cfa281c11186a70d5e1a8c13c8273054d088e289850f137a19f417e865b09da0bec111902a848f2b9c06385130cfa143c5a88247049704dc17d9124848f150c4de824b07162564123424b8a8628dc13e81390bc1091e8ba902a818f093c1258ae70a26281c06386d71152098412d909f03da0e2c15383c91709031e289867d048e1a8c3548bdb049e091c2878abf095a2b9c5a884c90c92139421180c715911326289850f0cfa1a8c35486a712b2175426280c6848f143c5738abf04ce098412d81ed09c2091c09e84c9018e2b9c1278abf04ce098412d81ed09c212b43248b3489c3143c1c5854312b2175452882a7034613822eac4ad0afe2c540da90cd0ebe17542f34abf8496091c5738abf16a12f6e12f82591df92afe28785130cfa196c5ed813d026e192455f803697b7143c2dd84c7081e30925a8cae703d92d2635486a7036e071c6de4b3587262b2258ac57f095a03c434e8d9c8cd31a0c1d1866920a9008e0118b05881a173a580c76b00452bfe360911c80db14e403646318c9e18c257cc7fb15fd2bbe24d85f895d334fc2458d4495cf04842888ebb0242144a572ccb5196210d46594ac98afe0f4c364875f1b452b1e30286a2958b125c2c24ac38dc63dda55fd0cf05f63d9a1acc35916fd1e968a2803704662f223bbc54b0eee4182313c6270f492ae60e385e093d71a244f545cb8cda172a558c65b0dae379a267c2ff099d2aae33e86dd0d451f163e28cde95331b744a843438686370a548c54d0b19295613088d88b1b16348068cde871339641c44a478b7e0e22522c67d0c0a39e251bc67d0a0e0bf44de823711a240ca51ac611169d11d660a847481631a1c05841fd86fa07f2511ce41033d284e4e7812f162d112e8238ece85af2dbc87083fd08960b5a22cc4590959282e27e8338840b331c34482048223093c0018111205a052414149eb85fe454a0aac163039a05547f4412185f60e6c1bc8120939b08e426344619ece1182372c543027a1b948bc49c785c228224d6ce4700d9075e12789ad1c8e075c4dec67d0cb618c632986570c6126b61278fac82230bfc088893691b31a0c46c4989a1f23d5a4a1c535128525f6105831c928713140364937849e3e5a058c0b11f2d1f1e17d873e899f133c3e34027851a009a498c65f103e3162480c01b005e106c8ab48d9875a20d2467c39b10690bf601882fd048e449245fc055083522f62a280ab18191fc676887f08aef13142bb915a85e707e417948bb81fa39aa452c9890efa27e2451c033031d21b612785bc9027204c522466b939a2a2433582ed1d6e25e2409c96f138e419454047fb81822bf23b2c34f049e1d9486a920a8fc30b9c16f905301c11e865188e5114d50066017801889c314d427045bb87162b0a016c01f005909462dd825087a300c41e84351826e0d4235ec0031e5d0fde2a08c1086070c0c68b433b9a0e3d2a172c09507ed00b6016833a83ff06440ff40c7948e031a158c9771fde2c42107c385218103064de802385ca030415880230d7a27c43d08ceb1eee083c209840b071604c414687ac80471af415880c105ca1e842a1802300511e8634586bd0a29008e32e82fb00463eec107841308161eb42db828d228d1d5e17d8e0906e11af615889f10a7e16b474442b18182000c4f881f316020df4333894915320ac44d645638a6a0634270455986fa0eb45a485588713194c1c49178821b1a2408642358826102c3c940c1846a0302102c2fb06f20e6c48082050219094617e8250818303042b187e113e1158e06082e513e20e0c153839b069e1ebc3ab837722e1030617280c1070a27c415381a31e950306060868b0ac61432334d0d524160cf22b1c0c105ca0de47a586bd054e03cc08f40c183ca03021fcc1610ac503061fc82e50cba173c2e686550c9a16dc370837907360b2406085a10b7209941f043f983ca0fe44f840c185f60de414b8f4b018245f21fcc3830eae0a9a1c3c38b05c20e1a172ca650cd21e844f8817f05ca0fe23f0cf770122083c20584130f5a0a3437747ad97e6150c01b84eb07a10fe633585fd0cba0fe434787f31bb6003c57b8af1160238b458243f99c3606cc63142e593e219a40bf853905ca0e2c0c483f90b9a1b94270841707e623623d0c6690f4205fa1b7c4bf06dd1e8632e8e368efb04bc82f8cfb0d191c562b9905c8cd317f400186930fea1dd433446fb89ce386a366ce25105519a60f989ad14ca41944a445e789462bea2ecc6af054d))) (q (q (ReplayFast.packedGroup 6 0x2425680f11a85001e27781ad1a7e00ec0048c01000e350c237846518e2350403c843f1a8e145402f869b021e44fa003c0091a7e13bc5ea8e1301da10f423f81ad00be00ec00381450f4606ac38387f918e1001e0d68d3f00be00ec0048101105e10ac6a083e3000e3fec60a899100f631c42db86ff022e1c2c686809d02ba06446fc8ce4835b06bc01d83c90a2a04045c9867b22d206b20d7c03b0a1d06b686b85bf0b860a0a08bc11303422fbc0028736807700ec6a184eb1a7a045c26b8009020245a46008041136e1bfc3a98404822f04042219169180100ee01d84ac821b00242bf869d1a8901e678387f8808f1fe403d8c7101d60a6469a403b8a8213ac6768491022e385a004c101008e350c2d580790322011c6a185ab021a06840d681af1a1a0ddc69e800918e2071c600803b01ca011c6a181011be612d46a284910fe10dde2d584eb0a2a320c125410d808e350c2d581c7180232840b78ce5101e0ddc1c281c7180232840b78ce50012011c6a183e7036e04347c843e788da12b21efcae702d50dde0238d43172605462d58150838f011c6a1810117263c448f085ab015605460ad81510a29056e2d5824b095a1b7c84c40ab8b5601e649181ea8013011c6a18079038e02ac0048ded180100260238d43038e119c6a0815b00f2068c68681ab194204240d98191172605bc672880f0eaa13ec2a98f691a8a34ec69a84870a320abc0758008838f056c02384ad1a85056e03c81b1008e350c5c985a680f3011c6a181010e363c3c6008065008e350c3ee8d3d0372071c0e681cb039234346a28d3b19ca022c0b78ca105320ddc69a846701d60abc6a083e7090e1c5c21640478202011c1ef807902b6300402787590a7a1f7c17081ec82b701e41ef810102b616940f5415b80f20f7c02381cb0392100467281ed02de1ebc7bd8ca080f304041ef80790802056c0f44401808e3c3c69f81c919ca07346a284f107be011c24f8c0113fa05bc2d68ca106ee1fa46ea8597028d056e03c858b07be34fc23f8047093e04045c981df030230044fe80ed02b61fa47ea8ca1003a016c0b784a71a7a33943d883e502ce3a6c277842a82b72e4c08083df00f2077c0ad418182b61d6203cc3df1a7e01ac023810103d607b40dc81c7039a072c1dc8d0d1a8a34ec04580791eaa060469a40799a7e04041ef81eb039233940e68d4509e2071c686808b039634ec0dc8e1703da247c23f806b008e127c5c98c0113fa03b40b78ca10fd23dec70d8d350c5e0abc6a48e9d0c423a6c03c43df9a7e11fc023849f020206ac0d181b3194234341ef8c0113fa05bc01e8ce5039210040f88755090513ee0e48ed90a02157c08e866909f51d5608081c903e206fc0de8d451a763b64280855f0746047427dc9ad0afd120e600808b1726154c7b48d3b1a6a0abc90e4401808e06c40d9848287bf3c3c023c0471a7a100427d8ce507be071c68681cd1a8a037424f8d3f13fa13c44838d4107e2410c56044fb808e3c9469e43df808e34f427d840119ca04045c98213180205bc65083df03d23d142f043df8202011c69e840119ca084c600816f194213ac1ef81e513250f7e27d83df080233945c98101008e34f41098c0102de328480a81ea89072e4c7804401808e34f427d87551e4a300424f89fd18e207240b3802b09060404200475598e2011c69e849f0202084c600850113fa2ba40e4840089f7011c69e8f25008e34f4142827d0b8a300410b800318e204043248ca102de33940e48d3f08fe100601d92030dfe1c2c074809d17d206442c581ea842f127c080821313f9011e0238053886a34fa023c04718021f54638404798e22b4c00d805300a2346c65084011a8e011c080901109061e543aa879709f6085c202479581d21c343d88bc5094e06440c9858b02da3432389cb5d19c9100602380e904f234d45e5870d0e263a6c3cb87951a7e11fc20087e5094e135c277858b0a1d2b4e08080848907120c2408d491886351210bc015025a085a492c101042634f472384ef1a7e3c3c4928c709327000c0a347f193263502080c0c9019603345c28c7101f2300408087d58fe21f52080c10101f227f2563c36b1a652afe2808ce495732e0c3584769871a151c3b44a8b8cb61b5c84c4a378cba3792510c39b07c126961e98da49273089c06047699cf6201a300c4e103e1179e4018e71179113de33c84f68b3f180449c89a502522882091cca7091a2684789812289a70df432e82270b3e173c26981150e6207b2269c38305c2134a2cfc60b06fa1cc448e851489a71ac423882a688130a3401b418789461da208ac1150cba0e2c2d68de4822b352c2a29051213e061c08a8ab10812118c2f38514881302bc2a2803500660084204822f151a116208acd4b0cba04543719098822b352c84f81870c16200c08a4187a1c2040451b41158a8a41440c38d4b213e045423141878c161e9208acd4b213e02bc2a2838b0cba061c2698643036e434c2cf81cd022a19ec5b785e10cb2170c20f4a37896a4382051c38b01462fb2511c12914464192313c5c5082918962a686250c4d26f600181f293270f9c2168e0f0139194e3298655024524c6275913e9237138c20d43878a2e15fa086c39b06f20bec08688ce851f152c1474319801e1bbc5fd82e1044e0e1c18c4829870a197436d8de48b2f) (ReplayFast.packedGroup 6 0x16d4738410f873e0ea40bf410d8b3e112421388fe820b3354669844717bd040689685c881db0bec2dc40e78cda346205fc0310fad02de2e9889e816719742fb40ad9c8e15ac7c440ab86fa0a9c11080ad081102760f381df05ea13d4070407f91d204ea03dc12b0252285203cc115127101b61bc828b073a0dca035c0570226069c0a14053897a1482025c2b1137901260e5918280870e3c68c401383ba00462b3886f05a21dba006c0cf03a6194c01b400981960b142f84007800e2e4c024804300123c440a84009808601240c880110392001c65081011726300401e800920fa16ac749817921a20ee46a4800d002631c4025846d013a13ec0db85530e1235147c88d3b0f020c7c0e2404b9eda010a009c5ab00f1003607280be8013001c650803d002600346a08d3f00124672021c0131a7e00346a08007194200246a1804b105e1e8c3838043180200f431e40438092064402180b2809701240c8804318e206c40d981a313fa1bd46fd40498026004469f800d1a82001c65080090096350c0248dfd180227f401e80ed00a501260258d43002207240068007194204045c9858b009201ac638804303262494686406b809e060423889b88093012c6a1800d1a8234fc2428c0113fa0122025c5ab0022072408081ea8093001c6508009007a03b40a2807a8027004c27780110392001c0808b5d0056047408d83df0245004e2778011039200346a08007194200240c88013180200f45ae80e71c8e04740b58d0d009216742d58d451a8627f40df851901da21c2024c10103e219a4036810c802713bc00881c90202333c0b340119a7e04046728011002613bc2788d451e3a06447878101172602ac6384013801a350469f83e9090a01fc0068d411a7e339400983e9090a10cc00880071942041c035808f001204041a2815d22da35146868d3b01262d542e98d4704e6346c024844f0f56005c0fb8ac6802700346a083e9090a012c3cd401199ca34fc0068d41000e32840048c01007a004400980b7105d004e0038ca119ca041c0068d411a7e0fa4242800913fa004c6a2834500ff1cac025c7a9089d00460088c0119ca34fc27784f11a8a012c79389fc8097001c650803d001a350469f83e9090a00240258d4301da01ec37e8791089d012e69f800d1a82002470081050a2e11bc3f18c710f563aa43fc4011800e3284600803d19ca041c0068d411a7e12140048d3d20fa00440258d4509de043c6a18e010a2e1f8c3d58ea900fd043e0068d41001226dc37e879123fd04162ce810121e1012e0258f43016f1e7c3d18e130e0e02dc89340bf98e201e623784ac802704046fa400d8202004c638800d0922119c1f5400d9a8634fc004800d1a7a02fc60089b70dfa1bc475480ed00ca01e408082c7020a339472381c902d63434045810f037e06f46a28d3b092e07e41d987ea821f11fc04b81011d3a0aa407084990c263522082c47f00f2039c004800d1a7a02fc60089b70dfa1ca475480ed00ca04041a28d450b3a1cbc0fc8d0d0552022c0dd8e9c81cf001c6508105020e1c4a03cc00d1a7a002403c86fd136e02fc600407989de003403c8d3c817f004c059cf0f18e1004e0068d3d000e328400984ef016634fc05f8d43008603a43f2847f086a06440c98e9b1a1a1ec42f7816c817f12440d640b38026026460080e5180213bc0068d3d000e32840048d3f20fa1f1c37e86f10e523d0c05f8ae9224e2afa009cb930202001c65080131a1a064c055c0430b56144c0ad80aa802702240068d3d000e32840048e4719ca041c1228d450386004c44582a91a7e2ba41a284f10e661c643d180e501ce3d0c6008d35086e09e46a340139c8e33941228d45000e3284083800d1a7a00246a18d3f086a11fc008c34509e21ccc3d18f42801b001c6508009002231c40068d3f0026350c02180e9032634347928c0113fa1f1c37e8e4719ca17541228d448023016c080846b0166412c1f884171eee00446a184910b5212ba008c10108d6412c02d80b307e2105c1e784d7000e32840878c01007a064469f8097001210f4076807b0dfe1c8c3768133020a004410f82151a3506b62d58cec80a73c1c03d404781ca43f2021c0531802001c65080430012011a029c10f1a8634f40298d431a7a001c65080431a7e2f14386879707ca100a006c00d1a86004e23281ac801b00340878c00801b03a410b80071942010c004807b0dfe1c2c0068d0d03260272006c4ef1a7e085c0748009000e3284021807b08fe1bf4378842b002606bc67281cf0a02351427e806b0112025c0808f91038e1264070800b0552003469d41c79a7e11fc2778009000e328402180e900f61bf4378843100d602246a485d31a8e071c69d82bd0019071e5c983390b7e2b320d7c00917aa384c04b8007194204048b683451a7635140fc8b55058635243178d34835b124408084b0822f014401dc0030285001e080800722d230042c58d3f022e350c4fe847f01da129c01d87b0828b48c438341178b56001a023c9fd008d043e0808212808f1fe40728f58807730040048e94800f00ec0048101000e34f48b48c010a1e13bc0238d43136e1bf403cc6f10fca34fa023c0790076143c27780071a7a04048b48c01008234fc02386fd0de23d0c7938ae8808f00240234079820245a483e80078076143c0808213000e)) (q (ReplayFast.packedGroup 6 0x141409182991f7a13b402b8c63132a295437142998a0e1a9c2a0816d1605096e1be822720ae0bec5e385b50f2605847f3825b0a82150c274831d06d6133a12dc2fb098602cc5e385b506fa089c82b87930a0a05847f389eb0306141c7de825b04c2173c0118b0509d60c4425681b512f5096e11390570b6a16dc1438a470736156437142478b7a0dec00f897c848b0d24229423d9d4613b2119c3490c1a0be20c1cf0f030602120f7c689059215a40f74217869e3f9a0fdc6c50dc507e64fc8fef122507de013802883e30e8c1a791bc83d32d345818115141d078e42b81e283cf01243d741e396fa1ac20eec0cb1db5075620d805b054d01a60348fae80f723e403d899b025a262a0e7c031003a38f462541c7975e242a0e2c9cd010106fe36c856f03a906f606985dd15dd06ce16282468363138474941af89c236f20d4c38b035106b61ee81ec834f128c2c6419380060d720c6c3530006141c05841558d0615cc2658e7d1d960bec1d686d510121a94354897f1ab1052e0ad8acc822713042aa87c50ce5039629f8e88817f230472840bd87e6246a05cc1cb02a901f632f85d680234734008402d806200b2037c02b07a101060948198802b296c56680bf002a01bc56a804113da003c20683fd1cf608cc3fa87b70eea2aec76289a680df02fc020811513d901064f6822701822b5200acacd14b603942d980bf0d920f4c05e85cf00de005413382651846363c69480eb009a01f437f875308060f946cc4015802a010413d80071a521d7c3608f0f190901065ff8c2f18121d7c026875b0ea6100c1f28c36802b03ac00a8d511a3e013403e86ff0ea6100c1f28d5a802b0ab405c8d2f0082005443e40b9807e29043af406f8bf62b342d9806f04ee09ec1328d21182634e405c87e70fee08cc56a40b9817218da037c5fb0c9a35ac130806f119e0e34089823318c21ffc64e8a9682272b6454a80e716a502f62d983d30d9202fc11385c1017a044c6d28d6b1cf6095440b8b52822709a412b8d7b1cf635dc5a940bd87a61b24089826f04ae27bc73d82331b7230fc6af87f5008221f415687750dfa07ec05e41139b4a39ec4f740e5959a17342e3860704da09c412d82730d920f4c0038c231ad6363c020887d055a005637e86ff0f321d4c11e8015080502fe1a98a450c162a643648141031a173c05f85071cbe2c142b18ac8817f02fc4a8860b031a17242e7835305f61aa489a8a450d9205041e9830501ca38a408a8147017e2544305818d0b9e0d4c17d86a9226a291436483d3028217240728e29022a0c140c940e587fa34a46288e430072016c02f8055190a32ec611830701ca3b5455940bf92a2182c0c685cf06a60bec3548a450d920f4c81e8a99060a00a481f80bf0226052c0c9411380520f4c36483050226064e2cf8cba817f1b240a085071cbe02fc564418d844e27b20c0ce7b0d2505e6108812515962c020b6c22709a603020aec34f1f65056e17086ef044e22b2029c7b70f92014a098c4c50a8215dc32f837d03fa04c4750818d03160a2c1fb80e0829b19e430290b8828322a44d2413b869e093c6ec411f85c20e0c7a5839b069e0f8463186e101e6068c08f41058b56092a07fca3d02de33642218cc881c7200c3d2409f82de3082009c6a1196900462a086be80171b642b3800b085e027c008865f0c360d8c6f1401180220c542b386d91d9605fa008c0e30026000c07f8881062a004c00585670db210bc04f88ed0022000c70a836306ba2df46f140ff8026132c288409f80260c5470a83568023002c268800b002216cc001867f130638ac0a340118a66159c8bd8003001616c4498809f01c6260c0a1814700a2197c26280110b05038e268800a813f14cc2b380030fda14b40c481468023000c00585b10c2e159c36c842f20c623b40e884a9200e0042009c013018e002a009c00b09ea14cc2b386d9085e004c0a089088027002c29986d90ace16c4285906309ea185c09d80e101fe19fc009842f072e2e1407c89830a12196c0a68a1f10621a840018ef301c61acc2c58fbb0bce2b341ed83431e8200e471385ed1222145c47b800101aa027c384873d0f221f3c082852702b6070c2ad815309e205f464c415b992e111c5e741059b7604142ae87e3038632520a0c3631aa904ee36c85330761045e2ff89c8802308e4769400ba0c6159c36c85330016045c0f181a111da14b4327801105e6004a08bc5330ace056c340864d001638540a6800322f6045c18a85ab06ba051c498813b072605040a28ac114ba289449e83671351056e18a801110de329c30e414d8a16264a072c0e51eb2249a005ce15029a002c2b38d71062a0dd2005c14d02b6159c00580cb019a03e41ac831500060d7430683d48017072c18a90630ace05b40ae800a82db072c18a817882b70c5483180ff02b6072c5d7816d02f321bc27f81e882db072c18a856702bb126444b81e882b703fc2b386d90a661dbc369864f058a14a424c815c829b19742b386d90a66053429685290c9e1b441b18e38829b056c18a886f0c9e23b40b6814d1ac629420b6c189194d05362b3815b16fe14cc0a6415b8932056c30e415da0c6159c4d0800b056a23b20adc0cb0022193c476831501b606240f44151869a33820a2cfdb018104ee262852b14a240e46ba41358cee04d2091c5cf0b8e) (ReplayFast.packedGroup 6 0x1b7c32d9173011221e44488a23041e216201ac51b11cd008632f8514803302cc010854306fa00640db80af001a00d418c80210a860df400c81b7015e2bf201ac3dd1eed006627585050a86006454680a8803304dc28384c306fa00843728035003223c401d40198a0e141401a8311095a13ac1be85430042130c3728ea3027e04dc09280ad001a00bc00c805b07a600dc3738dcf0e3e0d2202dc02f0d0a177411440198032064c1c9805a803307840368018806b141425680bb005e0084275837d09861b9475181370a0e00d45ad803707b62ada01ac021001a05fc0f0806d0176006401780350986194432a8aad06a102ee261837d00421b942a1800d0cbe05fc1be8553179902a6057845916dd016e54a8ad914ba1bdc5124037864a1832019c10308b100860d084c322f200dc1fa8021006602cc282800d1f2202b402d80a9051238bc0e9881106d206241b685851d6206f48e482e104ca08847d940a980b600dc26191790042102c0598507001a18340f081a305c20a846e98e4880b7130c8bc803707ea102c1f884c70166141c282800d1f2202b417080a91256016a054cf91051238bc0e9881103123ac440c405b895a18341a48acd01aa016c47d8257113a372c6e08c3b1af234246ae808f090a00f4075816f07b220744bc81c3100d016e2568311187634240b7894a806f02cc049854306fa130c32f8185006e377405780bb1ed2016a01bc18501661414049854306fa130c32f80f3015204c401b821f051a07dc1e1829e81e702cc170818501260df410c82a68167141c2828ac3015b141c037c00d06fa01bc0bf86db123a1fec113800d00de05fc1be8ee080df07a403740a1844e2652037c06f00360df446f86db0d0241742b9857d0af608941d780e10142318a037c37d11be1b6c48e85050986197c037905d0742253c8c781eb230603cc8db8573040220945fd80a3015a245437d8c40815b1a040c7836d0066073c7748582814724a4451837280df237c340858080b73b5c1534051861a07ca01dc03717e6461a006c00d0166141c17d868906fa130c32f803b003e016c5e38525079645e41a784930c1a014202dc01f0076003405982fb0d12130c32f8bc71c1a1494781850522f2433c02d8ea3213e20141ed8ab480b702cc01d85070c1901461228232803f237c01d8005001a02cc17d86890986197c5e385250a3a0df426184ed0d4e007a01dc00d044a093c26182fb0cbe1d9c1be803b123a014402d865f0d120bec0b083470a8227ac1e088de80b7150417d813700dd014601d854105f62d6c2829050807702cc57e401f869e0b84510400d807604ec00f800d0a0e0c843fd8b02801b139c1be905700760bec00f86890986197c006829f054e016c30c824f00a100361be90570cbe028c358803b052a094405983cf00b603d405682fb003e141428386890986197c5e387670c3210640b0846f015e048c09e8143001a3bfc2f9414385f6445c5e3413d83de1272091c6890bd6140c85b86e28147130c00f837d20ae02b401d82fb0a0a141c32f8e21178e1d9c35880a30dc607f419483a50daa05840b1892107ee1852051c0a3049e17ca051c5eb00a21b8c11d861503fa39f4051818e815b00ec1be801f0166141c82b80ad053e048c57c41319bde45e2091c2fb178e179434484c30cbe0c8415d861904ee27aa056c37d20ae00ec17d8bc70bca130c0598507003e01445ad82bb15f101463448161099e0dac1a3403b8166141c30680b3159a00ec00f83210986197c34484c701660bec5e385bd041638842378abd06fa247415d81830a0a06b447d403b86fa007c28280b30986197c0289179159a00ec22f898c80a302cc17d86890cbe08c45e3403b81660bec344865f178e08c417d8bc7003e02cc344837d0986197c8bc83db03060084123401f815a007c01080b306fa015c42085bd054e3884145805100be00ec82b86891c5e0eac57689a30bca09dc8ba40ad81660bec34484c30cbe2f1c0568123040e21b2091c2fb178e00ec3449175068e1414283837d0cbe13a435883c104b502b617d8bc700760df4344865f09d21ac40569175068e0f0434482fb068e141428381fb1c5d02b632f837d05f61a240c18f6709d6141405980030472433c0d5837d054e098414c403b89d6048c01d850502c605841be9057015a3d840a180570f3a0a9a056c2fb178e058405986890986197c1978eaf01da429c4bf8535015a082c7b38f030be6117409887ee824700ec282837d016604f42808183024608d48678299895a268a11ac2fb0d12197c11a80af08c108d60b080b306fa130c32f8e2110821b2c1468f02824704f4244403b807604f40b0837d20ae02cc28382fb0986197c39f860c807702cc283812300762be42a089b08077058401d412382c20bec344837d0986197c29a85010a523d9c091814314ea0cac7b041238cbe1a2417d8535098614a47b3861b1c5602cc1be801f00ae16f471082a706d609dc79940b385f60df45e385b50246089c82b80b302c21e4c11a85cf0532015c13b899485330bec5e3822706fa415c0598161046a0e240918eaf065e1a2452880ec81670bec26180b3044e0a645808feb0a0e2c0a14cc2fb0a0a0df411381230a0e1a242748ee71f7a173c132834f068e096e1d686e28247141c1be84c3044e415c12d801d0826)))) (q (q (q (ReplayFast.packedGroup 6 0x35ca047c1ab03021ff43e8808f030a2c3c6b98aba830b000c0c281d303e63fbc48241d38006074679681f2839f0df471a8cfe838b22f411b41858006061403c804a811f023c0d5419383262eaa047c08f036d06f600189d4836f000c0c241ad8a7a24020d5c05b02fd068e5478b29142633c20d0c4730521063e04e805b160502ee05d83da813b19dc85f8afc80b7016c36d816d013906160fc81f282a312840a28541160210340e2409d80b627c4414809d0db60e843678c730cba0de40a888db0af1027600181510d0617f4331868d0fea1edc326805b02c2280404e8211024a051416d409d8bfa1a0c02d800302c227c410888290ed6061202dc05b03b6281c0c7805b02a21b6c1d085fd03c2068c26c809d0da2151c42284b711aa2bd44859080813b05440c7805b013a17f436d81a08347016c04e818f074217f40a886db0336068632286810d26379c3f987bf167a0c6c531419b8da2126c367418f83ca016a04ec1810ffa1f4482a854700b60e14400849303ca163c434405b82a21a2c36d809d00b60e0c0d586810346054404e805b070606ac32889150c8a066c8c7818f003a3ba44c681a083571b6c1d78eee8347247419f850c834337ec4d1419d9ffa075202dc00313ae016c4f089111042261a02dd055033a470402d819b1cf62b341a788fb1e4a07620cec24115cd0276472809d140e000c36d819d070621dc48e8196833b07c40cdc19b0cfe06741d19055105a17a46e285010ec906760d1819d033619fc0a881a106f2463c41e81eb014e017a0d1c003032d06760cd819d0ff606861388cda833b414c345819b0a7a13d41d385110cbe386c503419b8d1618320cbc7fb0422292c7348a86830f17f43fd82111d4a2a1a0c2c8a503e505860f98e6913c905460a8868b001614520a8c00b0d1605442b9851282a314d42914143999a2f742238cd0827f2f9c5ec86b517c504f61a9850b016104ee0118a47028904de4e8877d1631048e29e829a80bf1b6c340837920ba15e41d0871500520ebc2be818f1fc6017a034c1230ee1009e01380688263009c379412f804e1132095c02717a5048e01386e88187009c06140f7804e1e9a00bc027002d03d60138ea681e70c7c00a40eb82b228ea064c1d103a635c205dc6a1072502ce0128c46815b42fc4b340a9938a3cb458640a38db205b2047cacf06fa1b6434183ad1d961d5c388856d0df102365718a61128228cc56e408b81823a5c07b8144811304b4333408789fa12ca038c685217101ae0358d6b0c6a3682035c62b0c5a35a202fc18f003a028a02ed0850b3601ac30d405380a60b5c3ec8fc280b7247c5b9403b884a10a4560402791c6009c3fa874b10d6066c01d8860804f009c34985fd004d00ee08a88b4806b089c08f402780b6009c0018862804f009c01a81ed00b623bc013850b0a1200ec432405b80b6009c01a81ec80b7238c47786dd06fa1cc445a402791de00d481a8026806f04b437b4033825a2c3a013c02900b600dc45a8a8b00e200cc562802680672a2c03885450192037423183f10151009e01b805b116a2a2c1c580710a8a022c044808d004e319463681b705161fbc4d88c6f18d20b9401983b719963a046338e8f18be1ad427888ca806740ac84f8d36804f22d432d9099006e0224046802706d61a7c63a4027804e061401b805b116a2a2c03885450066032c4478abd114202a2019c185006e016c45a838b0a8a00cc5b7822f117a017c211841e80672a2c03885450cb64264232849118b622ec2dd8033083e420402e836d055634dc3c18f67205619e434a869707a901c60478089011a41ac63b856105160dac75a8c87191e37c464686b511e5016e01b8189213e01c4515805a80e3021c0c48561011602340448c65051a0a2c0568003010e0dfc0c485611aae3fe403840ad8a7206241bf8a8b022a115422b8a5300b601c40e68b73189e264473540718a720e2c0c4837f0c8614ac8168657054e2ebc852405b8a0e186c0e68942806f02bc45a4035806a00dc477403b81160224426882710ce08ac7da4037800a142c0458089006e21e441b807110b204840ce8890806f001432d8037007638dc428403b800a00dc01d8071104500ee002803700761ef43bd8ddf00b601c61c28fde80b70484429403b825a3f34284865b0dc2398c462820f10b500de01b874d1c7e1ee40f9812f17d500de04580891f6a07ca01ac05b006e23bc001808b015a02cc01d88370a0e20ec49d84c10a923b3c3e587c30ce600d201dc0b30176023c04580710a3e151c6e88fcf011203ac28788cb0cea415401d885a81d7151c283867b18e6230a038c6df0cb6022c3e587cd0f861d44020851b11ce03ac038850710b2426445740eb811e13042a481510ce604844464071916e01c442d40bb811e21e4283887b030e21ca059c1f3011e022c7d387cb0f723f3436f865b215e04bc4119099106502b636f865b011221fc41f8121112a288c459909910b9016e01b88dd119a02cc463808b024202b444c867718e6151c02d40b3800a141c05981f2815b23840908003113207cc05688c70a0e02ce5878843025a3f32056c08b0aaa016e1808842806f23bc01b88c90a6e20ca01bc0030dbe196c0458089006e2324107853710aa04ac0cb874d1c7e1ee426d8641061621d201dca23112500de001812106f2) (ReplayFast.packedGroup 6 0x23450040cf80121c9a046c08d019e1b841cd815c819f033c59640dd8dc20572067c08d05f60e6c7a58d05042e033c59b805b1672189458e40cf82420232056c129025a26ba046c08d166e02b400180cf131e074451740cf815202b606780ad0bfa03740088125137a234c53f40dd8ff608440018a271d4a2982067c0cf002a180c0de89df130a1b344fa40cf815a000c2fe89df02f22752056ca7d0bfa000c51f89c111a604a44b3408d801202b42858509019e1b7c046853d211d033e0018a3f144e048c4ea40ad819e19ec07780cf0a0e19ec00180ad01ba42fc51f40dd81ba00546b981d30fb2022453440ad819e19ec05640dda17e2702067c0dd019e03b2077d0bf165503b659c8a1f0cee02b459c867701da42fc53e40ed967219dc00a81590a360d6c85f8469165d037600a8003147629cc58d89bb03a62572067c00303e603742a686b30afe143c06780ed025226740ac835b195633da076c54d002a146c0d38968819f033c4a085411191033e2a6866f002a03b44ce81591ca21dcc3df84f9084e033a076c54d0cde0d9c7f286bb0fb20e343a5877503320c2c0bb82eb214a277a06ec00303e626fc53d836712c9034634480ec819f146c4e1402181de164a004c0d10cba196c010860d04f6099c13985d10011008606e80d100e6197432d8f0f1fa60d245dd8bab04de033c01040fb81f605d207ec0fd1be9002606880091e1e2e2c5cd8007125e2dd207dc0890e69037607d80dd01a209bc78780090d5a0a9c32e865b141103ee06e80d100121aac35686a50cbe1984047826f0256050c7518f0f04f60a9c07d8ab88287197c04780d100e619743308e7b162625e45278a89025a05d439d8eb88257183c06e8c61071a034413780f9002a0214787801d04f6098c0958f210c0600245bd8ba117222e640bd8b888257034400486450c960c7c73d876d068d03ee48b89fb025a276a079c0fd0d8d037606e8ba9002a03cc21d8ba681e700245cd80d10cba196c0798baa81bb03440048b9b0cba196c06e80f384e618345c582670ba2001c4978f0f16e9037606880dd1e222e9206ecbab002a10dc5d340d1802a03ec06880cf0012197432d865f01ba2db45b0812b16ce050c1408b5f0c1a07d42e89199125e1d8c5ac87a3083a2da45b5847f07d203ca0a1c0dd019e2db45b4843b232d04ae06780dd16da10d45b440dd819e03740958bb108722eda095c0cf01ba2edc21f8bbf025609c45d4412b8cba196c0678bbf0c1a17445db80d1172e03ec32f8b8f233624bc3b18b790f4610745de83e9090a03ce28884ef08650376068843d172a10f406e8c0b04e22e9a06ec0fb01a2033c004865d0cb60a0413e860d0286174421e80092342466c3ad875d0f321c2c37e8edf1a3a197432d865f0cc20f242478bcb17022ddc0b7841d0a222e1c5da85011d5e11f45dc812b1759034606780d101ba052c13280f2828724645c740f381e60052068c0dd01a103ee0678009173e2d8c5ce80df887a005206ec0dd019e005421f8447176d03760678b6d002a10ec5b440d196e209945b240cf8cb6197c4cc4043887e005201fc4450029009621c801480430054355865d0cbe2efc5b88435176610541e480d700aa11d2004d1a7004a0024173825d04c22eac833819305be00845b28255171600fc02185d109de191c5d38eab17a23ad45d440258042064c3238645002a033c06980dd03aa00942fa40cf80121f8400481df03d50086004865b04ea033c0f28020819f1aac32e86ad0d4a197c330814703c5010e32286a506dd002632586ad0086133400481db0029009613b81428013010c0c980d10272002417480fb004a033c00a8f2b17562ea42238b648013191c32280df0011009609c80d10c8e1914081802522360ba2021c0cf03261a94021896d03960b7465e84bf076d010e02180cf1e55010e16e82e303261a940b1842f1072419c021826d1755058e0678163174605fc0ec41eb8cb600820ecc65d0cb611ec554416382fe196c54740cf83b2058c06e80cf0326192c1278baf232507660c986470c8a093c00a81d90bea076e13b827902850766355865d0cbe040c0ea80d3120212c20eac6470c8a00942fc41938326196c32e860c8327197432d81d5138e07540c981db0cb60f4c0ec41db8cb619741a441d98dce2f020c9c96d0cba196c0ec8f5b1c460d245d5819304ea0ed4012814a83b3196c32f81d50cba191435286611622293459f8aa90d1e25ea0eac65f011e17f41e98bc10cba2d1c32e865f011e28d20a5cb8d0029050e5b280f3975210f45d340438d5a415c068401580860052029c54b00a5028e15f86291e7d005600a8ad08087028c56685b3109e27b200ac9ed002a052c0514015937a005402189ed01e61dd40518ab7159a296c4d38c031056103455d40f3901600540a18a5b222a2a4a00ac0f30029010e0798043002b0c7c001801503e5010e0a1866d13da03cc2e88a5b000607cc05186c90086052c5494043857e010c10882d5083e2ada0a1cad701e727b40518acd0dae134c55b40a395aa050c56689ed137a028c5668ab7024603cc0bf41799d4a05e4469414393da2b3456a80030286296c55b8115134e074455d800d0a25050e00181f30bfa3a944698ab70422049408a876b134e074455d40e58dc2039206ac0d51cde050a0e9d065218a)) (q (ReplayFast.packedGroup 6 0x12c045801911e9022e42380790116024603e8a06811f131400b408b871603fc5b7407d80f2012c0208e7b0006022c2068211043a08b40318125213607ca03ccafd00f227c202dc05b00820d3c01a820480b7281c025807d0082281c02d804b030200343fe87d1169e2cf47f28b22809706dc0258227015a047c4de81b70096089c05487f50eea01e40c280ab061618ec04887f31bb617f40018147015a003c047868b07a60e0409b86b9197633741c6826501a21442055c1b7009601e40018ec8812306dc025816d011e1a2c03c86e300063b240db804b00f20614047800f044e05b404880c107020f4c35485fd0006051c056868b1976337413b851101fe1a241fc84b90155022e04580c10942416409d419394a2005a075c40701d5018e2a0915700c5053e294801681cb03940408afc81d7103c3d640e1822a2b7a06ac01511f603fc28940bb8a8e140a054c1810151013e6c58d870a32343a004c04f13e216ac02780d5019640d405d83131c0602ec004800b048502ee81a80ba81ab16ac83980090ada15bc00580e101aa029470540d58a1616ac83980090ade15b40708595009e03ac06a86a10106000c0a3801511ee442a06ac0030a1603ac2d59073001215bc2b680e10b2a0054041814710ae0352041cf0f0106373423c40eb801216ac00a850b009e002c30580eb1e1e382a075c003034d02ee2d58015009e06ac6fb4009801216ac00a80bb0326182c0048705115100262d281930c1622a433b850901d61dbc2d5850b009e002c36e89551e4a06b40a78257159600220a7ce27029e0d7c06c41ad802a000c46b81a7828e23dc06a41938cee31cc0c980eb0cee1dbc2d580150a12142c027800b00061b740d38649082a41cc4aa8f2502e6002406a8eeb11ed05ce7138281017a05ca0d3c04f1ffe069a0d5c7590175069e0c988a90cee1dbc2d58ead1345064e00586a10dba142c33b80eb0a121824004876f0b560054027800312aa064c05d80f91ffe3bd20c9cf2504fa064c46840eb8dba3b2a027c04f01d609bc13988a881d703ac36e85a3024103ae027800b0a1219dc2858193002a1b742d280eb0176089c20a80610792116a027c04f05c6013c2d281a70cee1b740cd8d55078a0e2c65341a7802a142c36e81a7003600bc1a581ab082e12c405d41ab89a606b20d3c1b30cee06fc0704117822e0052027c04f0bb2069a027c015034e168c284853f0a7a013c29d81ab082a02ea0d5c00b0cee1b743058a99001e002414041a78dba04820d0c50b10ad065e0968776801300240d0419580120a8a0c9c0090419061e004863082ff0024505417d801216820bcc009059d05d6004833a82e7002435e416f801222aa0b1c00918b1058600485e282bf0024625415d8012379a0abc0091111054e00490e2829f00247b5414b8012435a0a1c0091d4104ae0049098824300247dd40ff8012169a077c009040d03b6004820a81d7002414e40d980121ac2061c0090cb102b611380a8808302a400180410422089c0b040a98082030405480ad028a2c148e68a46815b010406080a9022a06da054c0410152000c00a80090356030425080d90bfa1a342a0817f052e1ff43e885fd03e605e46b98a828153000c05481f314de26d44108956815317f400181f30efa267c76388d2811b14dc00b404182fe01045034077801238da020c005032e02a402d808d00ee001400a866b1cb601043fa87751025010676680171cb61fd43a58665015a150426282090a8e14ac0bb89cb008225da056c05b10ae212472d87f50eea33f43d040a9811a1a2c28a80190a2502363708077019e061a040c6e1019d01de0028a4a80eb19f43514071802a01c4256835480e70e4c00a40658bfe005200bcb311402005c08a8af0802f25ac00a801700ca2ccc032801700e6089c501407380ca005c076807300062bcc29d89cd081a1dac7ed80810b5a134a00bc9c5015204a4076858b047e023472288831a9e1a444108eb7055e1fd43f987fd05de0bc43a587bf0e7205cc0ba817107da01d403b81c1032a05f43a087450e861cb400b87850186057c21083990aae43ea046c08d154102a60018065148601cc0548125147e000c4ea8011127102a600189c501da162c0328a43047e1a443fe873902e21fd43a58199021605dc0468003143a03b42c5823f0d221ffc3c783bd0382353c157838d02fa1d143c280a916720e647ad80ea815302340018a1d01da162c11f86910ffe1e3c1de838d1ade285c85389d480e72714032800301da162c04681ff00e628745218a2f047e023c380869116721fd43fe8d6f0e961ce40cc81710376042c7a4817c80e701940548b3680cb03bc076850b015a000c0a38509011a04843508065160e022439a817102ea053c039835314e60bb47e883fd088a3c6c07f4065811a000c076850b028e03bc05681210b16050c032807500ee0d4c09587350f121f040b8815902a6055c52b8a69133a42c47c5905f09761ed43de863f05de1d440cc817d0e821d1c3a180170f0e10841ff83ef09e6121c2ae80c307220ef20a1c08d000603b4285814701de02b409086a10dba05d439a8f81025702b43ba8e510f6e42c453441219e3643645eb8f2515c903be00180ed01de2a6451f40ef800603bc51d898f01da285c0ac850b145e07fc7c2907081df1424076c1ed011b) (ReplayFast.packedGroup 6 0x36ca054c0050dbe0c9a027c0a9009d03960728c2b1872005461940e581ca01f406f8db081cb36d40128dbe81bb02540688c188017002c068c09501a2365a005cc211832002c04a40d5825a03ea007c005001e0c3a060c14d00090236046896312e502362aa80c080b3023402c40d180f2364a054c6af004a02a2060c54b12bd02ce3048004811f0e1c6ce4011811e004202dc08d00b502b626e819b070d02ae06f87b31965006600c86af01be02a66ca8d110a32364204ac0950086020460e4095812a3082050c08b182e037c6c2408b802a01f460c405397c233640218ccc80a3141c00240419b1230740128d928043012c0454017806a005c0288053189d00660108d9a8027004c02080130031017e64a8bcf01be325a009c50b06b6000c02f80130c1601dc0f2814680ef01dc65c401383ca004a041cbd7004a32ca009c50b06b6000c02f814700ee32e40418cb1014216ac00940a1802a32ca041c50b0006051c1ad805f00ee32e420a853d196616ac00980df17ae020c109407780ee32c4659804301022f5c7888cb480ef01a4659405f80ee000c01d88f700ee000c01d805f02b6215a01dc50b000900866ce85191a25003e83384e30b6619e4205841317e6030a005c00f0016146c082400f8042002c0078040802300ec0a7400b8022002c49a8348813342ec1fd84b480230044005906700ca12b4206818d1509004600590670bf60c7c0328923095a10340018a4909c613ac2838b271e2225d40b58367022e02645a5867701661b5c558801102e502660018a49164e0bb459d86b30a9a212c2c390cd071e0d6c552400b8a160194005409581be367a048c5110dba144427b86a2811700d40068016802b10d400a40818876005203ec443002901e6223801480df110400a4069886e0052031c4a3002901762138014802f14ac00b405b8a5a005a02cc52f002d015e298801680a715c400b40518aea005a026c189002d012e29c8016807714d400b40358996005a011c009035d007e0048600802303bc148400d8ae6005a002c011003e14d40208005001a048437180110082007c29a85ad0241007e0068035002e004400f85050076005401181130015008e020800f0041007e0208011000a00341be86e3123a008a008c0410022005c002800d003e008c37185370241007e00f80230022005c299805300a20bec010804b071a429c4bf818b051612a425c8a75082234c2025c05b00a60c7c02b800500b2003401a804b00f238fc3dc87d3000607cc031812709be0c2c186918107fa18fc31d8211009a173c44d85fb001601742e585df01ce0ab41f2806880a7014c02b40118082015c008805380a6001402c800d006a0e3c010801f00f2016c71f882b1379004602b80230042007c4de84bd002201bc72b8079801a00d44068c07001e002a037c01100b60df417d838d06e205dc458874d0331002e0058b5280c7002c509405f8016220202ec00b0dcd016e00589ce80b3002c557405780162c5a029c00b151d014600588f08097002c475403b80162ca201ac00b16ad0066005802302462d32002c01f0016010401180811686273c002831f000600ea002c00b000607cc0028017008200345ab8a8f1e960e6c0bb897b0032273c01a80dd168500d6094828e8033002c5478f4b02ee001400b8041001a2d5c0728b43006a006458b8053160500d60058005002e112c594401180160454092801114250016005800503d2273c0058041070605f45a18b4d006a00ee0058a8f03e625ec0e98014806b00d4020400d8016000c0f9801f001a2abc01d804b162e014402f817503450146005800d155e0e8436d804b026a066c010800f0329012e005800d155e0de436d891d031d0036005800303e6012c1d682fb008242940bb801f139e003458b8a130dd61d3471f87b917d50036020804b001a00ec289404b8016283c005800303e6007c4e7804b169a284c5478b1710561de43a7819f0132324c16a80a08097002c00181f3151e007c4e7804100de2ca41b3897a8083002c507403b80161b64581800b019e283a011c00b160500860058b4c803f07a4005c04100f2012c00181810fea1dd4011840d1ebe002c108822d00c60494028400b809601e4011881b0a82002c0c087ff0f1e1ff43e887390fea1dd418f801f00b600ec001868b0ed60544289812503e627a44898a0509de0554185858f114e0ef40b8802114220bc42a78551055e03d2011c01f13e1002e0c087f50eea007c01d800300161fec4ec8211061a243409489808017012c29d81810fea1dd403c801f0076000c8e6881b081a141402c812509ca0144108814500460544326800b00ba15941e98a11123a01f46288057227212ac2cc810f0c360acc1b2818b04ca09dc16984a880fb0bdc3b4830280f3007c503405d80962944001805c803f007c3a487fa803f012c2a081210b5a012c020803b003e211a01dc07900961a2c0488019071602bc01d9081054a09ac134826d01a900ee048803b00f2012c0458407081e3ddc03e84e301d901f604a87ac8077012c020868901161a1c341807d03021ffc3c78e7b063e005402d868b0c1a0f4c0548da51b8e0cc4196833309d6357c6d68d0b19ba0ae408381c1015600ec2138a9d05b203d2055c0410d0e1a24341807d1cf62c9c5a584f10b2102a651a8b468117))) (q (q (ReplayFast.packedGroup 6 0x35c10e802c807f048c0598faa804b035c2f34013802600fc0124013985236dc0218dae8013004c04c4005801200120d0c1a1000901d603a8004827b04f400241b5a06a0012064c0c9000906ce0098ef48363004c78d41af8026108a0d6c01303620012011c013004600120a0c1410009041600981048357004c2d741a7909e00120d2c7610009068e5458004803f0014009801e833f004c125419b802613220ccc3590009065e2708004832b004c5a4419395560012063c0c70009063e1658004831b004c4c4418b802627a20c4c0130bc106160098cea8273004c09c418180260f1a0bec013194d05de4a8800482eb1c7400241738b1200120b7c013091905b6228800482cf004c407415ba38a00120abc0131ce505560098e5c82a3004c85d414f89aa00120a6cebd0009052e5bf8004828b300c002413b9ae2001209bc0131d2504d645480048267004c7ab413190be0012097c6d7000904a636e8004824f19f400241258cf60012091c6790009047e33b8004823b004c553411780262962089c013153d043e0098a9a8217004c551410980260ba2083c013076d03e6009893281ef1a8400240e18d46001206cc69b0009014e34f8004808b001401580450d423362022c5fb00a600ac1318ca504de327c0fa80d9195a09ec66c8f0f0002011431c8ccc808b01143ad86ed04290366015827504ee014a061c013043502462698948811b0384588407d811a01f44cd408d94be04544ee406780260e52023c0131b9101060098aa4807b17cc736861e8073286c02a83c923ba3054835402b802600140158003007232d4020803d03da1424047810d1b2500f6002803d00ce182c01e802b128a2dbc488403d807232d47928c1d007a00147928c1d032200ac046869b02ae011c640408f800a142430480908083004c002803900a2142c047819300e6008c020408f800a004c285805109ae00e465a802b09ce023434d86991e4a307401e81ed0322023c689810902661c84392873d0e06030c8148cf48187004c0f68ceb2282427c0158003039248044ac816f1ad20e2c10191851a4d023e0d280d8811b364c7928094808300ac046808e8073000c6c98039008201ae7518072808324c4035864880733a8c04a402b800600e460e802b036a0104498864901a201ae00286990b7e052a015c0050056142402880170072307402080d10d3601ac095841480d7001401c8c1d0c160342015c013000a072401c8c1d02ce32ac015811d05fe19f4061806b0a1607b40688a47031901ae002867d05fe030c01c850f155601042df83c880cf36246cf80691b2500e600280130072008c0338dbd1ce6072c19e824f04ce097c264806b1b3d019e0028039063e2aac4958f0f04ce09e46938c81000e075c6b44039800a03e407b8509195624ac8b48f0f010a084c67a8d27196a00e46c48067020e16746ce81c31b2601a41f2848b1b3e099c13c80071ad2265c0fa82ad025d03de78780f901ee00e404240f7800a004c6408e7319ea019c6de81cb1b0207346ce909f01f245044d08d13037207b40c880230216001c133825904be367c6938d69132e026c31682af0e1e1c246d08d6101ee1fbc6dd410b802639cc67a8dbd0396360484f80f922822684689810b1e4a362408786c31a4d043e191813107ca364a03ec01303da043c03e8113000a00240018a3914e20d9c4ad4113800607cc08980050dba243c067893e82270014009810f00fa2a6c850812902261a840018147022e29b402e806519a1045e00286dd0ec229aa089c003028e13bc655859d192232dc2788cb2821f00141a9810f1556000c0a386dd08a22a644a980e31461043e03e84ef0a1d038e0028013001204a42468ca70b56188465a822304f203ba03ec013000a2a6c03e80d5161222e4533860b0cfa0d4c52288a9164e2c2c481838d05f620d44f98adb068226cc07140d58026001428481ec80fb255c5888013000a2a6c06a8003145a42848328b0b0eea19dc03e40d58026001454d80d5071e142458780f580c61e3206ac09d00260014587867b1536000c3058b190dae018c3c68593071a1f643ba906513a6089c5fe8e610caa073a04ec509000901f636b8009110e2c3a024c3530009005e0f68013800a0d6c00b80050dbe004c0248ee30c16018c59e4017800a005c36f801300923b8c305800310ae051c3ed8cb480db01f406a404d9a56001200bc005070a005c04e8ab10dbe28dc5034017800a01240f280f50dbe04ac2878017009a01b4031854b0176043c0cb894511fa251a087c00500921b7c0958ade80db00140f286df02562bda026c0050dbe07940958afb000a0794024850f002e1b7c09580f500c6164c3ec87b715c242bc4a6401783c20794746804b009a01b400b40d78c160012016c0d7005903fe20a84ad00e503ee0318a9081eb03d402480130a1d03d6002800306c103be5eb80df196503b62a580348177018c2c640a9800a19ec05d4033806607ca024c0050092139c464404986f2001407680ef04f21a84054850b0dbe01241f040ef800a03b405486a10a161f6c03940ed800a421c32880a90a1603b41eb83cd23220dc2076c0050152142c48f90870c9e146c1ad907907aa079c11e403f807e01a461840e781ce01e40378081184d039e0738c2d002a30d2012cdc1004a30ea073c07d01be) (ReplayFast.packedGroup 6 0x6004800f025205dc00180310342003c0948009006a027429e8001007605dc0018147024e0bf465883c9007203bc00e40399e2206da000c003001200ec0a3812902ee064c42b80831e1e09e413982670002001a01ac003001e002401d8147025205dc0b68193128a26ac0718a288063003c094800902ee057457e400f801e002412780b30062207c49b40318012003c127803502da1aa405980310506475c01c83352386050c14981190432030c01e40398012049c8dd40358012061c27e84a48063003c00b80310012000c1a5803501663c3c00480750222065201ac051016100c656582590181003e01a892b002e00d40078051006201cc06e80390b8a0f22018c031001d00e6001807301ba189c2e2806123ba08bc11b4035801e00d401c803101b900e601a80d9001e014406b8017025603fa01ac03500720024133815722e900e6787800900ea005c7518194806b003c78780510012000c01f89eb029200d403a8195008100d600780511e1e035c01a84151e2200e400b4035801e00fc00382790082012c6b380351ac9012e0c880431a4a348c01ac0150069010e1568f0f09de002418f911d0eb61c2c04d8c7f18fa0054848802b01e63212000c009063e32a400081d71935010606a800e807f099c0078f0f00a20024001807502a605240ca8016806b00ac018c009017204da013c00900060d2c058400f804e003c1e9807701ae05046cc8043010201a4611802b1e22363a013c063003b0414015400f8012000c0c280b08017006402b40098012002c007809d02ad003e0048da700170024005800f026a04bc08f8bc3010e157c03f81650296046c0b0817880170024005809d1955002e0048e8100160df40048f910abe003c00b81550a8a012c53b80e9167a12b42a580e4801f002c004800f1b4e05140d3822700a20df402a82130b6a029c20b400f8016089c56580d708ed002e004800b025202746d3816902d600c406d8139140e063c12980d70509002e0048cab0012002c0ab819f00e5002e004805100160f24790400b81ae00240b3815701b9002600484ef004e035c037800b0b66171c00789350a1d003e01380d70016003c060825901b9002e013800f044e035c0378035001600fc0ee801c807f0254015808b01a20262005c035001213bc037850f004e003c11380d701960f54076802b0016028201ac92b001f009c06b8acb207a0102004c0270012044c0078acb00b9007607683d4801f009c113818b0013009c06b80090b66171c565812300de007440d800f09d642e403d8cf91972096404f401d801201bc287802701ae063c2d98acb043a0404353812300de01c4401905102bd00260138009164e01741088227003a278c00180a303e5007601380d7026a2832004c02701ae04d40378035003a29e40048b20805b1f64012c3bf0c66164a004c02701ae04d4037806500c600ac81e81dd0012094c6c1401d804e035c09a806f00a2049401680e101d21a9c354880320a2009400e803f00ba019c0358dd3059a24a2035c135050a063405b4067826a021412c90f9016d017601380d700a200b4020c5cf04fe0c5c12980cb042500fe01380d7044e060c18b4035804e035c30880650281009e03780411502010401a8027007e02a405d8a84808f29b40968a188083010401380350ce20e3c02380a90d75011e0378b3c808301bc0858035004e00fc05480bb0081009e037850f006a00fc0378051004e24b40238b2701f21adc4b8404792c203ec4b74027806a1acc01f806f0006011c08180270c9201aa013c02b00a2005c0c886b300ce02ac0cd805d1e1e3c940dd80272265017686680b50d6a308a01ac06f00ba00d4078805100c62c7a01ac06f006a03c4001806303e62c3c540896f006602fa01ac0a500de143c08f8035001a140a057c0fd01e6052a02ec05d014a01bc03d81a3002d017605284ef015e0174037850f004606b460c802b00e613ac05540a580de02945a240e9968a12b4031802a815f00fc5a5803f00de2cec03181ad0055029603180f0807f2bf409180b301c21a9c037905101d20294057803f020603ac5b7410380de067a057c19f0166422c0578085021a042409982c10be502be0658e6b1e4a05ea052c0e9024602cc070806f0006040c24f80af02a2032c0528e6b0c9206540bdc1ab0219054624f80b3000605448ee88d1042609fc086824d0355054624f81230166038415b8f0f01cd04360598003050a0a1c12481c4815f048c05980e10d521a9c0578b6f21c20fc40ce8623035d040e03780f1833e00aa076c103021103a60378016815303b4054407b895a03c4015407783722d12037c06f0076000c0da8151000a01dc04e807b01d204340c040e9800600ec0da8147000a03a405a407b8076000c0da815100f600144428077013a06cc003817b036a00140c041b39e1e000c6e9825904be0a8447b418181d235fa0bdc44900ba176c800811282a301dc001803b036a051c0028caf01d305440d940778006001401d81b5011e051c03b8c9101d203bc2d5802a81d33c3c000827304f2099c64d8ca902f6001a047c88500f60e3c0c081f280df00ec0474027802a01bc6798c7f1b2a365c0e080e9178a12041338709004e001a0ddcd7d002a35fa0dcc611168106de02a8f0f08e902666c282131831011e0a88046805b)) (q (ReplayFast.packedGroup 5 0x4b40d28857011a27da006c01101ea00ca005c01103e6001c096810f000a023c1c781b5002204b4087800b0065001e00181f3001a001c0048116801b001c006800f0026001c00489e48027001c0048129019e2992007c00915050036003800b802200240058789011229ba005c0110012002c03e8a6a8017022401640078022001c08782ed1fa20ff40c581450239001e37b8011000a001c0058e510eea1e243bc87d1161602740128b0e801739443bc873902b205c2003ce510ef21eec3ba87890fa21dcc6ed82ed21623f440028007013a002c01b8b44801701b42c94007801e00141dd8aeb164a134c4ff4005800a005c00880050a1e002c0108011003e0314003812f001a00140cb818900460ff40048003023e068c20a8e29209e0a441408211044e058c1758013102a1ef43bd830913b1004e0088ade801704bc0958011000e0014097811f082a00a4744800b17fa089c0d4865506d6073a003c1ad0046001a008c00f0076340c00b400181ee0002007c053000100360598001009200340b78017000a004c0d8803b001e3c940be85a5013a167465580530002001402480030c3e04840a38011011e011402f89e7027e01e406f8cd08027072c0834011828e23dc66180450c563302007c0010246003400b81b102fa00140b7800704c6432a006c00d001e002c57e400f8002014c0ae400d940e002e0ba8000801301240004007800203dc07380128003000409a80d7001600640038015001e0f240008009002209f419b8172801700040978009024e00545e1800d000e003c1e491dd082a002c00281631142195c19a8059027614040564019802a001c00783c90002001400488bf0a1e05cc1fa817e802300040978009024e004400581c6802b000400483ad0002002400881310df20cf2008c00f00020014008857b0a1d0046000814d001a001c007841500b600040a58495019a05340038213003100360008009001a0eb40a7400d8002003400480c7033100360008007001e10541e4800d0192068c80d400d8002003c002800d0a1d003e00580090006014409e400b800e00040028093003600bc04b80c501a612d400780bd083601440ad80270015003e0268000800f001c028800f000e024c04b815b0696013c008400f800200140978009000605dc058400780020014004850f000e01cc0ee800f002a0eb40008135026217a430e4015800223640044007800200142878001026a09cc13c8f0f002a099c003401580020014057802b0062005400e40318002001400b8d231aca0644021401d80120c7c6b38d2503ae31fa007c57b092a052a000c0010012003c0948177140d) (ReplayFast.packedGroup 2 0x800312260014003800302520242003c003122600140018949022a005a002c9770007000c0048011000e07cc09680051632004400381f3025a043c005800d013a240c1de878b0efe003c008812d021e011c7728b26801f0044094800703e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28689 : (runProg 6 (evenMask 217) (s28689,get4 s28689 0) p28689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28689 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u38 38),(R Z6808 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2674⟩,⟨⟨(R Z166 u20 20),Z4294,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1019 84),(R Z5488 u50 50),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1986 7),(R Z6996 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4745 u50 50) u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2222 108),Z7270,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3353⟩,⟨⟨(R u93 Z628 93),(R (R Z4926 u22 22) u38 38),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 Z1539 126),(R Z6142 u99 99),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2449,(R Z7736 u28 28),Z2449,Z2449⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3974 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,(R Z5353 u100 100),Z899,Z899⟩,⟨Z1767,(R Z6846 u28 28),Z1767,Z1767⟩,(R Z2876 u120 120)⟩,⟨⟨Z285,(R Z4422 u100 100),Z285,Z285⟩,⟨(R Z1125 u118 118),(R (R Z5628 u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u56 Z2036 56),(R Z7097 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u65 Z431 65),(R (R Z4793 u50 50) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,Z5801,Z1355,Z1355⟩,⟨(R (R Z2320 u46 46) u61 61),Z7521,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3412⟩,⟨⟨(R u80 Z679 80),Z4981,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u93 Z1583 93),Z6526,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2490 80),(R Z7762 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4022 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R (R Z5393 u53 53) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1830,Z6884,Z1830,Z1830⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z316 7),Z4586,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5676 u53 53) u100 100) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z7143,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3245⟩,⟨⟨Z486,(R (R Z4851 u38 38) u76 76),Z486,Z486⟩,⟨Z1390,(R (R Z5843 u53 53) u117 117),Z1390,Z1390⟩,⟨(R u126 Z2391 126),(R Z7591 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3445⟩,⟨⟨(R u7 Z722 7),(R Z5030 u50 50),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1633,Z6710,Z1633,Z1633⟩,⟨Z2590,(R Z7825 u99 99),Z2590,Z2590⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4107 u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1003 84),(R Z5456 u38 38),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1922 u117 117),(R Z6910 u99 99),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z333 71),Z4671,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),(R Z5716 u38 38),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7208 u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u126 Z3306 126)⟩,⟨⟨Z535,(R (R Z4870 u50 50) u76 76),Z535,Z535⟩,⟨(R u93 Z1475 93),Z5978,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2427,(R Z7647 u28 28),Z2427,Z2427⟩,Z3505⟩,⟨⟨(R u80 Z798 80),(R (R Z5216 u22 22) u50 50),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1654,Z6743,Z1654,Z1654⟩,Z2635,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R (R Z5301 u22 22) u50 50),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z6817,Z1744,Z1744⟩,(R u84 Z2701 84)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4310,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5498 u50 50),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u7 Z1993 7),Z7011,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z392 1),(R Z4750 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5755 u50 50),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2274 108),Z7285,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3372⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 Z1545 126),Z6226,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2453,(R Z7743 u28 28),Z2453,Z2453⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3986 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R (R Z5367 u38 38) u50 50),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1782,Z6858,Z1782,Z1782⟩,(R u56 (R u54 Z2882 54) 56)⟩,⟨⟨Z290,(R Z4494 u100 100),Z290,Z290⟩,⟨Z1129,(R Z5641 u50 50),Z1129,Z1129⟩,⟨Z2058,(R Z7118 u28 28),Z2058,Z2058⟩,(R u126 Z3203 126)⟩,⟨⟨Z452,(R Z4798 u76 76),Z452,Z452⟩,⟨Z1372,(R (R Z5812 u53 53) u117 117),Z1372,Z1372⟩,⟨(R Z2342 u125 125),(R Z7530 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3422⟩,⟨⟨Z687,(R Z5000 u100 100),Z687,Z687⟩,⟨(R u93 Z1590 93),(R Z6550 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2497 108),(R Z7777 u99 99),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4034 u53 53) u76 76) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z947 84),(R Z5403 u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1839 u44 44),Z6889,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z320 71),Z4602,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5692 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z7150,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3256⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1421,(R Z5855 u50 50),Z1421,Z1421⟩,⟨Z2402,(R Z7596 u28 28),Z2402,Z2402⟩,Z3451⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5042 u50 50),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1638 80),Z6723,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2608 u118 118),Z7834,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4228 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),Z5465,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1955,(R Z6925 u99 99),Z1955,Z1955⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z338 7),Z4702,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5721 u38 38) u53 53) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2175 108),Z7222,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3319⟩,⟨⟨(R Z543 u76 76),(R Z4878 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u93 Z1485 93),(R Z6002 u99 99),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2432,(R Z7692 u28 28),Z2432,Z2432⟩,Z3521⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u1 Z1672 1),Z6750,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2646,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R (R Z5309 u22 22) u53 53) u117 117),Z864,Z864⟩,⟨Z1757,Z6834,Z1757,Z1757⟩,(R u56 Z2830 56)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4331,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5505 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),(R Z7043 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1322,Z1322⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z7355 u28 28) u99 99),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3378⟩,⟨⟨Z652,(R Z4946 u50 50),Z652,Z652⟩,⟨Z1562,Z6394,Z1562,Z1562⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R Z7748 u28 28) u99 99),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4006 u38 38) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R Z5376 u50 50),Z908,Z908⟩,⟨Z1790,(R Z6864 u99 99),Z1790,Z1790⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨Z294,(R Z4518 u38 38),Z294,Z294⟩,⟨(R u7 Z1139 7),(R (R Z5649 u53 53) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7129 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z460,(R Z4828 u76 76),Z460,Z460⟩,⟨Z1376,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1376,Z1376⟩,⟨(R Z2347 u125 125),(R Z7547 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3428⟩,⟨⟨(R u80 Z692 80),(R Z5015 u50 50),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u93 Z1595 93),Z6610,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2507,(R Z7800 u99 99),Z2507,Z2507⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R (R Z5408 u53 53) u117 117),Z958,Z958⟩,⟨(R Z1897 u53 53),Z6893,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z325 71),Z4642,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5698 u53 53) u100 100) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z7156 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3260 u125 125)⟩,⟨⟨Z496,(R Z4860 u76 76),Z496,Z496⟩,⟨Z1427,(R Z5862 u50 50),Z1427,Z1427⟩,⟨Z2411,Z7611,Z2411,Z2411⟩,Z3458⟩,⟨⟨(R u71 Z745 71),(R (R Z5053 u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u80 Z1642 80),Z6734,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2613,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4266 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1011 84),Z5472,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1968,(R Z6961 u28 28),Z1968,Z1968⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z4716 u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R Z7249 u28 28),Z2207,Z2207⟩,Z3324⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4884 u76 76),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6022,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2438,(R Z7713 u99 99),Z2438,Z2438⟩,Z3547⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u65 Z1692 65),Z6756,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2661,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3931 u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),Z5322,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1761 u100 100),(R (R Z6841 u28 28) u99 99),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2872 u117 117) u120 120)⟩,⟨⟨Z247,Z4343,Z247,Z247⟩,⟨Z1114,(R (R (R Z5604 u38 38) u53 53) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z7061 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u65 Z424 65),(R Z4784 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R (R Z5785 u53 53) u117 117),Z1337,Z1337⟩,⟨Z2310,(R Z7378 u99 99),Z2310,Z2310⟩,Z3385⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4951,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1579 u29 29),Z6442,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u108 Z2485 108),(R (R Z7753 u28 28) u99 99),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3642⟩⟩,⟨⟨⟨Z35,(R Z4014 u76 76),Z35,Z35⟩,⟨Z932,Z5381,Z932,Z932⟩,⟨Z1822,Z6875,Z1822,Z1822⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z306 7),Z4556,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5661 u38 38) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z7135 u28 28),Z2083,Z2083⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z476,(R (R Z4839 u76 76) u100 100),Z476,Z476⟩,⟨Z1386,(R (R Z5834 u53 53) u117 117),Z1386,Z1386⟩,⟨(R u126 Z2384 126),Z7587,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3437⟩,⟨⟨Z705,Z5020,Z705,Z705⟩,⟨Z1606,(R Z6642 u99 99),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z7817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R (R Z5439 u53 53) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1908,Z6898,Z1908,Z1908⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z329 71),(R (R Z4658 u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1202 56),(R Z5707 u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7165,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3293 126)⟩,⟨⟨Z503,(R Z4866 u76 76),Z503,Z503⟩,⟨(R u84 Z1435 84),Z5954,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2423,(R Z7616 u99 99),Z2423,Z2423⟩,Z3498⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1649 80),Z6739,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2629,Z3759⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4275,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1015 84),Z5480,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1976 u118 118),(R Z6982 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4736 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1271 121),(R Z5736 u38 38),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2214 u44 44),(R Z7255 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3335⟩,⟨⟨(R Z620 u29 29),(R (R Z4893 u50 50) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6082,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2443,Z7725,Z2443,Z2443⟩,Z3569⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z6769 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2665 u99 99),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5290 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6810,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u56 Z2683 56)⟩,⟨⟨(R u84 Z179 84),(R (R Z4297 u53 53) u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1020 84),(R (R Z5490 u53 53) u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1987 7),(R Z6999 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z370 71),(R Z4746 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2241 u99 99),(R Z7273 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3355⟩,⟨⟨Z629,(R Z4927 u22 22),Z629,Z629⟩,⟨(R u126 Z1541 126),Z6162,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2450,(R Z7739 u28 28),Z2450,Z2450⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3975 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5359 u53 53) u100 100) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1768,(R Z6847 u28 28),Z1768,Z1768⟩,(R Z2877 u117 117)⟩,⟨⟨Z287,(R (R Z4470 u38 38) u100 100),Z287,Z287⟩,⟨(R Z1126 u118 118),(R Z5632 u50 50),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u56 Z2047 56),(R Z7100 u99 99),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3119⟩,⟨⟨Z436,(R Z4794 u76 76),Z436,Z436⟩,⟨Z1358,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1358,Z1358⟩,⟨Z2334,(R Z7523 u28 28),Z2334,Z2334⟩,Z3413⟩,⟨⟨(R u80 Z680 80),(R (R Z4987 u53 53) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1586,(R Z6534 u28 28),Z1586,Z1586⟩,⟨(R u108 Z2491 108),(R Z7767 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4023 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),Z5395,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,Z6885,Z1831,Z1831⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z317 7),Z4587,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5679 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z7144,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3246⟩,⟨⟨(R Z487 u76 76),(R (R Z4852 u38 38) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1391,(R (R Z5848 u53 53) u117 117),Z1391,Z1391⟩,⟨(R u126 Z2393 126),(R Z7592 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3446⟩,⟨⟨(R u7 Z723 7),Z5031,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,Z6713,Z1634,Z1634⟩,⟨Z2596,(R Z7830 u99 99),Z2596,Z2596⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R Z4191 u22 22),Z88,Z88⟩,⟨(R u84 Z1004 84),(R (R Z5458 u38 38) u50 50),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1923 u117 117),Z6912,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3018⟩,⟨⟨Z334,(R (R (R Z4679 u50 50) u53 53) u117 117),Z334,Z334⟩,⟨(R u84 Z1220 84),(R Z5717 u38 38),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2164 108),Z7210,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3315 u120 120)⟩,⟨⟨Z538,(R Z4875 u76 76),Z538,Z538⟩,⟨(R u93 Z1476 93),Z5986,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2428,Z7681,Z2428,Z2428⟩,Z3506⟩,⟨⟨(R u80 Z799 80),(R Z5217 u22 22),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1659,Z6745,Z1659,Z1659⟩,Z2640,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z6829 u28 28),Z1746,Z1746⟩,(R u84 Z2707 84)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1051 93),(R (R Z5499 u53 53) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1995 7),(R Z7017 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071⟩,⟨⟨(R u1 Z398 1),(R (R Z4768 u22 22) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5760,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2280 108),Z7292,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3373⟩,⟨⟨(R u93 Z641 93),Z4937,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 Z1546 126),(R Z6362 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,(R Z7745 u28 28),Z2454,Z2454⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3990 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1787,Z6860,Z1787,Z1787⟩,(R u56 Z2884 56)⟩,⟨⟨Z291,(R (R (R Z4498 u53 53) u100 100) u117 117),Z291,Z291⟩,⟨(R u7 Z1132 7),(R Z5642 u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z7121 u99 99),Z2071,Z2071⟩,(R u126 Z3205 126)⟩,⟨⟨Z453,(R Z4803 u76 76),Z453,Z453⟩,⟨Z1373,(R Z5817 u50 50),Z1373,Z1373⟩,⟨(R Z2344 u125 125),(R Z7532 u99 99),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3424⟩,⟨⟨(R u80 Z689 80),(R (R Z5006 u38 38) u50 50),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u93 Z1591 93),(R Z6562 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z7780 u99 99),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4042 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,Z6890,Z1871,Z1871⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z321 71),Z4619,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R Z5693 u50 50) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),(R Z7152 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3257⟩,⟨⟨Z491,(R (R Z4857 u38 38) u76 76),Z491,Z491⟩,⟨(R u84 Z1422 84),(R Z5856 u50 50),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2404,(R Z7598 u99 99),Z2404,Z2404⟩,Z3452⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1639,(R Z6724 u99 99),Z1639,Z1639⟩,⟨Z2610,Z7835,Z2610,Z2610⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4239 u22 22) u53 53) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5467 u50 50),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1957,Z6926,Z1957,Z1957⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z4713 u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5724 u38 38),Z1235,Z1235⟩,⟨(R u108 Z2177 108),(R Z7241 u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3320⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4879 u53 53) u76 76) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u93 Z1487 93),Z6006,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2433,(R Z7696 u28 28),Z2433,Z2433⟩,Z3524⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z5252 u22 22) u50 50) u100 100),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u1 Z1674 1),Z6751,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2652,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5312 u22 22),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1758,Z6838,Z1758,Z1758⟩,(R u56 Z2832 56)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4335,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R (R Z5594 u53 53) u100 100) u117 117),Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z7045,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,(R Z5778 u50 50),Z1326,Z1326⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7357 u28 28),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3380⟩,⟨⟨Z657,Z4947,Z657,Z657⟩,⟨Z1563,(R Z6410 u28 28),Z1563,Z1563⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R Z7749 u28 28) u99 99),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3621⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4007 u38 38) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z5377,Z909,Z909⟩,⟨Z1791,(R Z6866 u99 99),Z1791,Z1791⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨Z295,(R Z4523 u38 38),Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R Z5653 u38 38) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),(R (R Z7130 u28 28) u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3211⟩,⟨⟨Z462,(R Z4833 u76 76),Z462,Z462⟩,⟨Z1377,(R Z5826 u50 50),Z1377,Z1377⟩,⟨(R u126 Z2377 126),(R Z7568 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3430⟩,⟨⟨(R u80 Z693 80),Z5016,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1597,Z6622,Z1597,Z1597⟩,⟨(R u121 Z2535 121),(R Z7801 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R (R Z5413 u53 53) u117 117),Z969,Z969⟩,⟨Z1898,(R Z6894 u99 99),Z1898,Z1898⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z326 71),(R Z4650 u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,(R Z5701 u100 100),Z1177,Z1177⟩,⟨(R u121 Z2128 121),Z7158,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3261 u125 125)⟩,⟨⟨Z497,(R (R Z4862 u50 50) u76 76),Z497,Z497⟩,⟨(R u84 Z1429 84),(R (R Z5864 u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2412,(R Z7612 u99 99),Z2412,Z2412⟩,Z3489⟩,⟨⟨(R u71 Z746 71),(R Z5198 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,Z6735,Z1643,Z1643⟩,Z2619,Z3756⟩⟩,⟨⟨⟨Z141,(R Z4267 u100 100),Z141,Z141⟩,⟨(R u84 Z1012 84),Z5473,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1971 u118 118),(R Z6964 u99 99),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4719 u53 53) u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1265 121),(R Z5730 u38 38),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2210 u44 44),(R (R Z7250 u28 28) u99 99),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3325⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4888 u76 76),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6030,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2439,(R Z7715 u99 99),Z2439,Z2439⟩,Z3563⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5268 u22 22),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u65 Z1694 65),(R Z6757 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2662 u99 99),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3939,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),(R (R Z5323 u53 53) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u100 100),(R Z6842 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2873 u117 117) u120 120)⟩,⟨⟨(R Z268 u22 22),Z4350,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1116,(R (R Z5613 u53 53) u117 117),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z7085 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u65 Z427 65),(R (R Z4787 u76 76) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,Z5789,Z1339,Z1339⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7491 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4956,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1580 93),(R Z6494 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2486 108),(R Z7754 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4015 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,Z5382,Z935,Z935⟩,⟨Z1824,Z6876,Z1824,Z1824⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z309 7),Z4558,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5668 u53 53) u100 100) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z7136 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z483,(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),Z483,Z483⟩,⟨Z1387,(R Z5838 u50 50),Z1387,Z1387⟩,⟨(R u126 Z2386 126),(R Z7588 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3439⟩,⟨⟨(R u7 Z716 7),Z5021,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6646 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7818 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4087,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z5450 u53 53) u100 100) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1919,Z6899,Z1919,Z1919⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z330 71),Z4666,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5708 u38 38),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7166,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u126 Z3294 126)⟩,⟨⟨Z514,(R Z4867 u76 76),Z514,Z514⟩,⟨(R u84 Z1438 84),Z5958,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2424,(R Z7617 u99 99),Z2424,Z2424⟩,Z3500⟩,⟨⟨(R u80 Z787 80),(R Z5207 u22 22),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1650,Z6740,Z1650,Z1650⟩,Z2632,Z3760⟩⟩,⟨⟨⟨Z163,Z4279,Z163,Z163⟩,⟨(R u84 Z1016 84),Z5481,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1977,Z6987,Z1977,Z1977⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z366 71),(R Z4738 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5737 u38 38),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2216 108),(R Z7258 u99 99),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3337⟩,⟨⟨Z621,(R (R (R Z4899 u53 53) u76 76) u117 117),Z621,Z621⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6094,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2444,Z7732,Z2444,Z2444⟩,Z3570⟩,⟨⟨(R u1 Z825 1),(R Z5276 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1706 u99 99),(R Z6772 u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2666,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z6811 u99 99),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,Z2694⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4299 u53 53) u117 117),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1021 84),(R Z5494 u50 50),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1990 7),(R Z7000 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3058 121)⟩,⟨⟨Z387,(R (R (R Z4747 u53 53) u76 76) u117 117),Z387,Z387⟩,⟨Z1288,(R (R (R Z5749 u38 38) u53 53) u117 117),Z1288,Z1288⟩,⟨(R u108 Z2269 108),(R Z7275 u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3357⟩,⟨⟨(R u93 Z631 93),(R Z4929 u22 22),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 Z1542 126),Z6202,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2451,(R (R Z7741 u28 28) u99 99),Z2451,Z2451⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3982 u22 22) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R Z5361 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,(R Z6849 u99 99),Z1771,Z1771⟩,(R u56 (R u54 Z2879 54) 56)⟩,⟨⟨Z288,(R Z4478 u100 100),Z288,Z288⟩,⟨(R Z1127 u118 118),(R Z5638 u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u56 Z2049 56),Z7102,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u126 Z3200 126)⟩,⟨⟨Z440,(R (R (R Z4795 u53 53) u76 76) u117 117),Z440,Z440⟩,⟨Z1361,(R Z5806 u50 50),Z1361,Z1361⟩,⟨Z2336,(R (R Z7524 u28 28) u99 99),Z2336,Z2336⟩,Z3417⟩,⟨⟨(R u80 Z681 80),(R Z4992 u100 100),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1588,(R Z6538 u28 28),Z1588,Z1588⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z7768 u28 28),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4026 u50 50) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R Z5397 u50 50),Z943,Z943⟩,⟨Z1834,Z6887,Z1834,Z1834⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z318 71),Z4591,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5680 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z7145 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3247⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4853 u38 38) u50 50) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1392,(R (R Z5849 u53 53) u117 117),Z1392,Z1392⟩,⟨(R u126 Z2394 126),(R Z7594 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3447⟩,⟨⟨(R u7 Z725 7),(R (R Z5032 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1635 80),Z6714,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2602,(R Z7831 u99 99),Z2602,Z2602⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4215 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1005 84),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1951,Z6920,Z1951,Z1951⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R Z5718 u38 38),Z1222,Z1222⟩,⟨(R u108 Z2166 108),(R Z7217 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3317⟩,⟨⟨(R Z540 u76 76),(R Z4876 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1481 93),(R Z5990 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2429,(R Z7689 u28 28),Z2429,Z2429⟩,Z3517⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1663 1),Z6746,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2643,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5306 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,Z6831,Z1755,Z1755⟩,(R (R Z2713 u100 100) u120 120)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4323 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1054 93),Z5502,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1996 7),Z7024,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4773 u22 22) u38 38) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5764 u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7322 u28 28),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3375⟩,⟨⟨(R u93 Z644 93),(R Z4940 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1553,(R Z6374 u99 99),Z1553,Z1553⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7746 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3998 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),Z5373,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z6861,Z1788,Z1788⟩,(R u56 Z2885 56)⟩,⟨⟨Z292,(R Z4510 u100 100),Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R Z5643 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7123,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R u126 Z3206 126)⟩,⟨⟨Z456,(R (R Z4807 u50 50) u76 76),Z456,Z456⟩,⟨Z1374,(R (R Z5819 u53 53) u117 117),Z1374,Z1374⟩,⟨(R Z2345 u125 125),Z7541,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3425⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u93 Z1592 93),(R Z6574 u99 99),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 (R u80 Z2499 80) 108),Z7796,(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4055 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R Z5406 u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1893 u38 38),(R Z6891 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z322 71),Z4623,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R Z7153 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z492 u76 76),(R (R Z4858 u38 38) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1424,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1424,Z1424⟩,⟨Z2407,(R Z7605 u99 99),Z2407,Z2407⟩,Z3454⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5046 u50 50),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1640 80),Z6726,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2611 u118 118),Z7846,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1009 84),Z5468,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1961,Z6929,Z1961,Z1961⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4714 u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R Z5725 u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z7243,Z2187,Z2187⟩,Z3321⟩,⟨⟨Z545,(R Z4882 u76 76),Z545,Z545⟩,⟨(R u93 Z1490 93),Z6010,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z7698 u99 99),Z2435,Z2435⟩,Z3545⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u1 Z1675 1),Z6753,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2657,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3895 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z5317,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1759 u100 100),(R Z6839 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2868⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4339,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5596 u100 100),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z7046 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3102⟩,⟨⟨(R u65 Z421 65),(R (R Z4782 u22 22) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R (R Z5779 u53 53) u117 117),Z1328,Z1328⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7370 u99 99),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3382⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4948 u53 53) u117 117),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1574 u29 29),(R Z6422 u99 99),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u108 Z2481 108),(R (R Z7751 u28 28) u99 99),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4010 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,(R (R Z5378 u53 53) u117 117),Z910,Z910⟩,⟨Z1819,(R Z6867 u99 99),Z1819,Z1819⟩,(R u56 Z2897 56)⟩,⟨⟨Z296,(R (R (R Z4539 u38 38) u53 53) u117 117),Z296,Z296⟩,⟨(R u7 Z1143 7),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7132 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3231⟩,⟨⟨Z472,(R (R (R Z4834 u53 53) u76 76) u117 117),Z472,Z472⟩,⟨Z1379,(R (R Z5828 u53 53) u117 117),Z1379,Z1379⟩,⟨(R u126 Z2380 126),(R Z7578 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3433⟩,⟨⟨Z696,(R (R Z5017 u53 53) u117 117),Z696,Z696⟩,⟨Z1598,(R Z6630 u99 99),Z1598,Z1598⟩,⟨(R u121 Z2541 121),Z7809,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4079 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R (R Z5414 u53 53) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z6895,Z1899,Z1899⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z327 71),(R Z4652 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R (R (R Z5703 u53 53) u100 100) u117 117),Z1182,Z1182⟩,⟨Z2131,Z7161,Z2131,Z2131⟩,(R Z3263 u125 125)⟩,⟨⟨Z499,(R Z4863 u76 76),Z499,Z499⟩,⟨(R u84 Z1431 84),(R (R Z5865 u53 53) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2413,(R Z7613 u99 99),Z2413,Z2413⟩,Z3491⟩,⟨⟨(R u71 Z748 71),(R Z5200 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1644 80),Z6737,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2620,Z3757⟩⟩,⟨⟨⟨Z156,(R Z4271 u38 38),Z156,Z156⟩,⟨(R u84 Z1013 84),Z5476,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1974 u118 118),(R Z6972 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z363 71),Z4730,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5732 u38 38) u50 50),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2212 u44 44),(R Z7252 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3326⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4889 u50 50) u76 76),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6062 u28 28),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2440,(R Z7716 u99 99),Z2440,Z2440⟩,Z3564⟩,⟨⟨(R u1 Z814 1),(R Z5269 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z6759,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2663 u99 99),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z5344,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1763,(R Z6843 u28 28),Z1763,Z1763⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R Z269 u38 38),(R (R Z4356 u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1119,(R Z5619 u50 50),Z1119,Z1119⟩,⟨(R Z2024 u99 99),(R Z7088 u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3115⟩,⟨⟨(R u65 Z428 65),(R Z4790 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,(R (R Z5792 u53 53) u117 117),Z1340,Z1340⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7494 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4958,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1581 93),(R Z6506 u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z7760 u28 28),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4018 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R (R Z5386 u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,Z6881,Z1825,Z1825⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z312 7),Z4570,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1149 7),(R Z5672 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z7138 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3242⟩,⟨⟨Z484,(R (R Z4847 u76 76) u100 100),Z484,Z484⟩,⟨Z1388,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1388,Z1388⟩,⟨(R u126 Z2388 126),(R Z7589 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3441⟩,⟨⟨(R u7 Z719 7),(R Z5023 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6654,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R Z7820 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4091,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),(R Z5452 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1920 u117 117),Z6900,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z331 71),Z4667,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),(R Z5709 u38 38),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7172,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u126 Z3302 126)⟩,⟨⟨Z515,(R Z4868 u76 76),Z515,Z515⟩,⟨(R Z1443 u76 76),Z5962,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2425,Z7625,Z2425,Z2425⟩,Z3501⟩,⟨⟨(R u80 Z788 80),(R Z5212 u22 22),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u80 Z1651 80),(R Z6741 u99 99),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2633,Z3762⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4282,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5482 u50 50),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),(R Z6993 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4739 u76 76) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2219 108),(R Z7265 u99 99),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3351⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4900 u53 53) u76 76) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6130 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2446,(R Z7733 u28 28),Z2446,Z2446⟩,Z3572⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z6796 u28 28),Z1712,Z1712⟩,(R u56 Z2671 56),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z6813,Z1743,Z1743⟩,(R u84 Z2696 84)⟩,⟨⟨Z194,Z4306,Z194,Z194⟩,⟨(R u84 Z1022 84),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1992 7),Z7003,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z389 1),(R Z4749 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,Z5753,Z1296,Z1296⟩,⟨(R u108 Z2271 108),(R Z7276 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3359⟩,⟨⟨Z632,(R (R Z4931 u22 22) u50 50),Z632,Z632⟩,⟨(R u126 Z1544 126),(R Z6206 u99 99),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2452,(R Z7742 u28 28),Z2452,Z2452⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3983 u22 22) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R Z5365 u38 38),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,(R Z6856 u99 99),Z1773,Z1773⟩,(R u56 (R u54 Z2881 54) 56)⟩,⟨⟨Z289,(R (R Z4490 u50 50) u100 100),Z289,Z289⟩,⟨(R Z1128 u118 118),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2052 u38 38),Z7104,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3202 126)⟩,⟨⟨Z446,(R Z4797 u76 76),Z446,Z446⟩,⟨(R Z1364 u28 28),(R (R Z5807 u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R Z7526 u28 28),Z2339,Z2339⟩,Z3418⟩,⟨⟨Z683,(R (R (R Z4998 u53 53) u100 100) u117 117),Z683,Z683⟩,⟨Z1589,(R (R Z6542 u28 28) u99 99),Z1589,Z1589⟩,⟨(R u80 Z2495 80),(R Z7769 u99 99),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z945 84),(R (R Z5399 u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1837,Z6888,Z1837,Z1837⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z319 71),Z4595,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5686 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z7147,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3255⟩,⟨⟨(R Z489 u76 76),(R (R Z4854 u38 38) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1393,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1393,Z1393⟩,⟨Z2401,(R Z7595 u28 28),Z2401,Z2401⟩,Z3449⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5036 u50 50),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1637,(R Z6721 u28 28),Z1637,Z1637⟩,⟨(R Z2607 u118 118),(R Z7832 u99 99),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4219 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1006 84),Z5464,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1954,Z6923,Z1954,Z1954⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4695 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),(R (R Z5719 u38 38) u50 50),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2173 108),(R Z7220 u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3318⟩,⟨⟨(R Z541 u76 76),(R (R Z4877 u50 50) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u93 Z1484 93),Z5998,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2430,(R (R Z7690 u28 28) u99 99),Z2430,Z2430⟩,Z3519⟩,⟨⟨(R u80 Z804 80),(R Z5221 u22 22),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1666 1),Z6747,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2644,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R (R (R Z5308 u22 22) u53 53) u117 117),Z859,Z859⟩,⟨Z1756,(R Z6832 u99 99),Z1756,Z1756⟩,Z2825⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4330,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1060 93),(R (R Z5504 u53 53) u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1997 7),Z7026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z402 1),(R (R Z4774 u22 22) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1317,(R (R Z5770 u53 53) u117 117),Z1317,Z1317⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7354 u28 28),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3376⟩,⟨⟨Z647,Z4944,Z647,Z647⟩,⟨Z1560,Z6382,Z1560,Z1560⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z7747 u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4002 u76 76) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,Z5374,Z907,Z907⟩,⟨Z1789,Z6862,Z1789,Z1789⟩,(R u56 Z2888 56)⟩,⟨⟨Z293,(R Z4515 u38 38),Z293,Z293⟩,⟨(R u7 Z1137 7),(R (R Z5648 u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),(R Z7128 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 Z3209 126)⟩,⟨⟨Z459,(R (R (R Z4809 u53 53) u76 76) u117 117),Z459,Z459⟩,⟨Z1375,(R Z5823 u50 50),Z1375,Z1375⟩,⟨(R Z2346 u125 125),Z7545,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3427⟩,⟨⟨(R u80 Z691 80),Z5013,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u93 Z1594 93),(R Z6602 u99 99),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2500 80),(R Z7798 u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4058,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),(R Z5407 u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6892,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z4634 u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5696 u50 50) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z7155 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3259 u125 125)⟩,⟨⟨Z493,(R Z4859 u76 76),Z493,Z493⟩,⟨(R u84 Z1425 84),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2409,Z7607,Z2409,Z2409⟩,Z3456⟩,⟨⟨(R u71 Z742 71),(R (R Z5052 u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,Z6731,Z1641,Z1641⟩,⟨(R Z2612 u118 118),Z7848,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4246 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5469 u53 53) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1963,Z6931,Z1963,Z1963⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z4715 u53 53) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),(R (R Z5726 u38 38) u50 50),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R Z7248 u28 28),Z2189,Z2189⟩,Z3322⟩,⟨⟨Z548,(R (R Z4883 u50 50) u76 76),Z548,Z548⟩,⟨(R (R u93 Z1495 93) u125 125),Z6018,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2437,Z7707,Z2437,Z2437⟩,Z3546⟩,⟨⟨(R u80 Z808 80),(R (R Z5256 u22 22) u100 100),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1680,(R Z6754 u28 28),Z1680,Z1680⟩,(R Z2660 u99 99),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3915,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z5319,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1760 u100 100),(R Z6840 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2869⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4342,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z5597 u100 100),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z7048,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3104⟩,⟨⟨(R u65 Z422 65),(R (R Z4783 u22 22) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R (R Z5784 u53 53) u117 117),Z1336,Z1336⟩,⟨Z2295,Z7372,Z2295,Z2295⟩,Z3384⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4950,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1578,Z6430,Z1578,Z1578⟩,⟨(R u80 Z2484 80),(R (R Z7752 u28 28) u99 99),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4011 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,Z5380,Z915,Z915⟩,⟨Z1821,(R Z6868 u99 99),Z1821,Z1821⟩,(R (R u56 Z2903 56) u64 64)⟩,⟨⟨(R u7 Z304 7),Z4555,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7134 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z473,(R (R (R Z4838 u38 38) u76 76) u100 100),Z473,Z473⟩,⟨Z1384,(R (R Z5833 u53 53) u117 117),Z1384,Z1384⟩,⟨(R u126 Z2382 126),(R Z7581 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3434⟩,⟨⟨Z703,Z5019,Z703,Z703⟩,⟨Z1604,(R Z6634 u99 99),Z1604,Z1604⟩,⟨(R u121 Z2542 121),Z7810,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4082,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),Z5435,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,Z6896,Z1902,Z1902⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z328 71),Z4654,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5704 u53 53) u100 100) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2136,Z7164,Z2136,Z2136⟩,(R u126 Z3291 126)⟩,⟨⟨Z500,(R (R (R Z4864 u53 53) u76 76) u117 117),Z500,Z500⟩,⟨Z1433,(R (R Z5871 u53 53) u117 117),Z1433,Z1433⟩,⟨Z2418,(R Z7615 u99 99),Z2418,Z2418⟩,Z3495⟩,⟨⟨(R u71 Z749 71),(R (R Z5202 u22 22) u50 50),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1646 80),(R Z6738 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2623,Z3758⟩⟩,⟨⟨⟨Z159,Z4274,Z159,Z159⟩,⟨(R u84 Z1014 84),(R (R Z5477 u53 53) u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1975 u118 118),Z6976,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z4734 u22 22) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2213 u44 44),(R Z7254 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3333⟩,⟨⟨Z599,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),Z599,Z599⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6074 u99 99),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2441,(R Z7717 u99 99),Z2441,Z2441⟩,Z3566⟩,⟨⟨(R u1 Z817 1),(R (R Z5271 u22 22) u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z6762,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2664 u99 99),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3955,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R Z5348 u53 53) u117 117),Z897,Z897⟩,⟨(R Z1764 u100 100),(R Z6845 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2875 u117 117) u120 120)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4362,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1124 u118 118),(R (R Z5621 u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2030,Z7090,Z2030,Z2030⟩,(R u108 Z3116 108)⟩,⟨⟨(R u65 Z430 65),(R Z4791 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5796 u50 50),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z7500,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3390⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4962 u53 53) u117 117),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1582 93),Z6514,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2489 80),(R Z7761 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4019 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z5391 u50 50),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,Z6883,Z1828,Z1828⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z315 7),Z4582,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5673 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),Z7140,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3243⟩,⟨⟨Z485,(R (R Z4849 u38 38) u76 76),Z485,Z485⟩,⟨Z1389,(R Z5841 u50 50),Z1389,Z1389⟩,⟨(R u126 Z2390 126),(R (R Z7590 u28 28) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3443⟩,⟨⟨(R u7 Z720 7),Z5029,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6682,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2589,(R Z7824 u99 99),Z2589,Z2589⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),(R Z5454 u38 38),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1921 u117 117),Z6901,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z332 71),Z4670,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7181 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨Z519,(R Z4869 u76 76),Z519,Z519⟩,⟨(R u93 Z1474 93),Z5974,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2426,Z7632,Z2426,Z2426⟩,Z3503⟩,⟨⟨(R u80 Z794 80),(R Z5214 u22 22),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1652 80),Z6742,(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2634,Z3763⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4283,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1018 84),(R (R Z5484 u53 53) u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1984 7),(R (R Z6994 u28 28) u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4742 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1277 121),(R (R Z5741 u38 38) u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2221 108),Z7267,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3352⟩,⟨⟨Z626,(R Z4921 u22 22),Z626,Z626⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6138,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2448,(R (R Z7734 u28 28) u99 99),Z2448,Z2448⟩,Z3575⟩,⟨⟨(R u65 Z843 65),(R Z5284 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1714,Z6805,Z1714,Z1714⟩,(R u56 Z2672 56),Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28689 ok28689)
