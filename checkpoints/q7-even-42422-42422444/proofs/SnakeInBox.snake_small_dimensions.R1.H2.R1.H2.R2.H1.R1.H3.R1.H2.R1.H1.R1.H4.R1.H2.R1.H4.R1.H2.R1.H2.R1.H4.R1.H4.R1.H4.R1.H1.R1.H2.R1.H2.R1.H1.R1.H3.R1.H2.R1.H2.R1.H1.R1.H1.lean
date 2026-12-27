import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s40132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 918834386253217846) (lf 123705863938193) (lf 123705863938193)) (node (lf 516145) (lf 7305604288900155785236) (lf 516145) (lf 516145)) (lf 7181475939)) (node (node (lf 918828892453707914) (lf 11543863340) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288670245) (lf 126458065109076) (lf 3288670245) (lf 3288670245)) (node (lf 120410416455883) (lf 7674701306558673305632) (lf 120410416455883) (lf 120410416455883)) (lf 110621361578709332299202606)) (node (node (lf 46732801155093) (lf 117657945423896) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 1071961172771455038) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 7674728344649111994430) (lf 132506252353741) (lf 132506252353741)) (lf 7986798647)) (node (node (lf 32437539397651) (lf 963862685945610280) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691307031) (lf 1044949471886704648) (lf 3691307031) (lf 3691307031)) (lf 52232909840411) (lf 3326247))) (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 126456051843126) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 8191291198819703324692) (lf 15235342531) (lf 15235342531)) (lf 13208400242012121219142)) (node (node (lf 1433739) (lf 13691347020) (lf 1433739) (lf 1433739)) (node (lf 1044931881915957412) (lf 128657491050586) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388921869) (lf 7010528450110397169700) (lf 44535388921869) (lf 44535388921869)) (lf 140203773452495)) (node (node (lf 954862087519273109) (lf 7527046286976412385308) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 62125695672361) (lf 5682263782215928414216) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 1044957172494745668) (lf 14430150867) (lf 14430150867)) (lf 17114579134)) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 450585) (lf 8781316788803793485836) (lf 450585) (lf 450585)) (lf 53332690034775) (lf 3506485))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 94569275629730) (lf 123157785346106) (lf 94569275629730) (lf 94569275629730)) (node (lf 14228693186) (lf 7674701301061115166742) (lf 14228693186) (lf 14228693186)) (lf 1071984270166769830)) (node (node (lf 5435957257) (lf 16107044871) (lf 5435957257) (lf 5435957257)) (node (lf 6862972516324592599178) (lf 139653412798566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 1044931881713664038) (lf 5436465227) (lf 5436465227)) (lf 132507191877809)) (node (node (lf 118209782145171) (lf 102265050841116) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026328720) (lf 7231844327605877866504) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14295908500) (lf 3195149)) (node (node (lf 2214846491) (lf 8855473077860397006892) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 7231844329804901122060) (lf 105015911276699) (lf 105015911276699)) (lf 123710025162959) (lf 3260743))) (node (node (node (lf 1400971) (lf 10200743943) (lf 1400971) (lf 1400971)) (node (lf 127005875314855) (lf 13691027532) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436399685) (lf 6494019610548032061466) (lf 5436399685) (lf 5436399685)) (lf 131407411765419)) (node (node (lf 1543675923) (lf 8486313005409049673752) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292621) (lf 855768599447978010) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 7231979457584931782704) (lf 16040714443) (lf 16040714443)) (lf 1007667)) (node (node (lf 204821) (lf 1144000075715608604) (lf 204821) (lf 204821)) (node (lf 6863008549520194945170) (lf 7305703361494888349704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 122060220809366) (lf 3244315)) (node (node (lf 14966579355) (lf 119858847760436) (lf 14966579355) (lf 14966579355)) (node (lf 8523341871) (lf 8191210129628363997196) (lf 8523341871) (lf 8523341871)) (lf 9371954918370892693662) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 954863183272247350) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 175926021586976) (lf 6272613642368306118676) (lf 175926021586976) (lf 175926021586976)) (lf 15504007363)) (node (node (lf 647185) (lf 12080734260) (lf 647185) (lf 647185)) (node (lf 10920688686960707141640) (lf 119861129461846) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 129207314784459) (lf 7305793446681575456800) (lf 129207314784459) (lf 129207314784459)) (lf 132507192090831)) (node (node (lf 99516071190675) (lf 1008889886126374936) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 127557308473424) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670284) (lf 7674737351848366751806) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1007707)) (node (node (lf 85232590957989897410068490) (lf 119858042454056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 5903624713299868942348) (lf 105015642841255) (lf 105015642841255)) (lf 12765696389844702937114) (lf 3309867))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 139650191573046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 6493947550754970746902) (lf 1613893) (lf 1613893)) (lf 128108608643271)) (node (node (lf 1695879) (lf 14228217940) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 15033204832) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 7010555471708161441828) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8855513644349823500462)) (node (node (lf 84022336846697872777953286) (lf 7527082315773431414812) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7583703057) (lf 7453151213295266594824) (lf 7583703057) (lf 7583703057)) (node (lf 14698602707) (lf 1044957172628963398) (lf 14698602707) (lf 14698602707)) (lf 3195139)) (node (node (lf 18143888187405) (lf 100067101294636) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 7453160222693544607756) (lf 1531963) (lf 1531963)) (lf 69825498701911) (lf 3440955))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (node (lf 6912860231) (lf 7453367393773962166294) (lf 6912860231) (lf 6912860231)) (lf 131957033582760)) (node (node (lf 9731940489) (lf 6198808653873847435288) (lf 9731940489) (lf 9731940489)) (node (lf 8633913991695749628042) (lf 765686711295754248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 1044943976341749798) (lf 5302214727) (lf 5302214727)) (lf 1085498367650955440)) (node (node (lf 7896026202252887867526) (lf 954848889621086236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691421747) (lf 1044923083607244808) (lf 3691421747) (lf 3691421747)) (lf 1761367) (lf 3244303)) (node (node (lf 2080595991) (lf 139649520484396) (lf 2080595991) (lf 2080595991)) (node (lf 1532077) (lf 7305649320498383061004) (lf 1532077) (lf 1532077)) (lf 140202833862815) (lf 3244363))) (node (node (node (lf 42334217805837) (lf 774704907143184412) (lf 42334217805837) (lf 42334217805837)) (node (lf 6715398561535624495238) (lf 131955086458956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436399625) (lf 7231979445490303877146) (lf 5436399625) (lf 5436399625)) (lf 130857655943338)) (node (node (lf 10403094675) (lf 8264961083723387158552) (lf 10403094675) (lf 10403094675)) (node (lf 11879686285) (lf 127554087198752) (lf 11879686285) (lf 11879686285)) (node (lf 1712209) (lf 8781505959779352690736) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586)) (node (node (lf 88520954929301) (lf 9372026939125384740892) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557072917) (lf 8781442887394336833544) (lf 3557072917) (lf 3557072917)) (lf 6510272597) (lf 3375389)) (node (node (lf 8191210140627843104918) (lf 12080414772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 1044943974596919308) (lf 105015911309471) (lf 105015911309471)) (lf 6510338081) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 9371900852629469298742) (lf 2617548835) (lf 2617548835)) (node (lf 5570601027) (lf 7305631310497920057364) (lf 5570601027) (lf 5570601027)) (lf 1053968771877191842)) (node (node (lf 647215) (lf 12214951990) (lf 647215) (lf 647215)) (node (lf 97318121824393) (lf 126458199326806) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314768067) (lf 1044949473497317408) (lf 129207314768067) (lf 129207314768067)) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 10201366552) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 5903588682303826657288) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 8191291221909447508030) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 69826438225983)) (node (node (lf 120407194820755) (lf 11275108392) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465887019174) (lf 6493920523659648335884) (lf 104465887019174) (lf 104465887019174)) (lf 122610245001371) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 954865382295502906) (lf 29140078370853) (lf 29140078370853)) (node (lf 6778626117) (lf 1044923084546768918) (lf 6778626117) (lf 6778626117)) (lf 128108608413863)) (node (node (lf 7600842271574581133446) (lf 14630871130) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884532267569981440010) (lf 139653010145376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 1044939578160955428) (lf 114912724082829) (lf 114912724082829)) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 8633886960198017777692) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849705) (lf 7010438362724686807048) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 1071984268622544976) (lf 14698569875) (lf 14698569875)) (lf 3482023)) (node (node (lf 1279039888305586188) (lf 9371783753541599313964) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11585104751532957843482) (lf 6493947545257412608012) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 105784551419033653416149022) (lf 3277119))) (node (node (node (lf 92368641532038) (lf 3506559) (lf 92368641532038) (lf 92368641532038)) (node (lf 88859811120682653817520134) (lf 131953878499386) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486173379) (lf 6125039693076896153626) (lf 127007486173379) (lf 127007486173379)) (lf 1925227)) (node (node (lf 10805715081) (lf 85772107743256) (lf 10805715081) (lf 10805715081)) (node (lf 24741897609229) (lf 720652914447876108) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1044931881982099498) (lf 7449731143) (lf 7449731143)) (lf 958563)) (node (node (lf 1677910037) (lf 117658213859356) (lf 1677910037) (lf 1677910037)) (node (lf 12550840499) (lf 7231862342004387381256) (lf 12550840499) (lf 12550840499)) (lf 5839052823) (lf 3227925)) (node (node (lf 6375596055) (lf 8633995059783214399540) (lf 6375596055) (lf 6375596055)) (node (lf 1417373) (lf 7010528436916257636364) (lf 1417373) (lf 1417373)) (lf 140202699612367) (lf 3457357))) (node (node (node (lf 95118293082253) (lf 11274616843) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322024707295297670) (lf 119860995244116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565257) (lf 1071984264998666266) (lf 565257) (lf 565257)) (lf 62129856929895)) (node (node (lf 12013723795) (lf 7822338305145354944536) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 855777395541000234) (lf 3288719403) (lf 3288719403)) (node (lf 7583965261) (lf 7674737344151785357360) (lf 7583965261) (lf 7583965261)) (lf 15168323762)) (node (node (lf 720660063086346376) (lf 6863008542915004121128) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99517816152213) (lf 1044939576281907208) (lf 99517816152213) (lf 99517816152213)) (lf 6510272537) (lf 3211553)) (node (node (lf 6509830173) (lf 9371999930721760002100) (lf 6509830173) (lf 6509830173)) (node (lf 140200551833775) (lf 7453160227091591118868) (lf 140200551833775) (lf 140200551833775)) (lf 123710025113761) (lf 3342687)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 9371954895824997842998) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 7231979442191768993812) (lf 14161584323) (lf 14161584323)) (lf 13134604253569890156580)) (node (node (lf 1302673) (lf 1053944576715079738) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 123159932829786) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634058123378647646346) (lf 7453232293481722200100) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 131407411994831)) (node (node (lf 810733705035423890) (lf 139648178307096) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8781505959783715651750) (lf 7231754255613330292744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 7674737355146901635140) (lf 6107603027) (lf 6107603027)) (lf 14093884496544365527102)) (node (node (lf 8043492070650799079562) (lf 131952670539816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855784546461073558) (lf 7453151215494289850380) (lf 855784546461073558) (lf 855784546461073558)) (lf 122060489179290) (lf 3375413))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 981886980059775034) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021381) (lf 1044928582104989718) (lf 55531042021381) (lf 55531042021381)) (lf 131407143297191)) (node (node (lf 3288473613) (lf 1138788) (lf 3288473613) (lf 3288473613)) (node (lf 129205167038635) (lf 16107044964) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968260748) (lf 1044957170347261988) (lf 114362968260748) (lf 114362968260748)) (lf 1657386792661942320)) (node (node (lf 100615985504407) (lf 819740900799725596) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030800529) (lf 5903651732698609958920) (lf 132503030800529) (lf 132503030800529)) (lf 5704818709) (lf 3227913)) (node (node (lf 88521223348365) (lf 117659287601196) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325083) (lf 6125039685380314759180) (lf 12819325083) (lf 12819325083)) (lf 123710025195735) (lf 3522881))) (node (node (node (lf 352267) (lf 819738704393715736) (lf 352267) (lf 352267)) (node (lf 100616656707747) (lf 116561923440716) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035941177349128326) (lf 7231844337501482516506) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13355992209000575352874)) (node (node (lf 14027071633) (lf 92369177608216) (lf 14027071633) (lf 14027071633)) (node (lf 1351104630041640972) (lf 855760903269236748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 8781505956480817807402) (lf 14966989007) (lf 14966989007)) (lf 974931)) (node (node (lf 1677910025) (lf 9371954881531346681884) (lf 1677910025) (lf 1677910025)) (node (lf 12282388643) (lf 6494001586253917896712) (lf 12282388643) (lf 12282388643)) (lf 122609976631447) (lf 3277079)) (node (node (lf 12819112095) (lf 8486457135990288580660) (lf 12819112095) (lf 12819112095)) (node (lf 4228341807) (lf 7010555458514021908492) (lf 4228341807) (lf 4228341807)) (lf 9371954918371161194702) (lf 3424597))) (node (node (node (lf 774704907479523466) (lf 94567328940076) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 22542605918217) (lf 1053958868151599188) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 1044931881311010848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856897071)) (node (node (lf 7748434236364146507923) (lf 8043735262827291246616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 936845487368699952) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 1044957171152568368) (lf 62128917192721) (lf 62128917192721)) (lf 8523800679)) (node (node (lf 87971199107208) (lf 102265856147496) (lf 87971199107208) (lf 87971199107208)) (node (lf 4228309043) (lf 1044942874816839688) (lf 4228309043) (lf 4228309043)) (lf 696345) (lf 3211559)) (node (node (lf 123705863954589) (lf 837769592960401462) (lf 123705863954589) (lf 123705863954589)) (node (lf 1144019321196298398) (lf 6272586620770541846548) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 123709957996704) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 8633995060882726027318) (lf 123705863905425) (lf 123705863905425)) (node (lf 516129) (lf 8191048004439824875540) (lf 516129) (lf 516129)) (lf 6778806307)) (node (node (lf 139275) (lf 12080021511) (lf 139275) (lf 139275)) (node (lf 26940786647049) (lf 128657088397396) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 8191210140623480274976) (lf 129206509478091) (lf 129206509478091)) (lf 110621361574202983892762670)) (node (node (lf 46732801187861) (lf 8265123213309972791320) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 891820486613844036) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 8191237178713918963774) (lf 123709085556881) (lf 123709085556881)) (lf 7986667575)) (node (node (lf 50031738724379) (lf 8486466136592473571368) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 1071984263790706696) (lf 34638307680295) (lf 34638307680295)) (lf 50033349713947) (lf 3408169))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 9371981917422762115126) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 1044957169273520148) (lf 14161633475) (lf 14161633475)) (lf 13208400242012121219110)) (node (node (lf 1695883) (lf 14227767303) (lf 1695883) (lf 1695883)) (node (lf 1044928033423917192) (lf 131956025983066) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 7231889378995314442276) (lf 42336231399437) (lf 42336231399437)) (lf 140203773452463)) (node (node (lf 1237015) (lf 7822194192156302082076) (lf 1237015) (lf 1237015)) (node (lf 3288702993) (lf 5903624711100845686792) (lf 3288702993) (lf 3288702993)) (node (lf 14698586323) (lf 1071984267817238596) (lf 14698586323) (lf 14698586323)) (lf 140203706269886)) (node (node (lf 18143888236565) (lf 6863008545114027376684) (lf 18143888236565) (lf 18143888236565)) (node (lf 434217) (lf 5682272791614206427148) (lf 434217) (lf 434217)) (lf 53332690034767) (lf 3522869))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 98967322140834) (lf 9371954898024021098554) (lf 98967322140834) (lf 98967322140834)) (node (lf 116561924366530) (lf 8191210135125922136086) (lf 116561924366530) (lf 116561924366530)) (lf 1071983720075411622)) (node (node (lf 3288604689) (lf 16107266160) (lf 3288604689) (lf 3288604689)) (node (lf 8633859947400709554314) (lf 131957099724906) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 7231979452087373643814) (lf 5436465223) (lf 5436465223)) (lf 132506789224625)) (node (node (lf 118209782210711) (lf 9371783744745506291740) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026295952) (lf 7305631303900850290696) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 117112082825364) (lf 3244301)) (node (node (lf 2214846487) (lf 126455380754476) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 7305631306099873546252) (lf 105015911211163) (lf 105015911211163)) (lf 140202833862871) (lf 3293511))) (node (node (node (lf 1663115) (lf 10201653272) (lf 1663115) (lf 1663115)) (node (lf 100617059360931) (lf 8855473095452583051340) (lf 100617059360931) (lf 100617059360931)) (node (lf 581701) (lf 7453250302382673575962) (lf 581701) (lf 581701)) (lf 129207851638955)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 792721503199559712) (lf 11611234469) (lf 11611234469)) (node (lf 14966972615) (lf 7305766433879904206896) (lf 14966972615) (lf 14966972615)) (lf 811091)) (node (node (lf 2214797321) (lf 126454307012636) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 7453277314084833198088) (lf 1482805) (lf 1482805)) (lf 118211594469526) (lf 3277083)) (node (node (lf 12819095703) (lf 9371927873127721943092) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 1044939576550342668) (lf 69823216705591) (lf 69823216705591)) (lf 9371950412022486253726) (lf 3391835)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 1008894837821472912) (lf 8486457137089800208438) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1597507) (lf 6493974571253223391252) (lf 1597507) (lf 1597507)) (lf 15504007331)) (node (node (lf 385035) (lf 12214255623) (lf 385035) (lf 385035)) (node (lf 97318121824421) (lf 9371927891819419615318) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416439491) (lf 7674728328156437577760) (lf 120410416439491) (lf 120410416439491)) (lf 132507192090799)) (node (node (lf 117108257235091) (lf 8855446045267516456984) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 130857453920366) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 8191246185913173721150) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1007675)) (node (node (lf 102814874558611) (lf 123156577386536) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841239) (lf 6051198665889813790732) (lf 105015642841239) (lf 105015642841239)) (lf 12765696388194831515674) (lf 3375405))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 8633995063081749282874) (lf 1351717) (lf 1351717)) (node (lf 6778560579) (lf 7010456384819777716246) (lf 6778560579) (lf 6778560579)) (lf 128108608643239)) (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 126458870415456) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 7305703376888051138596) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 9372026984762365821102)) (node (node (lf 84023517438318590189256710) (lf 8043591149838238384156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494582086001678942224) (lf 7674512142180183867400) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 8781650087062056714310) (lf 14430134467) (lf 14430134467)) (lf 3227907)) (node (node (lf 1279039888305635348) (lf 9371765739143089799212) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576050203) (lf 7674521151578461880332) (lf 34638576050203) (lf 34638576050203)) (lf 69825498701903) (lf 3473723))) (node (node (node (lf 92919001391241) (lf 3408255) (lf 92919001391241) (lf 92919001391241)) (node (lf 56628540153895) (lf 9371981919621785370682) (lf 56628540153895) (lf 56628540153895)) (node (lf 6912925767) (lf 7674728322658879438870) (lf 6912925767) (lf 6912925767)) (lf 15638249640)) (node (node (lf 10805715085) (lf 6715317487938654404632) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 666609718516678668) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 7010555475006696325162) (lf 6375989323) (lf 6375989323)) (lf 132507124760752)) (node (node (lf 7896026205551489900678) (lf 8486457122796149047324) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959857203) (lf 6125057697579801018376) (lf 3959857203) (lf 3959857203)) (lf 6376054867) (lf 3260687)) (node (node (lf 4228112411) (lf 100067638165556) (lf 4228112411) (lf 4228112411)) (node (lf 1532061) (lf 1044925282898968588) (lf 1532061) (lf 1532061)) (lf 122610245099727) (lf 3342667))) (node (node (node (lf 80999653353768227677749252) (lf 10470088732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486285992611741450374) (lf 139651667968076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581641) (lf 8191210137324945391642) (lf 581641) (lf 581641)) (lf 129207784521898)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 11611185293) (lf 792723702625468452) (lf 11611185293) (lf 11611185293)) (node (lf 7583965263) (lf 7305793455477668479024) (lf 7583965263) (lf 7583965263)) (lf 1859795)) (node (node (lf 84122774184073) (lf 139648446742556) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363716796102272647188) (lf 7231979435594699227144) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 712789) (lf 3473693)) (node (node (lf 1318945) (lf 8634112153373526245428) (lf 1318945) (lf 1318945)) (node (lf 140200551866551) (lf 1071984264059142156) (lf 140200551866551) (lf 140200551866551)) (lf 53332689952801) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 117659958689846) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 1044926382947483668) (lf 5033746499) (lf 5033746499)) (lf 55531981545509)) (node (node (lf 81605370723245044590002182) (lf 1144014370239397942) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128104984289447) (lf 128657222615126) (lf 128104984289447) (lf 128104984289447)) (node (lf 8043708269824413548682) (lf 6272640672762163413028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140203907735759)) (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 6051162634893771505672) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898653840) (lf 1044949475510583358) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 14093884496544902529118)) (node (node (lf 120409073901723) (lf 1144006672785375272) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465887019158) (lf 7010429357724455305228) (lf 104465887019158) (lf 104465887019158)) (lf 120410684874907) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778691653) (lf 6125057705276382412822) (lf 6778691653) (lf 6778691653)) (lf 131407143526599)) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 15435874404) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 1044942876695887908) (lf 114912724033677) (lf 114912724033677)) (lf 62129856716849)) (node (node (lf 87421443301523) (lf 98966515908636) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318390276241) (lf 7231799291609604079624) (lf 97318390276241) (lf 97318390276241)) (node (lf 8043744303020015894674) (lf 1071984269562069086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3383707)) (node (node (lf 88521223397525) (lf 112161729380396) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104749883086422042) (lf 7010456379322219577356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 105785658228184424664121374) (lf 3350935))) (node (node (node (lf 92369178402950) (lf 3539327) (lf 92369178402950) (lf 92369178402950)) (node (lf 88859811120685952419553286) (lf 9372026955618059157562) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023044291) (lf 6272613645666841002010) (lf 127008023044291) (lf 127008023044291)) (lf 61030076604459)) (node (node (lf 11879456905) (lf 9371648634557661675544) (lf 11879456905) (lf 11879456905)) (node (lf 26941055082509) (lf 738667312957390860) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 7231979454286396899370) (lf 7449862223) (lf 7449862223)) (lf 958547)) (node (node (lf 18143619768329) (lf 119857237147676) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 7453223270889304653832) (lf 12148170915) (lf 12148170915)) (lf 52232641372183) (lf 3162391)) (node (node (lf 6375858207) (lf 8855355988668131672116) (lf 6375858207) (lf 6375858207)) (node (lf 102266662387868) (lf 7305676342096147333132) (lf 102266662387868) (lf 102266662387868)) (lf 140202699612319) (lf 3490125))) (node (node (node (lf 112710479126669) (lf 11275427880) (lf 112710479126669) (lf 112710479126669)) (node (lf 1384489) (lf 9371927890719907987540) (lf 1384489) (lf 1384489)) (node (lf 663561) (lf 1044925284241145888) (lf 663561) (lf 663561)) (lf 69826572574827)) (node (node (lf 14161207443) (lf 8265060162915189489688) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 891806192560029738) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 1044943977012838448) (lf 62128917192781) (lf 62128917192781)) (lf 958565)) (node (node (lf 720660063086346376) (lf 100066832859176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148056213) (lf 7305793433487435923464) (lf 12148056213) (lf 12148056213)) (lf 712729) (lf 3277089)) (node (node (lf 6509830169) (lf 131953475846196) (lf 6509830169) (lf 6509830169)) (node (lf 140200551833759) (lf 7674521155976508391444) (lf 140200551833759) (lf 140200551833759)) (lf 15101313232) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 1053942375477182518) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 8191210134026410508308) (lf 15235326147) (lf 15235326147)) (lf 1603345245796859940)) (node (node (lf 1433745) (lf 12483354682) (lf 1433745) (lf 1433745)) (node (lf 128104447385737) (lf 14630551642) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478159274122) (lf 8191102056431446442020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407411994799)) (node (node (lf 954848893111279762) (lf 6862945485923151052828) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1450033) (lf 7453115184498247565320) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1044943978355015748) (lf 6107619411) (lf 6107619411)) (lf 140203773386943)) (node (node (lf 8043618172539944263818) (lf 139649252048936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 450613) (lf 7674512144379207122956) (lf 450613) (lf 450613)) (lf 120410617757850) (lf 3391797))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 88253503491431971867082756) (lf 8634058113476532584506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 1044931880639922198) (lf 117111747289283) (lf 117111747289283)) (lf 1071984270166999238)) (node (node (lf 5435957261) (lf 15436177510) (lf 5435957261) (lf 5435957261)) (node (lf 129204361715875) (lf 17046683748) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713499443340) (lf 1071984265669754916) (lf 112713499443340) (lf 112713499443340)) (lf 202317723467824)) (node (node (lf 118208171548823) (lf 8633895967397272535068) (lf 118208171548823) (lf 118208171548823)) (node (lf 797232803100295312) (lf 6493947543058389352456) (lf 797232803100295312) (lf 797232803100295312)) (lf 12544308434414017740820) (lf 3260681)) (node (node (lf 10805813389) (lf 119858310889516) (lf 10805813389) (lf 10805813389)) (node (lf 12550824107) (lf 6272613637970259607564) (lf 12550824107) (lf 12550824107)) (lf 123710025195727) (lf 3547567))) (node (node (node (lf 614411) (lf 837753102903230488) (lf 614411) (lf 614411)) (node (lf 127004935774371) (lf 117661435084876) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035945575395639430) (lf 7305631313796454940698) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13355992207350703931434)) (node (node (lf 14027202705) (lf 6715389545532692463640) (lf 14027202705) (lf 14027202705)) (node (lf 1351106279510409228) (lf 936825696159399948) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 1044942877098541098) (lf 16040730831) (lf 16040730831)) (lf 974899)) (node (node (lf 204823) (lf 1035913683048103964) (lf 204823) (lf 204823)) (node (lf 12282388627) (lf 1044926382142177288) (lf 12282388627) (lf 12282388627)) (lf 118211661586583) (lf 3293463)) (node (node (lf 14966595743) (lf 116560312827956) (lf 14966595743) (lf 14966595743)) (node (lf 4228341791) (lf 7305703363693911605260) (lf 4228341791) (lf 4228341791)) (lf 8265145767599913156766) (lf 3473749))) (node (node (node (lf 918820095555379338) (lf 1053936880133685292) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288670247) (lf 14227898452) (lf 3288670247) (lf 3288670247)) (node (lf 99740291233317385855918090) (lf 8781442900588476366880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 69826438324327)) (node (node (lf 1220629) (lf 8486457120597125791768) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 936845487771353136) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 1071984266475061296) (lf 123709085573325) (lf 123709085573325)) (lf 8523800663)) (node (node (lf 87971199090824) (lf 9371783751342576058408) (lf 87971199090824) (lf 87971199090824)) (node (lf 4228309031) (lf 7674737322161552801800) (lf 4228309031) (lf 4228309031)) (lf 794649) (lf 3227943)) (node (node (lf 123705863954585) (lf 8486340043499488362550) (lf 123705863954585) (lf 123705863954585)) (node (lf 1144019321196232862) (lf 6493947549655459119124) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15101198496) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 112162400469046) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4228259873) (lf 1044919785877618708) (lf 4228259873) (lf 4228259873)) (lf 7181492323)) (node (node (lf 253969) (lf 12080701492) (lf 253969) (lf 253969)) (node (lf 2751766537) (lf 131955623329876) (lf 2751766537) (lf 2751766537)) (node (lf 120410282221763) (lf 1044939577892519968) (lf 120410282221763) (lf 120410282221763)) (lf 132507192090855)) (node (node (lf 83417800140907063963435012) (lf 119856968712216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 127556503167044) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 1044942878440718398) (lf 132505178579089) (lf 132505178579089)) (lf 1040507)) (node (node (lf 50031738740763) (lf 117659019165736) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 5534689831825006821388) (lf 34638307581975) (lf 34638307581975)) (lf 12765696389844703002698) (lf 3195179))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 128655075131446) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 1071984264596013076) (lf 15235375299) (lf 15235375299)) (lf 13208400238163494748198)) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (node (lf 1044931881915957384) (lf 9372026973210245202010) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388872717) (lf 7305676355290286866468) (lf 44535388872717) (lf 44535388872717)) (lf 9372026984762366017742)) (node (node (lf 30238650343447) (lf 774704904525938716) (lf 30238650343447) (lf 30238650343447)) (node (lf 7583703085) (lf 6124985639985762959368) (lf 7583703085) (lf 7583703085)) (node (lf 14295916739) (lf 1044946177512521798) (lf 14295916739) (lf 14295916739)) (lf 140203706269886)) (node (node (lf 18143888236557) (lf 819749696892747820) (lf 18143888236557) (lf 18143888236557)) (node (lf 434201) (lf 5903633720499123699724) (lf 434201) (lf 434201)) (lf 69825498701915) (lf 3359035))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 98967590576290) (lf 12483067962) (lf 98967590576290) (lf 98967590576290)) (node (lf 14228750533) (lf 1044939577221431318) (lf 14228750533) (lf 14228750533)) (lf 132506789404841)) (node (node (lf 5436088337) (lf 17046757502) (lf 5436088337) (lf 5436088337)) (node (lf 8633913991695816810634) (lf 139653681234026) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6376005711) (lf 7305766428382346068006) (lf 6376005711) (lf 6376005711)) (lf 132507124957392)) (node (node (lf 6715326495144419672198) (lf 112160655638556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961228892078224) (lf 7674566185375712411656) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 117112082825364) (lf 3162383)) (node (node (lf 4228128799) (lf 128654404042796) (lf 4228128799) (lf 4228128799)) (node (lf 855786745484361882) (lf 7674566187574735667212) (lf 855786745484361882) (lf 855786745484361882)) (lf 123710025162911) (lf 3342663))) (node (node (node (lf 1155085) (lf 10201686040) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 126457528238156) (lf 127005875298467) (lf 127005875298467)) (node (lf 4765294601) (lf 8191147086930162090010) (lf 4765294601) (lf 4765294601)) (lf 130857656139978)) (node (node (lf 1812127763) (lf 9371756720948718764056) (lf 1812127763) (lf 1812127763)) (node (lf 11611234445) (lf 855771897982861344) (lf 11611234445) (lf 11611234445)) (node (lf 16040714439) (lf 8191210149419573297200) (lf 16040714439) (lf 16040714439)) (lf 811059)) (node (node (lf 270361) (lf 128653330300956) (lf 270361) (lf 270361)) (node (lf 3557187621) (lf 7674638242969750470664) (lf 3557187621) (lf 3557187621)) (lf 122060220711062) (lf 3293467)) (node (node (lf 14966579351) (lf 123157382692916) (lf 14966579351) (lf 14966579351)) (node (lf 96114251522628260181950494) (lf 7453367388276404027404) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1843297) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 1008894837687255184) (lf 8634031089679745056822) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 4765294659) (lf 7010483405318030360596) (lf 4765294659) (lf 4765294659)) (lf 15772442819)) (node (node (lf 385031) (lf 12214919222) (lf 385031) (lf 385031)) (node (lf 92919941079177) (lf 123159664394326) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206509461699) (lf 1044942876427452448) (lf 129206509461699) (lf 129206509461699)) (lf 140203907735783)) (node (node (lf 117108525670547) (lf 123155503644696) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 5460866824533992112136) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 1044943977952362558) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 25502367860)) (node (node (lf 120407060603027) (lf 1035920280117870632) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 6124985642184786214924) (lf 100617327796375) (lf 100617327796375)) (lf 122610245066955) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3473779) (lf 4630585349) (lf 4630585349)) (node (lf 55528088969251) (lf 112162668904506) (lf 55528088969251) (lf 55528088969251)) (node (lf 55531042021443) (lf 7010483406417541988374) (lf 55531042021443) (lf 55531042021443)) (lf 131407277777095)) (node (node (lf 1695903) (lf 14362435670) (lf 1695903) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 128657893703776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920055308) (lf 1044931881579446308) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 9372026984762097385646)) (node (node (lf 84023517546404981246148614) (lf 810733701544968220) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318524526761) (lf 1044916486537379848) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1071984267951456326) (lf 14430134419) (lf 14430134419)) (lf 3252619)) (node (node (lf 1279039888305635340) (lf 8633913990591875072044) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11585104751532957909034) (lf 6125012663782550487052) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 69825498701855) (lf 3506491))) (node (node (node (lf 756688309946753158) (lf 3441023) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 88858040197222780681601030) (lf 128655343566906) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 7674737329858134196246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131957033582760)) (node (node (lf 11879456909) (lf 702645111464624152) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 666609718919331852) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 7305703380186586021930) (lf 7449731147) (lf 7449731147)) (lf 132506722107568)) (node (node (lf 7896026205551422750854) (lf 116558702215196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 6272631650169745866760) (lf 3959873587) (lf 3959873587)) (lf 6376054855) (lf 3293455)) (node (node (lf 6375596059) (lf 102266661453876) (lf 6375596059) (lf 6375596059)) (node (lf 1482925) (lf 6494001588452941152268) (lf 1482925) (lf 1482925)) (lf 140202699612375) (lf 3375437))) (node (node (node (lf 81000833945388945089052676) (lf 10470121500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8486322021408760414342) (lf 117661971955796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 663621) (lf 1044942876024799258) (lf 663621) (lf 663621)) (lf 1071985919098699946)) (node (node (lf 14161191059) (lf 8264979098121896673304) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 936838890701586468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192783) (lf 7674728336952530599984) (lf 62128917192783) (lf 62128917192783)) (lf 1859763)) (node (node (lf 88520954929289) (lf 94569274638376) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170917) (lf 7305766411889671651336) (lf 12148170917) (lf 12148170917)) (lf 5839167513) (lf 3490077)) (node (node (lf 2214830105) (lf 126455917625396) (lf 2214830105) (lf 2214830105)) (node (lf 140200551866543) (lf 5682272796012252938260) (lf 140200551866543) (lf 140200551866543)) (lf 6510223393) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1044928581970771988) (lf 13356277955) (lf 13356277955)) (lf 1603345245797105732)) (node (node (lf 1187979) (lf 981886982677020730) (lf 1187979) (lf 1187979)) (node (lf 128104447402121) (lf 131955757547606) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 6494001601647080685604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203907735727)) (node (node (lf 117110136316053) (lf 128653061865496) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 6272523563778688778248) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8781587032269226901566) (lf 1728595) (lf 1728595)) (lf 14093884496544902529086)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (node (lf 100617260679318) (lf 7231790286609372577804) (lf 100617260679318) (lf 100617260679318)) (lf 122060489244874) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 55528894308389) (lf 9371900854828492554298) (lf 55528894308389) (lf 55528894308389)) (node (lf 6778560517) (lf 7010501420816051503126) (lf 6778560517) (lf 6778560517)) (lf 131407143526567)) (node (node (lf 1140957193) (lf 15033524320) (lf 1140957193) (lf 1140957193)) (node (lf 102815948431523) (lf 15704342628) (lf 102815948431523) (lf 102815948431523)) (node (lf 114362968260804) (lf 7674755351953225105444) (lf 114362968260804) (lf 114362968260804)) (lf 202317723713616)) (node (node (lf 100615582834835) (lf 9371756723147742019612) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030833321) (lf 8191029983444245594120) (lf 132503030833321) (lf 132503030833321)) (lf 5704933445) (lf 3178761)) (node (node (lf 10805813403) (lf 954857685714108460) (lf 10805813403) (lf 10805813403)) (node (lf 12819325107) (lf 7231817308207136849932) (lf 12819325107) (lf 12819325107)) (lf 105785658228184424395685918) (lf 3375425))) (node (node (node (lf 106507) (lf 702645114081869848) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 139650460008506) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 6493974574551758274586) (lf 127008023109831) (lf 127008023109831)) (lf 13355992209000575549514)) (node (node (lf 14026940553) (lf 6862945483724127797272) (lf 14026940553) (lf 14026940553)) (node (lf 1351106279510458404) (lf 792710508083281932) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 7674701312056231444522) (lf 14027448523) (lf 14027448523)) (lf 958515)) (node (node (lf 2214797335) (lf 1008892085149630492) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 1044925282630533128) (lf 12148170899) (lf 12148170899)) (lf 103367511432038389123694614) (lf 3211543)) (node (node (lf 10805829787) (lf 112162266251316) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 7453250294686092181516) (lf 1564735) (lf 1564735)) (lf 140202699579599) (lf 3227987))) (node (node (node (lf 112711552868493) (lf 954857688331354156) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786663461) (lf 1008922871475208276) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 6494019613846566944800) (lf 1663051) (lf 1663051)) (lf 69826572574823)) (node (node (lf 12013756563) (lf 8855355973274968883224) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 936842188833816618) (lf 4228259887) (lf 4228259887)) (node (lf 7584096337) (lf 8191264192615101841456) (lf 7584096337) (lf 7584096337)) (lf 958549)) (node (node (lf 87971199107220) (lf 9371765736944066543656) (lf 87971199107220) (lf 87971199107220)) (node (lf 99517749035156) (lf 7453367386077380771848) (lf 99517749035156) (lf 99517749035156)) (lf 794709) (lf 3195173)) (node (node (lf 87046200935750735069642768) (lf 139650057355316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 860289795624386718) (lf 1044917586854330388) (lf 860289795624386718) (lf 860289795624386718)) (lf 15101313184) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 12214632502) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 1044939577087213588) (lf 13624729795) (lf 13624729795)) (lf 1892455)) (node (node (lf 1695889) (lf 12483387450) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 126458467762266) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679437) (lf 1044926384021225508) (lf 1679437) (lf 1679437)) (lf 140203773485263)) (node (node (lf 954862087250813074) (lf 8264898035527627112476) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7583703087) (lf 7674476113383164837896) (lf 7583703087) (lf 7583703087)) (node (lf 5839151123) (lf 1044946177378304068) (lf 5839151123) (lf 5839151123)) (lf 17114710238)) (node (node (lf 8043618171440365453450) (lf 810742497637990444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3691421737) (lf 8191020978444014092300) (lf 3691421737) (lf 3691421737)) (lf 999919527894007962) (lf 3424565))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 119859250413626) (lf 95119098552483) (lf 95119098552483)) (node (lf 116561924366530) (lf 7231979443291280621590) (lf 116561924366530) (lf 116561924366530)) (lf 1071984270166999206)) (node (node (lf 2214731785) (lf 15704580202) (lf 2214731785) (lf 2214731785)) (node (lf 129205167055019) (lf 128658296356966) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362968211596) (lf 1044928583178731558) (lf 114362968211596) (lf 114362968211596)) (lf 132507192074449)) (node (node (lf 118209782161559) (lf 100066027552796) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026328744) (lf 7010456377123196321800) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 117112149942421) (lf 3293449)) (node (node (lf 720662262378037388) (lf 123156845821996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12550758555) (lf 6493974566855176880140) (lf 12550758555) (lf 12550758555)) (lf 140202833862875) (lf 3211591))) (node (node (node (lf 1155211) (lf 981868290979348504) (lf 1155211) (lf 1155211)) (node (lf 100617059377319) (lf 119860458373196) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865442438) (lf 8191093043734633545754) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 131407411962059)) (node (node (lf 7674638256168252833928) (lf 94568200896536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292645) (lf 127552745070604) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1044943976610185258) (lf 13893198023) (lf 13893198023)) (lf 1007715)) (node (node (lf 1677893641) (lf 1080949679992897564) (lf 1677893641) (lf 1677893641)) (node (lf 12550824099) (lf 6494019600652427411464) (lf 12550824099) (lf 12550824099)) (lf 122609976533143) (lf 3326231)) (node (node (lf 10671579287) (lf 9371900851529957670964) (lf 10671579287) (lf 10671579287)) (node (lf 8523341883) (lf 1044931879968833548) (lf 8523341883) (lf 8523341883)) (lf 9371954918371161194654) (lf 3490133))) (node (node (node (lf 918828891648401546) (lf 1080958477897957420) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26940786663433) (lf 1144030862041186388) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 7231979448788838760480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826438324303)) (node (node (lf 29139004497941) (lf 116558433779736) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 127555160989744) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595533) (lf 7305793463174249873470) (lf 132505178595533) (lf 132505178595533)) (lf 8523800631)) (node (node (lf 1269787) (lf 112161460944936) (lf 1269787) (lf 1269787)) (node (lf 4228309015) (lf 1044943974328483848) (lf 4228309015) (lf 4228309015)) (lf 1794139) (lf 3260711)) (node (node (lf 88521223381137) (lf 8633913996089433210934) (lf 88521223381137) (lf 88521223381137)) (node (lf 1144019320927797406) (lf 7010456383720266088468) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1859683) (lf 3424613))))) (node (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 1008894837821505688) (lf 7896161326730020814902) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 401441) (lf 6125039689778361270292) (lf 401441) (lf 401441)) (lf 15772475619)) (node (node (lf 385041) (lf 12080021515) (lf 385041) (lf 385041)) (node (lf 3288670217) (lf 139652204838996) (lf 3288670217) (lf 3288670217)) (node (lf 129206375243971) (lf 8781505950983259668512) (lf 129206375243971) (lf 129206375243971)) (lf 140203907735787)) (node (node (lf 86321931657363) (lf 9371927857734559154200) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 127556637384774) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 8781532989073698357310) (lf 132506252353681) (lf 132506252353681)) (lf 1007723)) (node (node (lf 85231410240267290920763402) (lf 981877084455125032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 65425170161703) (lf 5682263784414951669772) (lf 65425170161703) (lf 65425170161703)) (lf 12765696389844703002650) (lf 3260715))) (node (node (node (lf 873787397950750854) (lf 3359091) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15235113123) (lf 131953610063926) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 5903651740395191353366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407277777123)) (node (node (lf 1433735) (lf 14227767307) (lf 1433735) (lf 1433735)) (node (lf 1044931881915941000) (lf 139652607492186) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1495239061920104516) (lf 1044928583044513828) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 9372026984762366017710)) (node (node (lf 47832447000599) (lf 94568469331996) (lf 47832447000599) (lf 47832447000599)) (node (lf 7583703081) (lf 7010429355525432049672) (lf 7583703081) (lf 7583703081)) (node (lf 14295916691) (lf 1044949476047454278) (lf 14295916691) (lf 14295916691)) (lf 3187075)) (node (node (lf 15944730714125) (lf 8633895976193365557292) (lf 15944730714125) (lf 15944730714125)) (node (lf 335897) (lf 7231799293808627335180) (lf 335897) (lf 335897)) (lf 53332690034719) (lf 3391803))) (node (node (node (lf 2751602697) (lf 3359103) (lf 2751602697) (lf 2751602697)) (node (lf 98967590600869) (lf 1144016568390025274) (lf 98967590600869) (lf 98967590600869)) (node (lf 1630279) (lf 7305793441184017317910) (lf 1630279) (lf 1630279)) (lf 16108036326)) (node (node (lf 5436219409) (lf 17046790270) (lf 5436219409) (lf 5436219409)) (node (lf 8633913990596238000266) (lf 139654083887216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449747535) (lf 1044939578295173158) (lf 7449747535) (lf 7449747535)) (lf 132507124957360)) (node (node (lf 7895918115861830975622) (lf 8043735265026314502172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 8191075019440519381000) (lf 1466419) (lf 1466419)) (lf 14295793812) (lf 3211535)) (node (node (lf 6375612447) (lf 131952938975276) (lf 6375612447) (lf 6375612447)) (node (lf 1532085) (lf 7010501415318493364236) (lf 1532085) (lf 1532085)) (lf 140202833862863) (lf 3195211))) (node (node (node (lf 24740957921293) (lf 1143997877564981272) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875364007) (lf 128656551526476) (lf 127005875364007) (lf 127005875364007)) (node (lf 663623) (lf 1044931880908357658) (lf 663623) (lf 663623)) (lf 130857656139946)) (node (node (lf 10134659219) (lf 7527091320773662916632) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 855771898385514528) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 1044939578966261808) (lf 16040845519) (lf 16040845519)) (lf 679987)) (node (node (lf 204809) (lf 131951865233436) (lf 204809) (lf 204809)) (node (lf 3557187605) (lf 1044931879700398088) (lf 3557187605) (lf 3557187605)) (lf 999917328870719638) (lf 3326235)) (node (node (lf 14966841503) (lf 1053941275965554740) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 1044942875085275148) (lf 105015911309487) (lf 105015911309487)) (lf 6510338129) (lf 3473755)))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 7231844334202947633172) (lf 5033730115) (lf 5033730115)) (lf 15772442787)) (node (node (lf 385055) (lf 12214255627) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 14362116182) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314800843) (lf 7674737335355692335136) (lf 129207314800843) (lf 129207314800843)) (lf 132507192058063)) (node (node (lf 117110136283283) (lf 9371954879332323426328) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 5682227753418909384712) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906966672) (lf 1044946176975650878) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2089087)) (node (node (lf 120409073885339) (lf 1053934678895788072) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 6272559594774731063308) (lf 105015642742935) (lf 105015642742935)) (lf 122610245066907) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3539315) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 9371864826031473524794) (lf 55528894275619) (lf 55528894275619)) (node (lf 5704884293) (lf 8191075027137100775446) (lf 5704884293) (lf 5704884293)) (lf 131407277777063)) (node (node (lf 1695919) (lf 14630838362) (lf 1695919) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 131956428636256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 7231979450987862016036) (lf 114912724082885) (lf 114912724082885)) (lf 9372022478413690945710)) (node (node (lf 84023517546408279848181766) (lf 8486313007608072929308) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030849709) (lf 5903633718300100444168) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 1044957173300052048) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 102266124582956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957909018) (lf 6272586616372495335436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 69825364451415) (lf 3522875))) (node (node (node (lf 83572548509830) (lf 3473791) (lf 83572548509830) (lf 83572548509830)) (node (lf 88859811084653856798556166) (lf 9371999934020294885434) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 7674755344256643710998) (lf 118211393151171) (lf 118211393151171)) (lf 16108036264)) (node (node (lf 14026940557) (lf 8486204919017992585240) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131661) (lf 720652914045222924) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8191147095726255112234) (lf 6375989319) (lf 6375989319)) (lf 974965)) (node (node (lf 1253401) (lf 9371900838335818137628) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 6493992579054663139336) (lf 12282405043) (lf 12282405043)) (lf 6376054807) (lf 3326223)) (node (node (lf 4228112407) (lf 918833286741590068) (lf 4228112407) (lf 4228112407)) (node (lf 1482909) (lf 7453232280287582666764) (lf 1482909) (lf 1482909)) (lf 122610245099679) (lf 3440973))) (node (node (node (lf 81000834017446539126980612) (lf 774711504212951080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707362447494) (lf 981901273710936148) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5436383241) (lf 1044943975536443418) (lf 5436383241) (lf 5436383241)) (lf 1957999)) (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 127554355683364) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 1044942877501194288) (lf 6510223437) (lf 6510223437)) (lf 1728691)) (node (node (lf 88520954912905) (lf 98967321215016) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170901) (lf 7674701293364533772296) (lf 12148170901) (lf 12148170901)) (lf 794711) (lf 3522845)) (node (node (lf 53328528777241) (lf 128654940913716) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866527) (lf 7010438369321756573716) (lf 140200551866527) (lf 140200551866527)) (lf 1585320401457250336) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1044931880505704468) (lf 13624713411) (lf 13624713411)) (lf 1603345245797105700)) (node (node (lf 1187975) (lf 1008908580441292858) (lf 1187975) (lf 1187975)) (node (lf 97318121808009) (lf 139652339056726) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478226456714) (lf 7010510435711887654948) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 140203773485287)) (node (node (lf 117110136348821) (lf 131951596797976) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 6493884492663606050824) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1071984267414585406) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902398014)) (node (node (lf 6862900449933387776138) (lf 128654135607336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104465886920854) (lf 7305577262904345001996) (lf 104465886920854) (lf 104465886920854)) (lf 122060489244826) (lf 3309873))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 29140078338053) (lf 117660227125306) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042086981) (lf 8191093041535610290198) (lf 55531042086981) (lf 55531042086981)) (lf 127008828350631)) (node (node (lf 2214731789) (lf 1106020) (lf 2214731789) (lf 2214731789)) (node (lf 129204227498147) (lf 1144042956669141092) (lf 129204227498147) (lf 129204227498147)) (node (lf 936861435992506508) (lf 8191291207615796346916) (lf 936861435992506508) (lf 936861435992506508)) (lf 202317723713584)) (node (node (lf 118207768879251) (lf 7527091322972686172188) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833297) (lf 1044917586049024008) (lf 132503030833297) (lf 132503030833297)) (lf 46734814781461) (lf 3211529)) (node (node (lf 10537361549) (lf 116559775957036) (lf 10537361549) (lf 10537361549)) (node (lf 12819325099) (lf 7305604284502109274124) (lf 12819325099) (lf 12819325099)) (lf 105785658223678075989245982) (lf 3408193))) (node (node (node (lf 221195) (lf 774702708119928856) (lf 221195) (lf 221195)) (node (lf 96218610196643) (lf 8634031101774372962380) (lf 96218610196643) (lf 96218610196643)) (node (lf 963883583311200390) (lf 7010483408616565243930) (lf 963883583311200390) (lf 963883583311200390)) (lf 13355992209000575549482)) (node (node (lf 11879587985) (lf 8264898033328603856920) (lf 11879587985) (lf 11879587985)) (node (lf 1351106279510458380) (lf 792710508485935116) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 1044939578563608618) (lf 14027448519) (lf 14027448519)) (lf 974947)) (node (node (lf 1677910025) (lf 123155772080156) (lf 1677910025) (lf 1677910025)) (node (lf 12550856883) (lf 8781388844198808289288) (lf 12550856883) (lf 12550856883)) (lf 122609976631495) (lf 3227927)) (node (node (lf 10805829783) (lf 8043735278220454035508) (lf 10805829783) (lf 10805829783)) (node (lf 4228341815) (lf 1044928581433901068) (lf 4228341815) (lf 4228341815)) (lf 140202699579551) (lf 3375445))) (node (node (node (lf 112711552966797) (lf 963864887586111532) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751782949) (lf 123159530176596) (lf 2751782949) (lf 2751782949)) (node (lf 58829979623499) (lf 7453277327278972731424) (lf 58829979623499) (lf 58829979623499)) (lf 62129856897103)) (node (node (lf 14161240211) (lf 112160387203096) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 855780694075883568) (lf 7449485359) (lf 7449485359)) (node (lf 7583965201) (lf 1044949474571059248) (lf 7583965201) (lf 7583965201)) (lf 958517)) (node (node (lf 84122707067016) (lf 8633913988392851816488) (lf 84122707067016) (lf 84122707067016)) (node (lf 1499191) (lf 7674728314962298044424) (lf 1499191) (lf 1499191)) (lf 6510256153) (lf 3162407)) (node (node (lf 88521357631641) (lf 7822257256844736544822) (lf 88521357631641) (lf 88521357631641)) (node (lf 1144019321196298414) (lf 6125012668180596998164) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 123709957996704) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 1144014369366769718) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1044942875622146068) (lf 14161600707) (lf 14161600707)) (lf 61029808136231)) (node (node (lf 1302667) (lf 1144016569262653498) (lf 1302667) (lf 1302667)) (node (lf 792726454291169416) (lf 9371981937213971415130) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388921925) (lf 8781397866791225835556) (lf 44535388921925) (lf 44535388921925)) (lf 140203773485231)) (node (node (lf 954862087519248530) (lf 92369446043676) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288703017) (lf 5534689829625983565832) (lf 3288703017) (lf 3288703017)) (node (lf 102157552558725185994768402) (lf 1044949475913236548) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17114710206)) (node (node (lf 8043618172539877081226) (lf 8633886968994110799916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 450601) (lf 1044916486805815308) (lf 450601) (lf 450601)) (lf 1826911) (lf 3473717))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (node (lf 99517145063587) (lf 9371927876426256826426) (lf 99517145063587) (lf 99517145063587)) (node (lf 13691822274) (lf 7305766419586253045782) (lf 13691822274) (lf 13691822274)) (lf 1044962122311188646)) (node (node (lf 3288473609) (lf 15704612970) (lf 3288473609) (lf 3288473609)) (node (lf 129205167022243) (lf 131956831289446) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 7453277330577507614758) (lf 1695823) (lf 1695823)) (lf 132507192074417)) (node (node (lf 100615985488019) (lf 8633913981795782049820) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855234388183685070992) (lf 7010483398720960593928) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14295908548) (lf 3178765)) (node (node (lf 1302559) (lf 11543543852) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 7010483400919983849484) (lf 105015911276715) (lf 105015911276715)) (lf 123710025195679) (lf 3227975))) (node (node (node (lf 1269899) (lf 1008889888743620632) (lf 1269899) (lf 1269899)) (node (lf 127005338443943) (lf 123158993305676) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 6494001596149522546714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407411962027)) (node (node (lf 1204243) (lf 8043591147639215128600) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 765694407877148694) (lf 11879686315) (lf 11879686315)) (node (lf 14966972619) (lf 1071984266072408106) (lf 14966972619) (lf 14966972619)) (lf 1007699)) (node (node (lf 1677893641) (lf 10469802012) (lf 1677893641) (lf 1677893641)) (node (lf 12550824083) (lf 7231916385199915925512) (lf 12550824083) (lf 12550824083)) (lf 122060220809414) (lf 3195163)) (node (node (lf 12819095707) (lf 117659824472116) (lf 12819095707) (lf 12819095707)) (node (lf 8523341879) (lf 7231979437793722482700) (lf 8523341879) (lf 8523341879)) (lf 9371954918371161129118) (lf 3424599))) (node (node (node (lf 7527046286980976582794) (lf 11543830572) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2751782921) (lf 8634112170965712289876) (lf 2751782921) (lf 2751782921)) (node (lf 113813212455107) (lf 7305766425083811184672) (lf 113813212455107) (lf 113813212455107)) (lf 110620845065368920025317422)) (node (node (lf 46731190542357) (lf 9371900836136794882072) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 999903578733396030) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 7453367415764194721854) (lf 132506252353743) (lf 132506252353743)) (lf 7986798679)) (node (node (lf 32437673631771) (lf 116559507521576) (lf 32437673631771) (lf 32437673631771)) (node (lf 7986470967) (lf 7674755336560062316552) (lf 7986470967) (lf 7986470967)) (lf 52232909905947) (lf 3309863)) (node (node (lf 123705863938201) (lf 102266795671606) (lf 123705863938201) (lf 123705863938201)) (node (lf 9371806279240076607646) (lf 7231817312605183361044) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6913040483) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p40132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a7e30680268f1f20943c747638196081203cc0cb00ba0bac03c418780b2072c1d58763030d013e020816d01a2013a729c1cb00760e147294e9d802a008c22c445f808a117a74dc1db0bc51d8e3b182b09d33177c2f08e978a52166a722c6870e451d8e72287629d2b03642864e9387021dfa3e5c7b30f953a4602f81e11d053a3e011844080a300fc0284e8d81d2009a745c1d701613a260b585629d0f04d407c4e77842e09023c2c7850561355e0308d568b07160c6ac474b807639da049c74b01253a1626b80b09d07036c3abc4d901611cfe39f806e8e930a740284745806e024c01b87450e9220d441887350eae0124094827306ee09a2740c0591c511ef63af87bc9cff104c7354e059c0a024a6eec2f91bb939f606d8e78953f112c54f4e7b8f7a1f1e41b87c69cf3018418280b0892f018c24b4e7786f6095219bc337016139d638885b69c0f024c703812a8937018c24d4e7380860c1c0584e6f8396015c7374e71870a1dfa737c0e51cdb0e147144de99bd2024a3a7c74f012539ae329847c9cd31d140494de19bc2093a414c83d10521ba24b8c3dd12e1399e36183429ccb00dc13c802b0091384e0a980bd04fa0bcc3bf4df1813202ac38886810d620d0a3bfc0371c261fbc3bf824d001a00146f84e13806e1cf43ad8e129c0b381412947b1902e1ec2731c6c3067d37d600980931bea1ca23c4c7ef0f1139860f183909cbf0c2c35747c58f661f1272ec6bf06851cfe39f80928e8f1d1c0494e5b86161b1272cc0cd0675395e04c833a9cab1ce43a14e5381ca04a2156c3ab0559394628d85a10b0d393e18483fa9c9b01641564e4b83be0e62724c3070675391e42587a7907a1e9a722c8170f0d0b9e02e80cd05ce01e2721c30704d1013604c80a50099390642587e3907a1f8a3a6c74d012538fe12e83908f6b09841c847a58f6a1e9271ec5010d951c5e37d85a90e2d38ee0ef83fe9c730d341f183ae9c07032c7014e378a32356271ac9bb0b5e26e2719c4db016138c60648e189c5f03441024e2d855e1e160498df50f0938ae10a861f04a91dee418877a8e7320c439c4e298072024c70381309c4f21243d24e118f0a38441954741906e1d023c9c79306553566374870d1ab2209a712c717108f1c346ac88468e671fe439988471b6d388e6a387f89bd71ba46f587f89c2b016401d82151c2a0abc3bc8e21906e1e12702ce050ef5387e01d8e149c3b07040d2809300da1cfe3a288350e7d386e05c82d30655386602e8078938319cc4e04e178e92024a3dfc8310f7d1cbe397832a9c2b0854127472d8826154c2264727807202fc143815701261d143a487270e5a1cd43ab8e138092000c0944e11906e1e52707c0631c1b13540584e0b9c0e024a3cbc7970125382641887569c0f1d5c702c8310e911e5e3a58d9302511cbe39787969c0701740dc80788ea720d43a94e01807200ac05e81531bb701240498ddb0e6937b640b87628eef37b43bb4dff839204a26fec03f009d37ee41a87769bf300fc026475f906e1d7a6fbc0930ebe37d641b87469bd337a43a6419b80be066a6f9c0e702891d663ac88170ef937c609480491bdf1d4c6f6c8350e6937ae42488269bbf01846ef4d8580c6361201ac369006a08ea6f4c24d1bcf1cbc3bf4de586260e526f1c84b101f20f44074de18efe024c397874c9bbf0c3c162419f80be067a6eec2150499067e077819e8f27024c3c98ddb906a1d12029c03f00a537660218313042e09aa411c6b70e631cc44114dd780be067a6eac4e30bc50fe627185f287ef0fe405583f69ba71b3426d86ae9ba31a3438f4dcf8442088c3784dcd827a0e526e5c0730979372603984290979371e0c181aa8f3720f43cd4dc581b208226e1c1e707f602bc2f04dbd8e1a17bc6de883a9b83086c01347b58e661ed26dfc6fd0e2d36f641e87f29b7714846dcc1130a8136de3828716905720ac3744db58a0a1b2a3ecc8330fb136ce3f487f70f591f8642487e09b63035c19d4daf9b5a1bc23cec8330f3936b601080230c2136ae1138311058536a618782c09b4f0c341614da5891212d2289c7050e261ad4423884910391426284809d0a25368e10c82e3058136862ae855701f135ae20e8d6a9b3f018c26e841d0935367607381189b371ddc41a87929b33119c5be4d97807e03440b7804e9b2b1f046c9c8170eb1364622c8d8f8c521bc26c6c0a30152009a6c5c6f30c36362638687fd106620fa10dc21b043a1bc26c3c04509ba115a6c2c4df0935360e27380b09b0303b42994d7f8dd615826bec1db0bb535ee1e48a36841b025c0528208840f083404c82069af317c46bbc4d90a2135d605582089ae700fc069829700a135c601f829b00a135be06b83409adb0c2c3564d6b80c613742494d6380c6105c6b14d6989ae1776022841508b117662ee80ad0bb1359e01f80d500a1359601f80d5009d358e25784d50925358626b84569abf1c2423b8d5d8b0a356e38687e11ab3212441c4d5786220b126aac21f05811fee41e87fa9aa70b546a8c70d0f1e20944204d4f8dde353613083949a971bbc0ee81df0725352638484770b15351e42488469a8b03dc0cc4d438dd618fc31d831504d135062928527004d34fe19286ba9a7b1c2c1a683d7075934ee10f830d04e134e638485a10a36161269bc32505a934d627884f514bd) (q (ReplayFast.packedGroup 6 0x18547c1c7fd10213e0641687310d7501f6067807c9eff148c2a04f7d89123c827bdc5230a893de61a78f689eef14842a14f759aa20b627b9c82d1026196a7b8c5210a813dbe1a783749edb12242cd4f6b8a0217ea7b4c13d07253d9e3ee883a9ecb1f643d44f63891216527b0c76d10753d7e214853e9ebb04f42b04f5b861e0fea7acc6d70c293d5e2918594866f0cbc19b4f558d2a1a4c0588f510a0e17da7a9c69501613d4610081f901613d3e18b86a89e9b040c0d74f4b89b617ca7a4c42909693d1e0ef87209e8b204c4164f439c4e1da27a0c2b90ccd3cfe417834b1c4e0eca79ec7d10fcd3cee0f881ac9e73136428380b09e6f13843544f358a32162a71dc30f078638ea3e1c03b0f861efc6f38e170012093a799c05d019602c21f2c3ab07c93cc624b849b082e12f2772c0d91dc93cbe0ed80d90ead365601c85530e5a36540984f2d8c0e1992795c4db0d513ca629485949e4f077407781969cc70a647314f2586fa04a23b8c06b0ee207d2791c0f506a2065a784c0d31e113c8629485b90b293c7e0bd81449e3b03a40ea81b3032d3c6e0cb819b01ee1652708c2cd042638426f4c05700760bfc0e58de89d3f183c74f46338c661bc25f8c6110de1057e0af815917e13c6618483409e2f170c2f94f1581ae0812789c421083e1bc2788c3cf02351e1602c82fb07561e12787ce1508793c3626b84589e17148429f4f09853a0142783c6930e393c1627284589ccf036c7334f039d760eba780c4e308bd3bfe02081e301613bf62e187209df707940a24ef98d3a1c7277bc38102513bd61e8833a9de71a1c3344e2585f2085402c803b1c2e1d343bd87891c493bc6185833a9ddf0dec6ee4e8b80823a2a776c5ff0c313bae17e8e169dd302bc2854ee78afa0622772c5f104113b8e0f383f49dc30c240f38e829b07079c6c14edf8d5a1aac76ec6070cd53b6e0698dfc9db31a240584ed781ce0532750c1e300823a8276ac61d08b13b4e0fa806d0ee31d043b84ed19c2a1102767cebb07593ace2738eb29d9b105422b4ec987161bc26c1c3171b051d462718ec8820b01ac08287510e853b2e3ac82529d93157422e4ec789c6115a759c71b1d653b161c08dfe9d870d2c1d64ec1894a01b275fc55d08ad3af626b850a9d77389c4174eb9804a10fa75bc21b04813ad62a981309d670c5c3564eb186ee0fd2757c66b0c1e0912712c24d1c4a0ac2756c71b0bc53aae10d82449d531ddc6ee4ea787ee3a961fa83170e3939fe3dc870c9c230bc470882ae9ceb06ec70c4e6f9b121862735c3811cd337743ac8dfe9c731f842c24e2b81920142712c37707520fd270ec415087d385620d84190de1384e0248def1bfd38162e1871c9c03211c3894187834e061a6f8c0d90a1537863e9883a8aff15fc6ac4dbf82a637fa03cc1bb00f1061e07181868e8b010c3a2473f89a637c202ac0550e7d366601d8de09b2300ec70248498e0a3892422c0b71c39210e0228d909083070c700418785f6061a156c059055920fe02d8e6a907b016c73f483989a639d241bc2ff1cdd20d601e8e2a8e5b132c3964749808a1d22419c1c31c2520c617c8e1490571c2c71c48258e0a36fa40dc4731b31012601b80488cb31c1c32c465b8e0e196a32bc7070cad195638386548b131c242c445858e12161230cc6f30c31093601d824c80df015403742af80b20aba0c4c057031101ae02a806a88f3016c23c444d807a1132128c03b04a1095601d8254849f00ec12742538076094a098c039026104ae01c812a825b00e4096412f807204ba094c039025111ee02d847a80db0154036481989e6129a1b5c6f706d514ee37a853a85630164158447d80b611f2389c7050e250eb638583ac8b171c242c545878e12161a1d9c70b07650ec638583b0875f1c2c1d747158e0a1c5238cc7050e31186e379861a8c2b1bcc30a46178de6185a40bc8331055202641988088fbf20cc3ef47fd90661ff23fbc83d1071147e418851e802720c4009475190621d423ddc8351cd11ee63dd87b88f5f1eec3d747a38f761e8a3c8c7bb0f211dbe3dd876e8feb1fdc3fa47e98fee1fa23eec7f70fb91f4e3fb87d28edb1fdc3b64813904a204a405c82510151f4641287d08fff20943ff472b90921caa406c8491019201642488048f671ecc40d47f18f661fc23f7c7ef10311fb640b87ec8ee7205c3b94729906e1ca23bac8370ee91c36422870c9077210c386483990761c32417c8390e1920b6420870c904f20fc38646e9905e1ba23eac82d0dd11cae41386e88a3f1f5428f40138e56004a394c7290025377601d8ddc9bff039401c8dfe9c87010c7214e518e12394238bc7050e2d36ae0308daa9b4f01846d34da980c236a26d1c0611b4535860228d609af303646bc449380c6124a040c05d010101f602e807c84d3010c134449580c6125224cc063093109c6021827084db010c136426b808609aa137c04304dd0b2603082c88583018416042c380c20b0a162c061058935560308d54858f01841634459808a11620a2c0410289052e020814a829b01040a6407b80ba01ea03fc05d00fd05260208148828f01040a34d4580be35120ccc05f0331065e02f8196833b017c0ce445b808a116a22ec04508b9115e02284569b0f10746c34ea381aa35c269dc0431a753a8618b8e329be7075c02081691be5) (ReplayFast.packedGroup 6 0x183424386649deb035c77a8204823b105c83b834f02391a9e10b82708d4b1a9405786a69f2b17fc7cb86751f29435637582931b9e0c1c13550d38ada15c453b50d186923562848c61f21212d0e0178b4296ff08445bf50cf8ef20932866c3b71b45432e0e180c31c0d432629986f0a18f0744769c55302552d1668d846f1a4d2d0e0d48ed296832d045a28461168543161c2883280df0b4c03750c3855634f2860c6750c4142fe33a83df1f8d42f61e58198a17702fc13e82f30f76381c39a8003009142e62388d1aa16f08546cc4e1f85f2387a3cac7750f29425e5be846316f1322e007844c88930bcc10882d300aa01bc22487430ef6093a5bfc275212d2c765bf84a3163932266448469191542d62398d26908b1344180805700622112859c6eb0ac542868508b5aa16317fc30a50af85fe39c25e1cb8903862e125dbcbb718b6069c5e14bb78352068c5db50ad891219927e9c1c91fa52c3e5878b23161a06945904b0f961e2c440d38b38961f06a40d18b0e841b08e430d411182f205dc088820ca14f02a405280450082178485385dea157011402090a98a42158a853c5290ac52cbe0ad8b2ea14b09543ac8130a1471ee442950a184ea2d9a84fc04500861a34320509d808601041f583570731426e1e383f48487090c84cc3cd0481425e1798d989d27055c74950958dd61bbc114509385920f2416150918602093a08ec53f0239423e6c68458a11b181c336508b8c623f5a844c6990c0e18ea843c09d01361c6c3575085882e124a841c58f1bad42066e78268a0ff0f2c70c507d8b02062283dc1c901ca04c283cc03903a21d3283bc52b20eb1094378507382d2051a838c2f904a941be0e78130a0db0e9c1d2896ea0d701dc25c506981b217d2833c4e10cba109424a502d8b86381477e8f711fd240b42f98df3071614842af853f0c6635a2832c5290db61b5c2cb859502fa11d41d7900f0ca9418e0be84750b31418641688130ca9417e3d687e90b0d1f9e40987e6a0bb09941c8505b80ea416679884b8a0af01040a3801b0161236e021826b003a02c2465c8db00d2232a82ac68d0e39414e29086f0a0a310cc827c6010c29413609e904b8a5216547c38566a09310c430a504783b23e9229bc6e30a6e1862822c4890975410e2ff8615094e41063e98800a07f01a481ec82d0fa212b27c2c6011f0a19526f0c5a50b0920666f08818a077140c03984b89dbb018c0308edca0731ff441050378b3e17ba64bc37d192d40d638086051ab140ce37a834d07c63b3a818c4f10d6940be2ff86f31ab12eae031805f0b312e9e8178bab093e2e9a817c4a10946312a816c5210b861582815cd470e292eee031805d003e2eea814c4771a71409e21f8544a04b19bc38a4ca98cde0f5438f4bbb888212ea5d1cbbb177e0eac5d1479f8ffe1e7a5d1c05d00be2e8c5df4bd985a20b345ec4bc7978e0b3c654502380c6017428084b8a043180430b4c0985562eea5fcc06300be16f42cc4bbb80c22fe45dd81a5034e30225ddcbf900ba01845c781a31775407e23b8584a03b018c02f9016a037180415584770cb5405e291859a9747405c1c28bed184e06a45d150158e763fce014804895c340547f9889d0036027c0a680a107ea2b8444850198c4e1bc2570c86d069a018c02f8ae10f5e0ebc0c18e9711612b8642990191162060c570501980c6017c2948fff0b3a231c2cf882495c3017c570870b0e19405680a889ca02f017402f8c5117ee06a45d6501587ae2242809c4e9202320b439886b4a01f204c3d5500d904620b2805c82d18a71ffc30a4bf980ba018402f8baf18a606a45fc50099026195a803c2ab18a5224e1eb83dd1125401615590039e8a195a800c8470e291ae641687310d713ffe031805f0a5217342ce4fe380c601847794ecf8e163b3a5dfc05d00be2ece5d98fe3181a069c5df4bb39766315a7fec7af075d3fee0c18f029ff3144425c4ff78b4a161a7fac06300be3a5a7f9c3cf1fe322441cd88889fdf018c02e84b89fdb1cc44164feb8e121fda7f4c5c30be93f9e34386ca9fcb1fec3fb86dd0c2d2ece5fe81a917653f8e0d181a5172522562d288949fc30c3410f826a9fbf0c1c10b828b04d53f7609e85210a7e15842b184e30bb93f6e382867b0fee212c7e34ecf85563b3a7ecc225044e1bc27ebc217051e09aa03ec07d07a201ea73dc4c90826113473d847c8a1f036c2874fd5899a104c30f844c9fa703947034fd198fa06946344fcf9f22126a7e6c2ff03a6385a7e5c279042208ea7e4c159025d16d62f385b49f8f1be438a4fc581ae3f0e0ec80b09f83035c7dfc1db01613ef6272845c9f771b0c26b850c9f730c1416e8fb784320b027dac0231f3e350408d4fb39f662d9c13f8cc09f6709ec1438b5a9f6310cc6c54fab80823eaa7d7c6010c313eb60ac8b849c8339042c34fab808a15927d4c4e50e393e9e06c80cb1735395631c827080d739540354fa580c20c3c0584fa38cce367a070c0e101ca2e1a703c0391c0d3e862e183f69f3f18243784f9d85e2084c16682ae9f3702740284f9989c611727c3c4dd1f0d382e0e18e0b025d0d160ef83c3061e0fd219ec34501360cf266cc2ab0ce633627cbc5ff0c2d3e563118f93900a1fe27c8c5290b2d3e3e07481969f1b19cc38a4f8b8a4614fa7c4c6f310593e1e20e84589f0b))) (q (ReplayFast.packedGroup 6 0x17ca254c4a90f9e24a48e691c49253276c3e7c4a9079647343e78929125a0e6c49d492da39a0f2c4af91f3073624da494c6f5079624a4498920312591f3e25491cd07921f3c4cf89a4895712ac8208618934b040c23a89a513a20e6c4d386df80d21b7a4e8c39b140526961cd8a1a933f0f2425487cf239a11d438386f510761f4c4cf91f323a5267e4cf89a500d247da4d2c39b1349267e1cd8a008f9f415423a90f913a2267c4f389eb086e01a42ff84ab23e21f3a87cc9d523e627a2254c4a9150612a41e489db156f1bdc4db920714f524968f5882689530f2c254896512430f241e584a912421c1c23a89450dc2257a490c6f5124a24848ff46e1886e1bd441d8827224a1f4c3fe84ab05a243e2254c3c90952482408186f508ea271453380690dbe2adc38291f88dbf1bd411c84370dbe12ac1b587d10dc220b283ac42320e9482637a847513e227448fd899ea40b272490089c2933b20b44099200895326741e492050dea1c1c41d87d30e1a1dbc0818475241201a48f984a9036213a40f585f70bda2aa2904c6f514c2481e11c91b2a40b26cc8f989bea40710dc8ff52018c0a19ec32a51ff8c021c1c805499d879226728fec06909552676383899d0c021c1c37a88270ffa275421b8614939f036c19d499d8dea11d44e7899d23f701a48fcc83b0fa647de21784aaa3eb378c32a51f3886e180438386f5201547c63fe8614a3df1bd48f6c8270ffa41428f5c7fd209147a63fe90f8a3cf138405851e58e1a01a43b781b0a3c701a441d87d3095547868e289da8f3f1e7c1b551df9002200c3d187dd23b7476c1b551dd8736285a8edc6e70a754766067807aa3af109430851d589d217ca8e9c39b140947461d1897ca39f05f47c8514f89aa453a3d0c22b1b151b7e3d087a30fba1c3436f853aa39b0fac39051cb86ae3e7a8e4c41d09ba12528e3c9e9226627ba8e2c39b141d470e1d1898aa3830e6c49e51bf873628528dec96f073e272a8ddc51b1ab146e637c8ab2a36f1bec42451b58746247a8d9c7070c0246c66c48616a35f0c5c36550618e0e180483051ad949a25940c18aa0921307c40f68908a3571b2c19a864aa35313542f951a78c8e0a82695c67b1a55469637d85af1091468e24d84d5097946861d28910a33f042c743519d8db236da746c0630a7e150420b8e8ca33720443fe904ea3331bcc4f451979e3a17d2224c0b9089145368a68884a32b1bdc4424db39b660eca8c9c1df07f546461d18998a31f0e9448c518d89ea1ad2054c0190151462e1d28914a31314ac01351878dfa0f7c38a41f783ee02c2054c0a909354616212849aa3070fac3925181866e1b2a8bfc4e90bed45f613b8622a2f71f74400517989c20c448bc511ba2361b44369865b0fce162a88dc82f1ee61f8488d51798592009424d51778dd6157a8bac1dd01de06628b9cac515421c146ad5171a0ee126a8b7c5ff21a145b60f881b0a2d73d840d851698bfe402a7b3cf670a75356e6ad915ca2cf207c35a51658c0a3dca695c5af1a55458e37c86750e2545861f483929a57112c695515f82060404469515d8a3237828adcd810de14566013835f22af14b43784f838c023e0c82851558a5a05042b35153a2a62ab2506c39b1419454e2d28aa0a2a30e8c4cb514f89c21b2a8a6c39b111939fe73f84089f073e0c32d514b85be1b2a8a4c44b0c41451e30286ff0e5545161ee8a44a287115c32151418736287289fc39b144944f6409884f0e2944ee37a89daa27319d47e34e0b8072382a7b9c7071ee544de2198faea26b0c4436451338de64492898c1f1035544be27a8f80a25b1c147c0512b86221b1a894c21f061a0b22606cc0b08023032893c1d50411449638386011ee53cfe3858f3ea18315a44ef49f18e0a1c1c4f84771816e1dc278fc1e51e3d1e160e58784968702dc5a14e938df243025ecc27f1d252f1e5ec8bc6a08710c48214fcd80763f322dac4c50b6936560e88d9487cb0bec1f24b4589d22d12037c03100dd42e623590b8a0fb073483e4fcb80563f2a760c0bb1d813eee06d8fba9f8b0c247e24e6381b6398a792c1cf1e490ab617d82ac907f133441f483d899220f241cc1d3107120d617e88348e5b00f4396507383ae41ca72ac3151ca9448e1ef882480fb033c03e4ee583b63b923a4c0d30e91420e0f09082a1ab18ac86a50cd861e43326d5c65f1b5535561868d54a243191422c511f892e125429184170a89447621f853ea2371b8c2c55119831e166288bc09b013a0b0c0128494a22b139c889c3110161444637b870b1059443e11c82d8a21b063c87442d79aa20b5a885c357072144261198f969ceb032c73a5107842e09b2882c6ed0c7d1dde12987770091440e3778394a203033c03f50ff89c20c4433086a8a1fb084413b824ca0e3085483850fb8b9a3e4287cc4371f5d43de37f86fb158143d60b08b1ea16b036c06b85f8968b11a45a2481ba16a206c5c050b588d642d2879ca81086e2992035c02900d537562ab8dd4a1e3186c877d0390d6d420e07b9082a1db084417f824c8193032403d492381ce05ac08d49219242249421b8922a1d7086412050e98a46165a873c1e11f1d439605d84c700a9438e3788e1521c3182c01350df8c5a3c126d3c21f1b4d437617f837b1b2101ae05a806b0091436e0b180bd0091436638e83faa1af) (q (ReplayFast.packedGroup 6 0x15842b184e30bbd49a627884a6a4cf02742f05265815a142a287c50f01b602bc1a046b9864a1ae2931c4df092d498629586f09e9311d47a4525f864a403292ec7e10b0d496e2d49162a4b3167c2b35257864a1ada92ac2170c7d494e3828707158949463fb884b0e31493e26f8494a49b14a48b7524b8e0e1fda924c59f0e39491e09e83989fef14647fb52458af248da921c6fd0e29490619082d4a47f15d450b523d9be6158291dca990a3229da91cc9e50aea276a910c39b244148de486857511f92c8e0b38165164548d61d188d8a467136424084b4a463137c2f04ff980ba018c04a80a31ff148b691685752455434e916857511fa434c536522da45a29da917c505097148b62b58a8ca45715bc53652298c0a19c432b4d1191c60e844e545ed813a176a2f3c5e71a2217b464145e78bd2179c640435f86ba0d7c013522787360e94475522589ea34fa911c7090e0e2a82910c3a312e5468e8d184baa43f0c14161521d815e176a90dc82f0fc23522909c417092945ce28a853ea2df18fc31e913f89ca115a569c6730caa1b5c38a4931841a40e469f44a980d22b4a24cc44b1d250ed620b8498803344fc8b9801913de006489f86f7095241548e683b515262a8455a8abd144a146c381870922dd0ed678383b489530064254913f158a1bdc6cf84750e0a20bc3f089310a42157a89fc019227e006490983c913de10a45628705156a271490ac2391b15484e7c584a8a4230cc414f520784c60f9c1cb51f980a205e2501ca030d8902a618386c6803300648b980a89d1b0e9448240a98032484c23a80a91d1a466490889e89d1b02a44f280190e0e27844fa85a51b3e11d48cc882f0fc234e42c289df0a2a157a054c0191d1a0f2c1e48475239a450437b870720c21fdc33787b701521c8c8a783d5063647e490389bd03e21022902c60b0de13a362548019242a0f2437b870708ea20b483088130cde3a34292849b015e027427e86c50d960cec903864524093a3637b87071d1948660668e18a42f16bc2d28a8ca42b1bdc00c8d9f0e0e11d454d8abb155220bc3f08de11a7214542af8a8ea427126420b84230a7e12a2908d061241f19bc38e52018dd64802906c3df1091482e1ab9052a40309943215173879245ca8fbce3109790ed624d8721076a41da8b9d1730bee46a48fb51c78f3a1ff41b590f90c31443629192009bc701a479d46df9ec244c2255c36905b50066254910d0792148c2cb91c70dee1b7c00c91f90a46165c494817d1bc6396c4de40198dbe12a488683c90a46165c8e386f70e0e00644a289270472209c3fe84311f5d00662548523221a165c00c86df0c020f248e38475241626f452f823900d210c4255520b8a46165c0be8de2a4130e6c4d446df895244341e485230b2e471c37b8707137e4824494910d12be1bdc291859702fa1c1c36f8aa8a413257c0be801914c2482455451c782fa1c1c23a91991342482c494893313d2466438389e5104e20ec8e381f10ffa1db40d581ad01f60b442a284291f5d482e499817d003227544f2920980d220ec3b68f3aa407096c3058228a40314fc892c417087d3a3630088270ffa3d7c30a4019a352125401280191d1943e621480fb0a89378e38386f70dbf20ec3b6913101f61502254c4a90dbe2a0a3e7c67b2402378c7e346df8f9e1b7c37b8707095220b41e487ff224a26da868c35707891f3e2548a7a8dbf276c254c4a90dbe41548e687cf13de1bd455a8abd144a2a842ff87010e1214648684931955a2a4c69c8aa0925b146428b8a88924307ac20447cf925a12a436f87cf1e0e473437a8475015219bc87c40a98936105c05480630e460fb41f780b10a0a1b2c06684bc8dbf248436f8930a2e713548b951f9924e481c4af51f79cea3cc28f9c67b0df21c4a8f6c261221547ae1d18988a39f209c3ce87fd238b0dac3728616a2e7140424b46df924212a41e489ef0dea11d44e28ab50dbe45cc53389291559356e03481b09243248425491c512521c1c37a91ed08ea1c1c37a8aa91ab62a6a8e2c9a71575281e2198a06941b1c1c8f64a0b81963862472c0ff11c91b7e08186de940f040c8ef8fae90231c1c37044a98952473438e866f239e47ac8e28a0d20aa47341cd84751416281c30286ff0896195440888090c4147c61f78720a3d7276c8e7c4a9239e44fe89f89eea39f473c38e866f239a415423a87070dea20b4409839b0caa181451051cfa0aa1c7433784750e0e1bd441688130caa18144f651c5a1f60ee4390513fa39a44fa892c239204143e683091409cbf0ce4366492d8e0e24b255bc6050cf64522254c3c90952276c55b8a829cb71bdc9034a1b9cb61b32501ce5f0d9928062d4884893e30d5c1ca49eb8aea2ac245bc0ab040912a625488b712630f2c4b248b789520f2445b83cb1266249c11c87070dea20b43ff9136916f0f2c4af44a9895224c445b892902061bd45628aad0e0a07c4386876f0ad206ac8e78a9293cf1c1438648b78e0e12a449886f523da22dc8a049d18a0217da45bc8b7134f1c1c8f749a5886614ea45bc1030e0e1bd4240806308ea1c34416876f10260e8c55d9201116e264455989a50c8a098428086cd22163f142fb49a5955215a489891cf151d24c649889ee933f1bbc1e2493b8a021b1249bc339066202c2498c9f1125b47bc4f449298a02) (ReplayFast.packedGroup 6 0x1cec0248005049d3f4e02b8fd2a7f31bcc3fb4fe58de63f929fbc5c30bed4fd6039847ea7e71a8c38f53f18b9217da9f7c0d91c654fb638587f6a7d70c942044f538d263d4a9f4c4810b294f9e1858fc0a7cb16f42fb53e38b4a20929f0c09b013a1aaa9efc6671aaa190a9eec05d00c612ea9edc05f00c6166a9eccf871e1a12d29ebc14121654f568c98392a7a705042b193510ac14f460a08394a79f4c948ab4bab80be018c04f8e9917554f361b49334a79704d41ca53c987264f1e12e9192a78b04f47ae93c38dde0e4a9e0c4550d1e18ea9dfc3150d8d4ef643283a511114eee130916ea7732a5c2b58a86a76f1bb41c953b584b208a29d9c25d07f54ec61c893af82720fea9d6c5190a754eae2cf85f4a753079c1fd53a7a5de05c298dd21726362a629d2c13701f14e8e1ab8dcca74315bc4c2539f8ade277a9cec11303fe17d40de90830a814e6e7678a92a73315ac4ef51d1a3a227529cbc2171b994e561a78f9ea7270aac16a53918b723e423e7c4770f9d4d2e24b936d26954e3e9b6914ea71b044c7bf538b88962a5a527c70b0e0e293a51fc7090e1628fa9c4c6850ccd4e1e36d8db69997355431e4ca1873e26a25e8cbc719962f441698ca0a6cb018c9b249a387be0f744d1538587ba0eba9c1d32526f54e0626c85e0a6ff0254050833aa6fb0c14162537b8a521bc29b6c0af26d94de6182830b0ccd4dde18282c0a6eb0aac1d65265813249929b9c1dd028d395e0558e56a6e34ce49b7c30906753bc69948ef0a6db027419d4ec180663b029b5c219058d4da60ee80ef02894d9e28586caa6cb105c0135363a29e124a9b0c0af05814d7e99a89a0855f194c157535d8846124a9adc3950722078c0a352d18dde1bb496853019b6e209498052bb81324aea9acc66f0ccd44ee37b913aa5af43dc96b5357827a37341c99355862609aa918d2310b354d4e18b86aea6a3138c22c5333a66627229a7c5531fa54d3652a83d7145133c62b2922c99db0eac46a4b6596ca33b42328cf0a697453c24b53278d9a4c9c3635349a64a1bc29a3d32f0de14d16406865692f71054847497592ea0f5c4bd497187be25c278fcf1f02e14d0e1ee834b1d9d4d061d18984a67f0f74519533d872a4cee07986f0a673026c04c83faa66f0f747ed5335939a0aac4f75333958a0aac52a53318cd61a2c160532f86a60d54013532586b24c92973c043014e4b9a996d3290d954cae4de8575136d4ca604d809d0d5d4c9e26d850aa64b0d6c013532389b2142a990c31504d542ee01d90baa63f0c541385245872a4c7c1c85237a48a48dc2bd8a76a63f0c3c0f183faa63b293433d8a48a387470c4f2531b8b522a2298cc135072d4c5e4fa83a313354c56296835b0de14c4e6a08027021a1502988c13d1eba15942958458a61f1c647e38a9d0b4a2aaa986c39b13fd4c2e09e8396a613157c983c6ef07213cfe37b8f3ea60b48e41cd9303a47e283a4f5c9eb150d4c0637c8a20a5ff28f469e8a14a5ef461c97b8714a5ab37f414f523587ba0eb2836d2d520da48d297ed2fd073e0e8446c52fd91d60e9c4b9528ba516283a97dc97f0746276a97cc3df25ef0f744ff52f594664bce2b58a36a5e30f741d68e470e3103ae07580ed0de107f61ad839083ef07f40fb52ef83b20fea976c97f0ad626123c2c2150f094bae1ee9138a5d313c47c052e7808202941fd8396a5cb1714910c1430acd46f691091bca5c727cc193896e989714bc24a4c47989615e46234f31950a245c2b68a9488ff12e4798847f1b094b8628c92be989729b42b988fc988f15ac4804b3398962ccc2348c46a5bf158c77d855ea5bb180482452db84b2425296cc4ff0bc54b5e37c8a90a5ab41b44715151a2a227ba8c7d18f13e94b4e11c823512d94b46213835ea59f105422d52cd8c021952965cdfd05494b262e19054a58f07fc7f451498ce245228b3c7fb22cd4b1621990f0a5870e944ed50ef846643ba960c84d1b6d4afe92e882ea4f349e416d52bd8df61bf450952bb813a178a95cc3df108e44e295bcdeb1f2d4ad61f692b38d2a1c7a7aacf550e394ac628c851b14d946ce33891b29a93140c27d80b08fcf1f9c6a4479f84721e7c7d745898caa1f9c2c4521b8e0e486a957c3a512194ab637890e18c124382955d205004d4aa62149172a54f10ec2a252a5887e4a8e01282408dcf1b9c2c3522781f64a82688d2271a214a8621485469d1b3a344f0529f847e009a94ec9f525370e6c51452998a563e7a93dd27b1a6d0dfe8ee89e486f31fdc3db840906f20dfc6ac52978d1a41543638ee10d894a568e989d4a52746fc4f052918baa1c728d9c6f30fee20bc8d9881f101a1adc166927ca337466c93e528f818e1acc17b8792a51b08e44dc51e98de61c1c8f4528b874223f2815c7ff1f5d3cf679e84a69c7338e43fc481da0562072370c7070dc143be19390ef2041390637d851b0b5e39046db52898ffa3e5a943c6f510914a161a48703102d4a0e2cf88488dc311dc3705281864e1ada851d0a3081149fe37e8848a27b44f493ec6010cad270633d89c085b308e416c927ba4f24082500c6fb140149e63c88802a01320b43009008a4ef181438086710496188a93ac4df0bb549ce2709075093549c60128532a2f714ec8bd904ea02f063c80b51e9a3d2209a937cf1308bd49b637991b2a4d7)))) (q (q (ReplayFast.packedGroup 6 0x27e24d5c3df07ba27ea4d1c9a313560f5c4d855178aae373aa89d51304dd2cbe0b38b2eaa2b059c59f534da5f24d32a89c6a7054d23fe46b88feaa2350ec1c9550fa64a0e4aa86c1430ac1542ea8586391f7928ee384870b1475542e31c831509ca5254357866b0dda088c13881430725542632586c4a7ff13949ff8639004a117aa1ad0f31565457e2e38f06993b0e4c5adc1df01f1210626988409297105c22049358d0a50d2497cc9d050a2d6a48ec1fb0bf10d869ae849306c21bc2472c1fb0be9233e467894b020224ba46bd15f11ca24d2464c8c903e607b448e48c991ae07c446455078bbe2eac0585505982e2cb413e8c12946b03d40cb4a1194220f5c51a4771806206943b85503a6f21a2c363550188d211845bc4c919a26100c64854ff888a53f62208417097153ee0f88dc6a9f30d341eb8ece97ab027c04a8208975f53ac37593da91330aac031805d00c2017c0348bd5175e11dc0c18898a9ef219445a901d0aee22a2a7ac6eb0cd52eae0518baaa0c31bcc830508d80c6018484654f18dda18ea9a2c2ab2916391c8c34edfa7260aac9a2878a9beb09841524c0b9c4e34f2600cedf0cd12ef60f68c0b17732ef40d38c54976f05fc0c08df4962f069c5dc4873a9e221ca58acbb718012c4e58a94f516260b3458b54f5859e0b445a74bd180ba01845e854f38142027c1fa54f187462222a77c09500a153b6030805f07d64342a75c06300c219aa74cc09f00c6017c74c41f5834a07d2a74ce27281d1ef639687bd20f92c5658a8b4d05a62d72a4cc6072931539e7c38f0d09710d86012802306c15396011852f29c7166ca2d8594a9c310ec24284baa9bf12042dd8594a9bb173438e54db8c86361c33254d9886e413aa6bc4830cc953560ec8392a9a712b4820861aa9a337ac30a54cf896601eaa66c1fb0b8a17d2a65c5d51e0d532628394bca98f29ec2ba8aa8a98b25340808932a9871a5436354c1a7ce1b12a5fc6910d8d52f610185fa8b1311dc2c454bb86960aac1d954b98c9e18f2a5bc6fd0e0a0f8c80054b59f1a388c81054b38c0e199aa58c6070d2e199aa57c1e70bb54206321908107121bc293dc2ab24f5426e189909aa1030c4c84054ad87e6051aa55c4230b1a126aa54c0eb004d529e1c8839503c64cf48298146a3ff1bcc8ff54a587d647b2a51c52329431504a4fc59b293b439c2ca549b8cde4042a4cc6970c75525e07d8f70a79f4f3c01353e789ce4f9a88cc489223152562eb8720a927139c26f8f2ca1431a5c31e4cc1a64a438a13cc27921422d5213cccc104fa09e46564cc1993a0a0c660519f8a460d5c0ca919ea9231484a47c13d0ac533e63248cf8a91b14847ae4e398a32180421b861508ee38e2a45c3e3069a0eb280fc51b203d522619c826b2713181c9c445138cea1be428954878a0212d2a42c6851e59520e030831127dd2eb60d481a317595206a148918a8ff2a44489856d15012b4e35286a909ce1c82423c31105911b46383947f1026195456986d1108d51fe427882d0d9e1c52a3ec4d708b951eea3d827705023302a3dccad04f6327288dc707223541a683485f298b31bd43fb4bc198b2069c0d18bc098b32ed40d48c58980330045cb4c07980e2e32a3ccbff034a303a600cc11034a3002603cbf7034a301aa3bc99112de08e44b64231846208cc4f454759172220411c8888a8cb00aca3253fb84fa4feaa39c01f087d51c634d82bb0ccd51be7ec82c0a8db077c1e18f1aa8d7137c84254699ee207942a08527028d519e7ec8da898570714615546585060122a31c099015a1432a30c0f30299484e26a9212a8bf515c0cb545d869a0ebaa2dc1e1032d51660f2814aa8af008c21f4c3386f630ca662c38119890b8617382e10451515610f830d04d14dce0779372a8a7052c04c8dfca8a3137420e845ea89f002c0088d9892b3513c4ac81ed121d513e0f981f111a5493e20b924ea89b134c341544b8b7a165aa24c0e70291511e18a826ea88b078c0a551a98b7646a42ca5443827a05e2a20d43f264a3732a1fc60908a618fa9cbc34f272e4d5a212c6eb0b2e166c212924ea87b137c249543b8dde1582a1cc4f108621ad481c8614a86f1c1480054358c0e18f2a19c4bd0a22120c25d543185523b0a8a7d14f0d121992a17c6890ccd50b6405884ea8570c541505429a272388c7cb54278fee201aa12c34d1e760f5c3b48e27075d3ca62e68f28a0131bcc804542394420e6c4f64e0d83aa017c06c8e0ca84307540cb426d9b9e09b2437c06100ba0bb4437475781aa00fc0f38756a83f0b1416082270cc93ad60e88eb4a83b1a1c363541b89e636f2a0ac6870ccd3d063038f40a80322cc020803f280205dc455857110c55006a0a94011155506605a80291c25505645580a51166025c020803f0ae2218c0899414a82f029404b8041007e50561048178a82711d4332541183063942a07c34b075d33161be8cc4a81b119468f540b823e05daa04c0430082501e3768394a80b1c2c1a5872aa807010c020834f07295006452856911654ffe31c93209f2b1be47ca43e583960f9203bc077097545e6330917880df02e40374a3f8e0a28fa527c705149d466637b9198a0e7039c8394fb5804a3ed208ec4230239112601e8448a06b1c1c81a45838e12160a39fc3030e7d1e5e01c8796a7fb0b8c12253fb8efa) (q (ReplayFast.packedGroup 6 0x9941c6813f2a99003e5cf862f174218c45cb84d1161a011c0078cec808f2c340558269042e55c2007cb970aa62e8430e81bf06ee04bc3ae87c5089a011c005800f0f2e0bdc17e8b912a6a2e3a6f7c0ab2abe09aa676cb9d03ce076c3bb8b8885072c340df8217171600ac1418ced172607640f181df03ce2e245c280e1173a02f42a780491bde04aa676cb0d042e0a0c10f8b8f04420f5472e8b8903aa2e1c1e28cec9cbb0f543bb428397160a0c5cf8e5d17211f063f687c08e8b058c5c481d71f591cfe39f8b90800309cc00081d917121d140a98877aa3e2c32000cb9310ee0002041cecd171100065c98273161a55ec02b8001000e020c5c381d51712054c02487350ea63c92abdcb0d02ae2c345c983030eee2e240ea81db170e2e74269957b00562e2c14580e5017e2e42abdc1db173a134c1818273007206fc6ed80bf2ad521061498b9e8e8b077c5c380572a3e2c34abf8745108255ea3a2c1e7173a134c0ef8b8700ae03840df80ad01562c3405e957f269e1d145cb557f85ee55aaabcc377013202ac134945504de085c5c78b8b00b20bf4abf88412af22c32abfc37d1725397604c80ab1cb936fe6df8b86aafb10145c9557b842e2e2a7e9d15708ad3b362028b9081cb039402b81bf06fa1e5a3a2c0571fa61d142a4802d1d9a2e52420c1d903ce2e244208b9caaf3096c02854ab8cce52aaabbc051161955d6aaf8549004a55cc2a88b96aae7139422f5571850a2e2aab7c0d71d1555b62348b96aad72e7c1498b90aad30c5427286a8aaa70a54aa9555b818e5472aa1c29d1ccd547e148951e82530df4108827705fe09343be877b1b26385c00381289bd3031caa74d7186fa2e12001c551000521de1488d70818f2e7c0638b9710ee37a2063c0d1018e2e34823c29500a1031e0638de9972637a46454877aa862e848238b8d10ee429626d9056a0f743f45c5504781a2094c0284ecb9d9604ba063c0c710ed3e767c38b989c9b3c4c22c4de9853a35c62008b9090ef03446b88b8b0422092401f81d9208e2e3c17c8c8b04e60a745c882ed214a0b3412687790efa38846c98e4d07523e745cb954317420c5c3ab80b11bd2017ca798877170e37f409e955a9f3b00fc0689047171e35c45c58c8b053a2e4417c821104e609240ec90a5049a1de47108f9d0ca2546c5d086531732361c6cf85290a923e1c30e804f170a41ec5c395290ac1031e0638b8d052a3e6a063c4dd09ae138c25f803f01a20764a8d8ba1018e41e67848b90818f0c040688d711732016c5ce8b9b04f6031c5c58211049203446fe816d214a2e141268de720f1546e18b90df09ca007c05850a581a22e341c0951b1709366e2028b8884ab0eac0c4400d839e00e41c280091c2e38a43bd800d04a90026003800921490cae35980c705de0c4c1878b8d171e54bca988b8b1c3e366c195556785de0c1c1848b8d172608541c2907b84aa1d6483d55659742134426984cd172e2e745cc94b31b3e3dc42dc85cd13d619f455695638aea2a0aab0c473161955261c7814d267703c499d548988d22e6a8aac1451709421e07a86f10046008402f8313008618d413895611e0a2e5c8aa8d831d66421ca448b91080e55245c4556183be0e24189821f07860b2432f937b22ae375aaafc62f173d55761bb838f2ab741ec5c255598b36178aaabc6370de1555632882c8aaa718c47cd8458aaa300fc06980b08eef100c5c9438b80b20bec70b408987162c3425f813d01122e6c2618b971d9a11bc5ca408987162c340448091097e04f40a787772a4b11ac5cb477786ee3b34a3e8457172a1874789802d071a2e3413f87769cfb0bcc17c8b911cfa2e3a1c5c13d02da54945cd954f17260e2caa88b9709a21d5c18b8ba0aaa33c4c6b05525827a130c26084c7172e2e645d0952528a1553e2018b88aa9b3854013554b83ca051aaa4c4671f4d551e3188b9eaa57547c5c440038502000a3abc4cf2a562e72001c003171a1d5caa2c46b16191d5e2338b9b1ace094e14a8b9e8007056c179838104a643f45d0877d1bf6364c39a907b025a04bc5c38003010a073c0e8805f00922e4c5ce8467161a0c5c3ab8b9aaa87551caa28b851e122e44aa1814f04a62e3414a8c8b81a20142129c2f709a254c430f838104a61df43c08d930f8a322c09655478aa22e14aa2c16d2a87359482bc467173537a62a495430aa22e140eb80d102da4dcc0a59057170e0ddc185831706220c546b28df917222e4c5c78b8d173609cc06382151bd1550e273854d1739550617a8b92aa7f085c121553d88d22c32195c2cd04ea0caaa9dc29100a154e626f94aaaa6f04e41c9553585be395a85bc059216d54ce7518b9eaa6309d413e8b9f17162c34a978ea3173554be5cf8469161a35c4068951ca42712bc909552d84ea0b34418552b8992130c5cc8b9b00c61d5aa94c5911b3d549e1798d9916fe08545c590cd171d54963168b9eaa4710045c94e71970a3eb47385521aa42119c2358b9b1aca2c32a90c46b161a05b45c48b9f1e12547e2038b90aa3b101c5c4551b82da37f2206c61f081a1344226551981623d4c78384d90d95542e19c86cd01aa0a9a51dc7071475288e5118639062a13947c38459004a1084138866b07e61aba525c8f7074a2752511c6391f0e542a50fca4b07ae288a4fdca1f07ae291a4fcc3df07ba) (ReplayFast.packedGroup 6 0x137404582fd171e198c011835b1fa50236045801308ea02341ad82f917260e3c17d8ba105ee2e4433290d5173d0bee01186392ae614b484380f885f30d6c045801300460c0c17d8ba1171e18e432f82dda2ae55ca061c01500360354742408d88ea022c00982ef004209c472a8f2c8117004c0468ba105fa2e3c89483030115023604684db09ca1cfa046c01305de005400d8021000202c404682c9171e0bc45c8955f0d520ce4135408d80360bbc00a80010162004c011802106be023404882710d5209ac357833907d655045c840918c6a1bc2046c023003600541af83a900260bbc06f8021000203cc29880f70a5a2e1424d8b871732023430e8639172e023c3de8ead1739023e1e48da70789023613886af07d6424c8684013971a0bfc17c8b93171e0edc5c682f31722000400d82ef0026554458682ff172600543bb8b9b05f22e3c1808ba100460084164865f07ea3d6c1ad91570d2e55ccab64013971a0bfc5c982ef0002004c1fd82f9171e0bfc045c3b71725004e1808ba109c22e642728b970826139c5ce80150eee2e6c17c8b8f05e62e4417f8b930122023c046808b05de037c010870f0d3a0b0c16482dd07520f0c5c58b870422160483e87610ece004c3f8802b0b662c342f580c28eef0c045d0800109b639f23a9c4e10cba3f3a3a4c02508b20274239904716191d161ac920124091cfe5cd85b188ce2e5a19fc29d1acd0abe1858e3283af0a74148864082530bf415740e5973e556c83c40e1973e1d2439f40c5aa8e2e3205fc00105de0bdcaa88b90800f379c838400182522c340638b8900022e740f38776800304a458680990002053c6fe400182522c340638b89000203945c24001800e2e6c2628129161a031c5c480c1017e2e5c0008b8d015a03840ef8b9305fe0e14062861d08ba3e1c2a48b9900b6382a070c001171a04a458680e105e62e446b98b8b04222e1c0038b9b018e2e242f584c5017e2e5c0df80ad07023b1413b875b0eba379c3f882510c3a11747c38549173216042d840e1970e015c0708007173613140608001171a06fc1c087968253001c2398b9a818b00045c680071736030406281bf05fe0e1419f8d90818b001c5cd80c1017e2e5c0008b8d015a016c02b808b17322e1c20e81dd03be2e145c9800d0a92115a060c0c1018a003a061c0c7171102fe0039056817b2e6c23480bc800f001c5cf40bd9bd22c32003c0bd161a031c5c48001171a02fc5c882f30186001a05fc0ab2a85001e05e8b0d1d462e2c0638b8900022e340038155170a078c0ee81e503ae2e4c5c38b9d0ef6015c0ea8fcc800f00045c68753173a07540948057000e2e1c0ee81df170a2e4c05f83850e891d4e3a981e517091d4e0f08b8703ce2e4c0008b8d070a394c3a2c7590e89075626781d5172d1d160008b8d017a2c34751907a825302f45868ea3171600045c6803b037e024c3a68d931bce075c0948b8483af00045c681e317260dec87e4129817a2c347518b8b00022e3401d81bf017e03840ef8129172502fe0008b8d037e3bda05ec001171a02fc5c981e303be1d4c5c28b87017a364c76240bd973e02fc5c981e7173a1d4c0ef81d9171202f40eb8b9703aa2e1c02b8001171a00ec0df873b1cca2e2c3a2809283ab134c2658ba103aa2e623a2c001171a02ac17c82f311a9075e05f8b9303be2e1c02b81d9171202f40f38b9d03c62e140708753173e00045c681bf0156133c2a990c721764d3c6c98b9105f21cec5c78e6510ee2e2a05fc0bf170a075caa741d5883a437a05fc74500022e341c282ff037e02fc0ea8b89017a2f6205fc001171a1d6c6f3827f00022e341c28b9f037e02ac85790ed1bba02fc5c588d5971e2e4443bc2dd1cc51d4e0ec81e31712054c5c240478592126c1d48ee6800300040238b89018e075c7d68b0c808f011c43b8163000323543a980011726246caa74ced815a0264288491b83ae35c40ea412b818602fc007cb89018e2c32000c8d50ea6003c02381bf03c6077c48d8b8501c22e5c000812b174255d472a491b837e078c0ef81e7170a03847698b9c91ab011c39a88d504a62c3246ac047173e0a4c1478b91171602fca32400f808e003c1478b9e801f011c5c5800f2ad507de5ca8d69172d07560eb81d5170a37fc5c3400f83ee2c340158377001e02fc02487350ea6548c0ec81e303be2e246df8b848e7f031ca9541f784a6011e02381d7171203960f18776808f003c5c281f71742011cabc80e48d0318c413540e5970a003c0df80ab161a1d1407280bd0d023f246c9873b009211ac0158b9f172e422c5c541f783ee37ba141c157161907de04c8051170a2c340fb8b0d170a07ac0a98173050507de0ab80e5971207645c981db173a07545c380ab03ee09ac1348def0c3a0ddc5d08dff09a60c0c3ad80e50fde02fc39f41f7971207645c981d5170e003c05680ab014a027c5658acd0442087c5c783c5075623540fb916b12351a062a78cec801f09cc04c800f029e37e43a28b0c801f09cc04c8051001d0cfe139804781320142007c0ab161a2e7c0078fd72ae1003e5cf8b0d006e06fc04c80ab0c3a18bc3188ba1172e13440078b8503c607740f281d717262e1c5ce8b8906061c4402b80bd08ca1d1c3a68b951c421fbc34086b1008e09a4a2a820f171e0ab41658321067e2e42023c0a5013e))) (q (ReplayFast.packedGroup 6 0x54000808d016202cc0418b93010e2e3401d80ef170e015c07980f10006037c01180210e1e1c6c3788b9d039a0f945cc84cb0b02024c3a6874f1bda1fb46f387cb20fa16dc1d48549081e0b245c78eb11bb9103e328860708fa55cc2098b96870f023407980f100462e7c1c38843172d0e1e00d8001011a021c5c69531172255441c343e58cba18d2046c08d04e6021c5c6809d00a20e1e13f8b0c811b021c5c68387011a2e3c25f8083172603bc5c3800107ca2e5c27184dd09ca2e745cc8ba1039a194c71243e5a0ae0e1c0468b8f097e02740418b93010e2e340778b870006006c26b8ea109b22e5c5d08b9d0c3e073485b438781822e6c26b82f9972e02f60729544811b03bc5c3808d039a2e7427184d90e7d023604684dd09aa1cfa046c0ef170e015c00184bf010e2e3401d80931bda1d3c3e5808d01be00845cc80bd05920ea483e8b9d09c60956a908b96817b2e645d084bf00ae000c01d874f0f961d343f78651017a16045ce84e309b22e5c5cd861f082619fc2788478817b12fc011847d08f6103c24e843f1729023625f80df0042139427384e1172e2e745cc858120fa104c0464083810e2e3401d80ef170e015c00180df0042072c05e80bf010637b412a84bf09ca139c270874f172e2e745cc87cb0b0241f420983ab05f211f212ac0bd01e603c412a8383a0322e7a12ac01b002a000405880831bda02f405f80ef170e072c0438b8d01e603c406f802300420c0c33e8383173217ac8498d85171e15f412a4383804602f405f80ef170e072c0438b8d01e203cc00d8015000202c418180830f6237b406f8021159616d484986af171e1c3c1d583e50de206241c383830bfa160a2dac03b0ca21bc432f85b48cfb02f405f80ef170e021c5c6802301e203cc00d8015000202c418180831bda037c0108b9d0cfa2e6483e83ab171e424c32f86f08cfb2e1c2f586358b2e126a2f5c03b0ca219842dac785171d0c0e1818b9d099e132c5cb8b990b6755cc3a986f086070bec5cb84c317360c0c2648b9886070c0c28290670de10bee2ae9572810702f405f80ef170e072c0438b8d0076015c07980f10006008c04982fb173a020c26184c1172e2e642ae863328a1020e01180f101e602f40778b870396015c0018087171a00ec05f80930036005400084bf01620bec5ce8b9b1f4e3a0c04143038d520c0632e86f085f7133c5cb86331e0902fe00a801b000202cc06080b109b62e6a05ec0ef170e021c5c68015003600045d080bd016603040588b9b09ae136426a8b97173a2e642c0854d017d0be63289093171d02fe7ea87c1107102f65d080ef170e072c0438b8d0076015c00180bf05f21d340498e171bce1fb43df80bd0a920bec5cb861f089a00443a542fb8a9203bc5c381cb004615745ce87110b6a3c345cd40bd81de2e1c02b80030396021c5c6803b05f21d343f78de700460bec5ce80bd0c3e116c5cb40bd8e22021c5c68003004251343289093171e41c41bb80bc85f7021c5c6803b01de2e1c02b800303960be43a68de700463c045cb861f06f6437487e953104fe2e2c5c88d7316190be607880ef09a613442668b9d172e2e646d09450817b03bc5c38087171a03c4001802121262e3c1bd80bc817f18745d080ef170e072c1ea8087171a00ec02b80f301e2000c06f802300421bc43039093171e0f1410a83ab017e0ab415882cb0ca62e6417a8093216e37b41398189048215f45c58d8504662e743928711148d0bd607880ef0046134c26384d1173a2e6c5cb8da11ac102fe02b800301be1e1c7108ded0e8e062426884cd0afa2e5c6cf8b98817b072c1ea803b00ae0aa41d59071078a27f43be877b0f62385c33e83e4810f00040438135071e2e4c05e82610802100c5c88ef5171102f605f8b97010e0e3c5c9814101de2e1c07980150036000405e80b3018202c45cd84d509b613645cc859d17422e7439285810e222a7c54540bd817e2e5c043838f172602f40778b87010e0e3c5c980bf172e008413582f51742005400d800127de553a17ac03d0396015c00180150036000426880930fda075c5cd82f501623e9c06d952a85eb2e6c26a84d917322e742c0854d1071075e129953c817f03bc5c38087071e2e4c07880f30de2050401186372ae6514422f8ba11732138c5ce859d0e4a16043888aa6811b11f41d495548117111c06381d72a55021e07980f1004209c437880138c562e7a001c2ef017e2e8401080130006557c1384003817e2e84009955f06b60ddc05f8ba1011a2e5c0458013010e0bbc010826b04e621045c882f105ea2e3c5c9865f071e1bc45c280f7170e0be4586828d00062e2a17cc1571c2600ac5c58fd7173d02fe045801305de008433782f7172202fc79682dd908209aa05fc2f717220c0c5c9808d0116004c1778021000202fc1388269052652641fe40bf81160bf45c7866305ee2e441818b930cde02345cb8013010e0bbc010837706b60e3c3788b850a6203dc5c380bf0c760b747848b0c85bb11945ca8d63291102fe1358fdf04e60a445c58b0d0056055c709408d8116004c0468b9905ba2e8418180bf17250b7601180211caa18e432e835b05b902fe00d82ef002a00040468b9909ba02c404580130046008417e82f7017e2e3c5c886631f8a0be41348333058245641e3954902e2344217cc08d1732) (q (ReplayFast.packedGroup 6 0xe04126408b81062e5c0088b8501be005400d8001016603040588b9b09b213545ce8d951731003e010800f011604ac5c8830705b9022e0458011170a02341898b9306fa04b2046c05700222e140e48003001e022c0418b9701be008413883770189022e0418b97002a006c00084d1099e130c5d08b9d17360c549f78e832a55003e0be8083172e004400a801b00420004141831305ea024c5c8808b04d20ddc1ad80f90a6214b400784bf09a2133c0588ba1173a1c6c95d400f80222e140e480570006037c3cb872702aa003a045c093172205f4141831305ea00445c281c900ae020c5cb80390006557c5d0808d011613441478b0d0f762e2c39a815728c9024e01080931082390a049c05700222e140e4800302fa0a0c18982f50072020c5cb82fb1736130c0498d930aa2557217dc17d05060c4c0418011002a006c00080db055e02341498e6685eb18740418b9700222e1406f80150036008400080b3018204ac05f80b117362e4404684d909aa0a4c7218b9d17320ddc6ca4283802200845cf828302562e441498e4306b60e4a141cb93173e18bc5d08047049b020c5cb84d1025b020c5cb8011170a015c0e480df000603162a88e28811b53c431d86eb01f1020e0468083018903ce26b8b9a81e300441c08b8481df0c241878b91171e04ac13e90b6810700445c28381010503865c98fa5171d030e0088b85002a006c00080c2811b008c046845881873b8406d8b931ce60e145c6408d81060ddc0088b85004202bc13883811719020e04184e3173a00445c284bf03a2135c5cd80c101be000c26e8b9900b61e5c0a7809d1bfa0a0a041c011170a000c011800108ae11642a4861d01c22e6c0418b0d018e030c06a8b8900a237f40e1827304be053c7658b8c8107020c5c8812b0046116430e84570022000c7d6808d1b264fec062408381c22e6c011845908ae005400d80010106036c1578e792ac903860709560811b00445c280df0a923eb4096408380222e1406f802301060c1c1848305171a2e4c5c7845708b2152430e906f010f1d64838408380222e1400180df0046005400d80010162554405980d7161a2e240a981c30f2e015c5c380f501ee0232023c0111ae100ee3b287890ec21dec10a8385055a0c7c12640118006037c01180ef01e203cc5c38057008e021c0088ba106160c5c188831517222e4c5c78b8d02560eac01d82f501062e5c17d8b9d0b662e6483e84cb1bed020e023801117420c2c5c88315171a09ec18b8b9306222e3c777804700222e8418a8b8d007603bc5c3831717260c445c783ab042a0c2c5c8812b010e02bc02b800301be008c3bc877b1c421d7c70b82b103121324328808285eb00442da8ba08023011c0088b9106120c141838b93171e2e3417a8779060618741bd907086070bd43bc804700222e441838b8d06122e4c1828b8f06062e5c1bd88348607011c0578e9c85eb03bc5c3804700222e441848b93060a2e3c1d58307171a085404380af0006037c0118e210ebe0ac40c486510ca6020e2be849b173100460238011171a0c4ca914011808e026c008827304fa55da008c12b010e011c05780ef170e015c001802301062e742698011161a09545cb8ed5025642dc5c7830f21ba2e4a12ac12b0c3e2dfc5c5952f2a662e6a008c087007603bc5c380570006385c3df874d1bce000412a8b970c3e42446c88011000a0ddc2268ddb0a92053c0a54255808e02bc07980f1004602364218b9e8107008c04184c709a22e6c12a8b96810700ec0958087008e03bc5c3805701e603c400180230e9a379c0418b93010e03bc5c38057008e02bc0118ebf172e187c86e4083815e0c3c5c782152122020c5cb4087808e02bc0778b8701e603c401181cd03822e745c480c7161a5494041c55d173e363c22f404781de2e1c011808d2a422e5c02381cd1d7e2e72023c01b002a000404680b1008e2e247d38303174255bc5c884c7070e02cc0418b93010e2e340778b8700ae0ff4a93404786062e8417a804684ab15746b0404781de2e1c0e083fd04aa2e641818ba1070e006c00a8001011a02c40598087171a00ec02b800301be008c01080930e9a37b43f783e5216e1a0c5c78651008d0ff6a908b97011a008c76a43e581de2e1c0e0808d2a422e5c011870f1daa021c5c6803b01de2e1c02b800300360054000808d016202cc0498ded04aa2e641c38083172603cc07880df0046364485b8377171e0ffc1d481890afa126c1c1c6630de1095612a808d0046115c1c1870f06062e84266801b002a000404680b10166021c5c6803b01de2e1c02b80f1000615246d08b9d039a160404987ed0b6d0e0e1818ba1099a006c00a8001011a02c405980831726021c5c6803b01de2e1c02b80f10006037ca908b97070605046d083ff173a0ea40e68df720f90e0ea908b9706062e842668475070e006c00a8001011a02c405980831726021c5c680ef170e03cc00180df0046117c30e847d2ab22e72181c38700360054000808d016202cc0418b93010e2e3401d80ef170e015c07980f10006008c1f283830ca20c045cc85b506061bc432f83fd171e0ddc0a082151bba1de43bd8e210f8e385c1588185081d16d607880f30c6609521c1c3e5011a020c5c980f301e20e0c9a9447d8076015c0e68d9101260ddc6f683ff075241f21f2c3870036) (ReplayFast.packedGroup 6 0xc4c5c984010055024e05f93892425022e17c808b1736010c00084d70162007c5cf86311e1900ae015804781162e6a015cb9105f201140238b9f01ca2c340008acb159a13a400786c309ae3eec5d08e79171e0bf40608b8d042a024c1398299049e2e2c3c08dfb00561ecc39a90db171235e45ce81d508e22e542578b990ca63e0433f409380022e7c17c84d701822e340228e79171e0854361800f1742011c1a1833d06120b2c5c980930ef21df471087ed02520ab45cc8b871b0e15247c38ba10c5252cc7d195290afa20e45ce409381ca024c58640c185260c1c31888da817f12bc286409384fe387a046c77b20e1011e0728b0d008e2e340468b970c3e2e840079488811b2e7c30e808b17363eec6b48f870975022e0729560810f0114058801f08b1011e5cf8293060e011c7338b9a808f18745cf829300020c1c46d85b1060e011c0794085829e0512041cdcf04d5011e5cf82930e921a0201ccb85039e39c2009c46b08e207da008c62d0c8d003e0078b9f1722101c5c480c7161a11c42358b95172e105486f400f973e003c19f862d2a4a2c32007cb9f0d7a191a005cdd7170d002606d82ae800f000c00e801f00c62e645cf84c9172e18b484740038046020c5cb800f170e03d407b8003097e134426784c917422e745cc85910602126a001c00f170e00445c2800301be005400d800100122e74043800700162e8404984e70162004c5cd8fa71d2203545c48b91161a054c865400b800e00245ce8015001e2e1c0058b911d222e6c009c0830b61002e0418b9700262e3430f8009173a001c005808700222e140018015003654c401d81c300722e22003c08700262e340418b9700222e140018047000e022c5d0861f001a2e4c184830f17222e3ca98832b1c3e2e6c3c087c51faa10345cc8d631729001e057808700262e340048b9d01062e5c0088b8501be0214060812b17362e44061830b060a04c45d08b8f0eb6187c003408b810e004c5c68011170a000c06f831706222e4c5c781cf070a3a02023c08700262e340048b9d001e2e1c0088b850006037c2c88b9900b6011c0458ba1062e2e4c0e78e6c8117011c0078b8700122e742c88b990afa021c0098b8d01062e5c0088b850006187c0068e7b1726194c1878b8e808f02bc0438009173a00445c280df010a03040958b9b1722030c185830502622e845c787550f8e011a043c083172e00442a88b8480733cbc82b401380260c1c5c88313172600e46cd4047801e2e1c0418b970afa164441e8b98807300445c28083172e15440638b0d00260c1c5c8812b00222e141898b93039e0c345c780590006037c7d68e06802700e4586800f170e03dc011801500360084129826904d6004c9a440398072020cab6403980122e740058083172e00445c28015003600045cd8f2f09b22e2405881c301aa2c340a9855100122e740078b8701062e5c0088b850006037c703805b08ca2e645ca85911ac5002e00a801b000202cc06080b109b22e6a004c02100122e340058313008e0ddc1348039025655aa01cc00f170e167c005804706ee00840048b8d062609c407b80f50122021c5c780590c3a09a40088b8503a2020c5cb85530072000c06f80151c0e1d3c0eb87c517361cb45cc81551c1a2e22043c71d1c75011e0048b8d00160c4c0088b8503a2020c5cb8553001e2e1c07b80f50006037c0238e2900b2016c5c78b9907860e0c8944047804204ac04580871721002e0048b8d00422e4c023800b02562e44183808b010f187416e400b9726020c5cb80df00222e140238eb50eba1f147048009171a07442a9800f170e03d401c8003004238a41c5800b171e1134186861d072609c2004c0f1011a2e440418b97017e2e8430f808700222e140e885530006037c04580091c51021e0418b9700222e1406f830506122e3c5c98385010e3ad205fc08d172200445c281d101062e5c2a9800f170e000c06f8001061602fc0498e071c5203140a78377070a2e245c980d707ea062c1024093801e2e1c011802100b2016c5c78093173103160468b91061602fc0088b8503a2020c5cb85530006037c0c4408d80222e140e88083172e154c00180df0256023458680c7171203bc5d080c50313055470340c58042016402d8b8f17320314096c661108d03be0958011170a07440418b970aa6000c30f9531007503160078b87078655f2046c12b0119024e27086610592065424d408d80222e1400181d117b100ee3e1944f0899003e01d808d1742003c5c68011170a0724001801b00020c2c05f80932aa22f645864093811a2e8404190a5172d00ee0088b85001e2e341c08b910076003c5c68083172e00445c28015003600040498b93018a12fc261875701623e9c5868833171103165c8812b0259024e01d812b001e2e340968083172e00445c280150036000425f84c301622e6c06a8fa7161a43145c4403b825602345d0800f171a00445c281c901062e5c00180df00460004057831706222e4c5c78385075600ec0968189099e13242be8b9d1732126c34f85e30a5a158a046c00f171a00445c281c900ae020c5cb80030c3e13440468093172204ac12a824d161a0e140778b92812702340418b97001e2e3430f8011170a0c145c785512acd02360418b97001e2e3430f8011170a02341c0808a811b00445c2800f171a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dca47dd055099e3742470c70b1cfd235608a8f708cf30c7433c86b6919f0f543378724916f111c1249308836f166c0db84b8907b16a441e48778ba23c1a421c265045121062fe8614907f518476b8540907b0f8c424483984ba0984354483583064afa411c401104520ce0ff85f69053077c0cd400d89b600323f8c34d1ff51d76a468f710a421d723f7c6f30bfe24923f6c525030a4a9a3e5c3f10e3d1f262ff86208f8b01d423f47c38a463ada3e0d0690a1a17ca3dfc373024106ae08181aa82e717ec6b381728f7b2a940c189688f7727cc3d9c39b144d1ec63d88abf0cf62b0a3d8c6730cea2af23d2cac1158e19c4562479b8ba616640ef8724868b02c42e8869d0b32165478d86eb23061c941a2866c8f2f01a46a882da8f131a5c7964787872252b41ca42c98c0e182c16447858912527c298811a8f0317fc8b1942d1d251df63399167209d1dee335866506221ab23bbc81d0d691d9ea6086cc8ecb016471647618a4640747b885b927223c840748fab242615842fc8df31e4e157c1ab90e31f0d1d7e214904f12bd1d7691e85f48eb70afc114475986960daa3abc393072a0c4c0414755862609c23a9c18303da0f5c6e38f4328b91d3e0c1945c8e9b0d5c7b441d787aa075a3a5c5cd20991d2633786b3206e1c9239fc5cd0e7314a47b147358e0a4ae2396c82d10921ffc7ac472784721fec3cd91c48e2317f436b90250ccd1ba604586eb1ed91b06015863c8d070f7438b46819d3e19aa33fcdad023119f62ff86ff0dd1198e2918489293e151232bc707225d18d62e385eb8d421c722dbc84b0b6b1e9c3f186e7075d062e26f818a8b67065c0ce81e10b2916c65bb84a116e900ce5d38c48805300a4018803316a1154e789845689a7008408d44cf86263b8a266c09b116d132e0128440898b233c26280ff02062382262c8fb01fa2762261c0cb00fd12fe711904e88fb3a94390447b83c60c4c1fa444d89aa124a207c1d90412026c1fa440d855648a2205c0ed23110ffe2e085f907fb135c2b243e5822a150437785250a4e4a7c1ba438b8cae403c1d64387869e4e549554383a93a3a5a1becf611b8d0dee0748198867f032c03d432b9e26116a186c2611b9a04f437786ed0ac6114c9a44303a5f228a2180c3d71a7a1e9420442fda6362ac217dc92f04fe09dc5aa42f9804a0b04163831121ad0bd62448ef285bb183c04542b180420902157d2790c2d0ab62ec81e71ba10a0e343871e84ab148429293ba84a70cc4a61424f82720d5c8b0424d8d0a3d0210ac68b1db107de2908f71292214fc08584531981075e15483ac83ab0d3c7b483c7299a0fea0e9c60908a618ea0e8c3c707f507161a78dcc836b0f1c99c418b882e126a0c4c4f1202106160118118820304044a380fd13ad040607f81011255054e4e389bd09e626ca0a2c06300860c548f3413180c6137c7df400b80162f745e582cd17ad04ae0f092748253358ca3585f2824b04946178157168d04960b18155166903ce055826a81e32b3c568916a81df11dc79e901e81cb457ca6480b08007010c00140e181b635da06fc165165d031e0348f74818b19c435a40c38ff618048108365105103060f385e0817b0ae43354093804e183c15f808b891219aa044c1ed064a31dc63d865318e902160138d41254d016e25a80498976011e0678e1880731c2437a92e0805b4c6c389402b8dda0e42009c6710c0a3b7a007c15b02ce43d2006c3171f85002e0058cd105a232b2005c2d3059e329a003c30b0d820d02002c6a50d5a13843354003842e5532000c0010006036c023400381ca2c342398b9b1722000406c951c8003011c00780bd172e135c02280e5161a00ac0458b8d04fa04ac000800500723e945c7800b0c3a35a45ca802d00061f2439c877b0092030c6ee4003817a2e5c26b800b0c3a1164205947d001a2e645d08001008a001401c8fa5171e194c0038003107e11e42be849d1d7a004c5ce81c7039a2e245c381b50331004e2ae85f11785002e0068b99174202f45cb84d70002011400280391f4a2e3c329808b171a0854003802b05e60394586827d0006387c3bc87811c421f1c3d982b10cfe0ea4358850d093a11ec2be8185001500160068b9900b602f45cb84d7000e0114015808b171a0bcc0728b0d04fa04ac0008013216e0014070401381ca2c3430e8012800b001c015808b171a0bcc0728b0d04fa04ac01b8003000236646c8800506ee0e146ed8085170900e65c984d70002073c0e981c5170a2e745c487510aba35e42f88dd10bc1003605e8b971f0e18740458001017a2e5c0228e0f00560c6c01c8319172610740318007171a0bcc09580031b0e15240068b850ab63f640134039817a2e5c26b804501ca2c340008fa51f0e024c2388b94800f02f45cb800700722e842668f9c8073000405e8b97008a001c5d084cd173212fc015808b171a0bcc09580e5161a09f4044803917263e94ab28d86800f03045ce802b01162e34179812b01ca2c3413e808900722e4c05e8b97008a001c6c140c18056022c5c682f302560394586827d011200e45c980bd172e011400084c509a6132c5cd8ba117320c5c7074089817a2e5c0018001011203040a34089817a2e5c001800101120534060c55d173a131426980c11735030e1bb80030002053c09291548183003c5d0408b8116) (q (ReplayFast.packedGroup 6 0x379a5face2100360d6c5cf494f802a0f741e488ff299a0d0c2e18e070b82080c6fb894f027a05dc1e486ef0ac62cb400f80a107f60e5caa98c1c965b04f437785630dda05dc1e88ee50792381c0bf819b029e02c45ec841d082a07d425a805118f60324139825d065a0bb414d8c05182a2fd47358c1286870f240bf83d111fe53340cd813d079a17cc83485f51f563d742b2943b1afe135c6178343129f253c5cf49dd93c2371c499494f81420fec7b443438a5a04f40a783770e4238141f88fa51e6619ac08f86a9166a00043168d4f00a230145968bf506865414a0c48ff87a20f347178e4711af170c8c740fd87a20f3472985c311ae23fc4a780fd13b938be1e683d102fe005471785cb1c7139760c181009ca70f447234e39802a0f341e8817f1c5e38e42cf8e478bea2f5c0a18e4383b2544271cce39074a23f446889050306146482f8b8c9c5f14847b880fb0232039c2b0859f1c5e38e437b83a51c77241446881831bd938e64718d9b03da2784719c3dd0306371c3b48d471c4e37a2717d02d231d38b633990109c53008c08f4e258dda1bac0a080f89b1f0f44717401587a20f341e4889d1b42533409e8d8f1c4a005401f940a9c4b0f241e68da11c2e0f440bf889d299a363c09e8b9f0dde1bb41ad943b0ac6167c2e080b11c423b945ec841d082a07d425a8a33147a29345168e391489388609e811f02e9385e10185fb01aa510a5cfcf691b9a0c4c1fd8b9f1c09363e09e85211ee240b478590ab0216385c8708d8e9c2f4c5482981191c2e4c9270fd3512165385e20a94909c271a6c7964e0d83061464705d05f28b938266b5935d0ac5381e09e8043008a029c2b183fb0dde491a6ffc5631bf74f0c189910297b304f4050932517b137de1e483d1079a37dc1fd83131b9a0d6c08f4df7827a0f441e693b7262a047a6f7c103146537967d08ea6989308f40134c2f9c1e10746cf82b30cce1a6c7864bd99bca543a47cc0a107f5237e05a8ff28203040447c810311bd015625084c100a92f5e83482050be92e7e78b800d1fd1291e0f593aa8d670d2c0c183af0b0e463c1ea859f0e41172e2e594c501fe03f44ed45cb91fa234408188e282ff0f240bf83d1174106ae2dc85290ac105fe1e483d1194e05fc4f5817f07920f4465383cd231e0f241e683d103563a5c294859702fe329c8538b9f253905fe29481ab0b2e173c2e5859f1d2e0f241e88ca727b60f3416586b3214e3dfc29f80fb082e30bc624810b17ae2e7c6e08dcf25f237bc52389cb02fe27fa523c1f107920fdc2cf83cd0dfa21248de8ae517b205bc14f417f83e21c1437b839b172a11246de92511116223c1d1817f148d37be8e0893298933dfc07d8d9b189236864e683a511dd31266248d9d8af6238a624c3dd03e21c1437b8b95074a11249288dbd0746015c0bf8861148d30be65390a713ca0e6c50b92af173f31242ae8f7f0a5214fc20b93db264a4e0c2e78ca70216438461748c1a55e2792359c5290b2e0f341e483d1194e0b2c2cf90a722761c144178e270a524f6c5cf88c1129a4cfc51989db24a21acca0748c187920f341e8852927b6329c2cf90a70aea2e7a359c66f00ae44ec0f8817f1b7a2384274831b0d661b2c6d088c104e6291a5cfd13b0e0a1fdc4259123142e279452083dd1092470c1d286f9121a0c3455546cf81f243820d5c3d107922e7c873817d194e0f34367896b156227d452a81f10dee1c2c41d876d1efe06ac54346cf87920f445cf85cf032e00542cf817d194e14a49ed83cd0d9e27341cd83a3074a27fc4bc88ef061a3672367c3dd1bda1b3c36a8db71c8e4e126f6c3dd0e0a20bc4248e270db64e126f4d3872709379e7ad82ec973f14a41e883c9173d331e663883119ad377675d882a9bb70f5ca2e4dd7946a36bc0cb4dbfa3ea1c626d0d19113e536767938a35185d366e49983a511a136664c883a313d1365619b86c69b232aac55691f31561363e3768c2e9aef555c1cc4d718a021b326a8d30d13992e862dc8ba09a3316e44944cc187362732653c5290b9a2e7c87d4c7b9eb644a41cb4c778e42077c23e4c75a8ae538a624cf7f0a5252446ce8562985f0e541c993b30ead2f6619683332a0d2f5e29493db17973dc48558b7297872abc0f88966974314a47c88b9f9e4e15825cec57515592e6e1d1897897330f3497d4b979c4e2e324fdd3910b7250842fb49f993f227ea5cad13117273d0c5c64b91a72216e48cb4b8f8d0e53725c6c3dd281d2e2e48883a513d12e262ea8fa8970f1bb43778fd92252211c31e4b8596e615025bfc0f503392dee95e8703145103be2d084ef01dd2dde27980ee96eb4c6c5534b738216009a5a8c135198102de0e080b6801b03640064b47890a53924ecc6eb13b1251e4a38dd088f70e3c23d4b358c7255a2069c0d32a75001e06d8006965f05ac6ce4b0d8c0e4282568c60b28e12b3e10e8244959b0c2497741dd8e1e4b5a0dcc1b9067d067e0ee819e9597033ca674aa5803e3ed254fc03f1b81112637b8e7e84eb09d42244a8b86b64cf2523c4c7251d27f610c93fc93b314bc92649d78e0e46ca4b4c6f72509251e84f9296925f174c8f8492b86b248120fac6650cd61394889412b8b2204aa05bc0b703e902fe26a80be924b16446c2491b923611ac233846316ed246e48d847108da2dea48dcd1908e6) (ReplayFast.packedGroup 6 0x53ec28c8b950ed21f8471386b290a710cca078f650a7521460bf88510aea29c2428c7eb03e2172c385815f106f1bdc1be45cb802a0f2452085751465057e37b83d102fe1fac1e683c901f6040ca4b815f0b96278c1a5870b079a00dc97d813d04c20e5c1ea8f028fd700541e88957079a0f443f5886d10d6366c0fb857512991fae1e683d112660f448e0475d882a2e2422c46e789e61aea2aec5211ee252445b984d7882a14fa262c645128d0bfe0ec949481ef067407b802305fd13065bf819b03be3da217fcb7f033645d405681e12442077c6bb845885c74c94013860f20a5075e34b871f03ae52ca01bcf7123c100560bf83d1079a0f2400a803705c60bfc07d8f712276048451f839b13ea278449983438306377217fc03705c60f2400a812102fe0f441e6839b13ea2784499818310561eb43d7876d10a62774523912285c700dc1e483cd1981057e4e68def128100de1e6801507920f440bf89ff02424a741ee815f0b3e272c49e8a15030600dc5c6415f8bea07ac0af80fb1ee209f64e5893d020647820afc9cb252624f40c18b931b8d04862e187211fd203f60ec847c80ab1fac3f487af10a237a201bc7ad0f5e1fa4429919d0b0d00a61eb8e0c802b0f241a1801525924b9c1a180150052141c27f803700aa040407e813d1eba17c40ba40fd879a03f405886911b2a191483641018b8a543202ac343002a4b24014850709fe05fc1e8805501fa04842e281010be904863758bd70162375413386910c8503f61e693bc80ab0d0c0148037002a141c09e8d4f00a205da01bc03707a20f3402a852d023d015601483cd07a200dc09094cd07922e7c7ae403780aa0d0c01485070a023dc478580fb006e38748544055868600a428083d1079a01547b88f0b087e3874a48818480ab0d0c00a92c9068600a428384ff07a2231c02a85f501fa040626682051d16390a07ecfab002a231c1e6830d262d015601483d1079a0f242e285f1182a235a014c343002a0f341e485f30bf63c5c2e2877f25ce00a409e930b165a18c431c86c480534ef483686450ecd00561a180150a0e0f44014813d02862f5c2fd8041013617047998d8f079a050408c8f710aba53fc48d4015805200541e683d1027a050c46b8bd6802b00a41e683d1027a050408c8f7102862f5c2cf801502fe0f7401b84c50df236dc42587a70fc6366c72e81010dce4e1201bc015027a050c1e8820517ae167c1e6817f1bfa04f40a081191ee244ec5918e3a805300dc2e2802905fe42a201bc4d70ac900a61e483d10686241c53984cd11fe3bf41e6812104fa00540bf854905962f5c4a782051b1e167c2e08ee50eba02cc06580d707321b2c1a386ed1f0e177433786af0cd60aa417192f111a603f40008029166a0f6c1ec803716562c945948b1f098220da01bc03702b2057c02a8bf2966b2c9c0ac8bee920f05fc1a183cd07a229cc13e80150bf6141c6fe8b3491a7234c0c18906966b048400788d103062412539c34307a20f341e494cd166a010c53984ff26222e7e7728bf494e753341a185f30bf61704101894f14e61d7418a86ca966b53341a183d107922cd44a784d70b863b943bf8396929f0d0c1e885650ac6170c772894e966b0f241e683d1299a3fa460a427d879209f42b285c50b862cb62b193c31bfe0fea590c05d05d929ce19a830711b5253e1e493c30eff0fec18491ae84fb09f417fc3f90bba3c2a13ec27d14e62cb44a7834309ae170c2e283c905fe1b2c3bf8acd862e0fea3bfc94f26150bfe2fd83c90b862b34985427d965a17ec4a783c902fe0f441a184d70b8a066c2e183f9008a00541bb827d040637dc60282ff159a0cdc5fe83dd118d0bfe02286cb2a360e5a13ec3d1079a0f241028d8f024202cc99c80d716422fb45fd8bf717fa056413e82ff07b61dfa596c3c902fe0f441a184d70b8a066c02283cd0be2141c6b48f0b1e1a38a45fa8dfd14e62ffc2388b2094e70f441e685ca929f0d0c26b83cd0eba0cbc12e83150d9617c46b3944320d91d761a184d70b8617141fc83c907f6253c3ae85fa929f141c04344d78be615842958f0c87f3135c1fc48ff83b20fec2e18f0726222f5a3aec343002a0f441e68efd27860e4c9db85611b9e0d1c2cf85c50b823b9413583350d96021c7c3866f2652080c33582a925e2235a1a1c8ff06863c2c3ae9491082a170422c88ff06861d74a488f0b082a3dc408590ab205a14841e494cd1256009c9b2805d01420fec4a785f1261609846b39442929f105425c843e868723fca66813d0686170c3908e051e2e3fa41f890691f563d742b28d7f2906383c3358b3522050d0e5398343079a0f440bf8015129e167c3858b2d126625341b485391b16257a596d13b1bda278e0c189e294e70f2447f94cd1eba04f46fd83fb2789278e538810313c1253e4a783d112d5253e1e488ff299a381c1a180fb079a05fc1e8819b027a00544a7818302ea385c0bb88c7173e1bbc376943b0ac6170477280b117b2107420a845303ea12d402886a518f6032419682ed05361e94638494f94e6040c4f14343879223fca6683430b86381c1e883cd185e2fd44a783430b86231c47f8203079253342e18e070b822cb45cf4c2f8686170c47f94cd1bed30567038bf4929f0f2447f94cd0686170c70383d1079a253c5fa4bbf977e21b2609c3c91c9e))) (q (ReplayFast.packedGroup 6 0x16bc4b59055228e258a059c3d10792250438583cd12661bdc41783d1002a25442d3851b0a960f3449983c912820d2c38586f71c4e02cc2fe86070e561bfc4b140b387a202cc01b85a70afa04a400a89510a36152c1e68933079225041a5870b0cd60aa41d683dd12d6075c4b186ff205e257a2d3c3d112a6169c7bf45cb8bfe41222d3c3d112a6148c2a580b310d621b41e48941079a24cc00a895101f60e6c49e85cb0b4e1e643ac8d9b0456042ca71841726ca4c942f4c2b70c1e4ed22e5c3d507ba25ac2dac5bd0e41169e7138d470a46503c0be944b21d225ac2cf86fb1b6d152e1e883cd126647041e889650b4e0f3449983c912820d2c38586f7002a25442a580230a4a105ca7189530a3616d44b586fb1ab116d61e88037128a169c23b83cd002a254428d85cb0caa19bc49986f70b6a1c722e5c3cd07a224cc1e489410e161bdc7a2454b87a225941e6854b1b3516d62cf8d5e8b4f18044af454b87a200dc4a2842901660f3449983c912820d2c38586f710d621b400a89510b4e152c4b186ff0c0a16d428a85230e56205c4a987cd0fca407c23b859f23aa129a2dac5411d722dca2a5c3d1079209841c88395026a04e4624854b18264ce403d454b8c6a152a2d3c6ef06b22e122a5c26107220e541f983f1026a02c462483330187012c14f403781660f44435886d079a24cc00a895107360e8c6cd893d123e00dc37f86fb12c625ac13085cb0c6a16d421d932507220fcc1f880b11a9252f201bc0b3079a0f446cd89330746247c1cd893d12be0f244a0834b0e161bdc435886d002a25442d38967018625942e589630bfe17a421d80370c8e116c3fc844b100a1cac749854b0a3625ac69485bd12a517a629f85470a4a149c5b98c49056e4b6a2e5c2610c0e2a2c2f4853f0a8e1bbc29285cb16e517a621d9325004e172e62482b70451030e1e880b312be0f346cd89330746247c2d38967073624f41e4894106961c2c37b886b10da00544a886510c02030c13085b508761d7c99287f9072a1cac28a8b508b6b3e2c29f85470dd61bbc292852716e6468c62482e50451030e30089630186201c8a440c38dee1fec061803722e5169e1e8886b10da00544a883350a0224a436686cb0bf6167c322866f03f6080c4b182151ea6112c4b2896b0f9250b48f9458989123cb22c3c5530c8513061e683d112660f244a0834b0c02075c4b2417f8e161fba0afc35b1d0d04be27984070d7502ce1e88957002a15bc4a8403792c610a4858895e802b0f441e6815f0b0e00dc00a80b3129903de343871c81670e6c6cd8fdd127900561e88037002a15d44ab4037802a05fc2c3815f079200dc5208a9903060e948ee890d1fba29dc91d810301661ea43d687d90eda1fa429d8f4d1e6a10a4251806508ea12ec52f40b38306503c5c683d508062ac43908dc70b3e49743b440378aea07c40bf85870dee0f341e485a7006e29c4519870903060e948f080b31d76503a059c3c907a205fc47e84c1027a0ddc51988a9114a09cc2a483d508020f6c99f930b150e0974a4a871f0e42139c05880b30666012c62a8c291676032c0978bb11b26405201bc5a707a205fc2c3815f079a0f242da80f7074a00dc0c19292806f14840f8803701f62e541cd8a2911d6042c29f819d0eba158c6f98b2f0b1103de2da801507a205fc2c3815f07923f7410380f7074a2414a4b818310c621940f894fb172a1da448c8e27281e0f5420094950e3e1c8462a84e706660cb405845b58b0e057c1e683c9073636847ee89fe8b4f057c1e68b9920da3f748de421384261d922d1c1831bb5162662d846b1671161e0bf83cd07a20f2449989e1139a060c2d1858702be0f344f6817f002a0f441e489cd126627940f889e10306168c2d389f30b6a27bc3028889110a1fcc42585ef23e613a44fa94cb0b960f5438f94950cde3d4c2c4905b13a9172e1e683c907a205fc00a85a30b4e27cc0af89ed139a24cc4f281f113c2060c2da89ef109647cc4fa94cb0fe617bc27487b70c0a2224442840906361b2c33786950b1227542e5905900ca01d4a12951907e6272a2e5c5cb292a0824068819b08e62cf22dac9e113ca17a42da87b70fe6212c20485ef063613a4365866f0d0e4c3c4fa45e987aa0f7414189f48b4f24cc4f281f10b4e1fcc27a85ee8b4f273449989e10306161e3f185870da64fb22d1c3cd02fe278400a89e50b3e16944fa87210e3a0f5433785e9103e168c8c689f28b470f3400a859f02fe27844f285a513ea1c841ea83d1126607c40af89ed0bd21edc20488070e3a19bc2d385a3079227340c18709110e220c16586b10d0e27bc30286b304e6466441d90030eda0bc479d80b90f251ace83691bd12de523413d913b0c461c3436d8ffc8bd30f341e489cd07a224cc0c187a7075e1b549f6415f879a0f240af89cd0fd605fc00a89e507a236744f0818313ca07c491c8889110a3dc40fb80fb139627747a18dda8b97315c64181e1033500e60c1870b007217a41be415f8792057c98683c902be227444d85cb079a07dc6d0415f8b9605fc0af88b1115e0e948df81f71209057e3f5801502be172c41b88b3116a0e6c50b81f7255d172e0af801502fe1fac1e683c90d66172c4288a9914ee48ec8ee91c303060984554930b07aa214a41bc1f10e1620da359cda1074a241448688fd0306) (q (ReplayFast.packedGroup 6 0x5c7b6819509120f0c3404c0d980a0f0c7b64c058912022c33486071d652ff67b191190dd62fda5fdc81f24ad2fde244808b28da16625f9c5bd0dd6165432e8b488127005c21f8f6d032a024a5f7c6f117db005c74f4b93802e16f45fc800d16912e1610193e496ff1a5c7a04b498b7a1c7259bc017047e4a7c3068b389633123c1a248c58d3e1c7a45ec60d287922be34b871c915716f42fa48a58e12357244dc43b0a7d223606d8e72910b039c0a3487fa676051a2d8c5b1163121ae302914890c72cdc0b18c308f9b1f346198c348ed340e47cb454f82ae05545a4420b88ca323a088c2ab2335029e3389256814b1bbc2a2409787ae2eca03ec07d03790116324827880871c2441340418a9e310a01fc5ff18a5005e00b9403008200fc022804302f1011644683a110c5010e0f58043002e010401f817703fe03ec08a80451f56167c2dc85c3078e21ac45788c51c66226a022c8ab0ad62292021c017008200fc08880a5012e010401f820b01be218a00bc8850082010c8a6839707aa440c01f83a510c605dc0bc80fb03d6011484e801711363c740ff944b10d622bc6e3818329d21da2022c041008645344f892e6802f427444d83a510c6010c0208395068e0e5c1ea9409220646540538045002e50042af94170e360f44160887f0cce3b3c45e4b4f878e11f25a2ccc5187d21ee13d8b4e90f31bcc8b44875886201a427794d28fd701a427784310959132e2658b81281a349a3d2c6b51a2d138e332866b062251ba265cb452a022df2134c4fd0a0a541a110c44b1a59076e68b8d0f0ca6335a09bc3f32929034e1f5828281a3034431c80d305221fac36340d381a21fac31c84ca81a304dc22b84e301a2361c6b0803f04b6034c02e822103b609a491641db906612d4064413781a600fc068825b00ba009c025825f08aa02c431b852d268e098411081370b8a09a4982413781a2096c069805d007e009c29681370ac1034e31b80d1051a1fac31c829101a6115c3d2825b0096097c11081db007e009c09b8b928f4b01845fb41db807e05b46cb8f7703b60184031908d05da002c43d887910ea10cc3d841db804e02c429681db0ac1034e068825b044200fc05180d304d335045bf40d388aa0fe491640d181a23e6c22b40d1991618dc0688265027a05d4a7787a481a309a43f5828d04423e6c22b863901a638aca2a800b05da18dc6e7951700a214a404c80d101aa3e8c2fc84b7237a426c0a98c9090a31e449c944cb8d8a214400a8d60844310545f68b85259e116405782710442088c82984ca970b2fcc06984150fd60a3401f844117de028c04e805104b635045c24bef882a110422b852117de042c6e7802700c201745fbc2ed17eb002c4404bf3882a014c6fe8095013a116422b863704b61e945f7cf7108812fb65f68dfd17da014412c841504c2423c967852d26a23d725f6c415007e025404e932508b2115c13286370aa1234e4698bb2851b0a34a9f4bd98b1a137c9ae437b80be352c59c837a9773060c72041d1813e0742368c6730da12ec663c8bdd034a319a5d4c31f064e271a5d3c6f30dea29ea5cfcd410a89154693093ce8a9f153c2a88d0a9733284c1cf8984880b30c4622840518752e4e3d2817496ff2dcc2a14b3d833603e259dc34f07252ce63788b358a6214bc0134b2d943a0e7c4c84b2b944e0f5c52840e3923e0e7c49e402f817200bc0714b2988464e52367c6eb0d9d00ce5d38033175212946274b278e3e178a592ca27073e2662591c999064a25b2026c16b01ce01340a34b1f8bf6076c2f94a738a7a3602006c7210bea00342f94a478e1245a24f1c04b13bb080c06e494f8a0e1b2a483c917074a27ca30fc7050e162952268caaf152a15a454242b788962c520e7c259053d00ee30f84d10075072630782b70ccd070e48381c90386073c62b4907920e07040e58c2c920f30ac61348ff9a76199a0a8c15702a22c9a46bcbef02ba2cc2469c40307aa10045dc8c0c916742f41e248539aaa377c1c848518d8a1b1c06d8e48906f14c407c47eb852a554c318802500a2026c13547e580c244521e0c1df078228d21dfc60d0c1e2dca1b0ce09287a04f430690770cce0efc1b047e380323d5a3e6c381192d1ec66918cdb0ca634723d6ce1f1afd09a6028809b04d11e9601f94a88b9f06442e78f908f331b2c38e80d526451e4e11c94288ebf15ac54b475d937e271c4e4942913851cae30684910cd904162dd859881c7038c0d381048dab1c7c9f387208da74be44f546b58f621e92359c5010d9a12e406684c08b4f0c7c11982ae8a9b15342a78c3e8a971bb431e44c19c3212e20ebc3350c8a1b1a094c56b129902cea4985da806f0f4401b894d002a15ac4a84037816614fc1e881d712ce00dc4a283cd12660f244a0834b0e161bdc00a89510a2a148c292895f025213044b186ff0b9617fc6f54129928a254c1a5870b0dee2594094882e89834e24a4282df26c5075e1e8895f0d6202cc01b8945002a254421884f103ae258c323844b1a3e51f468d41d787a2257c01b894509e2075c35a866f08620f244a0870b079a24cc37b854b0c2a3aec260454b8e1624cc37b8d8889830f241e88941079a24cc30084c112ca25aca5983dd2861075e1e883c912821c2c1e689330dee3fb2059c3d1079a24cc05991b48253146c3f0901f0b3e) (ReplayFast.packedGroup 6 0x1a3c22a8640a103085c135507d8156487283dd0391cd603924d6c70b0e0e26b283cc09d068141de18582a4a0e30ccc837c04b054d418e1f99536a0bf1a7424940eb81d6046a82dc6ed0ead415e09e8564a08f14b49e9503987e24aca81bcd410a7d196615594bb20c61962812cb350b2940560bd900b9ace17ea802c16b2205400e2ea85f69ff7139c2f94ff383f605c27f6c50709fe3bfa7f4cfe12642199a182c2c3060a44d2054c26b264202a27efc13907d20e5a7ebd2651b893f560bb8c8b02e93f4e7e686cc9f9f137c2604fcd8a0a13f40584fc9813a02b41044fc59b5a03aa735c3f31cd53f0e28386cc80fb0f2c03e4fc187ba46924cec47713393efe49b80b10a0a1b327ddcdad26293ed626c86c49f5b4dcc1cb4faba1d2137c7d14fa98c1e199a7d3d41f0cd13e967bd945f21d13e8e291949e9f4335043784f9d8132499a7cdc6850d893dd629186f09ecb060c90d42c9861e0b227b0c139072d3d761f880b09eb30f9c1f480b08a6314bc2988495284216627aacf1b0a813d4e6a085410a7e10ec5b94f518c163d422f0c5e103c2166a7a8c6eb0c123d365b9854098970d5c8858c4b011d3d2676884b49e8b18e42b24f418dd618dc2b34f3d83f605e279cc43f1e153cd631e86410c123b1a799c11301093cbe2918eaa8aab2d0c16d40e981d20672091c44702461552792c70b0c02401278ec5c300193c6e08780269e07098478083868d830c2418586c09e030d6c9e54837831a20da77cc6a30d4202c277bcb35070d3bd609a802695172a2c9ad4eef84b208fc1514ee788161bc2295c52b1c813b866a0889a8b6f0f8c9f185a5030616da76fc4910cc93b6e155913c9db316944244ed7822a3dfa76ac2a90e213b4e34c869b0161137634c908909ba3cb26d9c2ab1b653b367ec82c69d970d5c0f281e1011e0e62078c1f100d203c2762c6f3201539e6a2b801698a71a1c62982828f57415473c8dd08cb7176c23e44a38c021ea43d587fd0f1e204c30c910f0946196a622d41d188a192a63dc6870c0e31eca4247e78306146c3f34ebf8c961b326d9c4770a36060c6d9858a855b172447240b3a0aa0ab40594ebd885203ec7bb47c58b8e1f1259ec13516793aee34386c48fcf1f9c80d4eb5855649f2759c2830e3a314e62988bc9d631a5c3038c7b0f112b4e569871e9d5b1fe4406927c9d4b043c74fc5211c813a767b7822b1d23151c745c4291b153a167b7823f1d0735042a0400d801a1c72740c5bd232d39fe08a8f6e9aeb1a5c6ba4e7d81f2009a73dd11f29c539e60f3921d07e939ce1928bb09ce30cb419980b09cdb518c2fb4d75a1ae115ca4c4b1d813635d2313c62f0c4e529a58dc72303b243622eac09d015a08122d8c5d5016112965f6866c806700cc0ab85b1163a127c2528b1a9cd7172439045eb8baa17aa733c489202d39961f893f29cc744347ab4e5d9aae377c3924e5386820c2418587249c93078c2b34e4785463b6c15042558dd609522c3c6eb0dde161a03ed39d1b72044c0ff85470bf617d4259908300f92e7e066807e8b4f17fc03485a6802f005c5cf47e5802e1f921bdc01706f52ce600b8b38966b005c59a46cf802e1b3a006c0170019154600b8550877f005c1df455d802e1572171c01705c5370600b8dc08dab005c36a4c49802e31225b9c01716e52d4600b8b5083eb005c0fa4767802e1d9a49bc017126d1a0600b868087cb005c1f241f7802e07da098c0170261102e00b840a9c87005c8704e41802e4ab2186c017061938ee00b94409c73005c9a34387802e0e1a072c01701c9085600b82149c1f005c7074e33802e5532004c0170011021600b80849c5f005ca8c4e29802e4d22710c0171ea5387e00b92d09c2f005c9b24e09802e4c4a703c0171ea937fe00b932e9a93005c6a44dfb802e4c926fbc017253d0d7e00b835e9bdf005c8714aa5802e2a926f5c0171f8137a600b8fa49bcf005c7e24337802e0cda6eac0171e65371e00b8f509b6b005c79c4d83802e360a6cac0171d0502c600b80b0804f005c0134d41802e35026a1c0171a850ae634382b91b29363e00b8d8e9b3b0a643654d95917a1c726c9c3eb1df9363e2e18efd1c0a0fbc7a98507040617e26bfc60d24c130ee61d866a98974dcc1c94b1986ae0fac7b4479b8b7a3d8a1a2c5bd2896312c2cc42f5802e1a1c7f1848905ea2c646bb879b05660cdc6da83449aef1a1c24482f5283e357618782829633005c057809d015a2c626a5c0170e420fcc7aa4d298d0e2d2268ec17d21f5345e2ff86ff256d343e78d85989a170aac8994cdb869e154a662c0fb1edd33061ea82828f8b005c81185010b920cdc36586870f8a3d4a64bd37f0d8d32463768353050636a4a0a4c8f8a0224a42fd8e7508fd320e30393de98f7361c9ef485190a24082638c78f0ffe34dc30b82a90bfa199a62dcf492599315e8848233063e2146428880298ab005c8af8f392301314e187941f185e519a45ecef3117a5052622cdd10d1a181c6229484989f11dc7c24c45986235ac61786452101310e00b86870d8a50747f1871d1dc20a0a61dcc2f0de130d61ea83ae986700849384c31a93235ac3c44c2fa6ba2f6477c4c2b8c0e1a5c3364c278bfe46ea60ac43710f1304e1de8f6c812710ec0494269802e3db40c98f630912521c6d2850504d2085415e86688787)))) (q (q (ReplayFast.packedGroup 6 0x37fc17c92caa64b1bcc8d8531b88b23c147c380af1f4d4c563228ccba712181c3428ccaa6274cc4332530f80464ab2984c0ab01320d02973c3a1127919b622e93610cd94b868108f9715794b6e48a88d112022414477891111ee1f9c46e4a638c363e5c21b8a62a5af12447d152918d3a4a42706ce0d153146268c48a7aa5a31c243858a3ca5971bb494e8dfe94731c243858a38a5732d1c5d58026a56f3b4c32052b3915222d42b488aca55f0b048fa52ad8922538a955d2bd1091392637781e71c914a9ea758550a53f183464f8d8d0d594a76243866aa52f3e5c4885231a462165a8f3d1e7122d4a3e4898a810aee2aaa7a0cf4119d549869308aba96eb34cc17ed31b05fa2dd4942c5a1152d49f64e38ac314a2289c5429033158d3ce67858e151e7149e67859275882a3ce2938c6f306f9499e76e8b14a4c73fe45f644b7819612da930c95f153629141a18a1ca2a72b145129153192549761538631053d2d765ae8a24a4ab34d453484ef155d2ece18b8efe962f13642864385962e0e145d9524d92fe23642bb898a96b746bc4cb490b8d9a1b1c28284fd062e3a845ad80b088cb4934485846508de3422926cd0116d611a467e4c0f9c0a136c7a74bff91a215e44a64b158c0e33aa587cb15161e11945e08001181e06945ff4ceba2ae14ac0134c1188de11a46754c0f981e11946084d798c0e414a5bccb7908e211b45c04b7996f211cc68f43fd9af20ff42865247936e15e446e44cb896a3e1c265523da87e390c71c523b91b215ec4c5451180e6144290ec49724c63c1a853cd61227e1b12641c09d09812dbe3428c82824f2364093897296c7182c32082290622429a485cb6d08c22dba47ac62f053d23ce47a890b09e223ca336cd870cd92d86a17849296bb28ec5628ab512ca293490e8aa0969b2d845ae828116992d765ae8b629c6b38d44e4521d8de60d0a5a6cb61169923d627784f511e9441614e82912209129628684db1c1e028c252466d9f7a19b290dcd35150a15d45575201a1d6327a8fac0050ccd42e618882c0993f199c334806317d932667de842690c72a0c2178a668a9f153c4314c95952615ac5414c9392ca2a0c5268e0d15413136011811a96d3115c48d4b57815e2c9a5a9cf131b1a154a13fc287050a09fc64a4b4d96a62d5c3298b4c96c30a1413f8c9f1926194c64c4b5d96d2194c5ae4b5f96be11845b04b3382ae2ccc23784651899425e85c90969a871bac6a151f1952a2a8c2d78ac6a3cf240448c8b7b238b19cc3bb45738ae615ec2b789008ae724342b98a8ca37f1bb42134127824e26128ddc127143946cea2294590e4146be4be8477131126d651882ab1369467615589b6a313257c5228a1d1c1a2a6a0d5c13d03553c862e18d4a8ec714043e285f68ec33dac2809189163e1d8a0d9cf711e163c849c885b90ec2484c0d951979cd6408c81c80e4a32b39ac8c685bd1692343c2708495068a008c0cb518d87d616d262dc7fb101e316c8274b859cd618d47328d49170a02c28c4c50108fe24a28c1c357168e37ea8c0cf9f22eb390c7144f3584c2415434686451e6945ce192916b89ea459e3858f80a2c3100435b51599c0638648aac5030bf5453618a871ea21f060c9c240a5814a0dd2726c4012725363e2798d3e9a331854371853a969f3dac2808d191252080c70c847e91cf2d3c04f88e6969f170c5a748e7a2be4b2477e85c31b1e3a9c8878e4d11cd426e2dc83c7213545267b58e032225451e0ff8f6aa27b24dc3655135812a02841a0501587821bc2645d13119164052898c54102f605dc29381fb029929fe21491fe93a713bc4e94a5794fe172c52b4fc59f8a046a897c4f5018916c62eb85b0a2530c1c13842b59a820ad484a46c1860e1b02765c3e91d95446637b94048f8b16f43e2511589be52aa889c501097924762e2891c94e710645394bb78a4a4a9a02bc057176d4026385883486fb1c2c1be411d8046047213ac03104e9255638390088cfb1bcc33e43838a520e0a484c34f26ad21ae37f886a919b242446681f312a9443e77e85c31bca078ca1d50f59a1a2dc42328d04a1b71bb486d8dfe9f573e8c24a80ad1f1e3eaa876c32d05410f0637783c128950bfe77e8de505fe518c9fb4fa5815a3e9221ec6f11c2a14f421e50e3887e151a870c6ef0a4e14946fb8374a1bf14847b8810f1c8123ee82a868d0c8a23ec79a50dd9c863e820e8c0a103a1436e2298642a1ab3fd42948e40a1a30d3c130839502824a646fb50cb8c020e2a863c6ef254e37fa862c5230b7a31dca2550bd89d23e02515c5fb21a526b62de93e501fb03f4390493f8e161c1c4d68add127e01a451550a984b642a20d9c1b30bf142ee1a08baca16f0524a2485270a8142be28d85af106942ae0118494a1530ad41144f4f9dfa3d3c70250a789b61aaa852c6eb0dda03e4850c1e503c61c82628c5d70e39301e0c9859a943f00642cc49ab9356287a5d6d51305492c5e6038bad162e31424bbc70b0e0e25da84fc3ef2929427615382a5277e1a9a84dc5291f22165479391c90ac9424e12d909491cf079c0f185649197232c473509183e223826a1d2551a85422e6c48faea113167c73143c18b7a0f02529d2bb0bed1ef63de8a5287830f043904bcb8a42226c5e54db3869a36ca843c09b04be4b2a773ce431dcd420e721863c88ab) (q (ReplayFast.packedGroup 6 0xdb411f8373079a0f3c1e387a513563b4411589f70cda0fdc5728ced008e50cc822809b01b2035451f819b255e2c3c2fe93250b6e256c4b0893912ba1bd439a49f793f227dc2198c3f0e0a15d450c49ab817e23ce11f837310c7225c2a047a586da08fc933922d1ff208fc2d9c3731d05122e1e383cf079a02fc11588f3149e0dcc11f836d0102122c2d989ab13f116ce35283f70f49122e1e683c7058e0fdc1e7934d10c62efc6a08017076a10fca2b85b3091614ac57f48f3879a02fc284823f06e60f1c1fb88f31b463e949a6866d19092b9670084608cdb4c6c572860d0cd93e9644b85449b4710fca2b8e170c1a4cf2479c36d047e0dcc1e38edd24ce181c916801728ae385c3358e131b4502fe7d280bf06ea0d1c4798ff9218e49f2931c3f724c54e1e25e84bb19da0354707527d878e293c1e68ba719024d34413885d249f1ff45ced05117393e9605f837511e63fe41e6835096e323d433340bf9f4a02fc9164b01a6f23422578ce311aca12f205fcfa515e20f1c1fb83cd017e293c35286b524fa4d3458088d7105e1fdc8198d47103e3f1c35b8325139102fe7d283c7079a2bc45728af111e63fe41e383f7079a0f3c323934d246e04245f6924f175a2dc415390f50cca036c05f4fa595e223cc1e383f7022a043c3238e471a763e9494fc6a524c74d343d24fa5a4c6327c18a91f495e33e94578524f9c62012ca1982f908813e961b788f31ff20f341e786091da23e9491b81090a56435401391a304b638c490c829e9f4b3b4491b926715a2096c684829f1c62012c25e84bb19da383a684d2190682036c25e460986de35e4304446d88da119e680846719f911b6231846d1a112b1e5f6929f00c2327a479c3c707ee0f3447983750dde2b1c766934d0a82218a1dac3b5249e3e9488f486390c649f268ac14d02e1344e9bc829e958f0f1c1e688f306ea1bb437784e308ea14241fb83cf269a15042228ba70c3e10bc6808d3502a6259c8f18a6891e70f1c1fb88f3149e4d345638d1315e12b1e28486a50d6a2c0468a882f1a6a351c5639187144d344e1e3934d0a120fdc1e68609088a49f42178d351a0118261b783cd078e414c087860b1c8618246c680a10d5523ce4798af1a45a04542b948f38a120f1c1fb83cd26ae2bc44798ae5190b191c222846095cb3e1c98d8421089e1dea479caf126ae0f1c1e78115040e14241fb86471a26321457288f295e34d5c1b783c707ee35e45785357878e4d328f4c91511ee24448f488fc9fb74d5c51648d795062a1c7ed8a8082a3054446b53839aca294a9b2ccd3195e0b445ef531f86164c7c15053639aca17ea66cd34d149e29e4598906115891aae3558cd8a6c30e8451241db80c601841fb88bf269a076a66cc06107ee22fc440889d118e230c9a68cd8a6af28144d990c314cd40ce52489c3157a2b048198a20a63b10cc8ce4f93a63a2952310d1ff1579185e2ff86211f26185a8ceca83233a28ca9a7c43315054d2627a8aaca68f182431d51bf8dde46fa230cd0d08c2344a640ca45157628744df8c8114f5290e30682f985f24a7250cca4307ae286299ec77b015e4aba99dc09b013a1ab294fc6a517da197c050929ea0f3187c3fb8d8b1096295a83bc60d26250c2e1858340975b2eb418a9076975b1ab483c8baca663142c6f8932f809605ea700c29b08c926d637989b49a37246c14d894894fb035484b4a758096080c0bc4a6f8e0a3802518c641000e0a92504c56b14f525264a48d1f08ce346a4a4c46d08c6349a2dbca3114ea252453e8a6f0b6e2822965c18328492dc65b88d1308d23432035cb6b17be3f440354ce9950a19cc5434c87990e101c6745153947e498247ac8f5054d348e3fe90b09837191c35a86a51a451e9632387a495e311142848af1085f335c2178a7a95e3486c6804a79a69a306a52bca4515722aec9758ab294231bcc413926d1b161ff42198a5693ef28441ee83df13ed26ae44989aa936b1bd457889b514f144a615391290545306e5228a1d156a0d3460d5137804612447c4cb3529c52b6630f8ba722a6209c93087fd226e29dc5438a0f14e228cc2db894c945f335c4d8cf971f5e2af24a1c7050e162b644a18a2f00d226c2431c4450a1234d46808cd510c6335c21789b49b3b19ac85c8664885f10bc2198a6099af10c42198a58990340cc55a4c6b946e4e6c4dc4c1b948a3b3c4df485d90ba26da5f0cd9d0d892bfe17e85d915fe31ac60d8be1034e25444b591a512a5122e5db930f29c6122c88f4bbf97aa2efa59fc29b00964c9a599c917122652044884b31a57a4002573c91511de245c46e8cd912312566103895895cb07b497349598de62334572489f840e1c144ac8ae6912f1baca758d40912b335c67382cf17c5224e2ff9324824b0fdc80e812490cf2b0455585a9152111862308d0482ab055459f485f81564c243238bac90bb2a0c7678a3290b71ffc7c448598066215661689448bbf0fdc96d934d02b7056c0b38b30894b2ccc5894157a8c6143405782c10949049657080a3013e081c2ef885502ae04944498897112a227a42ac85910be219c42d88550b6e2172620d10d1f4530fe6c589f8985b28b4502875314b90556973815508c23f445ef415598fe055461f4b3f988205546404163813609c20abc15702c605545984157985a055c59f435186a2) (ReplayFast.packedGroup 6 0xf1c1e680bf001202dc1e7822b031611d40968b3507ee4d341fe84d526d60db41b981511742055c6c38b470a0637dc2308a310532406418c83511a9104b65d38b5d22a604b498e913282a30f1c1fb80bf00124d3400883fd03160f349b5836d047e0dcc05b83cf083a2cd462385b927223c9c0a885670c662b9a20ec4d50936008c2958c4687fb2b948e48d9f1b0e12f42dc80790bed062e0088373078e0f3400480b7047504b69a68939156a2ae43688aba820b105c909818b2006126a05bc0a101461aaa008c009002202dc2228429174e0f3c1e38441168e2d748ff9152816f00445d383c700124d341e683cf025a02dc1ba86ef068e0d54a7188f4816f04b405f8011174e0f1c004934d079a293c1fb83cf016e38c46cb84bb085e33fc5ef870d0f5e3f6c2508d0101aa2c5c2fa40b786de2e9c1e683c7149e17941e78273083a119c0a78047097610bca318caf16d62f7c3868f8f11be1ee4634873b0ee602dc63e8409040605a474a8ee505a60ff40828e351a05119e26982c70236039c076815b01b22b9a20ec4b5085e2dac2398d00825b00445d383c700124d341e683cf00c604b4718841d06ea0d1c23384d501aa14344ae8dfe88cf4d341fb84bd085e4724233441d879a0f3c096806308ea004405f83c700124d341fb80fb06de365c2fd8d6509aa03542fa81090a1a54e472185b31b0e232c5a3802704b62d8c114829d20320aa464a8c8719d215ac7c18a8e825b018c0088ba7078e00249a683cd079e04b41ba83471bfe107444a895d890a23d65ae9153141a2172007c149001d05562328d9f13f6361a096c06308ea004405f83c700124d341fb83cd079e03ec1b7812d09aa05540848e430b66361c44a88cb168e009c12d822926fa0a7a465cba7149e2d748a99133107646743ee892d134922569a683f7085e11c22d9d0d522e1055626a84e9269a0fdc626849b172251242d9412d88ca472492e92190979004600480bf079e0f1c096815500221f3442cc37510631bbc2a047cd822a18266cb936280230f1c9a683f7079a0f3c0088f7106ea44c4377835529c605240a892db10ca431a008c3c7269a0f341fb83cf0c120454a248fa30bbe45640ad84b909d200420aac0632426105c3e681551b2e17ea3e6c06306ea431c1da415587ca3c6c58f85fb04b63c5414f412d801202fc1e783c71e1604b405281151f4605546fe8d972705055678583c7269a0f341fb83cf01f60454a248fa302aa13a42d9c15b0021055625a808110b24b6a096c0bf1e160f1c004934d079a0fdc1e780631b0e0f940968155091743842a241559e16514c7188d87269a0fdc5788d971aca37f42fb93e1222e439c0aa8ae6825b3c2c23284e9002242dc0ad4011a3ce2452004c0bf0bca0f1c1fb83cd079e3b74303801100120dcc11f836d00622c546c3934d02ae127417c84831bee11045728503008e311c0a78461025a2f7c60c848b05364adc0df81fb168631f2245c3c7269a0fdc238ccfd08d62daa230c25f051a02c41a8c1331fe504b61e383f7002200241b6823f1dba2c541e680311b0e0f3c9a6860706e6055c17c844115ca011c328861d04e60d4414d82970c7a04b444a8cc686a30f1c1fb800906da08fc76e8b15079a00c46c3934d04eb11c42318b6c82af4d346c383f7088a2b9426a850d1d2a03540bd8c4680133b741e6815706ea0d4400442519e3e17da004c3c7079a181c0ab83750dde138c1a980111dba194430e83f7079e09cc222934d001210bc661825104ea42e4a6d40098c0e3b746aa86670d323954317846128c6143400480d511e909d66578cd3091654b45cf8ce084a3330c1a9861d0102436c096848a82af00441e380bf0c0e3b741fb83cd079e4d340ab849d05f211041288109004e2b4412d8d09053e38c44918d97208a12f425d80e91a92070ca668d87091a118c6578bdf198609d4670448d98fe101c67142518c0e2bc4128825f1aaa34245b8425195e2344c2d94157879e0f1c00880fb269a0dbc5d3860707ee0f342228251021202044a1842f17be055c12d8229055220b441d870d0ffe1f743d7848d0c2a29844af8069137d1236371853b0dca0eb451941578102181c76e8b15004e44dc0ab8d550cd6199c246935d0121055e328861d04e6330c24582c10136384c0ab8d8708d9122e9b2883119a5094600883cf06de134c9338c4680233b74008823ba1c21502018c6071c263edc3354011878e02fc76e83e507ee0f341e7836f06e61824a24848b15a2096c11d8eb900221f344ad803126ae32ba018c431140900461e783cd017e0dbc1b98609078e3b741f2848b15a2096c11d94490c3a0fdc1b1827300224d5c018423b9dba0f9430385b30a7a036479690ad090612bc2f98e9b0bf500c610780811d722f7c61e8cc300620e0412888cb0ef24b9c3ba8a0500d208ea008c0bf1dba0f941b983c7079a0dbc245825b1c8e2b4430483cf085216cc008495b943a0e84488401188524d3400845b39a122bc414f40118c0e0fdc29f852329b61a6400887c108da518c2f1448b8c0e3b746a080d90cce3554160937701364b5206cc0912032391a05fc3cd017e03641e3823f058e293c11583f7269a122c4da8c81105a24e43ff9021269d122e05f823f09163fe42d94939949e362a3d2ca45055626fa2dbca4f211629e206cc48b017e))) (q (ReplayFast.packedGroup 6 0x3a409695031c1e07a42cf930324fe27aa096c46d052a1af4096930308c62d12250c3cd079e096c71883c70012049403f810906de036498a84a10882007c295922c894312f425d84fd0b6648b212dc25b078e0f3400481250da60dbc1fb8ba7094213565278c8111ae209c81984331a4512862b18ed104e9096e004812506e601fc084836f01b21914151825b245a3b449ee8ee681b3049403f8009078e0fdc1e683cf0b6e11149a684a11c6203641ba86ef09aa3b342ee44d58b6e002403f84a101b20dd41aa85df00960f1c1e68125269a11141fb84d48bbf01fc250804b078e0f3c00485b7024a4d341fb8645264e0a5c1488bbf06ea48b4a1f8dfe8b6f0f3c092807f00120f1c1fb83cd06e604240408445174e128402585df0da6250c2db84d58ac611b428580a3015e1354344941f0d01177e22283f70c8a4c54993937d269a177621793652655128625083cf079a02040928009078e0fdc2228ba70da6250c13a85630b6f29e4217803e8ac73e1c98d8539804a41da250c12500120f1c1fb8645088a4d3422cc42f1a09049603f8009024a1164238d02307c9116603f8115078e0f3c22c8ae117aa05d222cc3e500fd05769ee848a824b01fc08a812528e608ea092c1150a8d03666b98b3e80ff00240ae81250a020f3403f80d91ed639d4a7e4125a46e01fe004807f02ba0494811823a824b0f1c004807f079e1164250812488b301fc0ae8bb708b237f414d80951bfe0dd222cc3c700fe0f3c092c125047505861ba83532251057606c807f28e608ec22241499bfa35cc7e140d9829201fc06c8009078e0fdc1e683cf246e4d340ae8501290e3e1c236415da69a48dc0ae8e3107ee11646828c1d17c6491c5ff853902c201a447844599c620fdc14d829d085e2f7c6578ce105a6491a0aed34d07ee09d40408f8707f21164012907702ba0b1c115847082cb12f471884ca82b71404a438f8708c905262a3807f879e01fc0ed81490f9a002406c837300fe05241b783cd079e0f1c1fb934d02ca007475c85010bf645644948467097237cc26685d51bd6056c36593290cc223745898bc708e633520b2c10f1c2a10fc8118026829301fc1e781db00fe0dbc06c8009021e14f40a48d651bfa025419c86cb17de4ca20a4c07f0a7a0dcc06c81492252373c72341498ae60f3c1e383f7079a036403f8429269a256444f810f06e60dbc00481491d72059435e86c3095e0a7c7d18d3b0446199c930803f905a00fc31041658a7a05942b18f87190617720b2c3f7269a256444f820726d23bec7c885e702ca240c46888ed121e0d0c474416582ca54520a4c1251c2a3c6a03fc6330c120f1c0048633079e05242698c4d01b20fdc9a683c706e60f341e786ab058e1cec03f84651e0a4f643658b9f0bbd01fe280850702b601fc2db473b81ce37cc77d85f48d574c6c13a4633a46e05261b9800901b23c2c0a4950b1bfa44a4012845b212d052608781551e16052406c83c7079e00241fb83cd0e764d343558f0b22923e2c319473b82aa182406c83c707ee0f349a6853f04ea149498d46ab9aca0a749968dfc82ab3c2c2b940d9801219141e683cf01b248dc0aa83fd888a110420b86b283b731342204155878e0f3c1e68009262a036491b934d0c8a0fdc0ed81551c62444c1fe82971f8637f21fed34d07ee10bc60c8ba706ea0d1c5c3885d0b6e03fc9734155879a0f1c98a81550456057428083fd09690576217815d23d1055632283cd078e4c541e78375054e0d545c38471173e14040aa84b488e3444c21785b702bb2dac0ae8c1883b719141e683c7262a0f3c1b9950b1bfa134c16382a72432444c21785b702ce2daa06cc3c700124d3432283f708e2076c06c84a11ee20f341e39315079e3dfc3b090b70c67056c96d41db88e20f1c1e68009262a4d3432283f71e1618cc245801f012a076c89f8dfd21e918ce1e386451e160f341e783732892542c7238dfd1c32355488985df82b616de46e891111ee10c49b244a19aca397c6fe447188e203641e783c707ee4d345df823a891b19141458455126d03661e68009078e4c5432283cf06de0dcc087853d2a16391c06c8dfd04b6076c0138e171d3e10ec7d194490bbd11c61e3934d07ee0f3c2388bbf091511c60048645079e0f1c1b9950b1c8e37f412d8125206d119e58f82050bf511860528545047e225a20ec60f158d0d464e48ac514aa430c514418b8bfa4c9205bcd6f053d002600483c706a2062c05b836d047e00241e383cd0cda3b4420e427584ea11c220ec3f7269a191c008418b80120f1c0c583518d4a498a0c5c8f3016d055e11f886280d74d94035415188c61232096ccfd1a0e32bc5ef8c69198631f401e8844817f199c6aa8b01053d02de00483c707ee02dc94f80bf079a0f1c2228a43088102fe0048647001202fc1e6812d06ea04543e68e4722522eb469d8fa8816f00241e383f7253e00241e683c70c8e02dc98d80250cd904b61e683c70dda0d4c957809b26f24c7c47f82a0816f0fdc9a680119a0a118c686400980120f341e783c7002208ac0c58ba7025a02dc2148441168e16dc5ae40b7878e0f3c1e68009002208ac0c5812d016e016a096cba7085e24e453c40b7802202fc0c58ba7078e00241e6822b269a0fdc1e7847507fa04b405b8ea3051a2e846c386410cde336205bc011047e) (q (ReplayFast.packedGroup 6 0x1c8c05690d881873f8c07b848f0ba624dc06180b0927318448294921813e0744a758147276d243e51d8d889207043c0138e15206d23fe80e88f59efe4b5c78d48f3869e0e447b783c71c9e2112478cbd70bea050ca6a48ed84b2469c984937d1c9e00ac11448e987e238fa2acc55917ad235e12e9379234d232e11f8b35255a37da44fcb3904b2491411448979cd6170c5eb48959726329c8694863851a0a3c84b485d97da1e5437880251b0121161ca87cf92460a7a3cacbed004e41d4332866b0d3e0b023bac6f10a8a106c308477395e2342415347618c66184401386f10a7a4f7239bd2bb08cd1b4e7b7811505f21b4a00bd0e1002e1cdc378473d8a463dd439d91d7293d1cee80e8f751ef61cde6d68e328e5f3dbc08a83cf069e18cc369cf1b04b21aae3238e468c6710ec83a805a8c47148c24494a08c43350400b8e33026a1826743839307e6066a2f3cbed0de2529c12c8d40828b40740a245df9da6199a26ac34f0f0a12241ba823f1b3a1bac7b68f631e4e13549db45dd8b724e44793904a8b9f09242dbc5ff0c4516ce30394da89431284295456d89d2316a295c5b51cd616f45a483f11e6e343a28fc489047e36741a78b37166a04d49db8f6309ab519c60244a1869e39ac2de8b4917f22fcc6878b3921fe08fc9da448d87ca0454030806329ea1502239cb93001111b634b86070e3a1c7c2328e050b92190c1fa8d87061e30aa232cd5529610bbe6ed82ef1a79118e2448f7f08b3148c08b949e8823148c987901d0c0e3dd41a98f5487fb2fcc291901487f31a1c5c78eb2876b1a1c75943518b7a2fcc5fb872085e7104428f42f187422372177c2a902fa1ba214cd10d294509d60f681f312ad097e55a8a6115662aec3e78a9a84234ca44a7420b92ca1b7c55641c38e0a1c24553415b8a42226c78d8f7082a31594623414597da3dd2096cb41191211bc10541259c3a14fa06cc7092649032e54b89190ada2a1a05cc60b215101fe4888a7b0ada2a3a037ca83136e28cc8618a0e807701a416b403588e611ac6988d691a5900be08284c10972032c5294011876a31d2004c3c7001201fc06c83cf079a049401d8e31009602d401a8445269a0fdc096802f00de004205ac501017212f201ac03b053a0a5414d83cd079e38c401783c70012049406c934d0d620fdc1398445085e05145ef8caf1986338460c821105e60b4c01a87951c3500ee00480d9025a00bc1e383cf079a04949a683f70076097c037cfbd28fa1b1201dc00901b204b41e383cf079a04949a683f70076140405a815b00de1b2c99480b992961302037c125001201fc06c812d078e0fdc1e783cd269a00ec0ad806f0a020a64198833906ea13041aa8251026217ca05ac3cd078e158c232806f04b60db4768406f86de3b4201dc12d078e0f3c1e6807f024a4d345d3814f07ee0d8c13984450102250c01d842f14f22f7c5b588df0e6e1d043ba80b519c2188450887ef00dd02d614c829326fa32bc66193651f9500ee1e383f7079a0024092934d025a11142b18274805f0f1c1e783cd001201fc09280d9269a0fdca6682f1088a11641e783c707ee0f34004807f01b253341788125269a053c09680b51c62250c2228ba704e60a6c14a829d005e426c2178bdf195e338416989a9139226bc4938343137500be7188445029e0fdc1b1856308da1af401d83750dde3c8c2af8ee502a22f7c6578ce118d23064169802e807711141fb846d1c621524084816b1b2e3e3c64f8565038601846da82ef02a22f7c6618ce119fa341c05c803a82a30fdc0a840b5888a02d487a8b79213a0fe42838331010d0bc65a790230a0217ec494813b84061704099c215227902d63588273088a020413a856307f244842178025003e2f7c5b582c7126e237c05a8cd319c21cf417882cf0e5d04b61e383cf079a002403f812501b24d345d383f70c8a4c545278133027638c409683fd26d635cc88986c7085e19bc6698b31266504b61e383cf07ee002403f812501b20f349a68133027638c40a2864506ea04b46b886b31b0e44120a2cd971ed617d4217844521ce2f7c7e881298252254209dc3c707ee002403f812501b20f3c1e6934d026619140a2836d027505161e383f7001201fc09280d9079e0f349a6813306a219141ba950b05460d54096850112761acc12881fb028904b61fb812c86a319141e683cf06de04ee09d825f87fa43d209dcf13214d04ce1e683c7262a19141e78b4f025b10bc2228d0481b304941e683c7174e4d340998a4f1902209c3fe80d911ae40cc21990b081b30f1c1e68133149e04941e78009025a2e9c4178e2706a21fdc42587b707ee4d345df80d900fe191409d822b047e2b6495c922d0b9e123436386cd0d223f3209dc645079e2efc5d383cd078e0dd437783470dda0d4c1aa885d0ad631ac9e084631c6237fc95c923d08a6074c82c825f0cde3f3438c813b24b1118e153831b126e04ec490817082670f1c1e783cd00120494096934d01b201fc1fb93150ac6096c11f836d1da24f7457280470a0a12ec243802704ea0a6c6b986c7042a04cc0ba8ee519e1096e1ba81e98dda0d4c1aa82f929d6009a096c4a1078e0f3409286d3174e13540928ba7078e128403f825b0096365c0b583cd079e38c400483730da604241b780d9093a0fdc2b18ed108da4f7425d904517da) (ReplayFast.packedGroup 6 0x51244558149099a03f453985c91b6a246a0a4c0fb10aa338ca2488ab099a14fc75c912904e20a7c361833908cd003e07c800f069e3dbc11f8b86801f216407c836d079a151c0a492db28ae003a0a4c29b029126d63798ba486db0f3407c836d01f60dbc20289b50842096448149b581f64b6c6718a3b19b10db607c89b5069e3dbc735823f26d6005c031836c936b03e451d8cd912b523fe1ba83530eaa1aaa1b6c095040a2f0207ccc4701f20d4c47f836c8cb7026404e865a86db03e41b7836c870b302c417436d81f20d4c37686ef079a1c941b680a589c6199c052869d210903e607c8b930ae503e607c92d1174e01fc41387fd28fe335c85840f981f203ec08783850bce10164368865113a22e445881ed24e10e1607c837301f2043c07d8c8117da0f341c28687282a26d4332438581f203ec64083cd18fe02040878bed0c8e0e148948e47052234ec0054385804a0e1469d8e46870b327c82f866a81f30dd411580f901ff4b445d388270ffa01fc7cb947e81f303e463483cd076a23a41ba8081047e191c07f8207070a0254436888111860d047394385879a0dd411f848b28ae1e5207fce6b01fe0254436888111860d041028e7281ff39e43ca40f9879a0dd464380ff1886020411f8c690eaa46cc07c8095013e0284a79886d11220d041028385080903fe040822b25a22e9c41387fd18a24b9c07f928a990f0f3464340f986ea08fc1e690e101f21e52643c3b50c8d15de2bb891098a34a5c4894ba398a224da570cae117452f0604a80a10682321a5d1d4f310da22745d1889080032f04a3c800099fb27fc50e89a9142a406c5124c2da5a2283c5388a6d150229ec519806f256219f61a687af0cf92e966c489b0962335f407e4953a8fa425a3aac2710eaa4532178c2f1135122ae37992d10862056449e896512c625444a089530e0218041a6851b29a105660f68069174a05645884531915616f42ea8531068a1654855942081ff03fc0008c7f00d230b2676c92712ca258c4eb895e81e3237447b88d101e22432674d1bb151d338e4af8a1d15361d4c5224ae9958629a45138a95138e259c5518db314a1233610386f3119a2ba2569c0a129e62b4a2bbca7b0aee2aa20dcc1b923b217ea670c5c907e93366379870d105a1ebc3ff8fdb2092172c3008abc99ab1c2c3838a4c99a72b0c8ff8ab8998f27148ff89be9987355c6ef871e995f07643904c8985560c02643c0a1014621b44328881117e230c3548088990b3d3c77e85c3015a3a9a641d01124be054a392c2c11b5202ac057869f164e1c92640c86d10ca22744488753116131fe4d788dd1352249c3a989ba98fb1bc483394e298eb199c334860d092531a60cd81df18a707843904c3f9dc61c7261ed1a3008e386425a809d23092c5e2cf8a6e8f831f0495d8b1708cd30766b780db27ee48da60cce1521911f063e080ad17ad2eb60138df704b22eb47774b91869e009c12c839117220e520e7c3cf069e40e4a658137194e3eec8b889371f9a12e425a8e310876009c6fb81ce97ff0d3c81c94cb026e329c8b88f4917763f325fbc33909812fce084840a97c7408c1f283cf069e39ac8af8421126e09646b88bc7051e3dba5efcee11e352f1e0878760977f04547b7823f176e0f3c1a78d411bee04d47438bbf0a0a449c0b8828d052e0a6c4858396977f2f8499484c1224e13840b8829b14052eb6361829e974339ac71040b5974202d4108c33904212e8670c80cd04212e460a1877e970f005c00f90e295ff09741458dd315fd2dc61a783911e0207447c448f1a46e170c4784b6d82e23f5c36644218f0e36b4545440b869e3de409e81d12752154420580270842159a1c1d37b23ae0e0a5b5c1d1166a27ea5b1c5c326212d76308915a968b0e3c0bc4b43967e0a3c145825d069e08fc95386eb0d9a158c2af8bbb1f9a07948594b4192422862414d10301f220a41cb4b3f847e0d3c9538395072218340a081d11bed2cc65dd8f0114312c5610a8666961f1b345dd8fcd027205da506c43f28ae385c83b452d869e3de40e2813d141a0974084852d01f20f1c8c94b01879e08fc5d78b3513f64c644654aff85160a3c363465d869e0f3c1e38f6f09a623cc3e78aff000e134c7a480630cba154257fc25d0cce19a414985051c1e158c0a190b295cf0a7c71884b8800f35940034a238efe4ea4511922095cb19a4226829291e70d3c1e783951cc223ca56cce170a7d2b467b7810f17da0d3c1e783c70a464c3c78d825904520aec4fd8390954f552c2cb42938d960a4c3624a3197762fb450c82f904b208a45188a798a0248b2518ca3122f2293e22084b494631b2c90c8ed1097928665f682f9004d28361a78f79038a074412c8bed0aa1001e35e8007054d1f3e6aa8da926ee1f3c1cb489f975e2fb444f49fba3264ea42cb49f9804e124434049f7993e01845f68edf004d030e7b782831fc61a1c81c83c7069e04540848c9f0f2a3554a33941f004a37340618532936b355434389ab06624ddc012894293571b2c6b2829e92c30024343871f18a20fd418794150dd6532c5c7871d18a6435c7f18937283a4484267829f1d12096a4a5c0090d0e2f844a583b512bb1a1c28084fd050652bc38e49598bb639124a5c23f1aee252c2489076929734a43438be11fc637dc08480f70ba24cc24a1d43d0926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c3ff88f314ae21040d34863801e00241e68f6f0456097c48d8445147e1f6c47b8b3f0ac6218a4dac009172235945d64017869e3dbc11f80169237003c004825f069e3ce2019c4d300650a76337900084bf0a7400789b51236097a39bc7370be526d612f8a3f0de6252c3fb81dd100e10c45328a67156e296a4a9ceb9069e240a4a5ca6b0fde2b02496cac507ba293248dca3f007f1bcc01f490f8d062a4a47bc22b085e1f02466c28f15fd1f0651f89b504bf0bfc12f46898c8e2c2c83c4493974e1fdc416884b0ffe295c4a98f9728690a7624983730539118697793a91cda0fea14ec00f00120f342308493069e2e9c34487c10ac6311c0848bed053a009c83a9312853b00245d38689188e04245f6834f04b208a415d829d1dde248c1cb88f71eb50a760048259069e2e9c3448c4702122fb411482bb119a248c14e804b072e453c6f488f7a752239491648cd801200945d38689188e04242228bad123522665b093128f83003c0048493079a118432387c1021210740d388d705460a8402583408f831f0491b4493801e00241a78461174e1a2462384930dd62fb409a8f0127923a1a344c8c7113a22b47e088b08927226400780091ede08fc1a783cd262641d4249844d0d122f8244cc461001e00247b7822b147e1f6e5d387f7105a41e442587ff286a3e5c52b47758de639ba230c00f00120d3c0ac810f022a24842f343f98b5e29ba17fd1451575069e12c825d255d056600483cd1ede08fc2308a0d1b45003e1e6800f194e056400783f901fa069c1a7889905fe03ec3ed8b1119aa48dc6e682590aa217f43ba4899801e05641fc82ff162233540d38f6f045628423edc159001e0fe407e8f1c85ff069c1a7800f20a617f481682ff02b20fe407d8b1119aa1dd6379883b105a1db43ff904914be251451694fb14b90bfe007852102b20fe40d3834f1ede08fc3ba41a7801e05641fc82fe82b322640ac800f194e33540d387db069e414c2fe8b110de6243c3fb9049103e29a452f8a65225e299a3edc00f194e056417fccd519b22c420acc1a7001e056446a87da82b30bfc0d3800f069e35fc3ed9053194e183c0ac80fb080a3c6a17fc2ff1133069c3edc4450a12191c217921b1a3d0bfe0d3800f11aa329c32388cd12b64b444178e2717821fbc52f857b11ed069e00785c3034e32147a78c0f1712415c80141a7801e069c8168e6b25223bf470283170b861114323842f160a2264138d0690161069e17f800f879a003c0d38115245a252c0d3808104e2003c08a87db069e23a48ca80fd16b91f6e07d87d70b7a17cc27f8e8106891f5e2178497185a24b429d87db0fae1ffc7138fdb0b962f024a5c94b001e307c0d3494b834e0204138800f12964654074834f022a3c3c0d2494b84e2003c0d381151726252a61fc92d1ecd09c61e6827098771a1c61f8282983f04549164c15946e29042b48a3294f72a3c53d8569155109c6138800f034e0454605cb932459069621781a4978329244b18a9d0b4628825dacaa312ce29a44e38a5100d2060c5da4953907620b43ee87ff0c321b8c2ff853b15011fc69688a4512be287454d81a90fe109c600781a7022a03a40408445085e0ed40d241a9948a0f5c50e41a58c8e2f9c0948c6d034a32340b7895316f1069e0d48271034e28bc8ca922c970f2ad455c8ab30f4a48a2588ca61156a29144af8a9b0f4a060c23b911a834f003c0d48271069e3dbc11f8b1118d20f3404088e901fa069c9168b5d9cd6457c49b80b10a0e278a588c3cd01fa005a56ccab5148a2874a7c89be8f4b1e9455a48ab80de15ac5498b11142511ce4558a1c84e306a41388a2f08e648b2517c523084f00447bd427184e248b41e681a915b209c424b8c2d01fa1114213822b145e1fe4713880d1fb633f42b58a93162326e48618a36892f298455a8a4512be287454d89bf1b662a3a213c3750dde1bb41a9835522be125c22e8427004d2b660d483cd04e2252e51d8ba715d230b4676882f1c4e20347ed8cfd115610dc8b48a490b462a72455cab5148a430c4df427183520f3400780fd07c906a60d488ab129609c4916494b9a521282455c3cd03520ed463482710102069a44cc8a91176228460a88b8834f1114323842f0252307c63681a717cd09c61a7827102b23dd2138c34f04e110867e48b10835306a4210922c90ab320c92b870b135d14c65488a810ad22aaa0d4c473001e108425283cd035112961e68c9112960dd20d4c42f088a191c0408c1f17ce04a40d481a7191a31b40fd819a88431234007436d94c229144af8a1d15522a6c4df8069259509c61e68375047e1c9461d81598dd6183481340f99f5641d47d1400f82b2434c138800f01f2148c7d5810f1f46009456c40f1840e03c2138c00f02b23dfc8694159801e03e4298400f801e15ca0a4c3932a961c8207ec8bf10da227444088a1113222c2019cc4d16b9003e62380f906da0f3496d800f01fa0d3c21088e91cd6457c195888500660a3c146881b0a0e08142a7403384b20d3c42980331bfa0a54a854033892e020401980b1040a21b44408159114100ce04a83390a0e3c6c70a8033094a26ca07ec00f01f603e41e692db18fe338c42a843101fa08ac4d888010eda4b9c0f68d5a81fb003c1b7800f01f603e41b683cd25b631fc040832b0f9a03ec42a8ce31902) (q (ReplayFast.packedGroup 6 0x2e9c094822b25a220b4398870d0f5e1d3c76880bf265505460a580a711aa2e9c0a8822b194e04a6968882d0e1a1ffc3d7873c82230f94735834f11d2001c6a486471da20592053c14b014e04442508c1f0296029c08884a1000e2d1c09492b31ede08fc1a78007167237dc28f8dac82533dbc11f834f000e118c39d4111814e0d3c0a592d1022203a408a8ba7105a1ffc0b1822b0251058e968814b022204540538109174e20ec3f480fb069e4bd43e6848d0f821ec4397879500724acc26889bd10ba058a3e6c115069e23a47358ed1000e4f7468486471a9247dc1534111a5a2029c1a78f6f045631a40888ba7105a1ffc094c1290fb51f064b18a91153a5044555448d92be2a6c5479411155104a60948f97152215ac540412992be2acc54d8a8f0306191c19584cc82233dbc11f814b069e001c0ae848d0c4210a445f88811176227445c88c30ce20442053c0a706e6029c115800702521f343e787c105df2e9c41687ff0fb61c343d782ef10823e5c55f48419f2e258c51089c315560f5c192909085df28741778ad88fb729247cb8a448f9f3dfc09447cd814e08ac094814b000e3b5c1a88ba719aa20b438687ff10261ebc5c3806f086626c2053c14b000e1a540948b93014e1f063858c14814f2e9c416870d0e621ee43d787b1182a1f040538a950ad22aba053c0a703e215a44dc8a1307ae4faa053caab137a285c05382ef15591f0650782ef00dd1ec64a689510ad2255a3caca890ad22a62397ca6d14e2504453b467da5a22afc54a8a51150a2ae4513874f0a2e19f2094c72f174e4b4438687af17824b44094816110f210cc5198a0f0b4629c23a7c96714a22cac513874f15451cf65e0873d1f2e257a0d4c1a923111dce0948ba725a220b438687ff0f5e1cf65e08f9702c3291450e85a315350546323837506a61d540b082a100960542397c14b07ca12345694695822a2162249cd0f1e8e1662202c9b70ad626e20a5c4050926052c1a788f08bab146445244058926052c1a7902d194e101482992d1045617f499289110af62aa2249c14b069e001c249822b047e175407f84d5168e14ac30894f716711756249823f02960d3c00385d508c61cf22eac4930456052c1a7800718d2191c19585630baa10a41b9815c8bab4b446c54563948a257c5598a9b151e060c266c44b18dd124e0a5834f11d2001c7b78405112a31346c086f10bfa434c03f8ba725a2362430a842927ba39ac6a4807f25a22e9c6c48615085212f47018a2a880b052c7b780fb000e1cbc80e8404891f352423f415b974e4b442bb928f2512209a0a5c15b0296048491b415b8296001c290864708d208fc249815a88d3391c1fecdcf0ea9058e4eb8aac8297052c2b940bfa5a2001c92f8d3f0cde13a425a84bd1c6248640b18e19053e0094111809d017e126a0a5c14b188d058e7189219053e058c70c415186163c6438f414b800e11a411f86470296124c5a383fd0b7a148c78d8f5729be1514257815127c9052e234823f000e191c247849306e64384863814a892702540508dfd2175123e04c8dfd10bd052e5db814b033639f2234c8ff01f611a480e8c8088d323fc3558647000e11a496787cd17be217c153881b04ae36545eb446995e21dcc12b9128884f330c6ae8c3a83b3381477e85c30d2a0fd40ec89d0870717540a8425f9fc6183c3ca4151899a1aa458d4007879e001a035c7a515b22bd4564846915e5001e1e38006801f0024291901d261e043c6fb8ad0800f001c0078009069e01ac12f8427091e3eec1c181511b990e0e1a784d30705123e0078009079a001c035842701f6097c294861f0a5a124c91b856327224b947c7442780120d3c9bd85291ede08fc0ac8fbb23ae538a0acc0091fea3dbc11f834f167e2cdc12e814116d60e4a035c00f000e00241e687c101020564222842f174e123c08487db00d608ac11f936b0f9e538c2978b351082363405088bf051e1abc3d8406b8fb61f0424780fb02b2003c0048007085e11141e68081029e0d3c139886304b209746d38b6b06560e4c2138f2720e6248c212806b16721bc449688a90a2a45ea431c00f00121f040ac88f28fb71f042478109001e0f3400381590c3e218c115823f0fb627dc337868b1f6e27e445688bb117243dc30bc44b0c2d218e3e0848f0212003c0048007069e227a247c00f00120f3400387c102b22e9c21780810c3e3dbc115823f0fb6123c9b588cd0f9e2dc2420cb3503a24c1a3e7c61f28a22e94213448f80123dbc11f834f175e232c59a8e87026a123c9db93c71e01123e0048baf1ede232c1a7823f166a3a1c0c88135079a4c4c24789370f9e0974146828f01621b342838b6c8f9f002458083970d1643343334159800e003c08a8159145d1f06623825f800e310412f442794c2257c4df8a8f15661e94034844b17a5102e55a8ab30f4a459212fc0070a46003c0ac8426842300241b988f2800f003c004886304be0d3c0038dcd0212054612c825d0815001e007891b088a10bc0038c1b00120f3407e825f10c631343e0822b11e6097491b82110f9e3c3427f80b10b8a050c0a847cf8422119a003c86306e6003c00483cd147e097c48d886301f6124c2968c4d09a60d3c47987cf15ca001c2698c4d0f9e2264375825d14460e4c073811a892700241e68ba7085e124c3fb882d0456) (ReplayFast.packedGroup 6 0xaac05f83b283b3001c72190dd0de208fc84941cf8f4a24446748adf15b1069e34b94b3115e1c7c1598ce082e30f340b8419ba3fe04fa0b8c007001211b407f83cf02e103fe31a80fe82e3001c004846d19aa03f40b883e5174e1c343d788aa82e3001c004846d25b6029c1d0801725ce26a45028a1d144a1f9c50941638e3e133c31e41598de640448ff84f114cd055e2918f7f203a481478d413fa6c22452096c465161903fe2de8c770689030e37f8616816b04b42038b6518222d7a003c3c7000d01ae6a484b8800f0f3c003403987ba3b6a00bca1507422412007c473201e2e1a003c007002e00241e6834f001e01ac01c80b5047e3eec5dd8162816b00247b788f304b209740618fc48073005c004806b001e00e41e680070a5a2d0c32e406b80d6003c01c8017245a0f3405a800680d701ac1b9806b001e001c01c801700120f341a780ff0212227c51840ff801e00e403583cd000e48b40ed914880d7003c0038039002e00241e68f6f047e311c598825d05160a3c1468b0e801f00e400b806b01fe003c087800711aa00241e6834f178e18cc00e89b4801f03fc087800700d6235400b800900720d3c2f3800f2046231c45d889d117222c445a86f907ba1bcc76c40ff9ee201ae07f837300d600e4003815d085204fc238801700120f3400380390c3e2efc01f88b8827f005c00480ff00d600e44668007047e2edc308834f151503fe035801700120f340b88f6e80d7005c00483cd0072001c1a7806b021e0454007892116822fb411f82590452391c07f89ab0d861cdc2b940ff8d7a198435f8ae681872fcc004403981860dcc07f8017001200e41e6834f11da0b1c30f8ba7105e351c52b86b50d4a191c01f931d19bd03fe06183730186005c0048007021e045401c834f079a1aac12c8760818700e400b80091ede08ac0618ba70c3e209c41787fd1a8e4b8452b40c38072005c0048f6f04561ad4352800702ba10a43444039802e00241e680c3007214b407f8211034e1bac12e834f09a6046c073839307f6079c336922081ff0d3c829810f083900e6004834f1ede056411f92a70dd62b1c71280390335030e003801700120f341a780c301fe04fc084841d29d6069c17c8df711ae191c7688d09054104fe5d3861f0f0a3cc441780cb1a8e51fc8b1867524be38d207fc00700120f3408a810f124210745a0823f0da5030e00b8009079a001c7b7823f00d6030c26a84891b3a1bac9ed851e818701ac00b80091ede08fc115834f01fe030c3758ac700722cf2061c0091ede001c1a783cd29d6069c17c8df7026a20a2035c0170012055c7b74039827e327200bc3cd000e00e4035834f11d2005c09b94cb00662ffc003834f11d204dca65803320a618cc308801d039d00ce3438fe31f9a44f200bc01700d60d3c0038039018605c40198b4710ee0dcc7e2810920c62eec49b802704b22112019c03900d6005c00380c302e20d3c429803302120dcc1a78bbb1da20764013907500923d220ecc02504b230f41144171869e001c08a810f26b609645e340c3869e23a43438fe305060fcc0b88fcd01860a4c0b0c8850729005e035834f11d2001c01c8f6f047e058400b813702e23eec0b1801f12722eea0b8c6871fc63f345f041619aee2d1c39d861117762ce200bc06b1ede00e41a7800718d205c400b8ed10656346c02391a320ea12ea00bc34f0656058400b805d115a21b445d8bd5056d05867b780070a022f8c3438be080d700e40358ca703b209440b0825a84a31a1c1418c3b0e3a133c198837312c226aa0ecc03902c201ac63481d904a2096e5d38ad9012e10cc2314251884e001c12d8fe3192235fca0a8df70dd64e9211dcf25014d0766003803900d607640b0857725a208ec04b8433007d08ee01c8427192250541ba81658bfa08ac9924161807201aca65800711aa14840b0810f06e60dbc234863322424b7a0b0cf7100d5037e1a98165218d025e5d38cd51466283c8ce838480d701ac0b0922c80d7037c08a8f7f01be04540b0806b008e08ec02f94f3112221b444e8bd5012d01ae01c80df022a0944003806b00ba028c82c406b81be001c01c811504a24b440ae8429176e116c863837526d62f8434990591c6200fc0354251800e096c0b8c68712ba2f820b0c0df000e00e428081610b7a17ca0b0d02307ca14040b085f306de17242e389370d961a1c9398f4882c314042528161290e444c71881710046282c12841719b0a126c4e880af0d262c6a0b0d02307ca14042208023082e12e47188e7504a1037e0b090d30072256c00380df1aee3e2c66a8429007d037e0b8944902c2001c4ad86f3040e4b44053870d08c61ebc2148af101be234447585a31209118e96886f3105a1c343ff87af21622f020b8c161040e21642a0823f21c205963aa8ae082c300e45c980070a02323c23386870672253a0a8cce3122100e61e6803882974b4452489ff146628f42ff87011c6d0446522895f15362aa40b08f4329f502fe96892ff070a060c49e40a793fe0e844774039800e052c05388d5017e0d3c3a581c504b2044407d8109174e05440b1886d1152227445880391169058e2a880271432475c20d805a82a32eec78e41119ef20fcc09e81c5069e001c46a8f6f051a0a3c76893dd02e2132c0888dc4817f029c653815106de052c05388d50242))) (q (ReplayFast.packedGroup 6 0x3c00392a3002616f469482b30925004e0048375001e001c128819f042208fa007c0072546441c115833d0c92003c0ac8f7f06a2004c7d98e310882014428184bc82b308ac0038c8b0ee5003e5c9822b02b2003c180c6f30251056611581590ee50846645821085f308fc4b6401380262662178c99723fe2642164c98b130a15a44bf42b7884e3bca159d38f09290a4e1cf8a1682e325dc0b8896c824326f450b8aab0242297a147d3a113150a2e325825b8d0e5074362936d1cae036c9b7895884a3001c3258c42849726244c589850b4200a20e7c31f039e08ec9c982ab0f161f847138fdb1a7a4bfc50b9029142508fe4c48997123e26144b989791b6625f211dc39f144900a64c4897f123e25cc0148978842304441cf81d98ad6284a0e7ca4913fe28f45168a4d049611dc0348cbf173e2f3a0cfcca112d905c64cb897f12e625e40b2c2ab0dea0e120acc5410dd630bc2a3866b1d721c920a8c5091a6a0542009c997132a25b44bc8b23002505461938cf6827f073c5264121849601a45e64111941e0e7c4bf40cb85624802053d2a51ef501fe4c48a15153a28f44dd8aa104960aac65e406fa5a22a3454c851b142e2aac5208aa90e020d3481740178d963ee464f4009a5fa001e1e38007002e00241a78261072201bc053807f1ffe074203fc3cf00fd029e1e78009069e001c1308395033e01bc00b8143072207141e6807f00c2018c04a81d110da220444e8865116230ac10281ed0306401c45f407f800e0d3c1308395028207141e690d11d3e23cc1308845072a050c47485eb098a3074058406f800e005c004834f04c20e540a181c5079a0f3c7b7823f21a2499c04a886d1102227445f8205181100261e78009002e329c1e783cd00fe029c03780cb022a03ec9688111174e025c9278826819704240048017000e181c34b8465211a190c86d8e410aae1c7203fc0090242005a037d2d10012005c00383cd00de01fc0658ba7104e1ff409f802f173a025a09fc3cd0012005c00386070d2e1194846864308a6436c1ba91571bed032e7b88016814f002400b80a7079e329a053c3cd027e48dc065836f014d04fe06580fb0012005c0038e05205a11b433783cf18fe05445d3823b0335032e065923700df0f340048017000e4b247028efd1bca53cc0f1930903be01bc1aa8e4908a618b431c8df7054101be0038375047e01ba065c3cd0012005c003902d00fe032c1e7802f027e47fc2148f76822f0dd40b286f08197005c1e68009000e1a5c2328d79211a436a05fcefd2722077c6f240a781f6005c0038521021e045c9028c8121b901fe32290551ba2175c12983f480df1b3c6754017802e01fa017c95f157226fc3d28aa9148a28740f883250601005e1e783cd002e3dfc00b8523005e3b3480e810f08b207646ff8b47221900be00b8411000d005e0038017005e00241a78261072a0e4409c81d107f63c0c05783170b0d00be03f801700de0f3c1a783cd005e001c08a8f6f1e6a08fc3108edd1ff203f2037c06f00ff00bc916406f879e005c08a83cd000e00bc3d5806f00be017404a80a129e621b45ea817080df005c017811500de0f3400387ab25a201fc1a390c715d2125c69a86f31f0210041928c6b0ade26f203fc017022a438401783cd000e1bc4721865b18d2122c852945708fa176c26c8fce802f00bc003801700120d3c130839507224d6c0e880e71d0a434a00bc02f246e001c00b834f04c21e1c00d810f1d09005e1e7802f00de0f34968813f12b61bcc41787e10e1a1ebc17880a70556005c86180bf142e3944509406f800e0f34758402f800e01bc1a78261072200bc03f80cb079e3c0408288f303a208fc59a9180820b2fe45a48b850d2e4652065c07f005e001c037834f04c20e441ca81e307aa0f34545935b26e6221437585fd0c0e109400d83cf2896166c2cb93391c9e11d42cf8e19040a032c322890a8197032c0828dbf0ce63cc203fc02f000e01bc1a7826107220e540f1807f1e02056447981d107f637dc72183171e26190a0acc06f000e3cd403783cd000e0d3c1308395072200bc03f8f0102ba214c31a88e9079e067c0ac8211012a21b4440889d117e22c44618f1903060aac1928c608423078c77f8d49297905669688ba704c203f404091811c8614cc20c841f0c8610bc3378bb524be05644df415d8c0e1a5c7648643083e14ca03fc02f000e01bc1a7826107220e540f18a8b110a3dbc115807f0bfa4b445d391b0805f01bc1a7800704c20e541c881e3079e3c9c0178ed721d22214a344105938a2b0c48a8965064a2ef2017c06f25a200bc1f281151d3a22e2044c4290f4100be968806f079e001c1a7826107220e540f183cd15164d6c44286eb0c16181c164801b1ede151473c822b085204140ae93391c9e0fec0178205062e1404044415d84c20e441ca81e311d218d42628eff00d603345058e311bea189c96880899b16331c669895f156a0224488406f879e001c00483cd02ba2e4c5d38eb119aa1c343d788270ffa2b6403792f320a2073e51289650b462a820aec00700120f3475888fb02ba0f9434a8881113a22e446188bf045649ea0cdca4d144a24544b28753154105c61a088d282bb001c00491b302e20f3475890c51986073c379819b0852057407d810f190231fc0ec834719aa1c343d7813f014e) (q (ReplayFast.packedGroup 6 0x2882004c3cf001e00242e6872108fa077c7c84009801200a400788e700ae01fc82a8dd10b3e0f5446a80a7079a15d404b40a792ae29dc50b8e0d148101fe02b8007001e002446a802911ce0f34088807f147605c411d8ca101c6029c0b2923e814f1bd452489ff147a07c418f86050a320de202bc02918760a0c02b830f2711015e014800718760a0c184802f8c965072014c029000e2c92014c0bf093a001c00780a7024233540a5814d02a22e9c01787f70e1a1edc40f876f0f5e00a419380e3073e01fc4458a1d141e07c4094840923fe49b47c086b707b20f6c21c842d045a13b427c90e500ae3cea014c973005234746ed40bf800e003c053812119aa053405f8ba7104e00bc3fe813f073e281450e94d9141d04fe38687af194e00a205fc007001e029c05f8121000e04fc3798b2c827f3354003814d027e0c9c3fb881f1a6a1aea09fc00713221bcc4178e2725fa3b5c01441218c0e1a5c09094b8817f381481680bf0cde1a5c5d38a3b0fe21fdc386882f103e1ebc406813f259a4a048d7414b801e001c2e1847d299a4bf2090c69728aa52ca053c3cd001e001c0908c85014e271c5138a5113322f0c561831f1911029e003800f024232140a58ca104760e7c0538a208243001c0908b2482a3001c46a92fc8243001c090814b001e054439f8ca106424b4403f92fd01c60e7c46a811103e227fc50a86f50a3220d4470925f0b3e233a0a8c0070242052c19e864902a1052e19e898b12e625e448f8b2307ae07c44708ae3081e2bda090c007164a001c007902d017e044437a92d11dfa170c75381e318d23814a23866f0242497c6504121867a25cc4bc891f164626240c18c290702317a007c3cd001d03fe5448a990ad229c2014c9730052247a017c23b132d00a62d18988801f00bc007800701fe48b46e89055084e4e241ea859f0b7a06a40148121080a08cc18f885125e904866498a2481ff00bc9168007067a00bc00786350242330c0a583c10b7a26b407f872108fa077c2a9944b0b3212c40b8864f1a86002c650414b8242330c19e8c6902b2058c0718ca106420e7c51289ff029628520b1c9c714a2259c5618aa30556060c18f8c60805f003c01790551ba2079c1fa80af099e1a3400481150b0e1502094c60101bf08cc992402f800e00bc97e87c30d2900be06f812919aa058c01786f3105e389c3a78cd519421bcc41687ff064208cc7c090212691058e003828e81bf003c0948cc30c6a001c8628c6902b24bf408a82ad107e150423e86eb02e6080c06f866f0d4602c446188bf110243bc45c4159867a25b44cb8979123e2c8c4c4814b8556060c630412d85562552094c00f0252109c9c44129801e04b4093c0070c9d048645786970c0e037e3278162801f0f3400740a5886e45a203fc293131501be0378a130dfe2882037c7010e062a42007c00f0dde029403f800f000e1bbc13680a50242049c037821108420dbc06f406f86a60b1c377800700de01fe5a393db1bfd01be01786f30c92335403f819f025201bc41d82330fd225e44c29411123d049e09080a5001e0f04647800f06aa0f040ce812106a60b1c00386ef04da0cf4324807f033e049c616867d19da0c94979818318cd049e003800f07820484324833d06a60b1c377826d106203ec1b8811528f65124093819a824302940f4800e814b003c00380a50242052c43b815902e22e9c12d415986aa1bbc00394e3223e045497e414b814a3354003849705f2038c379819f063e0e7c1198797140904860a580a519aa336401740a58296001c00786ef04da0d54648833d0c920294a71806302b204840d2d47b059105661a988f4814b052c0078c91000e192419e83530dda1bbc392836d033e1bcc0d28129045608cc052824a8297003c00383c10296125c17c819f04760c7c1198851047d052e0078355078206741a986ed068e1bbc0038c910e4a0cf4324819f034a05645d3867d0fe20c94094814b18ce08cc0718183131106961b88081001505660038545254a0292074c9b900d2296a023ca93155a15a4541400f801e011c0038b9905920e7c0ac8a0e801f003c08a8008808f2e4c023800f0012045407d80070c9603a449d86b30d0e49ca074cc430fad011e0078009022a001c0238c2d0ad62e62023c007001e002408a80e90c923b440d28e2b008e132a0d2c00f0012045400380e91486116c7688649097a140c028909681d303a40408445034908461458210847f29244a085a71459073e11981cf1361049e093896d12f20aac61c41cfa21250d2053c3210ce21adc40f8821101e2024206927713fd003e003800906ea003c0538ba7039e08fc0b8825b95b20e7c4d48a2113fe315c5124211842205c211fc0070d0e032a0e7cba70456001c090812905de1c2c0a6c979073e27fa090cba7220e08ac0408c150e1620b43ff82c902422a145318ab8814f001c158822b029a029c32581cf0a463deca7184af0d9a286c72b8d731b6234520e7c64b04b62cb4147926d0475029e00391070456029c1da934b01c6067c0e7823e829b001c7bf8649067a0ac4883822b05663ecc0288099029a3f52053c007014d0ace180899084a338ac73a817a84232e64088839f02b315a450b4121864e038c19e812117320e7c009c569141d003e1ba8009001e004c28089ad04a2323a009c00906ea) (ReplayFast.packedGroup 6 0x30642a980f994fa2522053c009069e011401f8f6f022a04241e68007067a0e441ca816b02d2057405381270349029e1f882c5067a17d438d864f0292420a01fc009008a001c01f88d5038a24249cb8fe1003a3dbc1e6833d0c923c740538e311c06510a053c00b265500fe003803f02ae001c01f8009069e01147b78115079a03c45c980f9168e029c76881711c624e1a07cc009008a00fc0788b93000e0f3419e8f6f022a2e9c3248fe10102002c07c893f105a1cc40ed40f9808a00247b7834f022a3c3c01f80f11726042400386491fc2327c99093ff18fa088c84b866b009a2f6467840f19ede045400380f108f61c7c9908c331b9d03c61a7800716761d5c6199354814f02841318120807f011401f8373000e1924004834f072a05ac08a82fb079a0cf405382c902d600343a8819a814f01840a4403f807e302c003804500120f347b792a3007e3c0404bc53305dd00fe00483cd1ede001c3e18007001201141a78f6f079a0e441f88fb720c6090c177821d012e28ec07680a70e3a445404c85db09b200fa053c009008a001c1a7906307220fc47b783cd012e03b451d92730d52027426d803f8982151c214803f014d03b6121801d0a8e4a940068251091d025e02280091ede001c1e68649069e4a8c1c883f11f6e08ac8318f01032e025c2a3842925a2362c2b14045878e0024076804501e20514964834f000e0f3407c862b20a648da0a2c3cd001203b402280f1028a0584075811b0c6e4f5a0b0c00700120cf40788d55028a011413280ed069e4a64829902d1e36077c315820700be0174005886f10d221f41938bb0828b0514078804501da48dc7028efd0b8618e423d856481e30f34076816101e2077e29082ee82c303c41e6800901da40b4022834f20a6182c2908d792532001c76681df021e3c6c6c6805d00c602549bf8df9029240643148161097610a445f8b4d05e1058604a82070a1610fc05a414980ba09e2022c007008a05240abc2171bb24c8438f41498292011400381df09a608420a4c007008a03b4004834f20a61484111809103d1011602280f182ae48da022c3cd0012058402280ed0a42329ca65834f20a646148169039029203ec003820506763964917853f085203c41d382f0840b002481c80ed026e0d3c0038205178e192c00e8fd2840b00241a780ed0a42414c29f89531c2a00743084161801203b402294cb207204dc0038fe30d0e02c401780db2a1101161e6814906e6001c02280ed02c2192419e947b2475076e4e389c5138619c442a41618b86303c1364045801203b40a4834f1afe011444b80070c920cf40b04045800e192419e810f05c6018402e8095001637e40224161a8f649320adc893251d055e004889701d902fe15580be829300240a280ed03be08ac653889702b505161e680ed00120d3c829800703be087412040ed878e03b462340f98d1a325c4a340ed801203b481c821b069e001c08780f9079a18cc3c381491aaa0fcc23d814502c241540ab823e82c30f34004834f0c6640e4003875704d6092c291853d003a08fc8d18fcd1e0e38c45b44145879a00241a786332046009c1118f75282a323a07cc21b001203b41a7814501f2076c552816104ca3c6c1e680fc83b7086c004834f01da051407c810f2072001c0b0826b003a00946e7853d079a02040ed8207040a0fcc11f871d00a6059406ec6bf01b908161a7814883b740e40038e6b22be014c5eb8db516d10586004834f0436043c9ad4159851e1bc20a2c10f028a0f341da40ed879a08148698b93043600240ac834f040a03b40b08c4d1b021bc40ed8c3c82c33134303878522b505661e6820521a6002407681611aaa52c410d80071cd646547c78159074e4b6a0b0c009043608141a790d31cd60582076c00904360814269834f000e03b41359355015622141c940ed8436001c004834f060203b40738756860300241a7935a840b0f3410242f99aae0b146ef8e5d01562d5a102c573000e002419e821b021e0d3c5c98e6b17ae051c2e3805305f208148ac85530c9e35d484b881b198629cc6f785f105de0c02102c009069e086c17c8aa5000e014c0878e6b028e2e4c19e8081223a1bac0938c3119860dcc4218f1b012a0814180c00b0a9e215a17cc0070436014c0048e6b021e051c5c9864905f229cc2928164808b011443742f980120d3c003875684f3002c13c886e85df001c75b42b380ba2fd2149c01b003e14ca10dc3cd0012086c3758f6f069e001c73b8a8a851f08a46a0426d870617e212dc9b314ca299c4be8c571459092e17a828a847f02642ed833b014638ba11dc64b0d8d02460038090813302642f6422d8c1a1a1c4a18ef28437002410d8f6e81230244990421b800e086c84c4211a64207a69aa871e83bf3dbc00440a7814e2ad20dec8af0b1a1e220d4d467118a51ba0cfd1691579066e768909682e319340b2d0971e1a2de20b1c4db09b21c8a0a8c8d9130a15c44c54009878e0022022c33d0089011e936804681bb1af406e8e20829b1a1c2d9414b94c22a6c23b8ab4827f36c40de4129890602c2090c109004d04460148668812f514404b40a7951e2a6c55485a1014d02fe7569020814f29845478ab915362ddc5544097aae619a203fc97f12da247c4be8b5b132201a421b8be480af086c5f840298d3e1a74058400f873e)))) (q (q (ReplayFast.packedGroup 6 0x6345f684e2894b19cc7c691c50ada212a251c52309451286057848309423e9a251c5d127d1128624184db096912666a08bee892f435c3338493857e009a213c4272829123e01494d6891b0f54a14436586ca40ba09dc5011ed624a458f813a8917060c7fb427b84f63e52232c489290a119223ec6f30472354a23dc501235624ea239c5010d0a452c9c44191a046140424484b900ea0ba417286cb0dd21a040c8821487873f8c34382f5215a1bac1e1828288e314542a040938a46024c6d244698cde316a233c66f1e591196244864b0d65118e75c8244867f0d7419f4459a6fe2f4221cc34f26f6181c1e385dc885b09646e6407983561bbc376810100f2523a212c01507a510863438e0486cb0d9499244119ea2191431f82550249103e3719008881b39ac014871d0e3e171c7ae41d59ef2075418981c4881749e4a48440587d6374484f8fbb03310fd634b82610b650ece73586871fc60eca1f8c66f29650f963038e2887b70f7476a43b3a072315438e41a796fe069a1d0d38928aa05321ccc2a9246908b61169414870b1a5c5a443838e0a209a1c0c5ff0ffa20248be8f9686f702ac1878b1486f317fc11c870b26490dc611c84a886df17f40ef436d8cde16ca1b0c51b20110d562ff849886a71a5c70243458e0a40fa1a1c0d50a19075600481d4817308f405c433f8c1e1d6a19dc523261d096e305825a8047008c823432b800e2422193c007272d06163058184860315245bd42f18c1a4a72177c52511350b1e26f8360858b1bbc1bd42b38e0e2672149c70b06850a3e38492be85171bcc52342798df620f2136c2ef1d55097e3798d1684b70d7485442518472128a0cdc70b10f1055e6068bfc8023148c0ab80110335092e19f807b1596294a10dd2bb2169084680e85231c51081604e93e10b0d07d670b902483d340742918b490b6a16f40f4859507e213846e341e9969216d49f283f11e5507965fc85bd1c0d077e81892690cde504a0edcca70b9a1f8a0e7c2590eb506f65d08e04816f2c7405b41a98dd6416a0d2d4a31efe3e2c20b8faa8293148c0a48f748337055c7bd418586b2210a0b9cceb004e1bbc229856682e3377c6d382c7058a355c7668225015e1d141cc855b0b0d0596290813d24d505867b88521030a4f4c08c415d92f6523a0abc1851f55052651a9230828b122485680bd0ef6139c0568d0e824f07ec101821481ff1224856877b2676136c260406b826201aa07ecf271c963e3a07cc26510860e5498380f182723d6a076ced5075903961cf8a28812f361c5b7407f87c6060c70540799ad607d2023c1fb11ca07940b940458296102a01fcba9164500261e783c70012011401f804700fe0f340e28265069e4a6496494cb11aa001c73b868d000e3dbc03c812080ff01140048047007e532c09e81c511aa40e41a79063000e24247f088db0eae088c294941522e201fc048c5051e9101fe0038009008a00fc02388d5038a532c484834f027a1d5c1e68fe104465054294917114760204787807f1622096c5d3882d0ffe073c4e180a5136d011e1e6803f008e1a34004800701224a8c04b887708ae1d141204097800e00fc022804720aa002481c834f20c608fc01f8047000e011404892a3001240e47db93890562025c81c834f20c6001c0764079812a4dfc5dd9366808f0f34078800701ca01e45c987c30456011a072c009007e01e400380f105620d3c07240f180120d3c01f807910ee49bc81c804520c6001c07888db01fa192c07c40f1801201141a7803f00f23dbc43b926f000e0e540b580fe81cb1a1c12f80f70cca16343784079807e0024022834f000e039415892a301e201e4299828b00ad01e6022803f01ca03c4004834f000e40e47db9063022a15043759415047e1c7478392730482007405880791ace554475f40798a8e10a451d822b02f601e49178d8b162103c600392a30562002481c834f20c6465c1da80570a6603b608a80ec81cb002401f9039069e011483180071ede03c41ca816b01ca08fc783926f01ff03f4325909681fb00241a780451ede045476840e5822a002481c834f20c6001c072864b1da2007c0b240a780a205ea048c009008a3dbc08a922d001201141a79063007e40e40728b93232e3f8c07e403f879a011401f8091001207141328007048200241a7803f008a02440e28007027a029c13292991ede048404a8bd523f1029e70285c31e8902461e68091000e39dc0038091254600240228f01007e049c05380ff067a041495982c91f66276454f4047808e29ea07fc0070f85029e1e68091014e001ca9f40a7814e0dcc04840a7801201147808091000e029c9518096814f024400380a7000e0024022834f01224a8c01f81271e0245bc375860b1c661512053c01d0485024601f8009008a001c7b78109079a0cf404880a704ca355409382b31ded029e0048045020a0f347b78109022a0d3c1c880a725660d3c721838704522cd2053cddf037a06a2048c009069e011401f8f6f022a042483180a704ca099c0a280ff0122390c0908c191e264d1c35080f90161024605182930bb6024438e40ff808a00247b78115028a029c1a7803f174e18ac31786f10e3a14542cf8c150f62402407f4145879a029c6aa8007067a049c1598045007e00247b78115069e042405381270c6a099c8318e430162) (q (ReplayFast.packedGroup 6 0x184c32e46718216001c130830d0c8a390c12a8935277618fc92980252396361c1228fa302b1139604280070ce21394355815d885a14847bb802302b91aae0e180890c271bcc41687ff0d8a3e5c3098431136502260448aaa89cb3dec214846301021b141b8c70512d627d44e4837114d5056617e85d9000e1bcc4178d4704c23c040a7827306ee0a8c150804b06361b047219083277618fc27291cb01620674351867d027208e423e8c37193639a462e412f810a001c35580fb02b2191c36981c30d8a3f7437981c310761fd441687310ffe14242ec82fd025e34bc3098d350c5a27ca369c0070da6118c7c546d38c8e001c36987238d8a1a762148f8a82b3042c07d80070de60c34721872303860bf40ac822b048a0d643da83d5264a18b436b884913e9056600382611c861c8c34e835723da0edc0ac47238a4608448e583d28d57001c35584630a8d1c0e29286a08d57001c37986ab0c8e1b4c416883b0d8a1cc43fa84291eee3dec17e8695025d1b4e3828aef0d9f27d411c89c88d8b1bcc330916913851aae04286708c2708e4309904913a91aa600091ff12c91a7637981c3105e1f846a382fd0bb21424351867d047232dc69a8967155e2a545289411154519f64fa89e513be1a0c4e646719ee2001c1e991ed049e0ee417c82fd038615c62a386f3105a1ffc1ea84290c2a1b5c42489f50c5e272217cc523246102161e88084831b09842b88642811315bc54840858d3a0f2c04281130ce206342a380071e5e4b44044418d8796044c2a3818d25a2044c5db8dfb20c636ec2148db90dd6350412c9095260e0be430b80070cc106360898bb71bf623a48318f7b0a46128c0c68f750cfa37bc05886110096096414f82a30672191a042c0850d391a8e4dc89c913763f044d7469d9b7617be4de856f137102161e586710bde0214089869d0a8d1a8637786eb04c2353c3da851f275d1a7651f80888c17149c37786eb048a000c2548219260e440c241866726722eca042c3cb010a3504078c259212a4c1c0789102810b36ec042860b0386001c0898545085219820a9c1530de102166dd8007010a1a562ec82fd0c8e32e411c89f513e627944f684f50a2517be08986711b76001c7bd83cb0852187c2f7860b0cc11a26562890f149919f609a88368bdf044c33883cb0c3e3dec21487a10a4636ec042864702262edc6fd8dbb000e1bc40a98ecd0d4a1ad466f8cbb279a30920a9c60f02bd04be4de89b302a6271c09785ee8ce3044c336c5410a4a438a330c6f3242a45a44f6463799aa18da32ec43114c9196e7888f6e8c9b1c1431946399d7a18b231bd21513dd18ce11c862c8c5f08e46c592270c5b1bcc8e7462987d6312a313c50727e90f06a6f8e6b078246341a88b492896375c793868d10720e52310c39501ce4d6a2efc7fb0e4e43e410645c58cde497a0b9ce4304ca05ca09dc13b169d13e6216813d020229d40ff91471e3a0ffc32393110b8a0914058825d26164e8c72782a0885b0d642164017878e14040038e7f1dae0ac47b58c8f024e005a07cd1811c8603e226fc66f0ce616cc4f74131a0f614047a98f6b12522c7c10184c109be04c42f18f7f07a605a490341719ea609641ac8e6b11d20e546a4817085370a8415182290096150478c930684530a841518b2f00963c641cb404f9ea609641ac802105de179c27c8f5109a20e5428f81391a92013c10c829b02e205ec1018a0b0bbe11fc2f9417182d217ea027c92b04b20d641ca82290c2e05c4a5282051e320a7c02785fa89a3148c26883572301025e04b94848c17044c5db82610c8a4eec780860b1e6502160898bb704c23c040428e431bf606143da83950272185c1e581708c2f061418781cf07ea0fea304c6451269181695285468be317ec96c85f4897b37ec1c8839304ca3bd2227ce2b00a2035425e4087827a3734881943b291e4d4422780868bdb0984a1f8e471bf64f4462445eb84b208f4150455d9c7609942ae45e785de3d448b782651ea5137626e8d748bbb097419682a48a07140c03a833313c5175e29f90050a8d17461778e6b001a171c2a98dfb11d1168e12e90ec89b7009c6a085a282bf057c26d825d1e01169e251918311d2418c05845a386b604d408586088b0f2ca4a4245779bb20e522b0c3950722190c09c8acc8203098409e930b2746353c2b081010b8623e41864179827a05e45ea855c8ae3133c77c456d9fda17ea2b3c50706f63fb22b2cfe724ca38ba0e4d039099e1a1c7808e2f03921c744fb80988ac73b7476985b28ab716cc34d86990aa5155e13084cf0c6a39942a9cd49016239c403a89e28a9f3f7c09c839725de05e22a4c1391fe514b6177825b84c23c047a88c4909f2147c296835704b63e82296c3fb0272142a28fc0af062e450a285c2611bf60e5227cc2610f6a4c1c1ac8f4c89a3148c5a3917485d70cd481c84d5099e13447808e2f1f9a08f41758027013a538482c44ed8876435c2438c9882bf350426d835b026a042c9ea815e89b735040138bef0876435c2438fbd237d13563438fe705061c740f38fcc89a340e414f84cf009638ba267c3f31ec1132e1fd93c2884f0fac885420180c22c820fcc02106b209649ad41bb8dd6109a099c1f9040206ec25c8063090604ca258cfe70d0e532c7f18ba28953091410c8eae831b148c73384891eda) (ReplayFast.packedGroup 6 0x1bcc929882d0ffe06940ac92dd05c102de360810b1c8609842d983f50cde1a6405b82fd017a0f2436083f50e0614fa05ec6f3038620bc713882d0ffe09840038429087a42141e483470cd60b7c15489fd053e185459786d7072e29bc1ea83ad14a902660458085017a032481c833502a60f2404c8bb709aa0bac6fd82590c223dd426d4099811603240a9815d010a02f41e48335000e1bcc04c80f11ef60b1e1708431058d0b8652d8a5f128a28b452e85a106c103c6214945701e20b1e66a84a881e3148c43b8e7a813340e414186870aca0fcc86c80991ef60cec21f40c9810a001c05e808b01922edc7b88dfb01e2052432383c919aa057c25484db085209642f5854523461bac170415f9bf6148c2d3805720e105266fd80070de60984a5287b51e0233541ea8c49004e390c0c282a9105e389c0a4860123fe25547b984290cde11d43218d61096905264f78ec3149903c61fa86470792001c6fd8617004e136c6a081351ec6169c1c98c0513fa41c2064c0f1019205740ac91ff086205ea064c0f1017a02143798261294a133c7808cd5032e20b43ff8731082a3ddc0bd84310c3608ac17c804b0192082435440f1817a022c078815d079205247bd808925a21fbc0bd4149885202f40788085000e3dfc96884a881e3001c13083f50d2e3cb49858f7f058e523205ec08b02922edc05e85450a4e312401383c901e102f621480bd02be022c0a9815d23fe05620afc149176e022c05e815302ba37ec1e4861702bd12a6379883b0eda45a4254896315562924a7d8a9c854315bc54b4149811602f40a9815d010a05247bd83c901bb02240e186f3105e1f843f780dc829310a40a44153866a09843228f01054237d4624804b176e4c9a05ec08b000e02f45db8f7104b6054c32e42b5847a096415a80f08cbb1a9432386b524a6309425484291ef6150e2ec8b7482a7022c05e81530a85185e11e85e88a872edc2a286ef0a4e31242f48fa482a7022c05e83c90c3e2edc7b8825b0c8e001c2148dfb02a6176417e8c2309531bcc6c5916906d227b20a9c52302a502f605e815d000e1424323814908523dec2ec81c305fa02246978c230bfe34d4992836913e505263798f7f038645a404440bd81161bcc130830d1e023dfc0e1882d0ffe1cc405e8149082b02141308f01011610a475c861b04560be4064843f1c8635048e584151f3e190c882884705d90be614f831b23fe299c55686e7158502f61308f01061a022c05e81498a8614943508c49056902f6130830d011616cc34c866f0c0e021400386f31efe070c4178d47105a1ffc17e85d91e0214242149085017a067433e861b0c2a0da436b8c21180629bc69a87bc816f148c30385b30792052434d89fb1ec1022e04280b70116001c1e983eb2216081612c8f52839f08ac936862d13dd04be21d853d1bf604ba0accaad0ade2a4a097cb511a99022e05b8085000e05647ee8205011617640e184a901f604bc0e780190cba016a0e7c1c30de620bc6a388270f3a0bf417c867d06d61d6436d8a551f2629ba097c4a901f602dc04281591fba022c0e183bf025e073c5b98d4109d9073e1ab800709ca073a254c0b7010a05647ee808b05fa070c00386f3095220bc6a38d910c2e19c42a386f3105a1ffc21489b11a8208ac12c9095076e4c1a338c1c30a8a197621486c48c2f1bcc0e1882f1a8e20b43ff868905f24a847d744a9816e02140ac8fdd01160bf40e180070de604bc1ab86170a2a1bac6a081cf045612a423a88a5264a17fc54e4617816e02140ac808b0a8a10a40e18215800e1b12094cb15042a0af40948664825f021409742f983861bcc41786a31a8e08e433e408b816e081404281591fba001c7bf91830116185c3f182f91f3a10ec2428e190975185e0858fdd0ae34ae407ec25901f91396115837081fb0e4407e8dc321d1022e29183bf01150be6003919f0fc6009c7ce82591fbe0be49c089250981022e7b190ad01163db47ce81e10fc9081605b808502b23f74003820509ca03ec37981c306e220bc1158d470d2a26f44e489c71372496c4e144e5810a02dc1028159000e070c95086c4840b05641028255000e494c3914255877e03fa102c5231fba001c5db854508b610a432386c50e0a2c1c9c58ac082b3001c130830d1e0213440e182050c8a09543388159176e2b3c9dd420584c23c04268830d05fa070c00384e501f615c41ab91ed049e4604292853d1a82185c1028e192345185e1ea83571c861bcc4178d47000e185c24b822b0cde18b438c89f48ae31bcc0e1882f1a8e1a8c319867c89cb098478084d1061a0bf40e18007025e15c48f6412f800e0f4a05bc085016e04ba06eca5b14be28b44a2941114b902de003865d09ca02dc35592230c2502de003865d09ca02dc0408f2f07a621dc1ab83eb125e1c7c1c9893702d205ac06e82a68cbb02dc36094a50cb91b06216949108a62dca32ec00702f610c41fa8637a3fe18dc66340b7800e02dc32e46ab81a60ed232ec4e50c263dfc96880d32445139628486470c26495458440b7898a02dc2a3417b94b615bc52f40b7800e52941308f7f25a21bcc41687ff0852118c30a85fd016e012c21f8415031902de05b817a86e31bcc41687ff1f2e18b44f6412f810a001c09784e5010219c4309870506e225ac55889c914d608ac43a46138d8a))) (q (ReplayFast.packedGroup 6 0x545418e5b136d073e3228df4839300d40978a7702ba2a1c00a81dd000e276c09e89b7039208e454081cf1f2e1be439941dd87aa1d3499f41cf8b3e16948268a7083930984322818d13e23534a03863d150628cc99f919d068e19bc86541a58e0a27d20c6c2610c1105e611c932482d31bfc2ff870b222205e4992880b0e62147411786250cf21ca43bc90fc81930d544058809109e2084064415fa08a12842888da4825f057c097803502d105e62ff836482d3001c0ac922d002a05a20b8c6f90cea20b4411900082df1c1433a901082d310cc4ed8a77136e2a0427a82390ed234fa0afc261025e00d40ae93a3002a056421986f314ee26dc8b98a3282bb00d4916415988662a12064c6750191054e71190b0829318343d6412f806a001c097814902a615d4555922d10f2066c3828a4116322ac20a9c9db14ee2a0427a8931136e0f240cd8a32829304bc01a800704c205242ba89e5245a4e8c520870b242a00549954149800e276c53b84f5126226dc00a922b14ed04be55780350aea2a12064d1612271022e16a919d086e299c9c98a2c8113279486089da810b2c146c54035810a001c01a807d20f602247a98f6b04b210b40988335047a0ad414f816f0a810226042803500fa41ec205808b07920cd414c80b901120974130814911ca054c2cf82950d8e19bc30f86f3129607745374089866a02242f582a5016e3a0a05cc4ff1ff61b2a044c089016e19b2044c645079241ec30f8335053e08f474180fb0111022e04280350116098412c800700fa41ec0978b731a8202e4064415382723cf20a4c5e304e104be7bf80c88117102c83d866d0116148c881813902d217c2045c66d016e104483d808b0a7d02de205907b00fa001c025816f165e17d42fd839703ce13fc05b85e28117001c231829f24220ce42a780b12352032201ac085006a022c2e882ef1ea610b411e83d10a5a191c04cc2b5025e1502045c08b010a00342e38e6b0cda026412c825d16e63504058853f14ea106c1c6843c81330214045800d0b8e00d433680fd1cd639c404c8647054903f60b783430bf50266042803501162e4c735800d0b8e39c473294a501624b44025829f045608f46a08e8b0a7d022e042803501161bcc1e886470cda02645b98d410a7e10a420d80b9038620ec3fb916923fe1f4c40f8a65157e077c55e40b98a7e0a641ab8e14816f0a6473185bb1eb10266012823d025d022e003810104c23d441e8808b0cda02e405b861f0e0614fc09284290496190c6c5822b053e0bb4597831108c20e5a045cf5104c20404379831b065a0ccc05c861f0e0620b429f81250ffe1cc4214863f0c863c24337904f0a9e1adc2b18ac2806b021404c808b02e201f407e8f5304b2026407d80070c8e0a6c1158035054a012c59785d7072e440c214814903860dc20a4d4df04aa3d6431b40359ea6001c03e825901fa191c14d821d045610b404c831b26120a5c01a821b1e320d041859307015e4de429f85e30d6a10a469990f123e100d6323852329be09547c58d6d0d6a00d45c140fd9ea610b4027408b810a026403e8007011639ac816800d0b8e02f43238f9901fa052412c825d048a41bc0584149800e08a415284630686346a07ec0070c8e3e6407e8229111a0a4440d40fd800e118c14b9096817b001ca5283d281170214045807d000e02f4064c1c30c2502f614c8f8b06ae385421f408b8132042c7218261020203ec03e8007016e070c05e80c901162cbc6a789f10a7e037621486368193040413080990216390c03e80b7017a070c07d800701920f5406e8b2f1a9e27c4285853f082e138a06ec0070de620bc6a38261053e08ac1228219264a18b438889f4819309841cb930702d609b414f40bd84363c641859307024a190a05bc5230422472c14c40998a821bbc04c8e6b001a23a42e380b104064cba04cc5471ee2150403e80070cda3d4c027864704b20a6c983822b04320f543ae8099054a38c405b86a50d6a2fac66f82cf19f502de375860b07ce47d204ccf7f1ee23c6495d90688117098400381cf053d022600384e5053d021604580c901ba021410282ea810b022c04c80b7019202f47ee810b010a03f417e92530de60564044882f1a8e36448f982a081fb460c1e4857081bb022c04c80b7019202f407d8085000e037432380fd24460dc411582ef025f001c5b98dfb04b20a8c597839481fb169c0af807529c103760458099016e032405e8fdd0216021435286470d6a0f242a192b9230603f205ecfdd077e02f429284ec819302dc7ee808b010a037404c80b701920f2400386f3058e03241e481a481930cd408580bd004a149406482830d0e2fbc1c4879902f20722064cfdd019103760458015010a022c04c80b701ba1424379864724aa056458491ff105a10c43988a65018a29a206ec0bd1fba1bcc1e4833b01120b8496887ee81930f2419d80dc817b042c5b98c491bf617a205bc099016e022c36080bd01920bbc0a440f1a5a246b410540c9813202dc04586c10a5902f636083f5025e096c24382f105ca12ea05bc08b0132042c72180b90d82098405b8f350c8a1c0c9dd84d70c7d02de042808b0132042c72180b9000e1b0413086f3016e335441687ff0e6202f426781a505c210c430d822b05f2012c597818d0a160e5c2288f5c81730d5c05c8fa0817b) (q (ReplayFast.packedGroup 6 0x38b404f40b5800e000403289071182000405a857b09ea1bcc477870b20223e043378407249236f205ac6f30c3e1fdc40f800109ea15ec69f801511b9027e8c589ee810f23741d289a080cb00042b9405fa58623f201ac35b01ce3532000c001000e00d403288bb0bfe017c04381ab002a22c4a3a80d8810f408c45088bb0146007c379845f115a51cc2258431160645a202fc0350002019445d80071112028c050809f003e006c00e88c3010e22741a5805f027a423c5b184cb291d017e45d88ad0dfe007c051845f118617fc031805f0de6191c064844b118e31bc6928bf90b0622c2032c0652046063445088bf00e310c48ff4065820222b40038889118601c4032889c80e3001c1e494ed23da51d446383d51dba1beca5a88be80cb1bcc1a580650ad622a2032c70b203a01f4458886d0a3640248578183105e167c4638e27186a1c8201ac00100e2019445a801f003600748479491006901960328000810f018402f83c906ae53b41e29475091a231a038c2610142027c038864500ca37349d1930b0a961a341fd4071916a0984050809f00c6018400386f3118601949d1930b07f630ac45f865724da0c6c115820128e90196456856f116900d62ba88a8800304bc01a800700020d5c0328b1907d6529421388e9072604d40438e6b231a0d5c1f588b3239a171c058825905062d74161808f00e20662043c3eb0e3e19bc1e480870866081405a90b10ad61fec5fd89b8816b15ac54840879502276c4db80c314d9019600083c900c901ee62d880680cb01940008357025e00d4003807b010e04f47b48a751eb2170427f85f2810f021c5438a8113b626dc382817880f701940008357025e00d400386f300f604f40d58f6914ea070c1ea8f590e1a1b141ff87b902b210cc0f593eb136d01ee03d808788661b1404381a480f72a1c5408a85019229b2032c001079204bc0808035000e01940c6824b085e01ec9cc92530de620b441387ff0f3a1f6464a8faf06d2057203dd2530de6276c4db8a83105a08e48154065800247b41ea8261025e040401a800700ca02d403d415d8a76476c28b928c816b10cc043c2150e0a1d7a03dc00713e6268410589f480cb2a1c54289db136e29b437d8239039252d40ae4001825e00d4032800100f60cd40438e6b2072457c5ae8e2f0aa62d8c0678dd50096253c2228fbd0169021e01a812f00ca000403d8087000e10cc30f811e810f187c3798a87150228cc1ee86f90fde296414e847a80f70004032812f006a001c1bb807b1e3a021c2198035025e001c37989a702d2140c2068cd5033d05a63238445160a047a043ca81150a276c45188a7146629b4385844b10f210ac21a816880f70194000807b002a021a08fc6f322d208544f64087886615ac54a8a37152e2a440a992ea80f704bc3238035150e2a045428a3307ba1be433a80c925d650a43bb8a6d109a08ac27488090b4641c448e85cf010d0006032812f006a001c08082611e0206fc19a864504963cd436381cf088a10bc3478691009602c409c81fb072e464c1e8807b023e000401b41bf84c204bc0808065006a1bcc0df8e6b0aae18d4732842f1ce202c4025829f0456186c3fd87fd103e087437988270ad61c2c6bd421d950a2964021903114e219bc5a441bf806a04bc03281bf0202001c9cc8035025e01940df84330c3e08563798d8b104e0da43fe87d91a3106fe30f826102021bcc5438a85146629b499f86fb037e10bc252815d200106fe53686fb037e2a0c0efc4bf1f1906fe53686fb000e276c1a588a3059619442d9866f0eee1c5427884f709d6212c4278a590ff61e9c398855b0c2a48d435b81bf0c060c743b24065825e00d400381df042a39ac81c915f16ba24dc0588065019e37540258fe727ee073c116821d08663354362421d936e467416c8a82842b077c0978035000e187c1148215043a276a10ac035025e077c11482510c3e095409d842f042904ee00384f90275095630f8007086615ac33089b884a3187c54089b702f317fc0bc4229800e0404114822c84971914130893b1ae21a3c49b813903f60e5c0f389d084534c54322822908664c54003863684532a1c4db8a33233a2a0c1ee834b0c020e2c761866f04a224ec52c41df825e00d400381df04523c7412589db134209542198660849700d40978f1d000e092c10e82558e164bca125ca81136e0de45194229825e00d40038101045208b69cc89da845304bc08081df006a08a4979870b086615ac90a89b884532a144db8a33047249ec7588a8283bf04bc00381df13e626844fa89cd07ba082c4f686750df20722105c007020209844ef86fb09be07220efc61f006a001c0ef820b043b10cc362421b87ba19d40e4420b950e2a0454289b714660f743c941df825e00d4080826103be082c10d8a3713720c9411c927b258a0db4549421b806a04bc08082610ad6077a105c26103be08162b58a9483bf2a1c5428a6d136e28cc99f86fb047249ec541836d0393207492b415d86da2a0a061c239018504be097800702ba10b40e481df299604dc49b8015163240e41608205086618da102c4d5171e08b20efc15d002a04bc0ae81dd039210cc0038575137a2ac4382866083bb09843228e3a839305740978035000e276c0e490391632532c09b8a33126e02c4385804b039e2a043f78a590066) (ReplayFast.packedGroup 6 0x247a046c81f0f060c8492086bb05b63b042378743011a0a22096c33d007e048e3278cac823b18e46c5411993aa42b44f040f3800241b206ec34f0aee2cea06cc4370429031637c86750702208435b828104f5030e37c86fb1305027e1a783cf013e0dd4158935b1bb242041c980ab028d02d615485fd26b1027e269809f26aa188204fc393072203cc44240118022027613f887b169500461408277050a2d62000c00700024ef400840938306503a043c9bb0c3e249c4e489af215e26e203dd2530de61fdc4258fc7158a4ccc4aa40759b164c942ff90f280e726f446e81ef124d019604e848309f6130202fc67314dd008e38281708023001c000801100be019401180731b26368403d870b00e901ee02f835301b210cc0cd4073800e0004008805f0002001c039918e80eb001c00091ef013d01ce00380010e0a10cc10a857911c500d637d83f880470004623801180ca000400380111ee2008c04f81b31d1a01cc01a80751b42482c1e5867e80eb0004003902d231e036433d8f0b08520584627919b1f0a292c15584750a0241ac04340359ee2148413080350c8a50fc6e08e4680e7001c000801100ca008c04f902d231e3dc405a80070002241c33986010a4200d408c9439149624ac061402380223dc4000800700e6063400a816100460f2c171811d0a7101ce03280111e1610a40008007205a463c483807301b217fc37c867521621fe46a388052272458c74985b707aa167c45b4073800e0004483801100ca40b48c787050a421bcc13083e50c0e0bbc2298643149619bc0c4401180ca0004008835700e639ac1f583c90e3e0e4c9b9887f1b560f12039c011000e000409780650de6463c37d807301b201d403d809f0cf60374003918f0cf61bec00387e30b3e1c4c4268809156d01ee1e483cb00f61404049873680f7001c8c787050c2501d60088001000e463c039812f026a001c000890702aa0362039c007000204bc37d835704c247b44f881f9294e0f541f488850dd6181c2a2809f0852077c483864507920914723401180ca00040038da100f6004473580c52072457c49b80b10a0e3f9c0b4812320b201d403983d28247292c0bf80d8818b000403d8007025e03646d0870b0de6241c062809f284e21aa062c007000204bc032807b002203147468e6b01b23684385840d013604b41e881231a923724362412d813a001c6cd8c690306191c22e84cc82470f4430940c5800e000448380d90a4616f40ae879b1eae292c23a84f120850046003812f01b21bfc379918f018a027c33d801101bb0fe47464011800e027c091918f0cf61bfc6d0812d00210316003918f025e036437f8da1018a3a342d780dd02fe292c28087370a0204cc7b540dda31e1bcc483867514dd031600380d91b421c2c29180c50fde056452540c5a31e03643798907026e05bc2788a4a80f7001c0008da1025e019413080c507ea027c30080dd000e0004746851b013e019473286351cd602c46d0819f1a9201ec6cd81830e161bcc417900923fe1f842cf84290b1617dc23a84b680f739ac7328d490c6a01ec058419f800e3a3428d809f1b421bcc525819f1eca366a0cfce8d08ee36841e88d0b010d03762918b490b7a16d42cb866f1eae0f540be937308ea0e5432a83471ffa2052062c00103f20984003812f00ca1bcc8c780c5013e048c32280dd1d1a16bc28d8d5f149635c472383350489048e8c786fb0de6241c339906114de11d42cf85af1eae3a32062c007000204bc8c786fb04c2368438580650de6181c0628e8d104e16bc28d91a50fbe29bc1ea866f072e048c32141699cd6148c0f283c1232905760f4852a80f701cc82c4011810e0f440088ab70a0201ea09ac0070002027c06c918f025e241c3528135000e000448380d90cf604bc032852302ba292ca6f864708ba08820aec67b0bfe50e20acc501091206440db83d282ab0004003918f02aa04d674685af026905560008007231e19d42ff81372872292a09bc523231e3d8c2cf813588961e0206ec64504c2148c06e89fb0612421a06ec1fd072e4dcc55340c584c2181ca5386ef018a02ac2df89fb1f5a165a062c60704c221fc1cb933907f63d6c769872b0a3d02d606c890713ae0372032c001246e000400380c500ca0d5c05a83eb084e0f2c141808f0c52076c20240b5800e000405a918f0e0a04d406c40dd802a021a032c0c5000e000405a80d900ca055409b9039000e368438594cb01621fbc52580331f9a005421280dd1b9505560008007016a036430f81358de645a42148154825f277c1d28900818b02d4032812f0189036606c8912825f001c000890711821bcc32384f5025e463c1f58135120e230427a87090e0e2c24746809f0e7e142209ac7f720223e043f984070e9104be27a816f0af6244a062c007000202d448388c109ea1bcc6d0870b104e20bc3fb90111f0215ec3fe8e27103e0bdc1928329080e10044718861122636f4a078ec3018a19dc7cb81cd042503661d289ec81870bbc70440b5816a000491b40b580ca098429080b506ae27c40a09180816b019405a812f0002001c0c680c301b104be130864508aa04dc82a868d207224dc2d886c901aa073a06cc09f11821bcc8c7857b11de238c9a188dc818719142f640b580ca001c00088c10de6241c27a80b506ae52946bc918f24a6))))) (q (q (q (ReplayFast.packedGroup 6 0x31405681b51c3201ec08a810480f70cf401f8dc319f2219c324861f0de620bc60a8d4701e60f543248fe126aa0c4c005822323ea27244e289c100f504161038df918f22d9c14288c8815b0004324802d00120f1c30f8f6f067a00fc3798ce701a204544178d47182a02b46aa80f3a8f6262c4cd8683130902b66738cd10756319c7c78f27015602b49db91f50d5a036635a8cfa81a3081c2018c78819325343978a32818f4c942ff8530805b0004439802c818b1924656402d805a031407980c701923c744ef807d0ad6276a064c0c501e6031c0168f1d00024d0403e856b25f5031e01680c51cd603cc00080c7019203448af9039066e02c44a785070d1a3afa068c00101e600b406280c712660324379864f01a2276c21989a713de0f244e6870b023e04141a9814681a340b45c9800d13be27842cf851b20120572064c96f048e2684119831f20f60362063c001236a031c00080d125f6040c2198113046a085438580c881a3000401680c50de640b45c9800d268247ac2cf851b07464024064c3c912f1031e00080f3005a031483d812c818b03241e880c9018e27d438286f3018a03444ed843323fe27bc3868ec5023e1ebc372824d27120e644e640d18192031400080f3005a031c4fa86f30792273409483dd08160a644ef91a513c1031600080f3018e27d44b787050de6193c4f992e3018a27b497489d50232276c62c8433104e3b1440f856b0fb217f437186b713be14ec337813d01f618ec31e81d301a205da064c001018e25bc4fa8705005a03cc4d08233020e01f406441078002031c4b789a10466091c4fa8705005a03cc3798933063e1e5c4ea80d9020e032206cc33d024503267d889da818f000406380f3005a01f497d93170e0a032406c91d0819303cc01680c7228e0322063c001262e031c97d87050239031e06380c9005a00048da93170e0a03cc37983c90252102c14c934123d642bc5cd41298a023dac7a98929163e1d9c1ac877f20ba192a064c001262e1c148c8864f01924bec08ec433042903261d1870501e6000437980c923a213c4218883b105a1df476287d30e620dbc8a840c9800204647ee899501924d0208cc55d0bcd031e0008119236a4c5c38280c70002046498b87050c5d044e8ef861a820f14047b58f5312522c7c101876700420d643258e191c86134407c812908fd031e0ac92fa816710bc2228cb2805f0aac3858d5308023b3a016c02d07a202cc0008133005a031c1e489cd0e1625bc8e180f30de624cc01781f122a249b4413828111c20f546e8871f13da005433789df0dfe0e02063c02d0792031a02ac3dd0b4a122c0c18054818f00048e180b3262e031c00a802c818f27341ee86f31402277a059c02d07920f44212800101e604cc01680c7005e454438391c3236a4d0405991eb23fe1a7409a40b38de6168428d83a3201225e2017d03905060fcc01794cb171e0cdc26a8c44805f0a0c1f98687079202cc17a8877066e3f9c01787991be22d140a640b385060fcc343871d0166176c26c864b1d75031e01683d1005a0f2400091c3262e1c1437980c722a249b43fb8235109604fc08340c7800200b406393170e0a1bcc3fb870d025618b2063d1c3236a4c5c11a836912f22e541ee817d0306262406392fb0ad2041e2129340818f1bcc874859f002a46dc9a0402d8002470c09980f3005a25bc4d0831f0466031c08e83cb12de268418f8233023a40e437989cd10a227bc3438113020e1c747d389db171e167c23a85d513c10476499926d1fca07c44f787b719821022063c96f134208cc98b80c70796047205ac7050de64c946a980b514dd04763828233063e1bcc4e683dd10a227bc7f293251aa6212c76a402d805a0f2c099812f207203cc000802d02324b4c379815522a21a1c38e8fa70b3e11d40898107171e4b4490a883b264a1fa43718585086629c2083d0390d0e3e9c38e828307e6047411f8107092216346fd8bee822736ec089811c82ab000481087f91c4e0e8c4bc834b10a20aac20083ac823b40e408e412f805a0f2c0008119025e396c8a8413f8d0625e2097c001262e1c14000811925a61bcc7f2864d0e1a04ae992884b06ce1ebc1d18154823b1a1c63d871d1f4e00bc0958e59027d00b6000811925a604cc936915107a600b40699316805b470c7f2884b24da454437987050c9a485441d9325025e03ec21487e90bfa1b5c371811d1ef600b433786650cce11d41548de108fa0c7c4c44119874625b2063c70513422794379893324da20ec99289ef0fd217f437185ff13da52149c4868508ea0aa46f080c70231058630f86f3123e25e44cd8985215e26220acc1030c6504de04b8a4d12ca2a84379840f264904ce09b813302b205761e489cc82b304dc4f2800125c627cc379916a82ab25e41ed9234828f1374618413782660f440998137079200040a381358002470c0978235026904de00091c302660f2400091b5026e051e3858b9a826f03cc1d1800112f204dc4c4814701f60da47458f7a828f148c37986df02fa166c7c58f7f082e10a40858dfb033646044ca41378de620ec3f4870d0ede060ca7d8e5106d204749a041358aea25fa099c133000225bc4d0823313e60c8412386f324da3f944f7881f0d6e19bc19e8aeb18e220b2099c001025b091c969812c825f18b497d83a30206) (q (ReplayFast.packedGroup 6 0x31b45f38c8d0016071c3b84011805a0f3c01683cd00a60154016800100220d3ca9f826d013a0e52008c011005a0d3c0298057078e02344298f6f09a633ac08d80730282501a046c02d0022014c02b8f6f09a60d3c9334057869e437a029c02d079e00b41e6802d00a600441a7800100ae023415880c8811b00b41a783c710a63dbc3108073805a3dbc00083c700e6002432d80eb01ce18ac9db81b526e2386400540578002014c008802d069e00241e3885300ae08ac3e180b502c1015e1a78f6f030a2a9478d4053805a0f34000802d069e00443038a8b00121bcc1e380970c3e3554068803f0cce19bc8064011805a0f3c000802d00aa027c1a7808d00220f3402992a300ae02748818dd9072502760a1855880a700b47dd865a802300b41e68001005a027c0398f71011a0d3c00483c706e6014c829890310a6088c1c881b526e238640088b1302ce2362046c02d069e015404f80c3000200241e6808d078e02fc04e82b12a7e2fb41ca83910ace02a204ec001005a3dbc26980ad0139030e7b8810f0a422fba046c001005a002405f8073007e0cf4119808d018902fe000891f005a015404f8439078e26244bc8001005a00244cd870511b207b437980df045633141be409f805a0f3c04f802d079a0004016800900e60f1c01c8233016902b6990826b060e08ea01cc99b132a030c4cb89790cf600e2052c649007e0cf406c409f805a0f34000802d014a027a04ec00100e608cc01680090cb6039c1cb933926e237e404e40a58de60004016800900aa029407d8073078e0dcc05680bf00a603cc0788001005a00241e38373015a014c03986f301f602fc11982630c962d541438cad1b624dc46398403196103ce0878bed1fd203c632582fa817f187c46c899b123e26144bc81ed215e262423291e512f902b603980d1007e0cf4062823313362654061821b12f10296016834f001200041e38375079a08ac03980a5016a02b2054c391015202ac3bf40b5a4da0412056c99b132a265c4bc867b017d0296000802d069e0dd411583c70012029403d40a987224bbc9d485f6814b00b41a7837500020f341e38009011a029410b80530c963ecc9b88390814b0ac432580a926b50236324833d0482085c0658fb3267637e203dc61f01bd015601683cd00a901ce03d896c80ab00b40048001011a015495180731ef207141938217051a04841e3811280e70154115802d00e649b405283c7005a002430f93f91096025c07940a5805a00040398055015a08ac00483c724da187c06f80a527f24c9442586d70bfe03cc5608867063e02d2056c22b079e00241e3861f015a1f0c17e926d026d02b630f93f9264a212c2ff8aab15822a443418a4880ab00b404683cf001200041e38f6f1cfe0424056813d1ef2071418981b526e235549d48e1902e6413402a80c78c96002a02ac927137a27244db89af00aa26ea056c02d011a39fc7b7810900120f1c30f8073069e000416480a504664fe4063926d109603e48c080f30242107c5b740a5937a26e42b489b6811b00b41e7808d005a00241a780010de6029411580f1015a0f1c3df861f249a20bc99281171c4e1b9429483a712322344477910f120902b61158d7924da02b2082c3a7122903c6115802d001200041e3861f01be4c942ff83a71225037e4498994814b01cc046802d00120d3c00086f3078e3dbc30f80fb014a3a94269924d00f608cc992926d0bfa4dec0788ccb16de4e243188da9072102960168f6f00120f1c30f800101be029403d823302b5029630f86f31316266c48f897f132a25e40828055014a26243c2897c81bf00b400483c70c3e3dbc046834f00021bcc087852120a62fbc2fe810501be01ea082c99b132a25e499b8996811b00b4004800102a201ec04682331fca212c1d38919121a240434188ee811b0f1c016407b874e2372039c02d000201ec04683cf00e503464cc83a7122d02361e68f79038a0c4c09e834f001200fc19e83c72752355404682651e81023632481a923ea0362039c02d079a01ec016808d06e60004016800901a201ec046833d007e081c1a78ea5020e041463c80731959041e379802d00120f1c30f870d0f72000419e834f072a0e4449183d5002223244cc93eb12d9041631580ea81a30cf401f82070c92034463c8073919208cc039408d80020cf401f8207005a00241a786f306ee0f1c1ba861f04560ac4068861d022e362c7f2870d0a521e440ce864f18f2305c63388c9178601cc0d1808c81a30cf401f864901a101ee01683cf005a0f3403d40d98d4a0362068c20701a231e413a8b32815b24541d3899680f7000403d80ad005a00241a783c7020e0412089c267071e4e9a083c2b1254639dc721839503c6147c1fd4105805a0d3c000807b1cee0e42079c6891559032673b935a815b000403d822b067a00fc379864915fa20b499287310bfe2aac55f9225138501ee000833d007e00b4004834f0de60f1c7b7861f01f601ec07981b51b8638640568115021203e472183871dee20bc6d4802714e6108c17e87e10cd612ec67a80c90f2a03c423b82e0815b3dbc1a78621069e02b2079c02d1ede0f1c1a7800907220e4c6aa826501ce3c9c07981151dee30542ec82fd199e33941d58c6481e70d3c1c880ad84ca2a9478d90d280f700b47b783c700020cf401f80090c92) (ReplayFast.packedGroup 6 0x26444df833d00060d3c327804d002e0e52026c1091c860f3c1a7800704ca39dc09083c716a62ca46aa863b0cd6002c9f08e18808f0034004800d069e00e41e38003008a0e541c8813907f602bc18b80070c9e336c3204045801a0d3c003953f06e900e6000800d000e00b2001c00d079e000a00bc04d1f65000e000804f000600340048039000e0f1c73f8115079a011400b8604808b00044df899112be2aec54782ff15520c7c38b81f12145000e00683cd001a001c324803900020cf40018045008e264473b8fb302d60372023c007008a4a8c0008649007229ec220845b1faa425c0b6900a808b000400389bf067a19247b78005132251ec7f0800b22b20202002c00114f5000e006834f007204540038e7f25460ac41e3833d0c920024000845b008a3b5c2a085470dd638cc001804704320e4403d9339015e0c5c02885e30cce3ecc0024045801a00e408a8e7f000e181400681151cfe0f1c0038009069e3d4c10b839100f64ce458e80a68073001c000802d93220e9c488402392be291454d814b0f4a060c631400d800236640118015001a00b40008b8b20f600340008b8b004600b45478abb14120cd4000803904b208f415a829f0a8202dc6cb8f6a807301f41e48f5312be4514522829917722a6a006c0530002011401680231572466402a8039157639ac5c9866d001a0f4408585c7037203f4738805704c239947a894a5053e02c451c823d14ea27746a08ec909d2526c38f40579cd6171c73886471f320a942ee82a7212e02c4001838d14e900e602a800115722a3c8cc8a61007213c40b78ab280731bec000870f233200e48d28a9b2112212202ac05500022a3c5048045004600b402b85570a59015e0118045005a3d4c11e82ef0c8e174404c405587a2008a016c001005a2aa2022c0011715008e01180011b3100ae385925e804700ac0008045233227a400091a103562a6c216813d14ea04045598023027606f45308abb05662ad40a480790aa1008e00091a102022acc55c80231e3a2aea022c04500a700040274039800200e2022c02b008a00044f4807d234101160008045151e282400089e92342257c54789bf233200ac83d81311576298438286fb00d21c343b78053036203ec1b48f7f0f2e2a6c20091a480a707ac20192830be901160008045009f28245474045800200ac8cc89e9137e2ae419291a1008a013c05e8a61157613c48964045800227a48d08ab9137e0c941d2895f151e4664559864708960114530808100d22b74974404584e60ddc1778f5308b609646798cc905360a5c173821916fa2fa466e8ea911bd00e61ea91ed05fd00ae000802b155100c65cb882e805700ac01c939f04e641b4018923880730e8c015402d8ade2a3a015c02d005600042b7857b298e3dfc54789110d823f72015c00113d200044c8803900561bdc0008ab9234215bca638a8f085a2c645e581dd0d56011201cc00113221bdc01c800115362aec2b794c7151e0594186824f23720bfc76c403980024682015c02b04e6470c015800109ea09cc358864f048e46644df823106422bbc7c0403183ee3f72015c02b00022aa2015c02b005b00044c8402b89ea00ac0009199137e0c9401694a522ce2912016c6b10c8e3e045848afd01b60384729402b800213d48cc89bf15760c94896401185a23332002c993131e26344c08d2b130d0006000802d000a007484c83c7113a002446381d1079a0f7422c8880800b00b402a801103aa00b41e68005002201540168001005600e4018800924a608ac1b98053254a151c21787750c023252029c373078e005c28092a30882113c2a4877f097900e6018803f067a0024929822b078e0dcc01c80530de620b43c78d8b24da022c4e240538012494c748403980724dac951864f0882334498e8cee806300c41e3809680634a8c158834f0c0e1bc411583c70062014c5ec80570886193c217808480af3b5c22685f280a7122429980398c9e179a015c02d00220f3c0008055000a0d3c00486f3078e3dbc73f861f01f6042407c91811c86009c77b841f0832108c2b08d550cd605840159487085e00e46518c3f233900e61198cc6805700241e381610de600fc19e80870466048a002c02d079a00140168373000a00b41e78009000200ac052803904760b9c039403980020014016800900aa0f1c01580a500ae014c04d80391de2192c0288fb280e70004016800900aa001415883c70056029402b8053015e02ac30f83cf254608ac379823b1c9e4c1c2a0807329c612548898429174901ce052822b00ea140482c4057842e02b2015c02d078e001400880090002015c039808d01561a2c11d8e4f00564de2046c009078e015c03dc34f27620372039c001005a00241e78005078e015c32882b10456192401f833d00f6305c7d98e3117ba090c8758bed0196083c8fa8cd1062e02ac6738197030e319a02bc61f0456085c0c58fe8800b0154016800900020f1c1e68005014a014c04d80570072192c02882fa807300e44b6405784c602b2029c05304761abc2738f4a80a74db44e7864b14050016008802d00aa00047b78109079a39fc1e383cf069e00245f7800507220e540da9073027217ec7ad8ea1193d00165f6814f0bca3f847f48c9f0cd600946198263000a12242c685930886049c2fb8081085e192c05989cf1a42))) (q (ReplayFast.packedGroup 6 0x11e04883c700c6120424280190b3e1644062835d2406011c05983d503ce24dc36585010a0a12bc7e691991eb20fb49c0800f011a3c2c42489ea818b02441e380190b2212142408063018a031c0f38046818f19147df8937297d03168eb83c7003254e4242806306be1bc2048c0910912121406280c72a720eec06486450de23f6430840c9878e0142062c3c9012212240628227044a031ca9c86f0818f0f1c00c40c58586487c8954091877a3a5c2cd8523012229e425c409187920f2c70c83bd0b36148c1dd809081872f2c3f640578002287400089cb0062015c0008055001228a438288eb0186283c08a8e908187000402a800914521c147d84031829e00b2009c013142900b6018802c817f00043dd40bd87d60d5c45940b78de6229205ac025048902ce273871b26a502be2f085d8815b15f424d40ab8de620ba01cc3dd007102a66f487e5164d029e2258084814b15ac042400f8002508c00780071329027e0ca89f8813b1bf41f18ed8801f0004007409b80022cb204cc6f727d9025e35283151a7647d2046c7010df228a2018c0070061022e00091e0810f24f40818a0e810b00044ef839b1425016602c8eea80f751dc03d823125a6268203dc991046226fa03cc00107ed01de189851e80a300048de404786be0f1201bc001001246f2018c00125f900b60008d10802f0864122800721d5004e44884890026289ca428a21005a0f0c5148705002e26a40188a1d0bfe015401b8775141e10a42918268806300c45078a1d006f00b400b89a90026289c1e18a290e0a1224a428a210bfe01542198774806300b400b89a90026289c1e18a290e0a1224a428a210cc610a450e85ff00aa1dd200bc02d002e285c1e48015142615a43118a0e805b004c51383cb005a0f446bb402d8912004c5139485144228742ff8a290df20f2c4ff81a1079e272c1a58037135201540168a0f0a463d5c8e3859f06064b02016c3cb13fe0d2c2448013144e52145108a1d0bfe28a437c870b00aa40bc29a8774802f12240098a27290a28847be8191290e01e4509806f079e26a4214802d0796272c50789ff0a2e287402885ff22321fe2009c0170d62004c01840178d62004c49e83cb13fe1c2c00b8429143a1bcc244878922d2288200bc6b1002624f40238489002d011e3588013127a3df40168a130ad6283a018c93d079600c2009c047142e289c03b8a290e7e02145098523002501de50e8047142e12240d0870500ee216c7b68f6300f6167c214808721620aa45108607077a3db40be889113fe2d1c79f8e391395021e3358a1d0c0e28840a99162810b0684513807b08523db424488910f12288404280870cd6287443c870b13fe06545f640879eda3d8c0f0865f182628d437840858012272c2448f6d02fa19a41548f3f13fe055c38f407b9eda3d8c0f0859f02fa122444892331b4a411427480cf0162384c51085131452002434f89cb0cd20aa415e8f3f13fd01de2918529141e15a45094047808e1224a428077144d011e0d0835100f201ec3758f63008e287203dc14501fd011e0d08079144e1bcc1a88a29008e3df495e8b1680f3122428081910972282c7b5407780ee01e450e86f3034e28a41e483030e1a27fc3d7807b13962e34761817d03060aa43748a1480f70f3403cc9a9064a01dc3038a1d0de601546a982a90b8a199a03bc7050e1228a41c28a14809b1b9407640398dee1c2c33986d127da20bc4258e270e3216045c64031860628a44ff81a1079e272c01880770b3e013450b85a9142614a47b1803880ef011c1e789cb0696068497887190552212c3d38b8d02fa1ba401cc077006e26a2018c9ff079e272c37b8a2906061c2c50280310b3e00e450b84f3255637b46de852902fa07cc2cd88eb08ea36e440c8a0f086e2872018c3cf13961bdc3858031141e20bc7138b8d02fa3e440ec403193961bdc38590e902fa00c201cc59f0b7216f45098a2906020c0c9438a0f271a00e497e4077944a0aac3398955143901d657184c315a901ce37b882c80af0f344d44055847208cc4e5800712e5014e28084690d95014611c8eec809b27fc02380511096013497b8a251efa4af2028c34b0f4e203c5c6923502fa0aa43748a250cb2013e1e889a8809b0f2c4ff92f925ee1c6495e859f20c9011e33786730cea28942c48a20808b08e41a582ab1f5e1fe44018e270f22010672683ac805b01f40164039800e3442016c3cf1a21008e011800713ca3dc407d8aa9005a200c3d18039002a26f201cc23900020dac1a48a16805b1484011800713ca14fc2148aa9002a08344de40239316008c1d3890c804723544f2839d0002285a00bc3cb00ee057a006c54d008100164b889748007026c77440018006000445c4003800600341a78005253200e47bc81c504ca04841e3800906ea0a34089400580060034003800100720f3c19583271ef2071410f83c7079a26fc00481b526e238640634003802e000c0068001000e00b41a78045021204540028e431da2008c0128265072a0e44839851f0ad9008e000800d000e000c00b802d02120e1c7218115079e00141a7812116720b142c38b29290e0d3c00083c7079a214c0114045800600340008007005a00241a783c706ea0f3415892a3008a0e541c8813907f6390c28f4017801a002400683cd000200340038039008e) (q (ReplayFast.packedGroup 6 0x358c29f4105801200cc06f802f030a2e3c9cf40dd82de2682017c0dd001204d48cc81050696054c4d480cb005d054e1cd81058012466409a80dd020a272a09ac0091aa1037600a8009006602146a8813301da0104007800923321c1c1a6856b0736276c43c92a9206901ce0048041001e0924076919902b2335406e801500de01ca053c34b069227fa039c0090bfe04d405385ff0c4a202c039413593be1fdc225815281bb056466a81850082003c07685ff0012466409a89cb139a2684380834d0eaa373c28a80dc826b056409a818482b3010469d94150c1e1d5209ac0ed0082003c0b7870702f10416a7c89a081df173407540d3994a2f241678caa80e303b4218847701be03bc27789df137209b411c8cb4808300dc2628fe300820cd400481851112220472d80ec80831a343638645006d00ce5c98033033a034c0768033030a01c45c980eb001227544d98105205a296c0ac8135000228b41a5851b047218043848a0512d21e343d4804082b301c4082902d0012275445080330736281483d8628820b01c452c80ed0066061400489d501a626cc11c8105140e2512082c071001202944ea40d380e2002402487c5125100ce343803301a638f41e487630f8a0cbc58d40d381da00cc1d981a7001e17fc1e88009084201c45c980eb0e12275452d82b9128a281428d8a2d069225a40c183d70f520eba019c687172600cc8af8283076a0edc63a403380663f8c8af810480670024069803307a501c60388159030901c603880ec82b31a1c210849d1726002407b88bd015205644a7419d92521f14647419793aa08e44d940dd8faa205c40987a901b9064e382809e831715d40454189808e25fa061d01f0109009601280c2830b00040c28a24830f212c6db4185808e0e6c4cb800713dd031e21880c682bf27d40af80be82ef148c0754033a04600ca093d0230a0211cc09341738b2a03aa0b8d0e901d5046608c8998814b0f4401681ff079601f405280ed02de08e4000934d06c6027c30f808b0bea167c21992870dae1dd20b7c001241102961b1802d00fa022c96380a48137026c4f440338a02352c7908e6b2072457c01980b08137001c04d416d8dee20ba0b5d0fb01d503b604d800701d905a6379882682cf001c06041658a7a1102054cb930b9202a20b0cb9301d5057e33989ee826f1f1c09b415b88da0d4c1fa41518e8204da098c66f0cea04c2075c0eb000e011c4c440299ea6183c01082ad0212123c01481510161035e06b820882b30ce4028411b8cf2046a097c12f01bd049e2fd812708f5041e0048687050630ec38e8309061e3f9c77980030912109483e4033a07239ac5c9862701a600cc75d8c7b0c95041621086871276140471e8107020a0ce41d0864a82af00240524155801202fa009c0131449054e403862482a30aec64f414f948a08e44e6414d8e42139c38f414b8012001c4cd8233157505261e38978828f54e438e4145828202c471086c706121c7a0a1c1e1078905063498fb51e0d04fe004813d81be04ee2b7808482730024045411ba19e046c394413782361d1a09aca6713660aac51640a98b8e02a2099ca170ade284a098d4b3001d04be27a89d2825b1c146ee412b859e0b4c652412992ce2594339896a82471bd4386412193aa24cc03489a0823f01f4016411d8de61c3208dc11b0736221c003804710e1046e000888e8233001c05f41178012037a031c06100c602840518c0081db03b44f44113a57a0c0454b401b8036515a087cde70da904261019154820f172465793f0820b3884058871f06121b2a00dc02100363d4c74741018b4a494207fc3e3248503f6000893c808f0e8c02340f981420dea079c0171aed038e00080e281e300048ee40ed80024502075c001252503a638490ae81cf000498240e58c0e1072026c3dd0099038639887d10ffe4124218836e81bf00041bf40dd9d6a32a49ba40d9817e0d8c0038047133103460748950819f1d64066c00113fd032e02a89a88193146c12f40c789de12b482085ca8183266c00080e4816b27bc33d89f4800b000400240b38df21bfc54b409f93ea0246000929a8093000494a4047873e015a013c0012699005e1e383cb00a2009c1e48049002e011a024c091009254e401383c904d901261e48027078e02d47978049149d024601383c9078e02d400c87e3143e0ee43908049018e1914059404988820122013c091008e009c0644047975e1ba416e809e804f0f2402383cb004e0304129892f018e3f3480e8bba818f2fdc36640c1808e0f2404883cb004e1acc5d580c706720cc42608fcd09fa064c06585991d2e0302063c3c901220f2c02380270d662eac36386cd018e032ca158fcc8197064c4cf8c06818f14146c183170b32064c7e640b38972031c26040278c8a011c1e480b30972009c83f80c7819a4cb2013c047016612d47f78f29004e1104747802503ea16f49164027808e02cc25a892f09723fbc1e490170a46128c21d8e310b3624dc0ca80271b9e0a7a02ac055143902ce02380910d861af405994dd125e29e480e85231f9a166c1f681950632095c062c2ef004d02ce28086bd0d860f1c8cc8645016603142cf85950a5248b2062d253105e351c0078d912ac647cc4f540b38a022eac1e584fd078e1f8c2918c070b3602bc7e6819507720c6412b80c3004d) (ReplayFast.packedGroup 6 0x57c00780f91e59035e0f585f481a704ac4d0801900b202fc38480d303d60c9485e85f881a704ac7f587b713424fac044c3d50002272c1ef872113e9016649480199266037c02c89cd026a050c06b882f0dbe1f8407d804701a6046400189f5003216947fb828f08e2276a00cc019011205ca00cc0f90031034e09a812b00b227340a180d701a6268206bc8890e121c1c4f7813f01f203d40b986eb01ae124c33541439266037c09589a113aa378c3b5876f0e621c3438289f50006363c05f413581be04ac4d0817d026a1c14384870713ea27bc00180bf064a04fc4ea812109e605060298afb22022b5a09fc0f9021904d60be8135011203aa09ac12b1342037c09a80d3017d04d63fb884b000627d42d28105a24601ca06ac879001d016649980df03e204ac4d0888307521c2c9f688270e1a1edc42587fd0ede1ebc023813513ea0f7434193eb11c200044ef832313961bf469e834d104a461c41590c326be0b3c70885ab0b5a01640be818101aa01340d889d51ab203b429b85a50152041423a82f323c504d61d48003018d0226054808882570f244e6870b00e204d438687af01be04ac09f816b273d02260bb8088827f0f244e689330306043a09ac07107922734385893302c2060c38687af021d04ae1e489cd0e161c343d7817d021f376c03940eb8b2e03aa086c59901d5041e2cd80ea820b167407540f9891203aa07bc5b901d503d60ca80ea81c3063c07540d78a5e03aa054c52901d5010e2e180a8804b1bcc021401f803e009205ac41902c900d637a8034813753ac24b408f83e2506a038c3c913ea46644e6807101be023c1ee88490b52035a038c0d7139a46644fa8705013620bc71387f7109601341ee91a501d601c405f819113aa27d43829199105a1ffc82480ec813701c405f809b0cde02d400781d700a1026e047919913ea0f244e683dd286d023e07c89f480e327d4358807102be1c148cc809a80e327d43829199105a01c4076808f01ea181c07089d501ee0f242448b472022273427494b7149e08444e540f593ea1c148cc87f7109603d2047c3cb139a46644fa8705105e389c047813105520412047c3cb139a27d48cc87050fee212c0474105a91601ca038c9f5233203ac03891a501ad026e3fb83c9013503e637e807281ef1ac44fa866f0cea057c2c4800e81eb003c03891388137212c04d40d7802a277a06ac59f0b4a16a4075873913bd034e06f87f7103e4892063c0bf139a1c2c06f84f5064a46647c040bd830a27344fa934500e5026e4e6808f81fe01ce00089ca80e30f740ae405380064c240048933024207c45cf80d70a1e2f12025c6f702422b6a020c36301150046069801117a60b345ed40118256004201bc00701c500ce1cd80fc805f0614007850108f603b4501866f0d7e1f240298806802f011c4bc40038002005c1e58002802f0004001802f002e012c01b8033013500de00489d480670024019804b01be0004001802f002e010401b8121018d012e0198001000600bc00b8041006e002407691d30b9620043e980df073605bc3f580fc80830104007402f81da0024020800f01d61c243f78049005e01043258073009601c438d800100060fb41f780371f9a1b2c49b83391f9d01ce000807280e301c421480ed01ee020e8ff818480e31c74004800100061a1c00c866f0d0e00bc35e818501d6002425a80ed009210c4627404b8e420a0c00080030096427c01b8009006603d40c2404b80e200dc0008003256a00bc38f86bf0012010404186ef06ba0ff4122818501da3fc4717926d00f60a7c025802c81070004001871f0cde0f14154818512aa03b2038c04103c20a0c06a403780020f24001402f805e0004001402f8792020c019802f1d760f2c0208009256a02f401b81410d9a0ce408280f91c623fc4aa8808f213e42842e980eb20b248747cc8ff101da06141a386ef005a05d470f80fb01e601c4214879f136504165ea810e81f300dc0208083017a1bbc1fe835d0546002412240bd806e00bc75d80bd060a020c00481410d9a3fc419c8937011e0fbc0a140bd805e1b3401b801d256a00cc0048339011e16c409e408f8e3a1c841f78e20810700bc75d8041207253b41f58357239a053476586cd126e03e401084271b4e023c041858f017903e61f5814d005e3aec8e68ecb29da1b3449b9039008209ac213402f800200bc0208159256a1d541ae80f907de314c04740f980821d5400e826f0d4e542c0a2402f805e427c019813e81eb03b40798e5b0bdd03ce9cf80de805f4ad401740d58332351407a8dae805f035407980db005d03ce0798fcd006603e206ac03301e63f3406a80f99c424c8c38e40f3a9da01ce0048ff0805f0a9401b40038066002401b8073005e06143438fe3020e03e407980030c1e03dc43b85d3126e1e64122829e800703cc0199415020a4ddc16080031fcd0416a0a82bb0d0e199407980f717b251ba07cc107005e06141da802f030a00dc34380f90d960cc461d40f9820e00bc0c282b703764b4408280ed1fc601040078033001214146b183d3050630ec07c86ed0c1e04d42a2810d093104d60bc932a820f00bc0838184820b00bc0c28105020f00cc1e88106820b002408280eb005e061407689cd0e16272c1a68041001e1c042ff9199006e0adc0dd8d590a32146c4ed89df0962)))) (q (q (ReplayFast.packedGroup 6 0x438583a9001203740ad800f00560d2c031823901920212015c003001200aa025c009233203b408b8161000200ec38583d102560d2c0d38015001e01bc61380848077002401d816101be03d407b811101ca0f2c025882d0f1e20ec3b6805301de05bc0198069021d012e08883cb01ca002437b804b126500ee01d800901b6023c49940db807600cc047c3cb022101d6419802c8077000401d40538006002405f808f13a9012e2f281a10006002437b89a1017e0484097832503e2014c03a403b801203940d0811100f603dc001811d134202fc4ea89df02420c9428d803b029a012c5cf910115f1012e001800915aa012c06d8f1902c6143201dc009000602fc19281a1003220b401d859f0e620aa44528d5f08ea061461580ed001e0a2c24f8d3e823b039407b80030dee0e6c50289a9144e0c9406587968223002406a410f864a12ac8b640f780120354384816107960394001800901ee268405f812101be04bc192814081ef0f2c01980e502de03d407780ed047201a436e8325055d03d6001815481df002402440e580120f2406ac9cd018b000498640a98de650dc36c89a4812f02a40754093813e1dbc4f3407b879601ea046c9db0113001c0c440818dca1dd203dc001004205bc03d802106c6027c00d802106c61c141cd827d0c6603b203dc0210036018c1b180e680c70e6c4488f1c8047167c0864021878e006c4ed913b003200842e1857501bd008600d913b0032167c4ed801f93ea1c1462c884b0209006e00a811d00361484755401b823a03b40008081005a36ec8ff8185002a006c816819301da1bcc6c58ec501961b5c1cd8072803701ec6dd806309d2000429092551e16007c0778f710046006c7f783bf018a0224010408188523c2a03dc5211ebe018c2748003023a00b400a807b01da064c6c5407b9b7603b4001800100f602340cb843123fe02040c2800f0c8a3e6a046cdbb1e1610ec214801b01da51d40018001012e0d7c0408e9f001d0206379808d00e621e411c816480c7047404080ed0a42024c07a802d1e1610a400d84af23fe03540c2902d00c603945e58fd90cd503d609a8093010200b427e85010006007c0768f0b085212cc25791ff030a5214a73842501ea53ac74c917681eb3c2c00d8bcb057e1a0206acff917963c2c2148f7101da47fc0c283bf0cd608948294093810203542848015000603b43798001026a01242188093139627d437e807281ab03b43798001205a03544e589f50dfa047c03940d5802a3c2c214902d01da0294049c6f30092027c0b783450065020600a8081023a00b40778f0b003610a46dd801f01da3fbc04980f506be064c74f80d481eb00b4785842901de025e30f80ed23fe06146c5887900f64c540074093810204740168f711b763c2c21480ed23fe06147f783bf179603bc00d8521003e1bcc044861f017e404404f8fd902610226000835f01360cfc74f8096804303b48ff81850de6187c010870d0fee362c3d7884b019602249f1896b14aa024c4fa40ef9ee23c2c00d84290a4236ec076801523fe06147f78bcb077e2fbc7ec835d29620084145800e8113032c07689a30472053c1f189f4810300b478580f501da10a40408007002a0f1c327864b23fe061493a8b6e810310a46dd80f501da148400a91ff0102061408892750abe043c07b80ef224a52140c98088822303b4007864710f2000c38286cf15d9043e07687091b161c2407686f3032e009481e87fd024208340b740f58a4200b47b88f0b1c3a349c2358e891701022602480bf09e2142406f804b011e40f4019806902dd01ce4fa818125060062021c00902962722015c02b13aa010c0bf800e808700ac4ea870b017e26849fc881f0de620bc4068051064a010c37380de80870ea40b0815b20360612015c3a900e6010c4d080c702c240b44ef851b005501ce37983a913421c2c4fa808907ba1c343fb87af10960004087804d1396057437e834d0afe03d2021c9a10752031c0b08139005726841d480c702c21bcc385870d0f5e01cc2cf88a508ea00ac3378043201240ec49940438b8e1724444804301621f2c4e590c302220612015c6f3005602fa039c3a9018e1bcc05f870b00e502f603889a113ea034c41687ff105e389c6a3849d017a063c0768019079627340b5804d0c2905ae4e68185266a1b8440883b108ea05aa0c8c72d01d9063e00c83dd07962732070c17d01c2376c4e6408f926600642cf808e802f001c00b41438286284a0c0c3df139505e64de84f5138d040638485a522ba0404980847508cd04e628c813882eb145c29d4173808e266c003809e82d705f408641658e0a27220aec9f524fe272a0acc93d012627fa0a9c43301d9053605f84f113a905165578d391529050e9068a96826b36ec016411d91aa00b208cc1770a81035e90b92851561008607c8d9d020e05cc010945a817b275421880ec8113057c05e405982ee05ca00cc12b1342006402c80bf01a61c343dc808901ae4faa069c7050e1205844fa405981a6000c09589f50e0a00640768059024227540f5843122fe40f2069c0ed0256268402c89d51266000c4fa8705023a20b43e8876f27f2212c09081ad02fa00044e59123086247f423a8581021901ce90791d50d71016600c805901a605844fa8705105e351c03980f593ea02fc8c390bf0cde) (q (ReplayFast.packedGroup 6 0x27c00083a9269a00240118bb900650026000800307520fdc9a680130036001404280090b3e05c4793800c8013004c0008003269a001404f801b0226061c0018005013e1c149fc80ec800b004c0168047000e0f1c08a899b12f200140048118802f000c04f400b800627240768239008627d2004c013003626145dc891e800703b400b80290016004c00d800f0012000c379800101b2021403783d102560d2c225804700021c2c2ff86f302d2066c1cd882d264a3564404842b086a222c398822f0a3a046c312400b80160442014c00b00560314005802b002e003c076800906f2037200bc01700520f44004800b002603b400d8eb10056061472d80dc8053002c009803b01da006c01680291d6200ac0c2803502120bbc0188e5b110100d6004856f01bd00a60768009005a00a4379812b0ade03c2014c03b002604241778029030a00c453f93dc806318d4156801b1df23d4405880770e3d00a676e80288057002401589cc801700b41e4800a802f0024009801b0109002e009800b02ee1c2429386eb000600ec07686f3003600c4a7580291ea60afc417809b0cd61f843378475028a497c00b4031802603b40c2803114fe151a018c013001600ec1e580b50a4a05dc02d80ad09c2051a005c03b002603b42a082ef0a7e042c214808304da000c018806100ba44d476e88810c8e002a018c35f17dd008e28d89f5139a24cc4e585af00fd00860bb801b00b2524c057401f8026006c382856f01a240f200ac013003600544ef40198026006c0bd401782f2404200ac9f501be272c13c89cc8027005406c801700321bdc00f80210062004c1e4861f0e1a0e6c3d180c9019d004e0188021003e005c00c86f706c6008c3288001073600cc04f80dd010e1c141c183250f2e1e746a98a05019e0aa4009807b026200d40424031803200c4000808e8063006400b803300321bdc01083c90c3e20ec3ee870d0f5e008c00f810301220e6c000934d13fe3b0c15481310071008600f801700321bdc0118651007600041cd808700261c2441387d902a64eb200fc0410033023400c8009000e1bd4011801f0c3e1c343d7804700ae266c4bc94b70e6a011469e401f878e006637a80170032167c00f86f5002e04ac01589cd00424e62011c0230012022c0118009227600c402580628063055c011c031002e005401f8023009a00dc499404d802a005c018803f0046061437a804d0ce6059c0af404d809a059c4fa404da496212c8c380cd0e0e1c343d7924b10960f7436894370e3211d436d859f270a05f40c1810c80471bd40c287070e1a1ebc925884b004602443398707004e040c37a883b0fba00e605480ec804706144b5894102520f745c680390da21c640be8475004500fe01f8031030a013437a83c92496212c03d93b9230e0f2403d856b0002284a026c007030a19cc04f403f830a00fc33980c0807f005401886f5030a0f24925881f007e1ada018c0890115005e0008016805700ac07640178796005c1b180310115011615483f1001d00c600a801706c602fc00b80a7008a01349a683d10e161bdc1cd8a2913520c94767818507061fdc417882d006211243ce884b0fc2389c3c793850382013c24e8013019604042aa80ce809f011400b83d1073626a4502870b01da10dc90a404d802e00543d980170dee0114385882d0f1e01341e8839b13520aac02a8d36809b005c37b870b105a1e3c4178e270fee207c01d849d034206141cd888b009a0aa479f8ec303960f6402783d113520c9411b82d71a7e497c05d806d098e0542027cd37009d013638594b1001e013444980ec809b0f440654045a61a005e02283cb002e2732022c3cf07a2272c00a80bf22761c2c4178e271a7a0aa43fb804712de212c1d489a126be01140298173026203fa022c3a9018e005600180c32276013400a89f501be1c143fb882f1096389c02283cb139a1a0c4ef80011396027489180e1012d01164fa913b0032167c0824015818644ec03a870b105e389c88887ff0132212c00a80e50006027c06e804501d9023e1cd80ca80eb005402680c3018a01ec04580f10ad2021200ac0db009a0054078404d8186022c07280c32276000c04789f5009a27341ee80bd13aa140400189f5139a0f7406981910b3e01d400c40bd81a6000c4fa80bd0b3e0642026c00300e201ec9cc40458472011430c804d0309023e0618003013e023c38580e5018644ec1ee80a502da20ec71387dd171a05f4064853b275a145436c928301d5023e0618003013e029438280e5018644ec41d839b0fba000407e89ff011e0f2403d8a1281cb054c06d40e38e0a187c03d8a9681b7030c0454015818615a400a80848193040c01940978b3e025a061c00706c6000c023805712fe266c37e83df0dea1c141e6896d018625f409187af286e19bc1e780e3019225e403d92ec81931c1437a90c329160614154866908ea47ea061c3cf000e011c1e6896d0006266c382897f0dea0d8c02b83df0dfa038c424870d0b3e1ebc0a4834d025a4dd4149817d027e0612047c10302e9018e00480e68097000c0b08e050e123c7478b866f2026230a01dc0090076012c00d813a809700240c5803b8096045c0c280ed0012466401d80ef02c211dc004870b105e41843f0866f1c0a1c742cf80c28097002408b804b00a200ec029c0ed02c2) (ReplayFast.packedGroup 4 0x2600480d4803b0bbc00940178022140401681090bf624a458f80170a02004c0168b1f021200440939023001a000c00d80b91c7a02c4348800f016600ba00bd023065e0ba40354011802a000c0028013001a006c17780dd002e0074030805d012a02840519023048a0d0422b8010802f03b406e8013005a0bbc00a800300363d4c000809f010a044c011801700ca183c22b800901aa0afc335847501f2146c2d780b6802f08e438280130de600a40c28013003602140bb85af00be02fc2808929021254e42604015802a047c0094015802a0f3c009801b01e500561e580a5002e0f441b180030026006c000808501ba037c9a68014802f0d8c00b401581da1bec00986f30e2e3b6442581770bbd003600683cb000603b43798013000200b401583cf00fa0052015c013001a0f2c0018001269a006c30f80ed06c6029404f808501be1c5c9fc884a801b03b40018005013e1c140098447001203541e480dd0002008c11c800d02ee00a637988270f3a150429f80fb085202041b540238006004c00d811301da1bcc039400d8026006c0018005010a027c2d7851b088e002406a83c901ba000408980ed006608e4382803d0de60a3c424882d016e29bc0e5840107c21e3c20984c908fa1e5c16d865308f2019c09b40098026006c0018005010a))) (q (q (ReplayFast.packedGroup 3 0x4008800301da1bcc009802323a6470400a8177023214fc07d91250126041c0be81af00d2037200ac0ed0022474c21880250ffa0e6c10689a880130f1c002c00300120f3c00240098026000408f80230022000c07686f30026006c052809f010a00cc00480d501d205dc0924011802a004200ec56f0266448c55840118026004400d813c802b005400bc0030009004600a8013003600441e48017004e0d8c00e80591b0e0022013c011000600540028070803b000c00a80110792187c07680ab1c4e00041cd934d02b1005e0018011079201e400a80110792004c00d801d1d8e005c004800d0006001c013864f1a19) (ReplayFast.packedGroup 2 0x2ac2003c0070012005c0284009879e0144003c003000e187c00880ed002a0024006800f0fde0122006c00d0006004c00d818d290a19149a683f71b0e343200ac0050022000c07686f30026495441d80190fa610c43f791ff094e003c0c284750041002600880ed030a47fc2188048800b00141e483cb0012)) (q (ReplayFast.packedGroup 1 0x4089882f0286351c00e4007800a0044076800707920f2c1e38049086200246c5800b01be03b421880110de613bc00f4009800a000c38280e30ade) (ReplayFast.packedGroup 0 0x26006c0028003000e035c38480ed0de6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40132 : (runProg 6 (evenMask 217) (s40132,get4 s40132 0) p40132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h66 h94 h96 h100 h114 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s40132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,(R Z5458 u114 114),Z799,Z799⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7061,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u57 Z2512 57)⟩,⟨⟨(R Z298 u66 66),(R (R Z4248 u60 60) u124 124),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u28 Z981 28),(R (R Z5781 u60 60) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1899,Z7456,Z1899,Z1899⟩,Z2850⟩,⟨⟨Z456,(R (R Z4874 u60 60) u124 124),Z456,Z456⟩,⟨(R u7 Z1148 7),Z6597,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,Z7771,Z2070,Z2070⟩,(R u57 Z3033 57)⟩,⟨⟨Z605,(R Z5159 u114 114),Z605,Z605⟩,⟨(R u28 Z1349 28),(R Z6876 u52 52),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2310,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z5501 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z7164,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2634 u52 52)⟩,⟨⟨(R u71 Z325 71),(R (R Z4548 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1018 u92 92),(R (R Z5833 u60 60) u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1928,Z7503,Z1928,Z1928⟩,Z2868⟩,⟨⟨(R Z492 u66 66),Z4926,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1195,Z6732,Z1195,Z1195⟩,⟨(R u121 Z2112 121),(R Z7815 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z652,(R (R Z5206 u60 60) u124 124),Z652,Z652⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6900,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2402,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z913 u66 66) u114 114),(R (R Z5570 u60 60) u124 124),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z7260,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,(R Z2664 u123 123)⟩,⟨⟨(R u7 Z341 7),(R (R Z4721 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1070,(R (R Z5868 u60 60) u124 124),Z1070,Z1070⟩,⟨(R u7 Z1981 7),(R Z7586 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2914⟩,⟨⟨Z535,(R (R Z4977 u60 60) u124 124),Z535,Z535⟩,⟨(R Z1232 u96 96),Z6785,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3373⟩,⟨⟨(R u7 Z707 7),Z5304,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z6938,Z1485,Z1485⟩,Z2432,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4041 u60 60) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z952,(R (R (R Z5741 u60 60) u114 114) u124 124),Z952,Z952⟩,⟨(R u36 Z1819 36),Z7332,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2761⟩,⟨⟨(R u1 Z389 1),Z4794,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1105,Z6257,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z7697,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R Z5046 u114 114),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨Z1282,Z6832,Z1282,Z1282⟩,(R (R Z2238 u108 108) u123 123),Z3445⟩,⟨⟨(R u71 Z746 71),(R (R Z5395 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 Z1562 32),Z7006,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2452,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u96 96),(R Z5467 u114 114),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7070,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z4308 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z993 u52 52),(R (R Z5794 u60 60) u124 124),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1905,Z7461,Z1905,Z1905⟩,Z2854⟩,⟨⟨Z469,(R Z4883 u114 114),Z469,Z469⟩,⟨(R u71 Z1163 71),(R Z6683 u52 52),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u100 100),Z7777,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z625,(R (R Z5170 u60 60) u124 124),Z625,Z625⟩,⟨Z1378,Z6886,Z1378,Z1378⟩,(R Z2319 u46 46),Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R (R Z5508 u60 60) u124 124),Z859,Z859⟩,⟨Z1712,Z7177,Z1712,Z1712⟩,Z2642⟩,⟨⟨(R u71 Z329 71),(R (R Z4584 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1023,(R (R (R Z5841 u60 60) u114 114) u124 124),Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),Z7513,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2874⟩,⟨⟨Z514,Z4941,Z514,Z514⟩,⟨(R u32 Z1202 32),Z6742,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2121 121),(R Z7830 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319⟩,⟨⟨Z663,(R (R Z5220 u60 60) u124 124),Z663,Z663⟩,⟨Z1447,Z6911,Z1447,Z1447⟩,Z2407,Z3593⟩⟩,⟨⟨⟨Z162,Z3881,Z162,Z162⟩,⟨Z917,(R (R Z5579 u60 60) u124 124),Z917,Z917⟩,⟨(R u36 Z1771 36),Z7266,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R Z2714 u114 114) u124 124)⟩,⟨⟨(R u71 Z361 71),Z4733,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1075,Z5981,Z1075,Z1075⟩,⟨(R u7 Z1990 7),(R Z7616 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2927 u118 118)⟩,⟨⟨Z543,(R Z5015 u114 114),Z543,Z543⟩,⟨(R u57 Z1239 57),(R Z6791 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2189,Z3385⟩,⟨⟨(R u7 Z716 7),(R (R Z5312 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6952,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2437,Z3665⟩⟩,⟨⟨⟨Z267,Z4056,Z267,Z267⟩,⟨Z964,(R (R Z5750 u60 60) u124 124),Z964,Z964⟩,⟨(R u36 Z1825 36),Z7362,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u65 Z418 65),Z4806,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1116 94),(R Z6341 u52 52),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2030,Z7704,Z2030,Z2030⟩,(R u57 Z2948 57)⟩,⟨⟨Z573,Z5055,Z573,Z573⟩,⟨(R u28 Z1302 28),Z6838,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u44 Z2243 44),Z3451⟩,⟨⟨Z754,(R (R (R Z5406 u60 60) u114 114) u124 124),Z754,Z754⟩,⟨Z1591,(R Z7020 u52 52),Z1591,Z1591⟩,(R u44 Z2461 44),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z5472,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1668 1),Z7075,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2556 u114 114)⟩,⟨⟨(R u7 Z316 7),(R (R Z4364 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1002,(R (R Z5809 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1914,(R Z7481 u52 52),Z1914,Z1914⟩,Z2858⟩,⟨⟨Z478,(R (R (R Z4892 u60 60) u114 114) u124 124),Z478,Z478⟩,⟨(R u71 Z1171 71),Z6716,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u100 100),Z7788,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3231⟩,⟨⟨Z638,(R (R (R Z5181 u60 60) u114 114) u124 124),Z638,Z638⟩,⟨(R (R Z1389 u92 92) u123 123),Z6890,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,Z2336,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z875,(R Z5545 u114 114),Z875,Z875⟩,⟨(R u36 Z1724 36),(R Z7200 u52 52),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2649⟩,⟨⟨(R u71 Z333 71),(R (R Z4644 u60 60) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1049,(R (R Z5852 u60 60) u124 124),Z1049,Z1049⟩,⟨Z1954,(R Z7537 u52 52),Z1954,Z1954⟩,Z2878⟩,⟨⟨Z519,Z4948,Z519,Z519⟩,⟨Z1215,Z6755,Z1215,Z1215⟩,⟨(R u121 Z2128 121),(R Z7848 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3335⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5234,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1471 u30 30),Z6921,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2423,Z3610⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3885,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z941,(R (R Z5584 u60 60) u124 124),Z941,Z941⟩,⟨Z1803,Z7294,Z1803,Z1803⟩,Z2719⟩,⟨⟨(R u71 Z365 71),(R (R Z4749 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1082,Z6043,Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z7641 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u28 Z549 28),(R (R Z5027 u60 60) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1268 121),Z6798,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u44 Z2198 44),Z3415⟩,⟨⟨(R u7 Z723 7),Z5369,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6973,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2441,Z3675⟩⟩,⟨⟨⟨Z287,(R (R Z4183 u60 60) u124 124),Z287,Z287⟩,⟨Z969,(R (R Z5766 u60 60) u124 124),Z969,Z969⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z7397 u52 52),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2826⟩,⟨⟨(R u65 Z427 65),Z4849,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),Z6457,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2042 36),Z7713,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z593 u92 92),Z5088,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1322,(R Z6854 u52 52),Z1322,Z1322⟩,(R u44 Z2249 44),Z3470⟩,⟨⟨(R u32 Z774 32),Z5414,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1597,Z7047,Z1597,Z1597⟩,Z2489,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z5493,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z7137,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2585 u54 54)⟩,⟨⟨(R u71 Z320 71),Z4408,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1009,(R (R Z5821 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1922,Z7495,Z1922,Z1922⟩,Z2863⟩,⟨⟨(R Z487 u66 66),(R (R Z4903 u60 60) u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨Z1177,Z6723,Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z7798,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3235 u64 64)⟩,⟨⟨Z647,(R (R Z5190 u60 60) u124 124),Z647,Z647⟩,⟨(R Z1393 u123 123),Z6895,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R (R Z2345 u110 110) u125 125),Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z5560 u114 114),Z882,Z882⟩,⟨Z1732,(R Z7236 u52 52),Z1732,Z1732⟩,Z2658⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4688 u60 60) u114 114) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1058,(R (R (R Z5860 u60 60) u114 114) u124 124),Z1058,Z1058⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7564 u52 52),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z525,(R Z4960 u114 114),Z525,Z525⟩,⟨Z1227,Z6764,Z1227,Z1227⟩,(R u44 Z2151 44),Z3353⟩,⟨⟨Z689,(R (R Z5283 u60 60) u124 124),Z689,Z689⟩,⟨(R u94 Z1476 94),Z6933,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2428,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3992,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z945,(R (R Z5715 u60 60) u124 124),Z945,Z945⟩,⟨(R Z1814 u100 100),Z7299,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2743 u54 54)⟩,⟨⟨(R u71 Z369 71),(R (R Z4766 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6067,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z7659,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u44 Z555 44),Z5041,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u121 Z1276 121),Z6807,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2228,Z3427⟩,⟨⟨(R u71 Z739 71),Z5377,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 Z1555 32),Z6983,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2448,Z3710⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4232 u114 114),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z973,(R Z5775 u114 114),Z973,Z973⟩,⟨Z1894,(R Z7442 u52 52),Z1894,Z1894⟩,Z2832⟩,⟨⟨Z436,Z4860,Z436,Z436⟩,⟨(R u7 Z1141 7),Z6513,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,(R Z7730 u52 52),Z2050,Z2050⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z5113 u60 60) u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u28 Z1342 28),(R Z6861 u52 52),(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u44 (R u36 Z2257 36) 44),Z3500⟩,⟨⟨Z788,(R Z5425 u114 114),Z788,Z788⟩,⟨(R Z1602 u96 96),Z7056,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R (R Z2505 u108 108) u128 128),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,Z5460,Z802,Z802⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7065,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u57 Z2516 57)⟩,⟨⟨(R u7 Z302 7),(R (R Z4305 u60 60) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z982,(R (R Z5784 u60 60) u124 124),Z982,Z982⟩,⟨Z1900,Z7458,Z1900,Z1900⟩,Z2851⟩,⟨⟨Z459,Z4876,Z459,Z459⟩,⟨(R u7 Z1149 7),Z6603,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z7773,Z2071,Z2071⟩,(R u57 Z3034 57)⟩,⟨⟨Z609,Z5160,Z609,Z609⟩,⟨Z1352,(R Z6883 u52 52),Z1352,Z1352⟩,Z2313,Z3509⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5502,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R Z7170 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2635 u52 52)⟩,⟨⟨(R u71 Z326 71),(R (R Z4581 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1020 u92 92),(R (R Z5835 u60 60) u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1931,Z7504,Z1931,Z1931⟩,Z2869⟩,⟨⟨Z493,Z4927,Z493,Z493⟩,⟨(R u32 Z1196 32),Z6733,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2115 121),(R Z7817 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z653,Z5208,Z653,Z653⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6901,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2403,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u66 66) u114 114),Z5571,(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7262,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R Z2665 u123 123)⟩,⟨⟨(R u7 Z342 7),(R (R Z4724 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1072,(R (R Z5869 u60 60) u124 124),Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z7597,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2923⟩,⟨⟨Z538,Z4978,Z538,Z538⟩,⟨(R Z1233 u96 96),Z6786,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R (R Z2186 u108 108) u122 122),Z3375⟩,⟨⟨(R u7 Z710 7),(R (R Z5305 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,Z6939,Z1487,Z1487⟩,Z2433,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4042 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z954,Z5744,Z954,Z954⟩,⟨(R u44 (R u36 Z1820 36) 44),Z7337,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,Z2764⟩,⟨⟨(R u1 Z392 1),(R (R Z4797 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 Z1107 94),Z6305,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2021 71),Z7698,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z563 28),(R (R Z5049 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1288,Z6833,Z1288,Z1288⟩,(R (R Z2239 u108 108) u123 123),Z3446⟩,⟨⟨(R u71 Z748 71),Z5396,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1566,(R Z7007 u52 52),Z1566,Z1566⟩,Z2453,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z809 u96 96),Z5468,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1659,Z7071,Z1659,Z1659⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z4361 u60 60) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z997,Z5795,Z997,Z997⟩,⟨Z1908,Z7463,Z1908,Z1908⟩,Z2855⟩,⟨⟨Z470,Z4886,Z470,Z470⟩,⟨(R u71 Z1165 71),(R Z6709 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),Z7779,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z631,(R (R Z5176 u60 60) u124 124),Z631,Z631⟩,⟨Z1379,Z6887,Z1379,Z1379⟩,(R Z2320 u46 46),Z3527⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z5538,Z864,Z864⟩,⟨(R u36 Z1715 36),Z7179,(R u36 Z1715 36),(R u36 Z1715 36)⟩,Z2643⟩,⟨⟨(R u71 Z330 71),(R (R Z4614 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1032,(R (R Z5845 u60 60) u124 124),Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),Z7515,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2875⟩,⟨⟨Z515,Z4944,Z515,Z515⟩,⟨Z1205,Z6743,Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z7831,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3321⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5221,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1461,Z6912,Z1461,Z1461⟩,Z2409,Z3594⟩⟩,⟨⟨⟨Z184,Z3882,Z184,Z184⟩,⟨Z926,Z5580,Z926,Z926⟩,⟨(R u36 Z1773 36),Z7267,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,⟨⟨(R u71 Z362 71),Z4736,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,Z6029,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z7634,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z544,Z5016,Z544,Z544⟩,⟨(R u57 Z1242 57),Z6793,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u44 Z2190 44),Z3386⟩,⟨⟨(R u7 Z719 7),(R (R Z5325 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6957 u52 52),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2438,Z3670⟩⟩,⟨⟨⟨Z268,(R (R Z4114 u60 60) u124 124),Z268,Z268⟩,⟨Z966,(R (R Z5752 u60 60) u124 124),Z966,Z966⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7367,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u65 Z421 65),(R (R Z4811 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1119 94),Z6359,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u36 Z2036 36),Z7705,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u121 Z2961 121)⟩,⟨⟨Z574,(R (R Z5056 u60 60) u124 124),Z574,Z574⟩,⟨(R Z1313 u30 30),Z6848,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R u44 (R u36 Z2244 36) 44),Z3455⟩,⟨⟨Z758,Z5408,Z758,Z758⟩,⟨Z1592,(R Z7036 u52 52),Z1592,Z1592⟩,Z2463,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z5479 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R Z7105 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2570⟩,⟨⟨(R u7 Z317 7),Z4368,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1003,(R (R Z5812 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1919,Z7489,Z1919,Z1919⟩,Z2859⟩,⟨⟨Z479,(R (R Z4896 u60 60) u124 124),Z479,Z479⟩,⟨(R u71 Z1172 71),Z6717,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u100 100),(R Z7789 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z3232 u64 64)⟩,⟨⟨Z641,(R Z5182 u114 114),Z641,Z641⟩,⟨(R (R Z1390 u92 92) u123 123),Z6892,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,Z2339,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z877,(R (R Z5549 u60 60) u124 124),Z877,Z877⟩,⟨(R u36 Z1726 36),Z7202,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2651⟩,⟨⟨Z334,(R (R Z4666 u60 60) u124 124),Z334,Z334⟩,⟨Z1053,(R (R (R Z5855 u60 60) u114 114) u124 124),Z1053,Z1053⟩,⟨Z1963,(R Z7544 u52 52),Z1963,Z1963⟩,Z2888⟩,⟨⟨Z520,(R (R Z4950 u60 60) u124 124),Z520,Z520⟩,⟨Z1220,Z6756,Z1220,Z1220⟩,⟨Z2131,(R Z7852 u52 52),Z2131,Z2131⟩,Z3341⟩,⟨⟨Z679,(R (R Z5266 u60 60) u124 124),Z679,Z679⟩,⟨(R Z1472 u30 30),Z6923,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2425,Z3613⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3886,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z942,Z5585,Z942,Z942⟩,⟨Z1805,Z7295,Z1805,Z1805⟩,Z2735⟩,⟨⟨(R u71 Z366 71),Z4750,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1088,Z6047,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z7652,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2936 57)⟩,⟨⟨Z551,(R (R Z5034 u60 60) u124 124),Z551,Z551⟩,⟨(R u121 Z1270 121),Z6800,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2207,Z3422⟩,⟨⟨(R u7 Z725 7),Z5370,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6975,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2443,Z3677⟩⟩,⟨⟨⟨Z288,(R (R Z4184 u60 60) u124 124),Z288,Z288⟩,⟨Z970,Z5767,Z970,Z970⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z7409 u52 52),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2827⟩,⟨⟨(R u65 Z428 65),Z4852,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),Z6465,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R Z7716 u52 52),Z2044,Z2044⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z594 u108 108),(R (R Z5100 u60 60) u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u94 Z1331 94),Z6856,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u44 (R u36 Z2251 36) 44),Z3472⟩,⟨⟨(R u32 Z777 32),(R (R Z5415 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1598,Z7048,Z1598,Z1598⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z5495 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z7142,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2586 u52 52) u54 54)⟩,⟨⟨(R u71 Z321 71),(R (R Z4414 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1012,(R (R (R Z5826 u60 60) u114 114) u124 124),Z1012,Z1012⟩,⟨Z1923,Z7498,Z1923,Z1923⟩,Z2864⟩,⟨⟨(R Z488 u66 66),Z4907,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1182,Z6725,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z7801 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3257⟩,⟨⟨Z649,(R (R Z5192 u60 60) u124 124),Z649,Z649⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6896,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R (R Z2346 u110 110) u125 125),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z885,Z5562,Z885,Z885⟩,⟨Z1743,(R Z7246 u52 52),Z1743,Z1743⟩,(R Z2660 u123 123)⟩,⟨⟨(R u7 Z338 7),(R (R Z4704 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1062,(R (R (R Z5862 u60 60) u114 114) u124 124),Z1062,Z1062⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7566 u52 52),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z526,Z4962,Z526,Z526⟩,⟨(R Z1229 u96 96),Z6768,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2161 u46 46),Z3355⟩,⟨⟨(R u94 Z692 94),(R (R Z5290 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1478 94),Z6934,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2429,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3996,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z947,(R (R Z5723 u60 60) u124 124),Z947,Z947⟩,⟨(R Z1815 u100 100),Z7300,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2744 u54 54)⟩,⟨⟨(R u71 Z370 71),Z4769,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6081,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z7665 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R Z5042 u114 114),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u121 Z1277 121),(R Z6816 u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2230,Z3428⟩,⟨⟨(R u71 Z740 71),(R (R Z5380 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 Z1556 32),Z6985,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2449,Z3712⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4240,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u28 Z975 28),(R (R (R Z5777 u60 60) u114 114) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1895,Z7443,Z1895,Z1895⟩,Z2836⟩,⟨⟨Z440,Z4863,Z440,Z440⟩,⟨(R u7 Z1143 7),Z6515,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z7732 u52 52),Z2058,Z2058⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5114,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u28 Z1346 28),Z6864,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u44 (R u36 Z2260 36) 44),Z3501⟩,⟨⟨Z791,Z5426,Z791,Z791⟩,⟨(R Z1603 u96 96),Z7057,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u96 96),(R (R Z5462 u60 60) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u32 Z1614 32),(R Z7066 u52 52),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z4306 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z984 28),(R (R Z5786 u60 60) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1902,(R Z7459 u52 52),Z1902,Z1902⟩,Z2852⟩,⟨⟨Z461,(R (R Z4881 u60 60) u124 124),Z461,Z461⟩,⟨(R u71 Z1158 71),(R Z6623 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,(R Z7774 u52 52),Z2072,Z2072⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z615,(R (R Z5163 u60 60) u124 124),Z615,Z615⟩,⟨Z1358,Z6884,Z1358,Z1358⟩,(R Z2316 u46 46),Z3519⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R (R Z5504 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R Z7172 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2637 u52 52)⟩,⟨⟨(R u71 Z327 71),(R (R Z4582 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1021 u92 92),Z5836,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1937,Z7505,Z1937,Z1937⟩,Z2872⟩,⟨⟨Z499,(R Z4931 u114 114),Z499,Z499⟩,⟨(R u32 Z1197 32),Z6735,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2117 121),(R Z7821 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z654,(R Z5216 u114 114),Z654,Z654⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6902,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2404,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z915 u66 66) u114 114),(R (R (R Z5575 u60 60) u114 114) u124 124),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R (R (R Z1764 u66 66) u100 100) u114 114),(R Z7263 u52 52),(R (R (R Z1764 u66 66) u100 100) u114 114),(R (R (R Z1764 u66 66) u100 100) u114 114)⟩,Z2699⟩,⟨⟨(R u7 Z343 7),(R (R Z4730 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1073,(R (R Z5871 u60 60) u124 124),Z1073,Z1073⟩,⟨(R u7 Z1986 7),Z7598,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2925 u118 118) u128 128)⟩,⟨⟨Z540,(R (R Z5010 u60 60) u124 124),Z540,Z540⟩,⟨(R Z1234 u96 96),Z6788,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R Z2187 u110 110) u122 122),Z3382⟩,⟨⟨(R u7 Z713 7),(R (R Z5308 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1499 u125 125),Z6941,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2434,Z3651⟩⟩,⟨⟨⟨Z247,(R (R Z4044 u60 60) u124 124),Z247,Z247⟩,⟨Z958,(R (R Z5745 u60 60) u124 124),Z958,Z958⟩,⟨(R u36 Z1822 36),Z7350,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4798,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1110 94),Z6313,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2022 71),Z7702,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u44 (R u28 Z565 28) 44),(R (R Z5052 u60 60) u124 124),(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R u28 Z1290 28),Z6834,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R Z2240 u108 108) u123 123),Z3447⟩,⟨⟨(R u71 Z749 71),(R (R Z5401 u60 60) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1579,Z7010,Z1579,Z1579⟩,Z2454,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u96 96),Z5469,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u1 Z1663 1),Z7073,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u7 Z312 7),(R (R Z4362 u60 60) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z999,(R (R Z5800 u60 60) u124 124),Z999,Z999⟩,⟨Z1909,(R Z7466 u52 52),Z1909,Z1909⟩,Z2856⟩,⟨⟨Z473,(R (R Z4887 u60 60) u124 124),Z473,Z473⟩,⟨(R u71 Z1167 71),Z6713,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),(R Z7780 u52 52),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z632,(R Z5178 u114 114),Z632,Z632⟩,⟨Z1381,Z6888,Z1381,Z1381⟩,Z2332,Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3839,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z868,(R (R Z5540 u60 60) u124 124),Z868,Z868⟩,⟨Z1720,Z7193,Z1720,Z1720⟩,Z2645⟩,⟨⟨(R u71 Z331 71),(R (R Z4616 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1044,(R (R Z5848 u60 60) u124 124),Z1044,Z1044⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7520 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2876⟩,⟨⟨Z517,(R Z4946 u114 114),Z517,Z517⟩,⟨Z1209,(R Z6746 u52 52),Z1209,Z1209⟩,⟨(R u121 Z2125 121),(R Z7832 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3322⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5231,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1469 u30 30),Z6919,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2411,Z3595⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3883,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z938,(R (R Z5582 u60 60) u124 124),Z938,Z938⟩,⟨Z1791,Z7273,Z1791,Z1791⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨(R u71 Z363 71),(R Z4745 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,Z6031,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z7636,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨Z545,(R (R Z5019 u60 60) u124 124),Z545,Z545⟩,⟨(R u57 Z1248 57),Z6794,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u44 Z2194 44),Z3388⟩,⟨⟨(R u7 Z720 7),(R (R Z5338 u60 60) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6960,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2439,Z3671⟩⟩,⟨⟨⟨Z269,(R (R Z4116 u60 60) u124 124),Z269,Z269⟩,⟨Z967,(R (R Z5759 u60 60) u124 124),Z967,Z967⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z7375 u52 52),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z422 65),Z4819,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),Z6383,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2038,Z7707,Z2038,Z2038⟩,(R u121 Z2962 121)⟩,⟨⟨Z577,(R (R Z5071 u60 60) u124 124),Z577,Z577⟩,⟨(R u94 Z1319 94),Z6849,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u44 Z2246 44),Z3456⟩,⟨⟨(R u32 Z770 32),(R (R Z5410 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1594,Z7037,Z1594,Z1594⟩,(R u44 Z2472 44),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R Z5486 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z7116 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2581 u52 52) u54 54)⟩,⟨⟨(R u71 Z318 71),Z4392,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1006,(R (R Z5814 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1920,Z7490,Z1920,Z1920⟩,Z2860⟩,⟨⟨Z482,(R (R Z4899 u60 60) u124 124),Z482,Z482⟩,⟨(R u71 Z1174 71),Z6719,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z7790,Z2083,Z2083⟩,(R Z3233 u64 64)⟩,⟨⟨Z644,(R (R Z5185 u60 60) u124 124),Z644,Z644⟩,⟨(R (R Z1391 u92 92) u123 123),Z6893,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R (R Z2342 u110 110) u125 125),Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z879,Z5550,Z879,Z879⟩,⟨(R u36 Z1728 36),Z7206,(R u36 Z1728 36),(R u36 Z1728 36)⟩,Z2652⟩,⟨⟨(R u7 Z335 7),(R (R Z4668 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1054,(R (R (R Z5858 u60 60) u114 114) u124 124),Z1054,Z1054⟩,⟨(R (R Z1971 u110 110) u118 118),Z7552,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z522,Z4951,Z522,Z522⟩,⟨Z1221,Z6761,Z1221,Z1221⟩,(R u44 Z2138 44),Z3351⟩,⟨⟨(R u94 Z681 94),(R Z5271 u114 114),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u94 Z1474 94),Z6924,(R u94 Z1474 94),(R u94 Z1474 94)⟩,Z2426,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3976,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R (R Z5586 u60 60) u124 124),Z943,Z943⟩,⟨Z1808,Z7296,Z1808,Z1808⟩,(R Z2740 u54 54)⟩,⟨⟨(R u71 Z367 71),Z4754,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6057,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z7655,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u28 Z552 28),(R Z5036 u114 114),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1271 121),(R Z6804 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2215,Z3424⟩,⟨⟨(R u71 Z733 71),(R (R Z5371 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,Z6976,Z1553,Z1553⟩,Z2444,Z3701⟩⟩,⟨⟨⟨Z289,Z4216,Z289,Z289⟩,⟨Z971,(R Z5768 u114 114),Z971,Z971⟩,⟨Z1871,Z7423,Z1871,Z1871⟩,Z2830⟩,⟨⟨(R u65 Z430 65),Z4856,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),Z6473,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2047 36),Z7720,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5101,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6857,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u44 (R u36 Z2253 36) 44),Z3489⟩,⟨⟨Z780,(R (R Z5417 u60 60) u124 124),Z780,Z780⟩,⟨(R Z1600 u96 96),(R Z7051 u52 52),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5497 u60 60) u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z7143 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613⟩,⟨⟨(R u71 Z322 71),(R (R Z4416 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1015,(R (R Z5830 u60 60) u124 124),Z1015,Z1015⟩,⟨Z1924,(R Z7499 u52 52),Z1924,Z1924⟩,Z2865⟩,⟨⟨(R Z490 u66 66),Z4914,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u32 Z1191 32),Z6726,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2099 57),(R Z7806 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z650,(R Z5202 u114 114),Z650,Z650⟩,⟨(R u28 Z1396 28),Z6898,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R Z2347 u125 125),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z891,(R (R Z5564 u60 60) u124 124),Z891,Z891⟩,⟨(R (R Z1760 u66 66) u100 100),Z7257,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R Z2661 u123 123)⟩,⟨⟨(R u7 Z339 7),(R (R Z4714 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1064,(R (R Z5864 u60 60) u124 124),Z1064,Z1064⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7576 u52 52),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2910⟩,⟨⟨Z529,(R (R Z4964 u60 60) u124 124),Z529,Z529⟩,⟨(R Z1230 u96 96),Z6770,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2171,Z3357⟩,⟨⟨(R Z700 u110 110),(R (R Z5296 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u94 Z1481 94),Z6935,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2430,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4020,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z948,(R (R Z5730 u60 60) u124 124),Z948,Z948⟩,⟨(R Z1816 u100 100),Z7317,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2757⟩,⟨⟨Z386,(R (R Z4782 u60 60) u124 124),Z386,Z386⟩,⟨Z1103,(R Z6095 u52 52),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z7671 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u28 Z560 28),(R Z5044 u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1279 121),Z6818,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2233,Z3430⟩,⟨⟨(R u71 Z742 71),Z5381,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u32 Z1557 32),(R Z6990 u52 52),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2450,Z3713⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4244,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z976,(R Z5778 u114 114),Z976,Z976⟩,⟨Z1897,Z7453,Z1897,Z1897⟩,Z2839⟩,⟨⟨Z452,(R (R Z4866 u60 60) u124 124),Z452,Z452⟩,⟨(R u7 Z1145 7),(R Z6527 u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2059,Z7769,Z2059,Z2059⟩,(R u57 Z3031 57)⟩,⟨⟨Z599,(R (R Z5146 u60 60) u124 124),Z599,Z599⟩,⟨(R u28 Z1347 28),(R Z6867 u52 52),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2295,Z3503⟩,⟨⟨Z795,Z5427,Z795,Z795⟩,⟨(R Z1604 u96 96),Z7059,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2507,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z807 u96 96),Z5464,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7069,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u121 Z2544 121)⟩,⟨⟨(R u7 Z305 7),(R (R Z4307 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z987 28),(R (R Z5788 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1903,Z7460,Z1903,Z1903⟩,Z2853⟩,⟨⟨Z467,Z4882,Z467,Z467⟩,⟨(R u71 Z1161 71),(R Z6647 u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,Z7775,Z2076,Z2076⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z620,(R Z5166 u114 114),Z620,Z620⟩,⟨Z1359,Z6885,Z1359,Z1359⟩,(R Z2318 u46 46),Z3522⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3833,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z856 65),(R (R Z5506 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,Z7173,Z1706,Z1706⟩,Z2640⟩,⟨⟨(R u71 Z328 71),(R (R Z4583 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1022 u92 92),(R (R Z5837 u60 60) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7510 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2873⟩,⟨⟨Z503,(R (R Z4935 u60 60) u124 124),Z503,Z503⟩,⟨(R u32 Z1200 32),Z6739,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2119 121),(R Z7825 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318⟩,⟨⟨Z657,Z5218,Z657,Z657⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6909,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2405,Z3591⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3880,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z916 u66 66) u114 114),(R Z5576 u114 114),(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,⟨Z1765,Z7265,Z1765,Z1765⟩,(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,⟨⟨(R u7 Z344 7),(R (R Z4732 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1074,(R (R Z5872 u60 60) u124 124),Z1074,Z1074⟩,⟨(R u7 Z1987 7),(R Z7603 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨Z541,Z5013,Z541,Z541⟩,⟨Z1235,Z6790,Z1235,Z1235⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3384⟩,⟨⟨(R u7 Z714 7),(R (R Z5310 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6950,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2435,Z3663⟩⟩,⟨⟨⟨Z261,Z4048,Z261,Z261⟩,⟨Z961,(R (R Z5748 u60 60) u124 124),Z961,Z961⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z7351 u52 52),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u65 Z415 65),Z4802,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1114,Z6315,Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z7703 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u44 (R u28 Z566 28) 44),(R (R Z5054 u60 60) u124 124),(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R u28 Z1291 28),(R Z6837 u52 52),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2241 u123 123),Z3449⟩,⟨⟨(R u71 Z751 71),(R Z5404 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,(R Z7014 u52 52),Z1590,Z1590⟩,(R u44 Z2459 44),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R (R Z5471 u60 60) u124 124),Z811,Z811⟩,⟨(R u1 Z1666 1),Z7074,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z4363 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1000,(R (R (R Z5805 u60 60) u114 114) u124 124),Z1000,Z1000⟩,⟨Z1911,Z7469,Z1911,Z1911⟩,Z2857⟩,⟨⟨Z476,Z4888,Z476,Z476⟩,⟨(R u71 Z1169 71),Z6715,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2080,(R Z7785 u52 52),Z2080,Z2080⟩,Z3211⟩,⟨⟨Z635,(R Z5179 u114 114),Z635,Z635⟩,⟨Z1384,Z6889,Z1384,Z1384⟩,Z2334,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,Z5541,Z873,Z873⟩,⟨(R u36 Z1723 36),Z7199,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2646⟩,⟨⟨(R u71 Z332 71),(R (R Z4642 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1046,(R (R Z5850 u60 60) u124 124),Z1046,Z1046⟩,⟨Z1951,Z7531,Z1951,Z1951⟩,Z2877⟩,⟨⟨Z518,Z4947,Z518,Z518⟩,⟨Z1212,Z6749,Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z7846 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5233 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),Z6920,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2413,Z3596⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3884,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z940,Z5583,Z940,Z940⟩,⟨Z1802,Z7278,Z1802,Z1802⟩,(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,⟨⟨(R u71 Z364 71),Z4746,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1079,Z6041,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z7640,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2933 57)⟩,⟨⟨Z546,Z5020,Z546,Z546⟩,⟨(R u121 Z1265 121),Z6795,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u44 Z2196 44),Z3390⟩,⟨⟨(R u7 Z722 7),(R Z5367 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6965,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2440,Z3674⟩⟩,⟨⟨⟨Z270,Z4124,Z270,Z270⟩,⟨Z968,(R Z5762 u114 114),Z968,Z968⟩,⟨(R u36 Z1831 36),(R Z7381 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2825⟩,⟨⟨(R u65 Z424 65),(R (R Z4824 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,(R Z6395 u52 52),Z1129,Z1129⟩,⟨(R u36 Z2041 36),(R Z7710 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z2963 121)⟩,⟨⟨Z583,(R (R Z5086 u60 60) u124 124),Z583,Z583⟩,⟨(R u94 Z1320 94),Z6851,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u44 (R u36 Z2247 36) 44),Z3458⟩,⟨⟨Z771,(R (R Z5413 u60 60) u124 124),Z771,Z771⟩,⟨Z1595,Z7044,Z1595,Z1595⟩,(R (R Z2478 u46 46) u64 64),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R (R Z5492 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z7126 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2582 u52 52) u54 54)⟩,⟨⟨(R u71 Z319 71),Z4396,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1008,(R (R Z5816 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1921,Z7492,Z1921,Z1921⟩,Z2862⟩,⟨⟨Z485,(R (R Z4901 u60 60) u124 124),Z485,Z485⟩,⟨(R u71 Z1175 71),Z6720,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R Z7796 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3234 u64 64)⟩,⟨⟨Z646,(R (R Z5188 u60 60) u124 124),Z646,Z646⟩,⟨(R (R Z1392 u92 92) u123 123),Z6894,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R (R Z2344 u110 110) u125 125),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,(R (R Z5557 u60 60) u124 124),Z881,Z881⟩,⟨Z1729,Z7212,Z1729,Z1729⟩,Z2655⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4686 u60 60) u114 114) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1056,(R Z5859 u114 114),Z1056,Z1056⟩,⟨(R Z1973 u118 118),Z7558,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z523,Z4955,Z523,Z523⟩,⟨Z1224,(R Z6762 u52 52),Z1224,Z1224⟩,Z2145,Z3352⟩,⟨⟨(R u94 Z686 94),(R (R Z5275 u60 60) u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u94 Z1475 94),Z6925,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2427,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3984,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z944,Z5713,Z944,Z944⟩,⟨(R Z1813 u100 100),Z7298,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2741 u54 54)⟩,⟨⟨(R u71 Z368 71),Z4761,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6059,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z7658 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u28 Z554 28),(R (R Z5040 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1274 121),Z6805,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2226,Z3425⟩,⟨⟨(R u71 Z736 71),Z5374,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 Z1554 32),(R Z6980 u52 52),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2446,Z3707⟩⟩,⟨⟨⟨Z293,Z4220,Z293,Z293⟩,⟨(R u28 Z972 28),(R (R Z5772 u60 60) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1879,Z7438,Z1879,Z1879⟩,Z2831⟩,⟨⟨(R u65 Z431 65),(R (R Z4857 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z6497,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2049 36),(R Z7725 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5111,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1341,Z6858,Z1341,Z1341⟩,(R u44 Z2255 44),Z3498⟩,⟨⟨Z785,Z5421,Z785,Z785⟩,⟨(R Z1601 u96 96),Z7055,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R Z2504 u110 110) u128 128),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z5498 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z7150 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632⟩,⟨⟨(R u71 Z324 71),Z4420,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1017 u92 92),Z5831,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1925,Z7500,Z1925,Z1925⟩,Z2866⟩,⟨⟨(R Z491 u66 66),(R (R Z4919 u60 60) u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u32 Z1193 32),Z6731,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2105,(R Z7810 u52 52),Z2105,Z2105⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z651,Z5204,Z651,Z651⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z6899 u52 52),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2401,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z5565,Z892,Z892⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z7258,(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,(R Z2663 u123 123)⟩,⟨⟨(R u7 Z340 7),(R (R Z4716 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1067,(R (R Z5866 u60 60) u124 124),Z1067,Z1067⟩,⟨Z1977,Z7582,Z1977,Z1977⟩,Z2911⟩,⟨⟨Z531,Z4975,Z531,Z531⟩,⟨Z1231,Z6784,Z1231,Z1231⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3372⟩,⟨⟨Z705,(R (R (R Z5301 u60 60) u114 114) u124 124),Z705,Z705⟩,⟨Z1484,Z6937,Z1484,Z1484⟩,Z2431,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4024,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z950,(R (R Z5736 u60 60) u124 124),Z950,Z950⟩,⟨Z1817,Z7321,Z1817,Z1817⟩,Z2758⟩,⟨⟨Z387,Z4791,Z387,Z387⟩,⟨(R u94 Z1104 94),Z6185,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2018 71),(R Z7687 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u44 Z561 44),(R (R (R Z5045 u60 60) u114 114) u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u121 Z1280 121),Z6831,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2236 u108 108) u123 123),Z3443⟩,⟨⟨(R u71 Z745 71),(R (R Z5388 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 Z1560 32),Z7001,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2451,Z3719⟩⟩,⟨⟨⟨Z297,(R (R Z4246 u60 60) u124 124),Z297,Z297⟩,⟨(R u28 Z978 28),Z5779,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1898,Z7454,Z1898,Z1898⟩,Z2848⟩,⟨⟨Z453,Z4867,Z453,Z453⟩,⟨(R u7 Z1146 7),Z6589,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,Z7770,Z2064,Z2064⟩,(R u57 Z3032 57)⟩,⟨⟨Z602,(R (R Z5155 u60 60) u124 124),Z602,Z602⟩,⟨(R u28 Z1348 28),Z6869,(R u28 Z1348 28),(R u28 Z1348 28)⟩,Z2308,Z3505⟩,⟨⟨Z797,(R (R Z5429 u60 60) u124 124),Z797,Z797⟩,⟨Z1605,Z7060,Z1605,Z1605⟩,(R u57 Z2509 57),Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40132 ok40132)
